/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/
#include "expr_parser.h"

#include <string.h>

#include <algorithm>
#include <iostream>
#include <set>
#include <unordered_set>

#include "base/check.h"
#include "base/output.h"
#include "type_checker.h"
#include "util/bitvector.h"

namespace ethos {

namespace {

bool stringToUnsigned(const std::string& str,
                      uint32_t& result,
                      std::ostream* os = nullptr)
{
  if (str.empty() || str.find_first_not_of("0123456789") != std::string::npos)
  {
    if (os != nullptr)
    {
      (*os) << "String is not a numeral.";
    }
    return false;
  }
  Integer parsed(str);
  if (!parsed.fitsUnsignedInt())
  {
    if (os != nullptr)
    {
      (*os) << "Numerals must fit into 32-bit unsigned integers.";
    }
    return false;
  }
  result = parsed.toUnsignedInt();
  return true;
}

/**
 * If str is of the form "bv<numeral>", return true and set val to the numeral.
 * This is the head symbol of the SMT-LIB indexed bit-vector constant family
 * (_ bv<numeral> <width>).
 */
bool isBitVectorConstantSymbol(const std::string& str, std::string& val)
{
  if (str.size() <= 2 || str.compare(0, 2, "bv") != 0
      || str.find_first_not_of("0123456789", 2) != std::string::npos)
  {
    return false;
  }
  val = str.substr(2);
  return true;
}

}  // namespace

/**
 * Definition of state identifiers when parsing terms
 *
 * This is required for non-recursive parsing of terms. Note that in SMT-LIB,
 * terms generally are of the form (...anything not involving terms... <term>*)
 * However, let-terms, match-terms, and terms appearing within attributes
 * for term annotations are exceptions to this.
 * Thus, in the main parsing loop in parseExpr below, we require tracking
 * the context we are in, which dictates how to setup parsing the term after
 * the current one.
 *
 * In each state, the stack frame contains a list of arguments `d_args`, which
 * give a recipe for the term we are parsing. The interpretation of args depends
 * on the context we are in, as documented below.
 */
enum class ParseCtx
{
  NONE,
  /**
   * NEXT_ARG: in context (<op> <term>* <term>
   * `args` contain the accumulated list of arguments.
   */
  NEXT_ARG,
  /**
   * Let bindings
   *
   * LET_NEXT_BIND: in context (let (<binding>* (<symbol> <term>
   *
   * LET_BODY: in context (let (<binding>*) <term>
   */
  LET_NEXT_BIND,
  LET_BODY,
  /**
   * Term annotations
   *
   * TERM_ANNOTATE_BODY: in context (! <term> <attribute>* <attribute>
   * `args` contains the term we parsed, which is modified based on the
   * attributes read.
   */
  TERM_ANNOTATE_BODY
};

ExprParser::ExprParser(Lexer& lex,
                       State& state,
                       bool isSignature,
                       bool isReference)
    : d_lex(lex),
      d_state(state),
      d_isSignature(isSignature),
      d_isReference(isReference)
{
  d_strToAttr[":implicit"] = Attr::IMPLICIT;
  d_strToAttr[":is_eq"] = Attr::IS_EQ;
  d_strToAttr[":type"] = Attr::TYPE;
  d_strToAttr[":list"] = Attr::LIST;
  d_strToAttr[":left-assoc"] = Attr::LEFT_ASSOC;
  d_strToAttr[":right-assoc"] = Attr::RIGHT_ASSOC;
  d_strToAttr[":left-assoc-nil"] = Attr::LEFT_ASSOC_NIL;
  d_strToAttr[":right-assoc-nil"] = Attr::RIGHT_ASSOC_NIL;
  d_strToAttr[":left-assoc-non-singleton-nil"] = Attr::LEFT_ASSOC_NS_NIL;
  d_strToAttr[":right-assoc-non-singleton-nil"] = Attr::RIGHT_ASSOC_NS_NIL;
  d_strToAttr[":chainable"] = Attr::CHAINABLE;
  d_strToAttr[":pairwise"] = Attr::PAIRWISE;
  d_strToAttr[":binder"] = Attr::BINDER;
  d_strToAttr[":let-binder"] = Attr::LET_BINDER;
  d_strToAttr[":arg-list"] = Attr::ARG_LIST;
  d_strToAttr[":opaque"] = Attr::OPAQUE;
  d_strToAttr[":syntax"] = Attr::SYNTAX;
  d_strToAttr[":restrict"] = Attr::RESTRICT;
  d_strToAttr[":sorry"] = Attr::SORRY;

  d_strToLiteralKind["<boolean>"] = Kind::BOOLEAN;
  d_strToLiteralKind["<numeral>"] = Kind::NUMERAL;
  d_strToLiteralKind["<decimal>"] = Kind::DECIMAL;
  d_strToLiteralKind["<rational>"] = Kind::RATIONAL;
  d_strToLiteralKind["<hexadecimal>"] = Kind::HEXADECIMAL;
  d_strToLiteralKind["<binary>"] = Kind::BINARY;
  d_strToLiteralKind["<string>"] = Kind::STRING;
}

class StackFrame
{
public:
  StackFrame(ParseCtx ctx, size_t nscopes = 0) : 
    d_ctx(ctx), d_nscopes(nscopes) {}
  StackFrame(ParseCtx ctx, size_t nscopes, const std::vector<Expr>& args) : 
    d_ctx(ctx), d_nscopes(nscopes), d_args(args) {}
  ParseCtx d_ctx;
  size_t d_nscopes;
  std::vector<Expr> d_args;
  /** Is this frame an SMT-LIB let, as opposed to eo::define? */
  bool d_isLet = false;
  /** The number of let terms this frame bound, see ExprParser::d_letTerms */
  size_t d_nletTerms = 0;
  /** The free variables of the let terms this frame bound */
  std::vector<const ExprValue*> d_letFreeVars;
  /**
   * True if this frame parses the indexed identifier (_ f i1 ... in) that is
   * the head of an application ((_ f i1 ... in) a1 ... am) in a reference
   * file. When this frame is closed, no term is built for it. Instead, its
   * arguments f, i1, ..., in are moved to the (empty) frame of the enclosing
   * application, which then also collects a1 ... am and is built as the
   * single application (f i1 ... in a1 ... am). See the close paren case.
   */
  bool d_flatten = false;
  void pop(State& s)
  {
    // process the scope change
    for (size_t i=0; i<d_nscopes; i++)
    {
      s.popScope();
    }
  }
};

Expr ExprParser::parseExpr()
{
  // the last parsed term
  Expr ret;
  // a request was made to update the current parse context
  bool needsUpdateCtx = false;
  // the last token we read
  Token tok;
  // The stack(s) containing the parse context, the number of scopes, and the
  // arguments for the current expression we are building.
  std::vector<StackFrame> pstack;
  // Let bindings, dynamically allocated for each let in scope.
  std::vector<std::vector<std::pair<std::string, Expr>>> letBinders;
  do
  {
    // At this point, we are ready to parse the next term
    tok = d_lex.nextToken();
    Expr currExpr;
    switch (tok)
    {
      // ------------------- open paren
      case Token::LPAREN:
      {
        tok = d_lex.nextToken();
        // True if the term is an application ((_ ...) ...).
        bool indexedHead = false;
        switch (tok)
        {
          case Token::LET:
          case Token::EVAL_DEFINE:
          {
            pstack.emplace_back(ParseCtx::LET_NEXT_BIND);
            // Only let, which is only lexed in reference files, is checked for
            // capture. eo::define is a macro, for which capture is intended.
            pstack.back().d_isLet = (tok == Token::LET);
            needsUpdateCtx = true;
            letBinders.emplace_back();
          }
          break;
          case Token::ATTRIBUTE:
            pstack.emplace_back(ParseCtx::TERM_ANNOTATE_BODY);
            break;
          case Token::LPAREN:
          {
            // we allow the syntax ((_ to begin a term
            pstack.emplace_back(ParseCtx::NEXT_ARG);
            indexedHead = true;
            tok = d_lex.nextToken();
            if (tokenStrToSymbol(tok) != "_" && tokenStrToSymbol(tok) != "as")
            {
              d_lex.parseError(
                  "Expected qualified identifier or indexed symbol as head of "
                  "apply");
            }
          }
          case Token::SYMBOL:
          case Token::QUOTED_SYMBOL:
          {
            // function identifier
            std::string name = tokenStrToSymbol(tok);
            // In reference files, (_ f i1 ... in) is an SMT-LIB indexed
            // identifier, which denotes the same term as the application
            // (f i1 ... in). This differs from Eunoia, where `_` denotes
            // higher-order application, which does *not* apply the desugaring
            // policy of f, e.g. its :opaque arguments. We thus drop the `_`
            // and parse the remainder as an ordinary application.
            if (d_isReference && name == "_")
            {
              // (_ bv<numeral> <width>) is the indexed bit-vector constant
              // family of the SMT-LIB theory FixedSizeBitVectors, which we
              // parse as the corresponding binary literal. Note that a symbol
              // of this form that is declared in the input takes precedence.
              std::string bvval;
              if (d_lex.peekToken() == Token::SYMBOL
                  && isBitVectorConstantSymbol(d_lex.tokenStr(), bvval)
                  && d_state.getVar(d_lex.tokenStr()).isNull())
              {
                d_lex.nextToken();
                uint32_t w = parseIntegerNumeral();
                if (w == 0)
                {
                  d_lex.parseError("Bit-vector literals must have positive width");
                }
                d_lex.eatToken(Token::RPAREN);
                BitVector bv(w, Integer(bvval));
                ret = d_state.mkLiteral(Kind::BINARY, bv.toString());
              }
              else
              {
                pstack.emplace_back(ParseCtx::NEXT_ARG);
                pstack.back().d_flatten = indexedHead;
              }
              break;
            }
            std::vector<Expr> args;
            Expr v = getVar(name);
            args.push_back(v);
            size_t nscopes = 0;
            // if a binder, read a variable list and push a scope
            Attr ck = d_state.getAttributeKind(v.getValue());
            if (ck==Attr::BINDER || ck==Attr::LET_BINDER)
            {
              // If it is a binder, immediately read the bound variable list.
              // We make calls to State::getBoundVar meaning the bound variables
              // are unique for each (name, type) pair.
              // We only do this if there are two left parentheses. Otherwise we
              // will parse a tuple term that stands for a symbolic bound
              // variable list. We do this because there are no terms that
              // begin ((... currently allowed in this parser.
              // Note we use nextToken here since we cannot peek more than once.
              tok = d_lex.nextToken();
              if (tok==Token::LPAREN)
              {
                tok = d_lex.peekToken();
                d_lex.reinsertToken(Token::LPAREN);
                if (tok==Token::LPAREN)
                {
                  if (ck==Attr::BINDER)
                  {
                    nscopes = 1;
                    d_state.pushScope();
                    std::vector<Expr> vs =
                        parseAndBindSortedVarList(Kind::NONE);
                    if (vs.empty())
                    {
                      d_lex.parseError("Expected non-empty sorted variable list");
                    }
                    ensureNoLetCapture(vs);
                    Expr vl = d_state.mkBinderList(v.getValue(), vs);
                    args.push_back(vl);
                  }
                  else
                  {
                    Assert (ck==Attr::LET_BINDER);
                    nscopes = 1;
                    d_state.pushScope();
                    std::vector<std::pair<Expr, Expr>> lls = parseAndBindLetList();
                    if (lls.empty())
                    {
                      d_lex.parseError("Expected non-empty let list");
                    }
                    std::vector<Expr> lvs;
                    for (const std::pair<Expr, Expr>& ll : lls)
                    {
                      lvs.push_back(ll.first);
                    }
                    ensureNoLetCapture(lvs);
                    Expr vl = d_state.mkLetBinderList(v.getValue(), lls);
                    args.push_back(vl);
                  }
                }
              }
              else
              {
                d_lex.reinsertToken(tok);
              }
            }
            pstack.emplace_back(ParseCtx::NEXT_ARG, nscopes, args);
          }
          break;
          case Token::UNTERMINATED_QUOTED_SYMBOL:
            d_lex.parseError("Expected SMT-LIBv2 operator", true);
            break;
          default:
            d_lex.unexpectedTokenError(tok, "Expected SMT-LIBv2 operator");
            break;
        }
      }
      break;
      // ------------------- close paren
      case Token::RPAREN:
      {
        // should only be here if we are expecting arguments
        if (pstack.empty() || pstack.back().d_ctx != ParseCtx::NEXT_ARG)
        {
          d_lex.unexpectedTokenError(
              tok, "Mismatched parentheses in SMT-LIBv2 term");
        }
        StackFrame& sf = pstack.back();
        // A function type requires a return type, i.e. (->) is not a term.
        if (sf.d_args.size() == 1 && sf.d_args[0] == d_state.getVar("->"))
        {
          d_lex.parseError("Expected a return type for ->");
        }
        // An explicit application requires an operator, i.e. (_) is not a
        // term. In a reference file the `_` was dropped above, so the frame
        // has no arguments at all; in Eunoia the `_` is the only one.
        if (sf.d_args.empty()
            || (sf.d_args.size() == 1 && sf.d_args[0] == d_state.getVar("_")))
        {
          d_lex.parseError("Expected an operator for _");
        }
        // The indexed identifier (_ f i1 ... in) at the head of an
        // application ((_ f i1 ... in) a1 ... am) of a reference file denotes
        // the application (f i1 ... in a1 ... am): its symbol and indices are
        // the first arguments of the application, which is thus constructed
        // once with all its arguments, e.g., an overload of f is resolved by
        // the types of all of them instead of the indices only.
        if (sf.d_flatten)
        {
          std::vector<Expr> args = sf.d_args;
          popFrame(sf);
          pstack.pop_back();
          Assert(!pstack.empty() && pstack.back().d_ctx == ParseCtx::NEXT_ARG
                 && pstack.back().d_args.empty());
          pstack.back().d_args = std::move(args);
          break;
        }
        // Construct the application term specified by tstack.back()
        ensureValidMacroApp(sf.d_args);
        ret = d_state.mkExpr(Kind::APPLY, sf.d_args);
        // A variable must have a name and a type. We check this here since
        // code that processes variables assumes they have two children,
        // whereas malformed applications of other builtin operators are
        // caught when type checking.
        if (ret.getKind() == Kind::VARIABLE && ret.getNumChildren() != 2)
        {
          d_lex.parseError("Expected two arguments to eo::var");
        }
        // (as t T), where t is not ambiguous, is resolved when it is
        // constructed, and thus requires T to be ground.
        if (ret.getKind() == Kind::AS_RETURN && ret.getNumChildren() == 2
            && !ret[1].isGround())
        {
          d_lex.parseError(
              "Expected a ground type for as on a symbol that is not "
              "ambiguous");
        }
        //typeCheck(ret);
        // pop the stack
        popFrame(sf);
        pstack.pop_back();
      }
      break;
      // ------------------- base cases
      case Token::SYMBOL:
      case Token::QUOTED_SYMBOL:
      {
        std::string name = tokenStrToSymbol(tok);
        ret = getVar(name);
        if (ret.getKind()==Kind::BUILTIN_CONST)
        {
          std::stringstream ss;
          ss << "Cannot use \"" << name << "\" as a first-class term.";
          d_lex.parseError(ss.str());
        }
      }
      break;
      case Token::INTEGER_LITERAL:
      {
        // normalize to rational if not signature and option is set
        if (!d_isSignature && d_state.getOptions().d_normalizeNumeral)
        {
          Rational r(d_lex.tokenStr());
          ret = d_state.mkLiteral(Kind::RATIONAL, r.toString());
        }
        else
        {
          ret = d_state.mkLiteral(Kind::NUMERAL, d_lex.tokenStr());
        }
      }
      break;
      case Token::DECIMAL_LITERAL:
      {
        // normalize to rational if not signature and option is set
        if (!d_isSignature && d_state.getOptions().d_normalizeDecimal)
        {
          // normalize from decimal
          Rational r = Rational::fromDecimal(d_lex.tokenStr());
          ret = d_state.mkLiteral(Kind::RATIONAL, r.toString());
        }
        else
        {
          ret = d_state.mkLiteral(Kind::DECIMAL, d_lex.tokenStr());
        }
      }
      break;
      case Token::RATIONAL_LITERAL:
      {
        std::string s = d_lex.tokenStr();
        size_t spos = s.find('/');
        if (spos != std::string::npos)
        {
          // Ensure the denominator contains a non-zero digit. We catch this here to
          // avoid a floating point exception in GMP. This exception will be caught
          // and given the standard error message below.
          if (s.find_first_not_of('0', spos + 1) == std::string::npos)
          {
            d_lex.parseError("Expected non-zero denominator", true);
          }
        }
        ret = d_state.mkLiteral(Kind::RATIONAL, s);
      }
      break;
      case Token::HEX_LITERAL:
      {
        std::string hexStr = d_lex.tokenStr();
        hexStr = hexStr.substr(2);
        // normalize to binary if not signature and option is set
        if (!d_isSignature && d_state.getOptions().d_normalizeHexadecimal)
        {
          // normalize from hexadecimal
          BitVector bv(hexStr, 16);
          ret = d_state.mkLiteral(Kind::BINARY, bv.toString());
        }
        else
        {
          ret = d_state.mkLiteral(Kind::HEXADECIMAL, hexStr);
        }
      }
      break;
      case Token::BINARY_LITERAL:
      {
        std::string binStr = d_lex.tokenStr();
        binStr = binStr.substr(2);
        ret = d_state.mkLiteral(Kind::BINARY, binStr);
      }
      break;
      case Token::STRING_LITERAL:
      {
        std::string s = d_lex.tokenStr();
        // note that control characters are rejected by the lexer
        unescapeString(s);
        // The lexer permits whitespace in string literals, following the
        // SMT-LIB syntax of string literals. However, like cvc5, we require
        // that the characters of the string itself are printable, so that
        // e.g. tab and newline must be encoded as escape sequences.
        for (char c : s)
        {
          if (static_cast<unsigned char>(c) < 32)
          {
            d_lex.parseError(
                "Illegal string character, whitespace other than space must "
                "be encoded as an escape sequence, e.g. \\u{9} for tab");
          }
        }
        // now, must run through String utility so that its unicode
        // handling is unique
        String str(s, true);
        ret = d_state.mkLiteral(Kind::STRING, str.toString());
      }
      break;
      case Token::TYPE:
      ret = d_state.mkType();
      break;
      case Token::BOOL_TYPE:
      ret = d_state.mkBoolType();
      break;
      case Token::UNTERMINATED_QUOTED_SYMBOL:
        d_lex.parseError("Expected SMT-LIBv2 term", true);
        break;
      default:
        d_lex.unexpectedTokenError(tok, "Expected SMT-LIBv2 term");
        break;
    }

    // Based on the current context, setup next parsed term.
    // We do this only if a context is allocated (!tstack.empty()) and we
    // either just finished parsing a term (!ret.isNull()), or otherwise have
    // indicated that we need to update the context (needsUpdateCtx).
    while (!pstack.empty() && (!ret.isNull() || needsUpdateCtx))
    {
      needsUpdateCtx = false;
      StackFrame& sf = pstack.back();
      switch (sf.d_ctx)
      {
        // ------------------------- argument lists
        case ParseCtx::NEXT_ARG:
        {
          Assert(!ret.isNull());
          // add it to the list of arguments and clear
          sf.d_args.push_back(ret);
          ret = d_null;
        }
        break;
        // ------------------------- let terms
        case ParseCtx::LET_NEXT_BIND:
        {
          // if we parsed a term, process it as a binding
          if (!ret.isNull())
          {
            Assert(!letBinders.empty());
            std::vector<std::pair<std::string, Expr>>& bs = letBinders.back();
            // add binding from the symbol to ret
            Assert(!bs.empty());
            bs.back().second = ret;
            ret = d_null;
            // close the current binding
            d_lex.eatToken(Token::RPAREN);
          }
          else
          {
            // eat the opening left parenthesis of the binding list
            d_lex.eatToken(Token::LPAREN);
          }
          // see if there is another binding
          if (d_lex.eatTokenChoice(Token::LPAREN, Token::RPAREN))
          {
            // (, another binding: setup parsing the next term
            // get the symbol and store in the ParseOp
            std::string name = parseSymbol();
            std::vector<std::pair<std::string, Expr>>& bs = letBinders.back();
            bs.emplace_back(name, Expr());
          }
          else
          {
            // ), we are now looking for the body of the let
            sf.d_ctx = ParseCtx::LET_BODY;
            sf.d_nscopes++;
            // push scope
            d_state.pushScope();
            // implement the bindings
            Assert(!letBinders.empty());
            std::vector<std::pair<std::string, Expr>>& bs =
                letBinders.back();
            for (std::pair<std::string, Expr>& b : bs)
            {
              bind(b.first, b.second);
              if (sf.d_isLet)
              {
                pushLetFreeVars(b.second, sf.d_letFreeVars);
                sf.d_nletTerms++;
              }
            }
            // done with the binders
            letBinders.pop_back();
          }
        }
        break;
        case ParseCtx::LET_BODY:
        {
          // the let body is the returned term
          d_lex.eatToken(Token::RPAREN);
          popFrame(sf);
          pstack.pop_back();
        }
        break;
        // ------------------------- annotated terms
        case ParseCtx::TERM_ANNOTATE_BODY:
        {
          // now parse attribute list
          AttrMap attrs;
          // NOTE parsing attributes may trigger recursive calls to this
          // method.
          parseAttributeList(Kind::NONE, ret, attrs);
          // process the attributes
          for (std::pair<const Attr, std::vector<Expr>>& a : attrs)
          {
            // all term attributes are ignored
            std::stringstream ss;
            ss << "Unprocessed attribute " << a.first;
            d_lex.warning(ss.str());
          }
          d_lex.eatToken(Token::RPAREN);
          // finished parsing attributes, ret is either nullptr if implicit,
          // or the term we parsed as the body of the annotation.
          popFrame(sf);
          pstack.pop_back();
        }
        break;
        default: break;
      }
    }
    // otherwise ret will be returned
  } while (!pstack.empty());
  return ret;
}

Expr ExprParser::parseType(bool allowQuoteArg, bool allowEval)
{
  if (allowQuoteArg)
  {
    Token tok = d_lex.nextToken();
    if (tok==Token::LPAREN)
    {
      tok = d_lex.nextToken();
      if (tok==Token::SYMBOL)
      {
        std::string s = d_lex.tokenStr();
        if (s=="eo::quote")
        {
          Expr t = parseExpr();
          if (t.getKind()!=Kind::PARAM)
          {
            d_lex.parseError("Expected a parameter as argument to eo::quote");
          }
          d_lex.eatToken(Token::RPAREN);
          return d_state.mkQuoteType(t);
        }
      }
      d_lex.reinsertToken(tok);
      d_lex.reinsertToken(Token::LPAREN);
    }
    else
    {
      d_lex.reinsertToken(tok);
    }
  }
  Expr e = parseExpr();
  // ensure it is a type
  typeCheck(e, d_state.mkType());
  // should not contain stuck term
  if (e.isEvaluatable())
  {
    if (e.isGround())
    {
      std::stringstream msg;
      msg << "Parsed type has an unevalated term:" << std::endl;
      msg << "Type: " << e << std::endl;
      d_lex.parseError(msg.str());
    }
    else if (!allowEval)
    {
      std::stringstream msg;
      msg << "Parsed type cannot contain evaluation in this context:"
          << std::endl;
      msg << "Type: " << e << std::endl;
      d_lex.parseError(msg.str());
    }
  }

  return e;
}

Expr ExprParser::parseFormula()
{
  Expr e = parseExpr();
  // ensure it has type Bool
  typeCheck(e, d_state.mkBoolType());
  return e;
  
}

std::vector<Expr> ExprParser::parseExprList()
{
  d_lex.eatToken(Token::LPAREN);
  std::vector<Expr> terms;
  Token tok = d_lex.nextToken();
  while (tok != Token::RPAREN)
  {
    d_lex.reinsertToken(tok);
    Expr t = parseExpr();
    terms.push_back(t);
    tok = d_lex.nextToken();
  }
  return terms;
}

std::vector<Expr> ExprParser::parseTypeList(bool allowQuoteArg)
{
  d_lex.eatToken(Token::LPAREN);
  std::vector<Expr> terms;
  Token tok = d_lex.nextToken();
  while (tok != Token::RPAREN)
  {
    d_lex.reinsertToken(tok);
    // never allow evaluation
    Expr t = parseType(allowQuoteArg, false);
    terms.push_back(t);
    tok = d_lex.nextToken();
  }
  return terms;
}

Expr ExprParser::parseExprPair()
{
  d_lex.eatToken(Token::LPAREN);
  Expr t1 = parseExpr();
  Expr t2 = parseExpr();
  d_lex.eatToken(Token::RPAREN);
  return d_state.mkPair(t1, t2);
}

std::string ExprParser::parseSymbolicExpr()
{
  std::stringstream ss;
  size_t nparen = 0;
  Token tok;
  do
  {
    tok = d_lex.nextToken();
    switch (tok)
    {
      case Token::LPAREN: nparen++; break;
      case Token::RPAREN: nparen--; break;
      case Token::EOF_TOK:
      {
        d_lex.parseError("Expected s-expression");
      }
      break;
      default: break;
    }
    ss << d_lex.tokenStr() << " ";
  }while (nparen!=0);
  return ss.str();
}

std::vector<Expr> ExprParser::parseExprPairList()
{
  d_lex.eatToken(Token::LPAREN);
  std::vector<Expr> terms;
  while (d_lex.eatTokenChoice(Token::LPAREN, Token::RPAREN))
  {
    Expr t1 = parseExpr();
    Expr t2 = parseExpr();
    Expr t = d_state.mkPair(t1, t2);
    terms.push_back(t);
    d_lex.eatToken(Token::RPAREN);
  }
  return terms;
}

std::vector<Expr> ExprParser::parseAndBindSortedVarList(Kind k)
{
  std::map<ExprValue*, AttrMap> amap;
  std::vector<Expr> vars = parseAndBindSortedVarList(k, amap);
  processAttributeMaps(amap);
  return vars;
}

std::vector<Expr> ExprParser::parseAndBindSortedVarList(
    Kind k, std::map<ExprValue*, AttrMap>& amap)
{
  std::vector<Expr> varList;
  d_lex.eatToken(Token::LPAREN);
  std::string name;
  Expr t;
  // while the next token is LPAREN, exit if RPAREN
  while (d_lex.eatTokenChoice(Token::LPAREN, Token::RPAREN))
  {
    name = parseSymbol();
    // do not allow quote or evaluation
    t = parseType(false, false);
    Expr v;
    bool isImplicit = false;
    if (k == Kind::NONE)
    {
      // lookup and type check
      v = d_state.getBoundVar(name, t);
      // bind it for now
      bind(name, v);
    }
    else
    {
      v = d_state.mkSymbol(Kind::PARAM, name, t);
      bind(name, v);
      // parse attribute list
      AttrMap& attrs = amap[v.getValue()];
      // all other parameter lists make fresh parameters, pass along the
      // parameter list kind k
      parseAttributeList(Kind::PARAM, v, attrs, k);
      if (attrs.find(Attr::IMPLICIT)!=attrs.end())
      {
        attrs.erase(Attr::IMPLICIT);
        isImplicit = true;
      }
    }
    d_lex.eatToken(Token::RPAREN);
    if (!isImplicit)
    {
      varList.push_back(v);
    }
  }
  return varList;
}

std::vector<std::pair<Expr, Expr>> ExprParser::parseAndBindLetList()
{
  std::vector<std::pair<Expr, Expr>> letList;
  d_lex.eatToken(Token::LPAREN);
  std::string name;
  Expr v, t, tt;
  // while the next token is LPAREN, exit if RPAREN
  while (d_lex.eatTokenChoice(Token::LPAREN, Token::RPAREN))
  {
    name = parseSymbol();
    t = parseExpr();
    d_lex.eatToken(Token::RPAREN);
    tt = typeCheck(t);
    v = d_state.getBoundVar(name, tt);
    letList.emplace_back(v, t);
  }
  // now perform the bindings, which bind to the variable, not its definition
  for (std::pair<Expr, Expr>& ll : letList)
  {
    // above, variables of the form (eo::var s T) should have been created
    Assert(ll.first.getKind() == Kind::VARIABLE
           && ll.first.getNumChildren() == 2
           && ll.first[0].getKind() == Kind::STRING);
    const Literal* lsym = ll.first[0].getValue()->asLiteral();
    bind(lsym->d_str.toString(), ll.first);
  }
  return letList;
}

std::string ExprParser::parseSymbol()
{
  Token tok = d_lex.nextToken();
  return tokenStrToSymbol(tok);
}

std::vector<std::string> ExprParser::parseSymbolList()
{
  d_lex.eatToken(Token::LPAREN);
  std::vector<std::string> symbols;
  Token tok = d_lex.nextToken();
  while (tok != Token::RPAREN)
  {
    d_lex.reinsertToken(tok);
    std::string sym = parseSymbol();
    symbols.push_back(sym);
    tok = d_lex.nextToken();
  }
  return symbols;
}

bool ExprParser::parseDatatypesDef(
    const std::vector<std::string>& dnames,
    const std::vector<size_t>& arities,
    std::map<const ExprValue*, std::vector<Expr>>& dts,
    std::map<const ExprValue*, std::vector<Expr>>& dtcons,
    std::unordered_set<const ExprValue*>& ambCons)
{
  Assert(dnames.size() == arities.size()
         || (dnames.size() == 1 && arities.empty()));
  // Declare the datatypes that are currently being defined as unresolved
  // types. If we do not know the arity of the datatype yet, we wait to
  // define it until parsing the preamble of its body, which may optionally
  // involve `par`. This is limited to the case of single datatypes defined
  // via declare-datatype, and hence no datatype body is parsed without
  // having all types declared. This ensures we can parse datatypes with
  // nested recursion, e.g. datatypes D having a subfield type
  // (Array Int D).
  std::vector<Expr> dtlist;
  for (unsigned i = 0, dsize = dnames.size(); i < dsize; i++)
  {
    if (i >= arities.size())
    {
      // do not know the arity yet
      continue;
    }
    // make the datatype, which has the given arity
    Expr t = d_state.mkTypeConstant(dnames[i], arities[i]);
    // bind
    ensureNoMacroOverload(dnames[i], t);
    if (!d_state.bind(dnames[i], t))
    {
      return false;
    }
    dtlist.push_back(t);
  }
  // while we get another datatype declaration, or close the list
  Token tok = d_lex.nextToken();
  size_t i = 0;
  while (tok == Token::LPAREN)
  {
    std::vector<Expr> params;
    if (i >= dnames.size())
    {
      d_lex.parseError("Too many datatypes defined in this block.");
    }
    tok = d_lex.nextToken();
    bool pushedScope = false;
    if (tok == Token::PAR)
    {
      pushedScope = true;
      d_state.pushScope();
      std::vector<std::string> symList = parseSymbolList();
      if (symList.empty())
      {
        d_lex.parseError("Expected non-empty parameter list");
      }
      // parameters are type variables
      for (const std::string& sym : symList)
      {
        Expr t = d_state.mkSymbol(Kind::PARAM, sym, d_state.mkType());
        ensureNoMacroOverload(sym, t);
        if (!d_state.bind(sym, t))
        {
          return false;
        }
        params.push_back(t);
      }
    }
    else
    {
      d_lex.reinsertToken(tok);
      // we will parse the parentheses-enclosed construct list below
      d_lex.reinsertToken(Token::LPAREN);
    }
    // whether the datatype name was bound in the scope of its parameters
    bool rebindDt = false;
    if (i >= arities.size())
    {
      // if the arity is not yet fixed, bind it now
      Expr t = d_state.mkTypeConstant(dnames[i], params.size());
      // bind
      ensureNoMacroOverload(dnames[i], t);
      if (!d_state.bind(dnames[i], t))
      {
        return false;
      }
      dtlist.push_back(t);
      // if we are in the scope of parameters, we must rebind it after the
      // scope is popped below
      rebindDt = pushedScope;
    }
    else if (arities[i] >= 0 && params.size() != arities[i])
    {
      // if the arity was fixed by prelude and is not equal to the number of
      // parameters
      d_lex.parseError("Wrong number of parameters for datatype.");
    }
    // read constructor definition list, populate into the current datatype
    Expr& dt = dtlist[i];
    Expr dti = dt;
    if (!params.empty())
    {
      std::vector<Expr> dapp;
      dapp.push_back(dt);
      dapp.insert(dapp.end(), params.begin(), params.end());
      dti = d_state.mkExpr(Kind::APPLY, dapp);
    }
    std::vector<std::pair<std::string, Expr>> toBind;
    if (rebindDt)
    {
      toBind.emplace_back(dnames[i], dt);
    }
    std::vector<Expr>& clist = dts[dt.getValue()];
    parseConstructorDefinitionList(dti, clist, dtcons, toBind, ambCons, params);
    if (pushedScope)
    {
      d_lex.eatToken(Token::RPAREN);
      d_state.popScope();
    }
    for (std::pair<std::string, Expr>& b : toBind)
    {
      ensureNoMacroOverload(b.first, b.second);
      if (!d_state.bind(b.first, b.second))
      {
        return false;
      }
    }
    tok = d_lex.nextToken();
    i++;
  }
  if (dtlist.size() != dnames.size())
  {
    d_lex.unexpectedTokenError(tok, "Wrong number of datatypes provided.");
  }
  d_lex.reinsertToken(tok);
  return true;
}

void ExprParser::parseConstructorDefinitionList(
    Expr& dt,
    std::vector<Expr>& conslist,
    std::map<const ExprValue*, std::vector<Expr>>& dtcons,
    std::vector<std::pair<std::string, Expr>>& toBind,
    std::unordered_set<const ExprValue*>& ambCons,
    const std::vector<Expr>& params)
{
  d_lex.eatToken(Token::LPAREN);
  Expr boolType = d_state.mkBoolType();
  // parse another constructor or close the list
  while (d_lex.eatTokenChoice(Token::LPAREN, Token::RPAREN))
  {
    std::string name = parseSymbol();
    std::vector<Expr> typelist;
    std::vector<Expr> sels;
    // parse another selector or close the current constructor
    while (d_lex.eatTokenChoice(Token::LPAREN, Token::RPAREN))
    {
      std::string id = parseSymbol();
      Expr t = parseType();
      typelist.push_back(t);
      Expr stype = d_state.mkFunctionType({dt}, t);
      Expr sel = d_state.mkSymbol(Kind::CONST, id, stype);
      toBind.emplace_back(id,sel);
      sels.push_back(sel);
      d_lex.eatToken(Token::RPAREN);
    }
    bool isAmb = false;
    Expr ctype = d_state.mkFunctionType(typelist, dt);
    if (!params.empty())
    {
      // if this is an ambiguous datatype constructor, we add (Quote T)
      // as the first argument type.
      std::vector<Expr> pargs = Expr::getVariables(typelist);
      Expr fv = findFreeVar(dt, pargs);
      Trace("param-dt") << "Parameteric datatype constructor: " << name;
      Trace("param-dt") << (fv.isNull() ? " un" : " ") << "ambiguous"
                        << std::endl;
      if (!fv.isNull())
      {
        // use the mkDisambiguatedType utility
        ctype = d_state.mkDisambiguatedType(dt, ctype, name);
        isAmb = true;
      }
    }
    Expr cons = d_state.mkSymbol(Kind::CONST, name, ctype);
    toBind.emplace_back(name, cons);
    conslist.push_back(cons);
    dtcons[cons.getValue()] = sels;
    if (isAmb)
    {
      ambCons.insert(cons.getValue());
    }
  }
}

std::string ExprParser::parseKeyword()
{
  d_lex.eatToken(Token::KEYWORD);
  std::string s = d_lex.tokenStr();
  // strip off the initial colon
  return s.erase(0, 1);
}

uint32_t ExprParser::parseIntegerNumeral()
{
  d_lex.eatToken(Token::INTEGER_LITERAL);
  return tokenStrToUnsigned();
}

uint32_t ExprParser::tokenStrToUnsigned()
{
  // forbid leading zeroes?
  std::string token = d_lex.tokenStr();
  if (token.size() > 1 && token[0] == '0')
  {
    d_lex.parseError("Numeral with leading zeroes are forbidden");
  }
  uint32_t result = 0;
  if (!stringToUnsigned(token, result))
  {
    std::stringstream ss;
    ss << "Failed to parse numeral. ";
    stringToUnsigned(token, result, &ss);
    d_lex.parseError(ss.str());
  }
  return result;
}

std::string ExprParser::tokenStrToSymbol(Token tok)
{
  std::string id;
  switch (tok)
  {
    case Token::SYMBOL: id = d_lex.tokenStr(); break;
    case Token::QUOTED_SYMBOL:
      id = d_lex.tokenStr();
      // strip off the quotes
      id = id.erase(0, 1);
      id = id.erase(id.size() - 1, 1);
      break;
    case Token::UNTERMINATED_QUOTED_SYMBOL:
      d_lex.parseError("Expected SMT-LIBv2 symbol", true);
      break;
    default:
      d_lex.unexpectedTokenError(tok, "Expected SMT-LIBv2 symbol");
      break;
  }
  return id;
}

std::string ExprParser::parseStr(bool unescape)
{
  d_lex.eatToken(Token::STRING_LITERAL);
  std::string s = d_lex.tokenStr();
  if (unescape)
  {
    unescapeString(s);
  }
  return s;
}

void ExprParser::parseAttributeList(
    Kind k, Expr& e, AttrMap& attrs, Kind plk)
{
  std::map<std::string, Attr>::iterator its;
  // while the next token is KEYWORD, exit if RPAREN
  while (d_lex.eatTokenChoice(Token::KEYWORD, Token::RPAREN))
  {
    std::string key = d_lex.tokenStr();
    its = d_strToAttr.find(key);
    Expr val;
    if (its==d_strToAttr.end())
    {
      // parse and skip value if it exists
      Token tok = d_lex.peekToken();
      if (tok!=Token::KEYWORD && tok!=Token::RPAREN)
      {
        parseSymbolicExpr();
      }
      // store dummy, to mark that we read an attribute
      Warning() << "Unsupported attribute " << key << std::endl;
      attrs[Attr::NONE].push_back(val);
      continue;
    }
    Attr a = its->second;
    bool handled = false;
    // split on the context of the attribute, as given by a kind
    switch (k)
    {
      case Kind::PROOF_RULE:
      {
        // attributes on declare-rule
        if (a==Attr::SORRY)
        {
          handled = true;
          d_state.markProofRuleSorry(e.getValue());
        }
      }
        break;
      case Kind::PARAM:
      {
        // attributes on parameters
        if (a == Attr::LIST)
        {
          // list is always handled in all contexts and is processed
          // immediately. We process immediately to ensure that
          // e.g. if this parameter occurs in a type of another parameter
          // we are parsing, it is handled as list.
          d_state.markConstructorKind(e, a, d_null);
          continue;
        }
        // parameter lists of define and declare-parameterized-const
        // allow for several attributes
        if (plk == Kind::CONST || plk == Kind::LAMBDA)
        {
          handled = true;
          switch (a)
          {
            case Attr::IMPLICIT:
            case Attr::OPAQUE:
              // requires no value
              break;
            case Attr::RESTRICT:
              // requires an expression that follows
              val = parseExpr();
              break;
            case Attr::SYNTAX:
              // ignores the literal kind
              parseLiteralKind();
              break;
            default: handled = false; break;
          }
        }
      }
        break;
      case Kind::CONST:
      {
        // attributes on declare-const
        switch (a)
        {
          case Attr::RIGHT_ASSOC:
          case Attr::LEFT_ASSOC:
            // requires no value
            handled = true;
            break;
          case Attr::RIGHT_ASSOC_NIL:
          case Attr::LEFT_ASSOC_NIL:
          case Attr::RIGHT_ASSOC_NS_NIL:
          case Attr::LEFT_ASSOC_NS_NIL:
          {
            // requires an expression that follows
            handled = true;
            val = parseExpr();
          }
            break;
          case Attr::CHAINABLE:
          case Attr::PAIRWISE:
          case Attr::BINDER:
          case Attr::ARG_LIST:
          {
            // requires an operator that follows
            handled = true;
            val = parseExpr();
            ensureNotOverloaded(key, val);
          }
            break;
          case Attr::LET_BINDER:
          {
            // requires a pair of operators that follows
            handled = true;
            val = parseExprPair();
            ensureNotOverloaded(key, val[0]);
            ensureNotOverloaded(key, val[1]);
          }
            break;
            default: break;
        }
      }
        break;
      case Kind::LAMBDA:
      {
        Assert(!e.isNull());
        if (a==Attr::TYPE)
        {
          handled = true;
          val = parseExpr();
          // run type checking
          typeCheck(e, val);
        }
        else if (a == Attr::IS_EQ)
        {
          handled = true;
          val = parseExpr();
          if (e != val)
          {
            std::stringstream msg;
            msg << "Terms are not equal:" << std::endl;
            msg << "Expression: " << e << std::endl;
            msg << "Target expression: " << val << std::endl;
            d_lex.parseError(msg.str());
          }
        }
      }
        break;
      default:
        break;
    }
    if (!handled)
    {
      d_lex.parseError("Unhandled attribute " + key);
    }
    attrs[its->second].push_back(val);
  }
  d_lex.reinsertToken(Token::RPAREN);
}

Kind ExprParser::parseLiteralKind()
{
  std::string name = parseSymbol();
  std::map<std::string, Kind>::iterator it = d_strToLiteralKind.find(name);
  if (it==d_strToLiteralKind.end())
  {
    std::stringstream ss;
    ss << "Unknown literal kind " << name;
    d_lex.parseError(ss.str());
  }
  return it->second;
}

void ExprParser::unescapeString(std::string& s)
{
  // strip off the quotes
  s = s.erase(0, 1);
  s = s.erase(s.size() - 1, 1);
  for (size_t i = 0, ssize = s.size(); i < ssize; i++)
  {
    if ((unsigned)s[i] > 127 && !isprint(s[i]))
    {
      d_lex.parseError(
          "Extended/unprintable characters are not "
          "part of SMT-LIB, and they must be encoded "
          "as escape sequences");
    }
  }
  size_t dst = 0;
  for (size_t src = 0; src<s.size(); ++src, ++dst)
  {
    s[dst] = s[src];
    if (s[src]=='"')
    {
      ++src;
    }
  }
  s.erase(dst);
}

Expr ExprParser::getVar(const std::string& name)
{
  Expr ret = d_state.getVar(name);
  if (ret.isNull())
  {
    std::stringstream ss;
    ss << "Could not find symbol " << name;
    if (name == "let" && !d_isSignature)
    {
      ss << ". Note that let is "
         << (d_isReference ? "not supported in reference files when the "
                             "option --no-parse-let is set"
                           : "not supported in proofs")
         << ".";
    }
    else if (name == "eo" && !d_isSignature)
    {
      // ':' is not a symbol character outside of signatures, so for eo::add
      // the lexer returns the symbol eo, and we look it up here before the
      // lexer reaches ::add (which it would reject, see Lexer). We give the
      // hint here for this common case; the lexer gives it in other positions,
      // e.g. (declare-const eo::x Bool) or when eo is declared.
      ss << ". Note that Eunoia builtin symbols (eo::) are not supported in "
         << (d_isReference ? "reference files" : "proofs") << ".";
    }
    d_lex.parseError(ss.str());
  }
  return ret;
}

Expr ExprParser::getProofRule(const std::string& name)
{
  Expr v = d_state.getProofRule(name);
  if (v.isNull())
  {
    std::stringstream ss;
    ss << "Could not find proof rule " << name;
    d_lex.parseError(ss.str());
  }
  if (v.getKind() != Kind::PROOF_RULE)
  {
    std::stringstream ss;
    ss << "Expected proof rule for " << name;
    d_lex.parseError(ss.str());
  }
  return v;
}

const std::vector<const ExprValue*>& ExprParser::getFreeVars(const Expr& t)
{
  std::vector<const ExprValue*> visit{t.getValue()};
  do
  {
    const ExprValue* cur = visit.back();
    if (d_freeVarCache.find(cur) != d_freeVarCache.end())
    {
      visit.pop_back();
      continue;
    }
    if (cur->getKind() == Kind::VARIABLE)
    {
      d_freeVarCacheTerms.emplace_back(cur);
      d_freeVarCache[cur] = {cur};
      visit.pop_back();
      continue;
    }
    // compute the free variables of the children first
    bool childrenDone = true;
    for (const ExprValue* c : cur->getChildren())
    {
      if (d_freeVarCache.find(c) == d_freeVarCache.end())
      {
        visit.push_back(c);
        childrenDone = false;
      }
    }
    if (!childrenDone)
    {
      continue;
    }
    visit.pop_back();
    // keep cur alive while it is in the cache
    d_freeVarCacheTerms.emplace_back(cur);
    std::set<const ExprValue*> fvs;
    // A binder application has the form ((f vl) body), where the variables
    // of vl are bound in body. Applications of :let-binder are conservatively
    // treated as not binding anything.
    const ExprValue* op = cur->getNumChildren() == 2 ? (*cur)[0] : nullptr;
    if (cur->getKind() == Kind::APPLY && op != nullptr
        && op->getKind() == Kind::APPLY
        && op->getNumChildren() == 2
        && d_state.getAttributeKind((*op)[0]) == Attr::BINDER)
    {
      const std::vector<const ExprValue*>& bvs = d_freeVarCache[(*op)[1]];
      for (const ExprValue* v : d_freeVarCache[(*cur)[1]])
      {
        if (std::find(bvs.begin(), bvs.end(), v) == bvs.end())
        {
          fvs.insert(v);
        }
      }
    }
    else
    {
      for (const ExprValue* c : cur->getChildren())
      {
        const std::vector<const ExprValue*>& cfvs = d_freeVarCache[c];
        fvs.insert(cfvs.begin(), cfvs.end());
      }
    }
    d_freeVarCache[cur].assign(fvs.begin(), fvs.end());
  } while (!visit.empty());
  return d_freeVarCache[t.getValue()];
}

void ExprParser::pushLetFreeVars(const Expr& t,
                                 std::vector<const ExprValue*>& fvs)
{
  d_letTerms.push_back(t);
  for (const ExprValue* v : getFreeVars(t))
  {
    d_letFreeVarCount[v]++;
    fvs.push_back(v);
  }
}

void ExprParser::popFrame(StackFrame& sf)
{
  sf.pop(d_state);
  for (const ExprValue* v : sf.d_letFreeVars)
  {
    std::unordered_map<const ExprValue*, size_t>::iterator it =
        d_letFreeVarCount.find(v);
    Assert(it != d_letFreeVarCount.end() && it->second > 0);
    if (--it->second == 0)
    {
      d_letFreeVarCount.erase(it);
    }
  }
  Assert(d_letTerms.size() >= sf.d_nletTerms);
  d_letTerms.resize(d_letTerms.size() - sf.d_nletTerms);
  // the cache is only used while a let is in scope
  if (d_letTerms.empty() && !d_freeVarCache.empty())
  {
    d_freeVarCache.clear();
    d_freeVarCacheTerms.clear();
  }
}

void ExprParser::ensureNoLetCapture(const std::vector<Expr>& vs)
{
  if (d_letFreeVarCount.empty())
  {
    return;
  }
  for (const Expr& v : vs)
  {
    if (d_letFreeVarCount.find(v.getValue()) != d_letFreeVarCount.end())
    {
      std::stringstream ss;
      ss << "The variable " << v
         << " is bound in the scope of a let whose term has it as a free "
            "variable. Since let does not rename bound variables, this may "
            "capture the variable. Rename the bound variable.";
      d_lex.parseError(ss.str());
    }
  }
}

void ExprParser::markReferenceMacro(const Expr& lam, const std::string& name)
{
  Assert(lam.getKind() == Kind::LAMBDA);
  d_refMacros[lam.getValue()] = std::pair<Expr, std::string>(lam, name);
}

void ExprParser::ensureNoMacroOverload(const std::string& name, const Expr& e)
{
  if (d_refMacros.empty())
  {
    return;
  }
  // Since a macro is never overloaded, the name of a macro is bound to it
  // until it is forgotten, e.g. by a reset.
  Expr prev = d_state.getVar(name);
  if (prev.isNull())
  {
    return;
  }
  if (d_refMacros.find(e.getValue()) != d_refMacros.end())
  {
    d_lex.parseError("The definition of " + name
                     + " has the name of another symbol, which is not "
                       "supported when definitions are expanded.");
  }
  if (d_refMacros.find(prev.getValue()) != d_refMacros.end())
  {
    d_lex.parseError("The symbol " + name
                     + " has the name of a definition, which is not supported "
                       "when definitions are expanded.");
  }
}

void ExprParser::ensureNotOverloaded(const std::string& key, const Expr& op)
{
  if (!isSymbol(op.getKind()) || d_state.isOverloaded(op))
  {
    std::stringstream ss;
    ss << "Expected a symbol that is not overloaded for " << key << ", got "
       << op;
    d_lex.parseError(ss.str());
  }
}

const ExprValue* ExprParser::getBinderList(const ExprValue* t) const
{
  // (f vl b1 ... bn) is curried as (...((f vl) b1) ... bn), where vl is in
  // scope in each bi, thus each of its applications to some bi is a binder
  // application.
  if (t->getKind() != Kind::APPLY || t->getNumChildren() != 2)
  {
    return nullptr;
  }
  const ExprValue* op = (*t)[0];
  while (op->getKind() == Kind::APPLY && op->getNumChildren() == 2)
  {
    Attr a = d_state.getAttributeKind((*op)[0]);
    if (a == Attr::BINDER || a == Attr::LET_BINDER)
    {
      return (*op)[1];
    }
    op = (*op)[0];
  }
  return nullptr;
}

void ExprParser::ensureValidMacroApp(const std::vector<Expr>& args)
{
  if (d_refMacros.empty())
  {
    return;
  }
  // A macro is only expanded as the head of an application to one argument
  // per parameter. Elsewhere it would remain a lambda, which may be applied
  // later, e.g. in the body of a macro it is an argument of, and then be
  // expanded without the check below. Applications are constructed bottom-up,
  // so checking the arguments of every application covers every use.
  for (size_t i = 1, nargs = args.size(); i < nargs; i++)
  {
    auto ita = d_refMacros.find(args[i].getValue());
    if (ita != d_refMacros.end())
    {
      d_lex.parseError("The definition of " + ita->second.second
                       + " is used as an argument, which is not supported "
                         "when definitions are expanded.");
    }
  }
  const ExprValue* hd = args[0].getValue();
  auto itm = d_refMacros.find(hd);
  if (itm == d_refMacros.end())
  {
    return;
  }
  const std::vector<ExprValue*>& params = (*hd)[0]->getChildren();
  if (params.size() != args.size() - 1)
  {
    std::stringstream ss;
    ss << "The definition of " << itm->second.second << " is applied to "
       << (args.size() - 1) << " arguments, but has " << params.size()
       << " parameters. Only applications to one argument per parameter are "
          "supported when definitions are expanded.";
    d_lex.parseError(ss.str());
  }
  // The variables free in the argument for each parameter, for the parameters
  // whose argument has any. Only these parameters can lead to a capture.
  std::vector<std::pair<const ExprValue*, std::vector<const ExprValue*>>> afvs;
  for (size_t i = 0, nparams = params.size(); i < nparams; i++)
  {
    const std::vector<const ExprValue*>& fvs = getFreeVars(args[i + 1]);
    if (!fvs.empty())
    {
      afvs.emplace_back(params[i], fvs);
    }
  }
  if (afvs.empty())
  {
    return;
  }
  // A binder ((f vl) b) in the body captures the variables of vl that are free
  // in the argument for a parameter occurring in b. Parameters are never
  // bound, thus a parameter occurs in b if and only if it is free in b. A
  // subterm with no parameters cannot lead to a capture.
  std::unordered_set<const ExprValue*> visited;
  std::vector<Expr> visit{Expr((*hd)[1])};
  while (!visit.empty())
  {
    Expr cur = visit.back();
    visit.pop_back();
    if (cur.isGround() || !visited.insert(cur.getValue()).second)
    {
      continue;
    }
    for (size_t i = 0, nchildren = cur.getNumChildren(); i < nchildren; i++)
    {
      visit.push_back(cur[i]);
    }
    const ExprValue* vl = getBinderList(cur.getValue());
    if (vl == nullptr)
    {
      continue;
    }
    // The variables bound by vl once the arguments are substituted, which
    // include the variables of the arguments for the parameters in vl.
    Expr evl(vl);
    std::vector<const ExprValue*> bvs = getFreeVars(evl);
    for (const std::pair<const ExprValue*, std::vector<const ExprValue*>>& a :
         afvs)
    {
      if (Expr::hasVariable(evl, {a.first}))
      {
        bvs.insert(bvs.end(), a.second.begin(), a.second.end());
      }
    }
    Expr b = cur[1];
    for (const std::pair<const ExprValue*, std::vector<const ExprValue*>>& a :
         afvs)
    {
      auto v = std::find_first_of(
          a.second.begin(), a.second.end(), bvs.begin(), bvs.end());
      if (v == a.second.end() || !Expr::hasVariable(b, {a.first}))
      {
        continue;
      }
      std::stringstream ss;
      ss << "Expanding the definition of " << itm->second.second
         << " would capture the variable " << Expr(*v)
         << ", which is free in the argument for its parameter "
         << Expr(a.first)
         << " and bound in its body. Since definitions are expanded "
            "without renaming bound variables, rename the bound variable.";
      d_lex.parseError(ss.str());
    }
  }
}

void ExprParser::bind(const std::string& name, Expr& e)
{
  ensureNoMacroOverload(name, e);
  if (!d_state.bind(name, e))
  {
    std::stringstream ss;
    ss << "Failed to bind symbol " << name
       << ", since the symbol has already been defined";
    d_lex.parseError(ss.str());
  }
}

Expr ExprParser::typeCheck(Expr& e)
{
  // type check immediately
  const Expr& v = d_state.getTypeChecker().getType(e);
  if (v.isNull())
  {
    // we allocate stringstream for error messages only when an error occurs
    // thus, we require recomputing the error message here.
    std::stringstream ss;
    d_state.getTypeChecker().getType(e, &ss);
    std::stringstream msg;
    msg << "Type checking failed:" << std::endl;
    msg << "Expression: " << e << std::endl;
    msg << "Message: " << ss.str() << std::endl;
    d_lex.parseError(msg.str());
  }
  return v;
}

Expr ExprParser::typeCheck(Expr& e, const Expr& expected)
{
  Expr et = typeCheck(e);
  if (et!=expected)
  {
    std::stringstream msg;
    msg << "Expression of unexpected type:" << std::endl;
    msg << "Expression: " << e << std::endl;
    msg << "      Type: " << et << std::endl;
    msg << "  Expected: " << expected << std::endl;
    d_lex.parseError(msg.str());
  }
  return et;
}

void ExprParser::typeCheckProgramPair(Expr& pat,
                                      Expr& ret,
                                      bool checkPreservation)
{
  // ensure the right hand side is bound by the left hand side
  std::vector<Expr> bvs = Expr::getVariables(pat);
  ensureBound(ret, bvs);
  for (size_t i = 1, nchildren = pat.getNumChildren(); i < nchildren; i++)
  {
    Expr ecc = pat[i];
    if (ecc.isEvaluatable())
    {
      std::stringstream ss;
      ss << "Cannot match on evaluatable subterm " << pat[i];
      d_lex.parseError(ss.str());
    }
  }
}

void ExprParser::typeCheckProgramFwdDecl(Expr& prevProg,
                                         Expr& newType,
                                         const std::string& progName)
{
  const Expr& prevType = d_state.getTypeChecker().getType(prevProg);
  if (prevType == newType)
  {
    // already ok, return
    return;
  }
  // rename the old variables to the new ones
  std::vector<Expr> vso = Expr::getVariables(prevType);
  std::vector<Expr> vsn = Expr::getVariables(newType);
  if (vso.size() == vsn.size())
  {
    Ctx ctx;
    for (size_t i = 0, nvars = vso.size(); i < nvars; i++)
    {
      ctx[vso[i].getValue()] = vsn[i].getValue();
    }
    if (d_state.getTypeChecker().evaluate(prevType.getValue(), ctx) == newType)
    {
      // same after renaming, return
      return;
    }
  }
  std::stringstream ss;
  ss << "Forward declaration of program " << progName << " had different type.";
  d_lex.parseError(ss.str());
}

Expr ExprParser::findFreeVar(const Expr& e, const std::vector<Expr>& bvs)
{
  std::vector<Expr> efv = Expr::getVariables(e);
  for (const Expr& v : efv)
  {
    if (std::find(bvs.begin(), bvs.end(), v)==bvs.end())
    {
      // ignore distinguished variables
      if (v == d_state.mkSelf())
      {
        continue;
      }
      return v;
    }
  }
  return d_null;
}

void ExprParser::ensureBound(const Expr& e, const std::vector<Expr>& bvs)
{
  Expr v = findFreeVar(e, bvs);
  if (!v.isNull())
  {
    std::stringstream msg;
    msg << "Unexpected free parameter in expression:" << std::endl;
    msg << "      Expression: " << e << std::endl;
    msg << "  Free parameter: " << v << std::endl;
    msg << "Bound parameters: " << bvs << std::endl;
    d_lex.parseError(msg.str());
  }
}

void ExprParser::processAttributeMaps(const std::map<ExprValue*, AttrMap>& amap)
{
  // process the attribute map, which may mark the parameter as a list
  for (const std::pair<ExprValue* const, AttrMap>& as : amap)
  {
    Attr ck = Attr::NONE;
    Expr cons;
    processAttributeMap(as.second, ck, cons);
    if (ck != Attr::NONE)
    {
      Expr v(as.first);
      d_state.markConstructorKind(v, ck, cons);
    }
  }
}

void ExprParser::processAttributeMap(const AttrMap& attrs, Attr& ck, Expr& cons)
{
  ck = Attr::NONE;
  for (const std::pair<const Attr, std::vector<Expr>>& a : attrs)
  {
    for (const Expr& av : a.second)
    {
      if (isConstructorKindAttr(a.first))
      {
        if (ck!=Attr::NONE)
        {
          std::stringstream ss;
          ss << "Cannot set multiple constructor types ";
          ss << "(" << ck << " and " << a.first << ")" << std::endl;
          d_lex.warning(ss.str());
          continue;
        }
        // it specifies how to construct terms involving this term
        // if the constructor spec is non-ground, make a lambda
        if (!av.isNull() && !av.isGround())
        {
          if (a.first == Attr::BINDER || a.first == Attr::LET_BINDER)
          {
            // binder lists are constructed directly from the constructors,
            // which hence cannot depend on parameters.
            std::stringstream ss;
            ss << "The constructors given by "
               << (a.first == Attr::BINDER ? ":binder" : ":let-binder")
               << " cannot depend on parameters";
            d_lex.parseError(ss.str());
          }
          std::vector<Expr> params = Expr::getVariables(av);
          Assert (!params.empty());
          cons = d_state.mkParameterized(av.getValue(), params);
        }
        else
        {
          cons = av;
        }
        ck = a.first;
      }
      else
      {
        std::stringstream ss;
        ss << "Unhandled attribute " << a.first << std::endl;
        d_lex.warning(ss.str());
      }
    }
  }
}

}  // namespace ethos
