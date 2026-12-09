/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/
#ifndef EXPR_PARSER_H
#define EXPR_PARSER_H

#include "expr.h"
#include "state.h"
#include "lexer.h"
#include "attr.h"

#include <unordered_map>
#include <unordered_set>

namespace ethos {

class StackFrame;

/**
 * The smt2 term parser, which parses terms, sorts, symbol expressions
 * and other miscellaneous expressions from the SMT2 language. It reads
 * from the given lexer.
 */
class ExprParser
{
 public:
  ExprParser(Lexer& lex, State& state, bool isSignature, bool isReference);
  virtual ~ExprParser() {}

  /** Parses a term <term> */
  Expr parseExpr();
  /**
   * Parses a type <type>. We reject types that are ground and evaluatable.
   * @param allowQuoteArg If true, we also permit (eo::quote <term>).
   * @param allowEval If true, we permit the term to be evaluatable.
   */
  Expr parseType(bool allowQuoteArg = false, bool allowEval = true);
  /** Parses a formula <formula> (term of Boolean type). */
  Expr parseFormula();
  /** Parses an SMT-LIB term pair */
  Expr parseExprPair();
  /** Parses a symbolic expression */
  std::string parseSymbolicExpr();
  /** Parses parentheses-enclosed term list (<term>*) */
  std::vector<Expr> parseExprList();
  /**
   * Parses parentheses-enclosed term list (<type>*).
   * Note that we never allow evaluation in types in this list.
   * @param allowQuoteArg If true, we also permit (eo::quote t).
   */
  std::vector<Expr> parseTypeList(bool allowQuoteArg = false);
  /** Parses parentheses-enclosed term list ((<term> <term>)*) */
  std::vector<Expr> parseExprPairList();
  /**
   * Parse parentheses-enclosed sorted variable list of the form:
   * ((<symbol> <sort>)*)
   * All variables marked
   * :implicit that were parsed and not added to the return value of this
   * method.
   * Note that we never allow quote or evaluation in types in this list.
   *
   * @param k The category of the parameter list:
   * - CONST if this is a parameter list of declare-paramaterized-const.
   * - LAMBDA if this is the parameter list of a define command.
   * - PROOF_RULE if this is the parameter list of a declare-rule command.
   * - PROGRAM if this is the parameter list of a program or eo::match.
   * - NONE otherwise (e.g. if an SMT-LIB binder).
   * This impacts which attributes are available and how they are handled.
   */
  std::vector<Expr> parseAndBindSortedVarList(Kind k);
  /**
   * Same as above, but tracks attributes.
   */
  std::vector<Expr> parseAndBindSortedVarList(
      Kind k, std::map<ExprValue*, AttrMap>& amap);
  /**
   * Mark that lam is the macro for name defined by a define-fun in a
   * reference file, see ReferenceDefineFun::MACRO. Unlike other macros,
   * parsing an application of it checks that its expansion captures no
   * variable, see ensureValidMacroApp.
   */
  void markReferenceMacro(const Expr& lam, const std::string& name);
  /**
   * Called after a reset. Forget the macros marked by markReferenceMacro whose
   * names are no longer bound to them, since the reset forgot their symbols.
   */
  void resetReferenceMacros();
  /**
   * Parse and bind a let list, i.e. ((x1 t1) ... (xn tn)), where x1...xn are
   * symbols to bind to terms t1...tn.
   */
  std::vector<std::pair<Expr, Expr>> parseAndBindLetList();
  /**
   * Parse symbol, which returns the string of the parsed symbol if the next
   * token is a valid smt2 symbol.
   *
   * @param check Specifies whether to check if the symbol is already declared
   * or not declared,
   * @param type The type of symbol we are expecting (variable or sort).
   */
  std::string parseSymbol();
  /**
   * Parse parentheses-enclosed symbol list.
   * Expects to parse '(<symbol>*)', where '<symbol>' is parsed by the above
   * method.
   */
  std::vector<std::string> parseSymbolList();
  /**
   * Parse datatype def '<datatype_dec>', not parentheses enclosed. The syntax
   * for datatype declarations is:
   *
   * datatype_dec :=
   *   (<constructor_dec>+) | (par (<symbol>+) (<constructor_dec>+))
   * constructor_dec := (<symbol> (<symbol> <sort>)∗)
   *
   * @param dnames The names of the datatypes.
   * @param arities The arities of the datatypes given by the names dnames.
   * @param dts Mapping from datatypes to their constructor symbols.
   * @param dtcons Mapping from constructors to their selector symbols.
   * @param ambCons The subset of constructors in the domain of dtcons that are
   * ambiguous constructors, i.e. require their return type as the first
   * argument.
   */
  bool parseDatatypesDef(const std::vector<std::string>& dnames,
                         const std::vector<size_t>& arities,
                         std::map<const ExprValue*, std::vector<Expr>>& dts,
                         std::map<const ExprValue*, std::vector<Expr>>& dtcons,
                         std::unordered_set<const ExprValue*>& ambCons);
  /**
   * Parses ':X', returns 'X'
   */
  std::string parseKeyword();
  /** Parse integer numeral */
  uint32_t parseIntegerNumeral();
  /**
   * Matches a string, and (optionally) strips off the quotes/unescapes the
   * string when `unescape` is set to true.
   */
  std::string parseStr(bool unescape);

  /**
   * Parse attribute list
   * <attr_1> ... <attr_n>
   *
   * @param k The category of expression we are applying attributes to which is:
   * - PARAM if applied to a parameter,
   * - PROOF_RULE if applied to the symbol introduced by a declare-rule command,
   * - CONST if applied to the symbol introduced by a declare-const command,
   * - LAMBDA is applied to a term from a define command,
   * - NONE otherwise.
   * @param e The expression we are applying to
   * @param attr The attributes which are populated
   * @param plk If k is PARAM, this is the category of the parameter list
   * which that parameter belongs to
   */
  void parseAttributeList(Kind k,
                          Expr& e,
                          AttrMap& attrs,
                          Kind plk = Kind::NONE);

  /**
   * Parse literal kind.
   */
  Kind parseLiteralKind();
  //-------------------------- checking
  /** type check the expression */
  Expr typeCheck(Expr& e);
  /** ensure type */
  Expr typeCheck(Expr& e, const Expr& expected);
  /**
   * Type check program pair. This method is called when (pat, ret) is
   * parsed as a pattern/return pair for a program.
   * If checkPreservation is true, we should expect it to be possible to
   * show that pat and ret have the same type and give an error or warning
   * otherwise.
   * This currently checks that the free parameters of ret are a subset of
   * the free parameters of pat. This ensures that programs do not return
   * terms with free parameters that are not bound during pattern matching.
   */
  void typeCheckProgramPair(Expr& pat, Expr& ret, bool checkPreservation);
  /**
   * Type check program with forward declaration. Ensure that the forward
   * declaration in prevProg has a type that is compatible with newType.
   * In particular, note that forward declared programs may have non-ground
   * type. Since parameters are not normalized, we need to check whether
   * newType is alpha equivalent to the previously declared type.
   */
  void typeCheckProgramFwdDecl(Expr& prevProg,
                               Expr& newType,
                               const std::string& progName);
  /** get variable, else error */
  Expr getVar(const std::string& name);
  /** get variable, else error */
  Expr getProofRule(const std::string& name);
  /** Bind, or throw error otherwise */
  void bind(const std::string& name, Expr& e);
  /**
   * Ensure that none of the variables vs, which are being bound by a binder,
   * are free in the terms of the lets we are in the body of. Otherwise, uses
   * of the let in the scope of the binder would capture the variable. This is
   * conservative, since it does not check whether the let is used there.
   */
  void ensureNoLetCapture(const std::vector<Expr>& vs);
  /**
   * Check the application args, whose head is args[0], for the macros marked
   * by markReferenceMacro. Report an error if:
   * - one of its arguments is such a macro, since a macro is supported only
   *   as the head of an application,
   * - its head is such a macro and the number of arguments differs from its
   *   number of parameters, or
   * - its head is such a macro and expanding it would capture a variable. A
   *   variable is captured if it is free in an argument and bound in the body
   *   by a binder in whose scope the corresponding parameter occurs.
   *   Applications of :let-binder are conservatively treated as binding every
   *   variable in their list of bindings.
   */
  void ensureValidMacroApp(const std::vector<Expr>& args);
  /**
   * Called when e is bound to name. Report an error if e is a macro marked by
   * markReferenceMacro and name is already bound, or if name is the name of
   * such a macro. Otherwise, an application of a symbol of that name may be
   * resolved to the macro and expanded without the checks of
   * ensureValidMacroApp, which look at the symbol the name is bound to.
   */
  void ensureNoMacroOverload(const std::string& name, const Expr& e);
  /**
   * If t is the application of a binder, i.e. ((f vl) body) where f is marked
   * :binder, return the list vl of the variables it binds in body. If
   * inclLetBinder is true, this is also the case if f is marked :let-binder,
   * where vl is the list of its bindings. Otherwise, return nullptr.
   */
  const ExprValue* getBinderList(const ExprValue* t, bool inclLetBinder) const;
  /**
   * Get the free variables of t, where the variables of binders (functions
   * marked :binder) are bound in their body. Uses d_freeVarCache.
   */
  const std::vector<const ExprValue*>& getFreeVars(const Expr& t);
  /**
   * Called when t is bound by a let in a reference file. Adds the free
   * variables of t to d_letFreeVarCount and to fvs.
   */
  void pushLetFreeVars(const Expr& t, std::vector<const ExprValue*>& fvs);
  /**
   * Pop the stack frame sf, which undoes its scopes and the let terms it
   * bound.
   */
  void popFrame(StackFrame& sf);
  /**
   * @return a variable from the free variables of e that is not in bvs if
   * one exists, or the null expression otherwise.
   */
  Expr findFreeVar(const Expr& e, const std::vector<Expr>& bvs);
  /**
   * Throw an exception if the free variables of e are not in bvs.
   */
  void ensureBound(const Expr& e, const std::vector<Expr>& bvs);
  //-------------------------- end checking
  /**
   * Process attribute maps. Calls the method above for each entry in the map,
   * where ex
   */
  void processAttributeMaps(const std::map<ExprValue*, AttrMap>& amap);
  /**
   * Process attribute map. This processes an attribute list to
   * assign a "constructor kind" to a constant or parameter.
   *
   * @param attrs The attributes we just processed.
   * @param ck The constructor kind contained in attrs.
   * @param cons The corresponding constructor with ck.
   */
  void processAttributeMap(const AttrMap& attrs, Attr& ck, Expr& cons);

 protected:
  /**
   * Parse constructor definition list, add to declaration type. The expected
   * syntax is '(<constructor_dec>+)'.
   * @param dt The datatype this constructor list is for.
   * @param conslist Populated with the constructors of dt.
   * @param dtcons Mapping from constructors to their selector symbols.
   * @param toBind The symbols to bind.
   * @param ambCons The subset of conslist that are ambiguous constructors.
   * @param param The parameters of dt.
   */
  void parseConstructorDefinitionList(
      Expr& dt,
      std::vector<Expr>& conslist,
      std::map<const ExprValue*, std::vector<Expr>>& dtcons,
      std::vector<std::pair<std::string, Expr>>& toBind,
      std::unordered_set<const ExprValue*>& ambCons,
      const std::vector<Expr>& params);
  /** Return the unsigned for the current token string. */
  uint32_t tokenStrToUnsigned();
  /**
   * Return the string content of the current token string when interpreted
   * as the given token, e.g. return`abc` for token string `|abc|` where
   * tok is QUOTED_SYMBOL.
   */
  std::string tokenStrToSymbol(Token tok);
  /**
   * Unescape string, which updates s based on processing escape sequences
   * as defined in SMT2.
   */
  void unescapeString(std::string& s);
  /** The null expression */
  Expr d_null;
  /** The lexer */
  Lexer& d_lex;
  /** The state */
  State& d_state;
  /** Are we parsing a signature file? */
  bool d_isSignature;
  /** Are we parsing a reference (*.smt2) file? */
  bool d_isReference;
  /** Strings to attributes */
  std::map<std::string, Attr> d_strToAttr;
  /** Mapping symbols to literal kinds */
  std::map<std::string, Kind> d_strToLiteralKind;
  //-------------------------- capture of let-bound terms
  /**
   * The terms bound by the lets we are parsing the body of, in reference
   * files. Since let does not rename bound variables, a binder of a variable
   * free in one of these terms is an error, see ensureNoLetCapture.
   */
  std::vector<Expr> d_letTerms;
  /** The number of terms in d_letTerms that each variable is free in */
  std::unordered_map<const ExprValue*, size_t> d_letFreeVarCount;
  /**
   * Cache for getFreeVars, which is cleared when no let is in scope, so that
   * the free variables of nested let terms are computed once.
   */
  std::unordered_map<const ExprValue*, std::vector<const ExprValue*>>
      d_freeVarCache;
  /** Keeps the terms of d_freeVarCache alive */
  std::vector<Expr> d_freeVarCacheTerms;
  //-------------------------- capture of reference macros
  /** The macros marked by markReferenceMacro, and their names */
  std::unordered_map<const ExprValue*, std::pair<Expr, std::string>>
      d_refMacros;
  /** The names of the macros in d_refMacros */
  std::unordered_set<std::string> d_refMacroNames;
};

}  // namespace cvc5

#endif /* TERM_PARSER_H */
