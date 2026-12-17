/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/

#include "lean_meta_reduce.h"

#include <algorithm>
#include <cctype>
#include <fstream>
#include <iomanip>
#include <sstream>
#include <string>

#include "../linear_patterns/linear_patterns.h"
#include "state.h"

#define INFER_TOTAL_DEFS

namespace ethos {

namespace {

/** Whether to collapse atomic theory operators into SmtTheoryOp. */
bool optionSmtTheoryOp() { return false; }

/** Whether to collapse atomic user operators into UserOp. */
bool optionEoUserOp() { return true; }

}  // namespace

LeanMetaReduce::LeanMetaReduce(State& s,
                               bool generateParser,
                               const std::string& configFile)
    : MetaReducePlugin(s),
      d_generateParser(generateParser),
      // The layer is read as the plugin is constructed rather than at the
      // end, since a module names one of its blocks while being written and
      // the first module is written before finalize() runs.
      d_natives(getResourcePath("tools/eoc/out/lean_native.lean"),
                "--",
                "SmtEval")
{
  // The layer carries the default maximum code point; this run's is the one
  // its input was read with, see --max-code-point.
  d_natives.replace("native_z_max_code_point",
                    ":= " + std::to_string(String::defaultMaxCodePoint()),
                    ":= " + std::to_string(String::maxCodePoint()));
  d_typeToMetaKind["$eo_Term"] = MetaKind::EUNOIA;
  d_typeToMetaKind["$eo_Proof"] = MetaKind::PROOF;
  d_typeToMetaKind["$eo_Rule"] = MetaKind::CHECKER_RULE;
  d_typeToMetaKind["$eo_Cmd"] = MetaKind::CHECKER_CMD;
  d_prefixToMetaKind["r"] = MetaKind::CHECKER_RULE;
  d_prefixToMetaKind["cmd"] = MetaKind::CHECKER_CMD;
#ifdef INFER_TOTAL_DEFS
  d_hasDefs = false;
  d_defsTotal << "mutual" << std::endl << std::endl;
#endif
  if (optionSmtTheoryOp())
  {
    d_smtDt << "  | TheoryOp : SmtTheoryOp -> SmtTerm" << std::endl;
  }
  // NOTE: any partial def can be forced by adding the method names to
  // d_partialExc, e.g. d_partialExc.insert("$str_re_consume_rec");

  // The model is written over the reals, so nothing it generates reaches the
  // operations over the rationals. What a package proves relates the two, so
  // those operations are named from its scope all the same: they come out
  // beside the model, or where every module sees them if the checker reaches
  // them too.
  // native_natlt is here for the same reason: the model no longer compares
  // the number of values of an uninterpreted sort with anything.
  for (const char* n : {"native_qplus",
                        "native_qmult",
                        "native_qneg",
                        "native_qabs",
                        "native_qlt",
                        "native_qleq",
                        "native_qdiv_total",
                        "native_to_real",
                        "native_to_int",
                        "native_natlt"})
  {
    d_natives.use(n, "Smtm");
  }

  // Why a generated definition terminates is Lean text rather than anything
  // this plugin derives, so it is said under :lean in the semantics
  // configuration and compiled into a file of its own, see
  // tools/eoc/compiler/sem_compile.py. The one of the deep embedding holds for
  // every input and is generated when ethos-eoc is built, see
  // plugins/CMakeLists.txt; the one of the input signature is named on the
  // command line, which the driver fills with what the input's set compiled to,
  // and an input whose programs all recurse structurally needs none.
  readTerminationClauses(getResourcePath("tools/eoc/out/smt_termination.lean"));
  if (!configFile.empty())
  {
    readTerminationClauses(configFile);
  }
}

std::string LeanMetaReduce::scopeOf(const std::ostream* os) const
{
  // Which module a stream is spliced into is what says where a name written
  // to it is reached from. A stream this run does not know is one whose text
  // comes out above both modules below, e.g. a datatype of the embedding, so
  // it counts as the scope every module sees.
  if (os == &d_defs || os == &d_defsTotal || os == &d_eoChecker)
  {
    return "Eo";
  }
  // The translation stands below SmtTyping and beside SmtModel, so what it
  // names comes out where the static interface does.
  if (os == &d_smtTypingDefs || os == &d_eoIsObjDefs
      || os == &d_eoIsObjDefsSimple)
  {
    return "SmtTyping";
  }
  if (os == &d_smt || os == &d_smtDefs)
  {
    return "Smtm";
  }
  return "SmtEval";
}

void LeanMetaReduce::readTerminationClauses(const std::string& path)
{
  std::ifstream in(path);
  if (!in.is_open())
  {
    EO_FATAL() << "LeanMetaReduce: could not read the termination clauses at "
               << path;
  }
  // the programs the block being read is of, and the text of the clause
  std::vector<std::string> names;
  std::stringstream body;
  // A block ends where the next one begins, so what has been read is taken
  // once the whole of it is known, here and again at the end of the file.
  auto take = [&]() {
    std::string text = body.str();
    size_t e = text.find_last_not_of(" \t\n");
    text = (e == std::string::npos ? "" : text.substr(0, e + 1));
    if (!text.empty())
    {
      // A clause is appended to a generated definition rather than written
      // into a resource, so it is not one of the blocks the native layer is
      // trimmed by and naming the layer here would keep nothing alive. Every
      // native type is an abbreviation of the Lean type it stands for, which
      // is what a measure writes instead. See NativeLayer.
      if (text.find("native_") != std::string::npos)
      {
        EO_FATAL() << "LeanMetaReduce: the termination clause of "
                   << (names.empty() ? std::string("a program") : names[0])
                   << " in " << path
                   << " names the native layer, which is trimmed to what the "
                      "compilation reaches; write the Lean type it abbreviates";
      }
      for (const std::string& n : names)
      {
        d_terminatingBy[n] = text;
      }
    }
    names.clear();
    body.str("");
  };
  std::string line;
  while (std::getline(in, line))
  {
    // A clause is Lean text and holds no comment of its own, so a comment
    // line ends the block being read, whether it opens the next one by naming
    // what its clause is of or is prose written between the two.
    if (line.compare(0, 2, "--") == 0)
    {
      take();
      if (line.compare(0, 11, "-- ordered ") == 0)
      {
        d_ordered.insert(line.substr(11));
      }
      else if (line.compare(0, 4, "-- $") == 0)
      {
        std::stringstream ls(line.substr(3));
        std::string name;
        while (ls >> name)
        {
          names.push_back(name);
        }
      }
      continue;
    }
    if (!names.empty())
    {
      body << line << std::endl;
    }
  }
  take();
}

LeanMetaReduce::~LeanMetaReduce() {}

bool LeanMetaReduce::isBuiltinMetaSymbol(const std::string& sname) const
{
  return sname.compare(0, 5, "$smt_") == 0
         || sname.compare(0, 8, "$native_") == 0
         || d_typeToMetaKind.find(sname) != d_typeToMetaKind.end();
}

bool LeanMetaReduce::printMetaType(const Expr& t,
                                   std::ostream& os,
                                   MetaKind tctx)
{
  MetaKind tk = getTypeMetaKind(t);
  if (tk == MetaKind::SMT_BUILTIN)
  {
    os << getEmbedName(t, tctx);
    return true;
  }
  if (isEmbedMetaKind(tk))
  {
    os << getEmbedTypeName(getEmbedTypeApp(t));
    return true;
  }
  return printMetaTypeKind(tk, os);
}

bool LeanMetaReduce::printMetaTypeKind(MetaKind k, std::ostream& os) const
{
  switch (k)
  {
    case MetaKind::EUNOIA: os << "Term"; break;
    case MetaKind::SMT_TYPE: os << "SmtType"; break;
    case MetaKind::SMT: os << "SmtTerm"; break;
    case MetaKind::SMT_VALUE: os << "SmtValue"; break;
    case MetaKind::SMT_MAP: os << "SmtMap"; break;
    case MetaKind::SMT_SEQ: os << "SmtSeq"; break;
    case MetaKind::PROOF: os << "Proof"; break;
    case MetaKind::CHECKER_RULE: os << "CRule"; break;
    case MetaKind::CHECKER_CMD: os << "CCmd"; break;
    default: return false;
  }
  return true;
}

bool LeanMetaReduce::isAtomicSmt(const Expr& c, const std::string& cname)
{
  if (!optionSmtTheoryOp())
  {
    return false;
  }
  Attr attr = d_state.getAttributeKind(c.getValue());
  if (attr != Attr::OPAQUE)
  {
    if (cname == "None")
    {
      return false;
    }
    return true;
  }
  return false;
}

bool LeanMetaReduce::isAtomicEo(const Expr& c, const std::string& cname, size_t& arity)
{
  if (!optionEoUserOp())
  {
    return false;
  }
  Attr attr = d_state.getAttributeKind(c.getValue());
  std::string rawName = getName(c);
  if (rawName.compare(0, 4, "$emb") == 0)
  {
    return false;
  }
  if (attr != Attr::OPAQUE)
  {
    if (cname == "Stuck" || cname == "Type" || cname == "FunType"
        || cname == "Bool" || cname.compare(0, 4, "$eo_") == 0)
    {
      return false;
    }
    arity = 0;
    return true;
  }
  Expr ct = c.getType();
  Assert (ct.getKind()==Kind::FUNCTION_TYPE);
  arity = ct.getNumChildren() - 1;
  return true;
}

void LeanMetaReduce::printEmbAtomicTerm(const Expr& c, std::ostream& os)
{
  Kind k = c.getKind();
  if (k == Kind::TYPE)
  {
    os << "Term.Type";
    return;
  }
  if (c.getKind() == Kind::PROGRAM_CONST)
  {
    // programs always print verbatim
    std::stringstream ss;
    ss << c;
    os << cleanId(ss.str());
    return;
  }
  if (k == Kind::CONST)
  {
    std::string cname;
    MetaKind k = getMetaKind(d_state, c, cname);
    if (cname == "$eo_pf")
    {
      os << "Proof.pf";
    }
    else
    {
      bool needsCparen = false;
      size_t uarity;
      if (k == MetaKind::SMT && isAtomicSmt(c, cname))
      {
        needsCparen = true;
        os << "(SmtTerm.TheoryOp SmtTheoryOp";
      }
      else if (k == MetaKind::EUNOIA && isAtomicEo(c, cname, uarity))
      {
        if (uarity==0)
        {
          needsCparen = true;
          os << "(Term.UOp UserOp";
        }
        else
        {
          os << "Term.UOp" << uarity << " UserOp" << uarity;
        }
      }
      else if (isEmbedMetaKind(k))
      {
        // a constructor of a datatype declared via $native_embed_*; its
        // datatype name is carried by its return type
        os << getEmbedTypeName(getEmbedTypeApp(c.getType()));
      }
      else if (!printMetaTypeKind(k, os))
      {
        os << "Term";
      }
      os << "." << cleanSmtId(cname);
      if (needsCparen)
      {
        os << ")";
      }
    }
  }
  else if (k == Kind::BOOL_TYPE)
  {
    os << "Term.Bool";
  }
  else if (k == Kind::EVAL_MAX_CODE_POINT)
  {
    // the numeral that is the maximum code point, which is what the native
    // layer says, see z_max_code_point in plugins/desugar/natives.eos
    os << "(Term.Numeral native_z_max_code_point)";
  }
  else
  {
    const Literal* l = c.getValue()->asLiteral();
    if (l == nullptr)
    {
      Assert(false) << "Unknown atomic term kind " << k;
      return;
    }
    if (k == Kind::BOOLEAN)
    {
      os << "(Term.Boolean " << (l->d_bool ? "true" : "false") << ")";
    }
    else if (k == Kind::NUMERAL)
    {
      os << "(Term.Numeral ";
      const Integer& ci = l->d_int;
      if (ci.sgn() == -1)
      {
        const Integer& cin = -ci;
        os << "(-" << cin.toString() << " : native_Int)";
      }
      else
      {
        os << ci.toString();
      }
      os << ")";
    }
    else if (k == Kind::RATIONAL)
    {
      os << "(Term.Rational ";
      std::stringstream ss;
      ss << c;
      bool isNeg = (l->d_rat.sgn() == -1);
      os << (isNeg ? "(- " : "");
      std::string rstr = ss.str();
      rstr = replace_all(rstr, "/", " ");
      rstr = replace_all(rstr, "-", "");
      os << "(native_mk_rational " << rstr << ")";
      os << (isNeg ? ")" : "") << ")";
    }
    else if (k == Kind::BINARY)
    {
      os << "(Term.Binary ";
      const BitVector& bv = l->d_bv;
      const Integer& bvi = bv.getValue();
      os << bv.getSize() << " " << bvi.toString() << ")";
    }
    else if (k == Kind::STRING)
    {
      os << "(Term.String ";
      std::string css = l->toString();
      AlwaysAssert(css.find_first_of("\"\\") == std::string::npos)
          << "Lean meta only supports printable ASCII string literals without "
             "quotes or backslashes, got "
          << l->d_str;
      if (css.empty())
      {
        // empty string
        os << "[]";
      }
      else
      {
        // native literals
        os << "(native_string_lit \"" << css << "\")";
      }
      os << ")";
    }
    else
    {
      Assert(false) << "Unknown atomic term literal kind " << k;
    }
  }
}

bool is_integer(const std::string& s)
{
  if (s.empty()) return false;
  for (unsigned char c : s)
  {
    if (!std::isdigit(c)) return false;
  }
  return true;
}

std::string LeanMetaReduce::getEmbedName(const Expr& oApp, MetaKind ctx)
{
  AlwaysAssert(oApp.getKind() == Kind::APPLY_OPAQUE)
      << "Bad kind for opaque " << oApp.getKind() << " " << oApp;
  AlwaysAssert(isSmtApplyApp(oApp))
      << "Expected smt apply app when asking for embed name " << oApp;
  const Literal* l = oApp[1].getValue()->asLiteral();
  AlwaysAssert(l != nullptr)
      << "Expected string literal in smt apply app " << oApp;
  std::string smtStr = l->d_str.toString();
  // literals don't need native_
  if (is_integer(smtStr) || smtStr == "true" || smtStr == "false")
  {
    return smtStr;
  }
  if (!smtStr.empty() && smtStr.compare(0, 1, "\"") == 0)
  {
    AlwaysAssert(smtStr.size() >= 2 && smtStr.back() == '"'
                 && smtStr.find('\\') == std::string::npos
                 && smtStr.find('"', 1) == smtStr.size() - 1)
        << "Lean meta only supports quoted native strings with printable ASCII "
           "bodies that contain no quotes or backslashes, got "
        << l->d_str;
    if (smtStr.length()==2)
    {
      // empty string
      return "[]";
    }
    // native literals
    std::stringstream ss;
    d_natives.use("native_string_lit", d_scope);
    ss << "(native_string_lit " << smtStr << ")";
    return ss.str();
  }
  else if (smtStr.compare(0, 6, "UserOp")==0)
  {
    return smtStr;
  }
  std::stringstream ss;
  ss << "native_" << cleanSmtId(smtStr);
  d_natives.use(ss.str(), d_scope);
  return ss.str();
}

void LeanMetaReduce::printEmbTerm(const Expr& body,
                                  std::ostream& os,
                                  MetaKind tinit,
                                  bool maybeLetify)
{
  std::map<const ExprValue*, size_t> lbind;
  if (maybeLetify && d_state.getOptions().d_printDag)
  {
    std::vector<Expr> ll;
    lbind = Expr::computeLetBinding(body, ll);
    std::stringstream osc;
    bool firstTime = true;
    for (const Expr& l : ll)
    {
      // if its just an $native_apply_0, don't print
      if (isSmtApplyApp(l) && l.getNumChildren() == 2)
      {
        lbind.erase(l.getValue());
        continue;
      }
      if (firstTime)
      {
        os << std::endl;
        firstTime = false;
      }
      const ExprValue* lv = l.getValue();
      size_t id = lbind[lv];
      os << "    let _v" << id << " := ";
      lbind.erase(lv);
      printEmbTermInternal(l, os, tinit, lbind);
      lbind[lv] = id;
      os << std::endl;
    }
    os << (firstTime ? "" : "    ");
  }
  printEmbTermInternal(body, os, tinit, lbind);
}
void LeanMetaReduce::printEmbTermInternal(
    const Expr& body,
    std::ostream& os,
    MetaKind tinit,
    std::map<const ExprValue*, size_t>& lbind)
{
  std::map<Expr, std::string>::const_iterator it;
  std::map<Expr, MetaKind>::const_iterator ittc;
  std::map<std::pair<Expr, MetaKind>, size_t> cparen;
  std::map<std::pair<Expr, MetaKind>, bool> pushedChildren;
  std::map<std::pair<Expr, MetaKind>, size_t>::iterator itc;
  std::map<const ExprValue*, size_t>::iterator itl;
  std::stringstream osEnd;
  std::vector<Expr> ll;
  // maps smt apply terms to the tuple that they actually are
  std::map<std::pair<Expr, MetaKind>, MetaKind>::iterator itt;
  Expr t = body;
  std::vector<std::pair<Expr, MetaKind>> visit;
  std::pair<Expr, MetaKind> cur;
  Expr recTerm;
  tinit = tinit == MetaKind::NONE ? MetaKind::EUNOIA : tinit;
  visit.emplace_back(t, tinit);
  do
  {
    cur = visit.back();
    recTerm = cur.first;
    // we use "null" for a space
    if (recTerm.isNull())
    {
      os << " ";
      visit.pop_back();
      continue;
    }
    MetaKind parent = cur.second;
    std::pair<Expr, MetaKind> key(recTerm, parent);
    itc = cparen.find(key);
    if (pushedChildren.find(key) != pushedChildren.end())
    {
      if (itc != cparen.end())
      {
        // NONE context means done with arguments, close the pending parens
        for (size_t i = 0; i < itc->second; i++)
        {
          os << ")";
        }
        cparen.erase(key);
      }
      pushedChildren.erase(key);
      visit.pop_back();
      continue;
    }
    itl = lbind.find(cur.first.getValue());
    if (itl != lbind.end())
    {
      os << "_v" << itl->second;
      if (itc != cparen.end())
      {
        // NONE context means done with arguments, close the pending parens
        for (size_t i = 0; i < itc->second; i++)
        {
          os << ")";
        }
        cparen.erase(key);
      }
      visit.pop_back();
      continue;
    }
    pushedChildren[key] = true;
    // otherwise, we check for a change of context and insert a cast if
    // necessary compute the child context
    Kind ck = recTerm.getKind();
    // Trace("lean-meta") << "print: " << recTerm << " (" << ck << "), "
    //           << metaKindToString(parent) << " / "
    //           << metaKindToString(child) << std::endl;
    // We now should only care about the child context!!!
    // if we are printing the head of the term
    if (ck == Kind::PARAM)
    {
      std::stringstream ssp;
      ssp << recTerm;
      os << cleanSmtId(ssp.str());
      continue;
    }
    else if (recTerm.getNumChildren() == 0)
    {
      // atomic terms print here
      printEmbAtomicTerm(recTerm, os);
      continue;
    }
    // we always push all children at once
    size_t cstart = 0;
    if (ck == Kind::APPLY)
    {
      os << "(";
      cparen[key]++;
      // programs print as themselves
      if (!isProgramApp(recTerm))
      {
        if (!recTerm.isEvaluatable())
        {
          // Note that we use eo.Apply unguarded. In particular, the
          // flatten-eval step has ensured that constructing Eunoia terms
          // in this way will not get stuck during term construction, but
          // instead at program invocation.
          os << "Term.Apply ";
        }
        else
        {
          // Otherwise, we must propagate stuckness using the mk apply program.
          os << "__eo_mk_apply ";
        }
      }
    }
    else if (ck == Kind::APPLY_OPAQUE)
    {
      std::stringstream ss;
      ss << recTerm[0];
      std::string sname = ss.str();
      // operators that print the identifier embedding e.g.
      // `($native_apply_3 "ite"` becomes `(ite`
      if (sname.compare(0, 14, "$native_apply_") == 0
          || sname.compare(0, 13, "$native_type_") == 0)
      {
        std::string embName = getEmbedName(recTerm, tinit);
        if (recTerm.getNumChildren() > 2)
        {
          os << "(" << embName << " ";
          cparen[key]++;
          cstart = 2;
        }
        else
        {
          // this handles the corner case that ($native_apply_0 "true") should
          // print as "true" not "(true)".
          // Assert (!embName.empty()) << "empty embed name, from " << recTerm;
          os << embName;
          continue;
        }
      }
      else
      {
        std::string hname;
        size_t uarity = 0;
        if (recTerm.isEvaluatable() && recTerm[0].getKind() == Kind::CONST
            && getMetaKind(d_state, recTerm[0], hname) == MetaKind::EUNOIA
            && hname != "$eo_pf" && isAtomicEo(recTerm[0], hname, uarity)
            && uarity > 0)
        {
          // an operator with indices that may be stuck: built strictly, so
          // that a stuck index gives the stuck term, as for applications
          // above (not $eo_pf, which prints as Proof.pf, see
          // printEmbAtomicTerm)
          os << "(__eo_mk_uop" << uarity << " UserOp" << uarity << "."
             << cleanSmtId(hname) << " ";
          cparen[key]++;
          cstart = 1;
        }
        else
        {
          // all other operators print as applications
          os << "(";
          cparen[key]++;
        }
      }
    }
    else if (ck == Kind::FUNCTION_TYPE)
    {
      Assert(recTerm.getNumChildren() == 2);
      // use the final deep embedding, propagating stuckness as for
      // applications above if the function type is evaluatable, e.g. if its
      // return type is a program application.
      if (!recTerm.isEvaluatable())
      {
        os << "(Term.Apply (Term.Apply Term.FunType ";
      }
      else
      {
        os << "(__eo_mk_apply (__eo_mk_apply Term.FunType ";
      }
      cparen[key]++;
      // proactively insert a parenthesis after the first argument based on
      // the curried apply above.
      std::pair<Expr, MetaKind> fwdKey(recTerm[0], MetaKind::EUNOIA);
      cparen[fwdKey]++;
    }
    else if (isLiteralOp(ck))
    {
      // ensure the remaining eo:: are eliminated
      std::string kstr = kindToTerm(ck);
      if (kstr.compare(0, 4, "eo::") == 0)
      {
        os << "(__eo_" << kstr.substr(4) << " ";
        cparen[key]++;
      }
      else
      {
        Assert(false) << "Bad name for literal kind " << ck << std::endl;
      }
    }
    else if (ck == Kind::VARIABLE)
    {
      // strict where a part may be stuck, as for applications above
      os << (recTerm.isEvaluatable() ? "(__eo_mk_var " : "(Term.Var ");
      cparen[key]++;
    }
    else
    {
      Assert(false) << "Unhandled kind in print term " << ck << " " << recTerm
                    << " / " << metaKindToString(parent) << std::endl;
    }
    // push in reverse order
    size_t nchild = recTerm.getNumChildren();
    for (size_t i = cstart; i < nchild; i++)
    {
      if (i != cstart)
      {
        // add a space after the argument, unless the last (first) argument
        visit.emplace_back(d_null, MetaKind::NONE);
      }
      size_t ii = cstart + (nchild - i) - 1;
      Expr rc = recTerm[ii];
      MetaKind ctxRec = MetaKind::EUNOIA;
      visit.emplace_back(rc, ctxRec);
    }
  } while (!visit.empty());
}

void LeanMetaReduce::defineProgram(const Expr& v, const Expr& prog)
{
  // forward declaration, ignore
  if (prog.isNull())
  {
    return;
  }
  d_rawProgs.emplace_back(v, prog);
  // must linearize the patterns
  std::vector<std::pair<Expr, Expr>> linProgs =
      LinearPattern::linearize(d_state, v, prog);
  Assert(!linProgs.empty());
  for (size_t i = 0, lsize = linProgs.size(); i < lsize; i++)
  {
    Expr p = linProgs[i].first;
    d_progDefs.emplace_back(p);
    d_progToDef[p] = linProgs[i].second;
  }
}

void LeanMetaReduce::finalizePrograms()
{
  for (size_t i = 0, nprogs = d_progDefs.size(); i < nprogs; i++)
  {
    Expr prog = d_progDefs[i];
    bool isDefine = (d_progIsDefine.find(prog) != d_progIsDefine.end());
    Expr def = d_progToDef[prog];
    finalizeProgram(prog, def, isDefine);
  }
  for (const std::pair<Expr, Expr>& p : d_rawProgs)
  {
    printCaseDefs(p.first, p.second);
  }
}

void LeanMetaReduce::printCaseDefs(const Expr& v, const Expr& prog)
{
  std::string vname = getName(v);
  // what finalizeProgram writes no definition for has no cases here either
  if (prog.getKind() != Kind::PROGRAM || vname == "$eo_ite"
      || vname == "$eo_hash" || vname.compare(0, 9, "$eo_model") == 0
      || vname == "$smtx_model_eval")
  {
    return;
  }
  Expr vt = v.getType();
  size_t nargs = vt.getNumChildren();
  bool isCheckerDef = false;
  MetaKind last = MetaKind::NONE;
  for (size_t j = 0; j < nargs; j++)
  {
    last = getTypeMetaKind(vt[j]);
    isCheckerDef |= isCheckerMetaKind(last);
  }
  MetaKind tmk = (!isCheckerDef && isSmtMetaKind(last)) ? MetaKind::SMT_TYPE
                                                        : MetaKind::EUNOIA;
  // A native that a case names is named from the module its program is
  // in, as finalizeProgram decides it, so that writing the cases changes
  // nothing of where the native layer comes out.
  const std::ostream* home = &d_defsTotal;
  if (isCheckerDef)
  {
    home = &d_eoChecker;
  }
  else if (isSmtMetaKind(last))
  {
    home = namesModelType(vt) ? &d_smtDefs : &d_smtTypingDefs;
  }
  if (vname.compare(0, 10, "$eo_to_smt") == 0)
  {
    home = &d_eoIsObjDefs;
  }
  d_scope = scopeOf(home);
  std::stringstream sig;
  for (size_t i = 1; i < nargs; i++)
  {
    printMetaType(vt[i - 1], sig, tmk);
    sig << " -> ";
  }
  sig << "Option (";
  printMetaType(vt[nargs - 1], sig, tmk);
  sig << ")";
  for (size_t i = 0, ncases = prog.getNumChildren(); i < ncases; i++)
  {
    std::vector<Expr> conds;
    Expr hd = LinearPattern::linearizeCase(d_state, prog[i][0], conds);
    std::stringstream ret;
    printEmbTerm(prog[i][1], ret, tmk);
    d_caseDefs << "def " << cleanId(vname) << ".case_" << i << " : "
               << sig.str();
    if (nargs == 1)
    {
      d_caseDefs << " :=" << std::endl
                 << "  some (" << ret.str() << ")" << std::endl
                 << std::endl;
      continue;
    }
    // The arguments whose pattern is a rule: a case of a program over the
    // rules (as $eo_cmd_step_proven) tests the rule first, by equality, and
    // matches only the other arguments, so that its match does not take
    // cases over the whole rule type.
    std::vector<size_t> rulePos;
    for (size_t j = 1; j < nargs; j++)
    {
      if (hd[j].getKind() != Kind::PARAM
          && getTypeMetaKind(vt[j - 1]) == MetaKind::CHECKER_RULE)
      {
        rulePos.push_back(j);
      }
    }
    if (!rulePos.empty())
    {
      printRuleCaseDef(hd, conds, ret.str(), rulePos, tmk);
      continue;
    }
    d_caseDefs << std::endl << "  | ";
    bool general = true;
    for (size_t j = 1; j < nargs; j++)
    {
      d_caseDefs << (j > 1 ? ", " : "");
      printEmbTerm(hd[j], d_caseDefs, tmk, false);
      general = general && hd[j].getKind() == Kind::PARAM;
    }
    d_caseDefs << " => ";
    for (const Expr& c : conds)
    {
      d_caseDefs << "if ";
      printEmbTerm(c[0], d_caseDefs, tmk, false);
      d_caseDefs << " = ";
      printEmbTerm(c[1], d_caseDefs, tmk, false);
      d_caseDefs << " then ";
    }
    d_caseDefs << "some (" << ret.str() << ")";
    for (size_t k = 0; k < conds.size(); k++)
    {
      d_caseDefs << " else none";
    }
    d_caseDefs << std::endl;
    if (!general)
    {
      d_caseDefs << "  | ";
      for (size_t j = 1; j < nargs; j++)
      {
        d_caseDefs << (j > 1 ? ", _" : "_");
      }
      d_caseDefs << " => none" << std::endl;
    }
    d_caseDefs << std::endl;
  }
}

void LeanMetaReduce::printRuleCaseDef(const Expr& hd,
                                      const std::vector<Expr>& conds,
                                      const std::string& ret,
                                      const std::vector<size_t>& rulePos,
                                      MetaKind tmk)
{
  size_t nargs = hd.getNumChildren();
  // the parameters: a rule's and a pattern's are named here, a parameter
  // keeps its name
  std::vector<std::string> names(nargs);
  std::vector<size_t> matched;
  for (size_t j = 1; j < nargs; j++)
  {
    if (std::find(rulePos.begin(), rulePos.end(), j) != rulePos.end())
    {
      names[j] = "__eo_r" + std::to_string(j);
    }
    else if (hd[j].getKind() == Kind::PARAM)
    {
      std::stringstream ss;
      printEmbTerm(hd[j], ss, tmk, false);
      names[j] = ss.str();
    }
    else
    {
      names[j] = "__eo_a" + std::to_string(j);
      matched.push_back(j);
    }
  }
  d_caseDefs << " :=" << std::endl << "  fun";
  for (size_t j = 1; j < nargs; j++)
  {
    d_caseDefs << " " << names[j];
  }
  d_caseDefs << " =>";
  for (size_t j : rulePos)
  {
    d_caseDefs << " if " << names[j] << " = ";
    printEmbTerm(hd[j], d_caseDefs, tmk, false);
    d_caseDefs << " then";
  }
  d_caseDefs << std::endl << "    ";
  if (!matched.empty())
  {
    d_caseDefs << "(match ";
    for (size_t k = 0; k < matched.size(); k++)
    {
      d_caseDefs << (k > 0 ? ", " : "") << names[matched[k]];
    }
    d_caseDefs << " with" << std::endl << "    | ";
    for (size_t k = 0; k < matched.size(); k++)
    {
      d_caseDefs << (k > 0 ? ", " : "");
      printEmbTerm(hd[matched[k]], d_caseDefs, tmk, false);
    }
    d_caseDefs << " => ";
  }
  for (const Expr& c : conds)
  {
    d_caseDefs << "if ";
    printEmbTerm(c[0], d_caseDefs, tmk, false);
    d_caseDefs << " = ";
    printEmbTerm(c[1], d_caseDefs, tmk, false);
    d_caseDefs << " then ";
  }
  d_caseDefs << "some (" << ret << ")";
  for (size_t k = 0; k < conds.size(); k++)
  {
    d_caseDefs << " else none";
  }
  if (!matched.empty())
  {
    d_caseDefs << std::endl << "    | ";
    for (size_t k = 0; k < matched.size(); k++)
    {
      d_caseDefs << (k > 0 ? ", _" : "_");
    }
    d_caseDefs << " => none)";
  }
  for (size_t k = 0; k < rulePos.size(); k++)
  {
    d_caseDefs << " else none";
  }
  d_caseDefs << std::endl << std::endl;
}

void LeanMetaReduce::finalizeProgram(const Expr& v,
                                     const Expr& prog,
                                     bool isDefine)
{
  std::string vname = getName(v);
  // $eo_hash has no Lean: EO leaves what eo::hash returns underconstrained, so
  // a definition compiled through it says nothing this backend could prove,
  // and the native layer defines no native_thash for one to call. Refusing to
  // print it is what leaves a signature with no use for hash unaffected --
  // nothing names the definition, so nothing misses it -- while one that does
  // use it gets Lean naming a definition that was never written, which Lean
  // reports.
  if (vname == "$eo_ite" || vname == "$eo_hash")
  {
    return;
  }
  Expr vt = v.getType();
  if (prog.getKind() != Kind::PROGRAM)
  {
    MetaKind vctx = getTypeMetaKind(vt);
    std::ostream* out = namesModelType(vt) ? &d_smtDefs : &d_smtTypingDefs;
    if (vctx == MetaKind::EUNOIA)
    {
#ifdef INFER_TOTAL_DEFS
      out = &d_defsTotal;
      // define is only used for very rare cases of $eo_, and for
      // (argument+premise)-less proof rules, which we assume are terminating.
#else
      out = &d_defs;
      (*out) << "partial ";
#endif
    }
    d_scope = scopeOf(out);
    (*out) << "def " << cleanId(vname) << " : ";
    printMetaType(vt, *out, vctx);
    (*out) << " := ";
    printEmbTerm(prog, *out);
    (*out) << std::endl;
    return;
  }
  Expr vprog = prog;
  size_t ncases = vprog.getNumChildren();
  Trace("lean-meta") << "*** Setting up program " << v << " / "
                     << !prog.isNull() << std::endl;
  // (*out) << "/- " << (prog.isNull() ? "fwd-decl: " : "program: ") << v
  //        << " -/" << std::endl;
  std::stringstream decl;
  std::vector<MetaKind> vctxArgs;
  size_t nargs = vt.getNumChildren();
  // determine which output stream to print on
  bool isCheckerDef = false;
  for (size_t j = 0; j < nargs; j++)
  {
    vctxArgs.push_back(getTypeMetaKind(vt[j]));
    isCheckerDef |= isCheckerMetaKind(vctxArgs.back());
  }
  std::ostream* out = nullptr;
  MetaKind tmk = MetaKind::EUNOIA;
  if (isCheckerDef)
  {
    out = &d_eoChecker;
  }
  else if (isSmtMetaKind(vctxArgs.back()))
  {
    out = namesModelType(vt) ? &d_smtDefs : &d_smtTypingDefs;
    tmk = MetaKind::SMT_TYPE;
  }
  else
  {
    out = &d_defsTotal;
  }
  bool isSimple = true;
  bool needsPartial = false;
  // check if trivially not recursive?
  std::vector<Expr> prets;
  for (size_t i = 0, nchildren = prog.getNumChildren(); i < nchildren; i++)
  {
    prets.push_back(prog[i][1]);
  }
  Expr allRets = d_state.mkExpr(Kind::TUPLE, prets);
  std::vector<Expr> calls =
      StdPlugin::getSubtermsKind(Kind::PROGRAM_CONST, allRets);
  for (const Expr& e : calls)
  {
    // if there is any (mutual) recursion, or reference to a non-total
    // function, set needsPartial to true.
    if (d_partialDefProgs.find(e) != d_partialDefProgs.end())
    {
      needsPartial = true;
      isSimple = false;
      break;
    }
    if (e != v && d_simpleDefProgs.find(e) == d_simpleDefProgs.end())
    {
      isSimple = false;
    }
  }
  std::string rawName = vname;
  if (vname.compare(0, 6, "$eo.l.") == 0)
  {
    const size_t namePos = vname.find('.', 6);
    AlwaysAssert(namePos != std::string::npos && namePos + 1 < vname.size())
        << "Malformed linear-pattern program name " << vname;
    rawName = vname.substr(namePos + 1);
  }
  if (d_partialExc.find(rawName)!=d_partialExc.end())
  {
    needsPartial = true;
  }
  // insist that builtin eo:: operators are all total.
  if (vname.compare(0, 4, "$eo_") == 0
    && vname.compare(0, 9, "$eo_prog_") != 0)
  {
    needsPartial = false;
  }
#ifndef INFER_TOTAL_DEFS
  // FIXME
  needsPartial = true;
#endif
  if (isSimple)
  {
    d_simpleDefProgs.insert(v);
  }
  if (needsPartial)
  {
    if (!d_hasDefs)
    {
      d_hasDefs = true;
      d_defs << "mutual" << std::endl << std::endl;
    }
    out = &d_defs;
    decl << "partial ";
    d_partialDefProgs.insert(v);
  }
  else
  {
    d_totalDefProgs.insert(v);
  }

  // $eo_model is used only for VC generation
  if (vname.compare(0, 9, "$eo_model") == 0)
  {
    return;
  }
  // exception: conversion from Eunoia to SMT is printed on defs
  if (vname.compare(0, 10, "$eo_to_smt") == 0)
  {
    out = isSimple ? &d_eoIsObjDefsSimple : &d_eoIsObjDefs;
  }
  // exception: the translation side conditions of a proof are over both the
  // checker and the translation, so they come out in a module importing both.
  if (vname.compare(0, 16, "$eo_translatable") == 0)
  {
    out = &d_cmdTranslation;
  }
  if (vname == "$smtx_model_eval")
  {
    decl << "noncomputable ";
    out = &d_smt;
  }
  // Which module this program comes out in is settled, so a native it names
  // is named from there, see NativeLayer::use.
  d_scope = scopeOf(out);
  decl << "def " << cleanId(vname);
  size_t macroStartArg = 1;
  bool macroSuccess = true;
  while (macroSuccess && macroStartArg < vt.getNumChildren())
  {
    Trace("lean-meta") << "...check if argument " << macroStartArg
                       << " is macro" << std::endl;
    if (vctxArgs[macroStartArg - 1] == MetaKind::EUNOIA)
    {
      macroSuccess = false;
      break;
    }
    Expr v;
    for (size_t i = 0; i < ncases; i++)
    {
      Expr vn = vprog[i][0][macroStartArg];
      if ((v.isNull() && vn.getKind() == Kind::PARAM) || v == vn)
      {
        v = vn;
        continue;
      }
      macroSuccess = false;
      break;
    }
    if (macroSuccess)
    {
      decl << " (" << v << " : ";
      printMetaType(vt[macroStartArg - 1], decl, tmk);
      decl << ")";
      macroStartArg++;
    }
  }
  // whether we should do an ITE output instead of a match
  // this is to speed up the Lean C compiler
  bool optIte = false;  // (ncases>=10 && macroStartArg+1==nargs);
  // bool optIte = false;
  if (optIte)
  {
    decl << "(__input : ";
    printMetaType(vt[macroStartArg - 1], decl, tmk);
    decl << ")";
  }
  // Trace("lean-meta") << "Type is " << vt << std::endl;
  decl << " : ";
  Assert(vt.getKind() == Kind::PROGRAM_TYPE)
      << "bad type " << vt << " for " << v;
  Assert(nargs > 1);
  size_t typeStart = macroStartArg + (optIte ? 1 : 0);
  for (size_t i = typeStart; i < nargs; i++)
  {
    Trace("lean-meta") << "Print meta type " << vt[i - 1] << std::endl;
    printMetaType(vt[i - 1], decl, tmk);
    decl << " -> ";
  }
  std::stringstream retType;
  printMetaType(vt[nargs - 1], retType, tmk);
  decl << retType.str();
  // Trace("lean-meta") << "DECLARE " << decl.str() << std::endl;
  Trace("lean-meta") << "*** FINALIZE " << v << std::endl;
  if (!optIte && macroStartArg == vt.getNumChildren())
  {
    // no cases necessary, just a macro
    Assert(vprog.getNumChildren() == 1);
    std::stringstream body;
    printEmbTerm(vprog[0][1], body, tmk);
    decl << " :=";
    // if let bindings were printed, the body already starts on a new line
    std::string bstr = body.str();
    if (bstr.empty() || bstr[0] != '\n')
    {
      decl << std::endl << "  ";
    }
    decl << bstr;
    (*out) << decl.str() << std::endl << std::endl;
    return;
  }
  decl << (optIte ? " :=" : "") << std::endl;
  // compile the pattern matching
  std::stringstream cases;
  if (optIte)
  {
    cases << "  ";
  }
  // If the return type does not have meta-kind Eunoia, then it cannot get
  // stuck. We ensure that all programs over such types are total.
  // We also are not a Eunoia program if we called this method via a define
  // command.
  MetaKind retk = getTypeMetaKind(vt[nargs - 1]);
  // determine if we should guard this program with stuck cases
  // we do not check for stuck for define, since it is a macro in Eunoia
  // and hence always reduces.
  // we do not check for stuck in checker definitions since we manually know
  // that such checks are spurious.
  if (retk == MetaKind::EUNOIA && !isDefine && !isCheckerDef)
  {
    for (size_t i = macroStartArg; i < nargs; i++)
    {
      if (vctxArgs[i - 1] != MetaKind::EUNOIA)
      {
        continue;
      }
      // optimization: check if we only match against non-parameter terms.
      // in this case, there is no need to check stuckness
      bool matchesParam = false;
      for (size_t j = 0; j < ncases; j++)
      {
        if (vprog[j][0][i].getKind() == Kind::PARAM)
        {
          matchesParam = true;
          break;
        }
      }
      if (!matchesParam)
      {
        continue;
      }
      Assert(i >= macroStartArg);
      if (optIte)
      {
        cases << "if let Term.Stuck := __input then Term.Stuck" << std::endl;
        cases << "  else ";
        continue;
      }
      cases << "  | ";
      for (size_t j = macroStartArg; j < nargs; j++)
      {
        if (j > macroStartArg)
        {
          cases << ", ";
        }
        if (i == j)
        {
          cases << "Term.Stuck ";
        }
        else
        {
          cases << "_ ";
        }
      }
      cases << " => Term.Stuck" << std::endl;
    }
  }
  bool wasDefault = false;
  for (size_t i = 0; i < ncases; i++)
  {
    const Expr& c = vprog[i];
    const Expr& hd = c[0];
    const Expr& body = c[1];
    std::stringstream currCase;
    Assert(hd.getNumChildren() == nargs);
    wasDefault = true;
    std::stringstream patMatch;
    for (size_t j = macroStartArg, nhdchild = hd.getNumChildren(); j < nhdchild;
         j++)
    {
      if (j > macroStartArg)
      {
        patMatch << ", ";
      }
      // Print the pattern matching predicate for this argument, all
      // concatenated together.
      // Initial context depends on the kind of the argument type of the
      // program.
      printEmbTerm(hd[j], patMatch, tmk, false);
      // note this further assumes variables are unique as they are required
      // to be unique at this point
      if (hd[j].getKind() != Kind::PARAM)
      {
        wasDefault = false;
      }
    }
    std::stringstream ssret;
    printEmbTerm(body, ssret, tmk);
    if (optIte)
    {
      if (wasDefault)
      {
        cases << "let " << patMatch.str() << " := __input; " << ssret.str()
              << std::endl;
      }
      else
      {
        cases << "if let " << patMatch.str() << " := __input then "
              << ssret.str() << std::endl;
        cases << "  else ";
      }
    }
    else
    {
      cases << "  | " << patMatch.str() << " => " << ssret.str() << std::endl;
    }
  }
  if (!wasDefault)
  {
    if (optIte)
    {
      cases << retType.str() << ".Stuck" << std::endl;
    }
    // should be a datatype with stuck
    // checker definitions we ensure are total
    else if (!isCheckerDef
             && (retk == MetaKind::EUNOIA || retk == MetaKind::PROOF))
    {
      cases << "  | ";
      for (size_t j = macroStartArg; j < nargs; j++)
      {
        if (j > macroStartArg)
        {
          cases << ", ";
        }
        cases << "_";
      }
      cases << " => " << retType.str() << ".Stuck" << std::endl;
    }
  }
  (*out) << decl.str();
  (*out) << cases.str();
  std::map<std::string, std::string>::iterator ittb = d_terminatingBy.find(vname);
  if (ittb!=d_terminatingBy.end())
  {
    (*out) << ittb->second << std::endl;
  }
  (*out) << std::endl;
  (*out) << std::endl;
}

void LeanMetaReduce::define(const std::string& name, const Expr& e)
{
  if (isParseDefName(name))
  {
    // A definition preserved by the desugar stage only so that the identifier
    // it introduces can be resolved when parsing a proof. It contributes to the
    // generated parser and to nothing else, see finalizeParseDefs.
    d_parseDefs.emplace_back(getParseDefSurfaceName(name), e);
    return;
  }
  // NOTE: the code here ensures that we preserve definitions for the final vc.
  // This is required since we do not replace e.g. eo::list_concat with
  // $eo_list_concat until the final generation of smt2. This means that this
  // definition (although it would have been inlined) is still necessary to
  // define what eo::list_concat will desugar to. Also note this definition is
  // properly preserved by trim_defs which is agnostic to eo:: vs $eo_.
  if (name.compare(0, 4, "$eo_") != 0)
  {
    return;
  }
  // definitions of $native_embed_* types only carry the name of the embedded
  // datatype for classification; they do not induce a definition
  if (!getEmbedTypeApp(e).isNull())
  {
    return;
  }

  Expr tmp;
  Expr prog;
  if (buildLambdaDefineProgram(name, e, tmp, prog))
  {
    Trace("lean-meta") << "Look at define " << name << std::endl;
    Trace("lean-meta") << "...do program " << tmp << " / " << prog << " instead"
                       << std::endl;
    d_progDefs.emplace_back(tmp);
    d_progToDef[tmp] = prog;
    d_progIsDefine.insert(tmp);
    Trace("lean-meta") << "...finished lambda program" << std::endl;
  }
  else
  {
    Expr tmp = d_state.mkSymbol(Kind::PROGRAM_CONST, name, d_state.mkAny());
    d_progDefs.emplace_back(tmp);
    d_progToDef[tmp] = e;
  }
}

void LeanMetaReduce::recordEmbedCtor(const Expr& e,
                                     const std::string& sname,
                                     const std::string& cnamek,
                                     const std::string& cname,
                                     MetaKind tk)
{
  if (tk == MetaKind::SMT_BUILTIN || tk == MetaKind::PROOF
      || tk == MetaKind::NONE)
  {
    return;
  }
  Expr c = e;
  Expr ct = d_tc.getType(c);
  EmbedCtor rec;
  rec.sname = sname;
  rec.cname = cname;
  size_t uarity = 0;
  if (tk == MetaKind::EUNOIA && isAtomicEo(c, cnamek, uarity))
  {
    rec.userOp = true;
    rec.type = "UserOp";
    if (uarity > 0)
    {
      rec.unsupported = "an indexed user operator";
    }
    d_embedCtors.push_back(rec);
    return;
  }
  if (tk == MetaKind::SMT && isAtomicSmt(c, cnamek))
  {
    rec.type = "SmtTerm";
    rec.unsupported = "an SMT theory operator";
    d_embedCtors.push_back(rec);
    return;
  }
  Attr attr = d_state.getAttributeKind(e.getValue());
  Expr ret = ct;
  size_t n = 0;
  if (attr == Attr::OPAQUE && ct.getKind() == Kind::FUNCTION_TYPE)
  {
    n = ct.getNumChildren() - 1;
    ret = ct[n];
  }
  std::stringstream rs;
  if (!printMetaTypeKind(tk, rs))
  {
    rs.str("");
    if (!printMetaType(ret, rs, tk))
    {
      return;
    }
  }
  rec.type = rs.str();
  for (size_t i = 0; i < n; i++)
  {
    Expr typ = ct[i];
    if (ct[i].getKind() == Kind::QUOTE_TYPE)
    {
      Expr targ = ct[i][0];
      typ = d_tc.getType(targ);
    }
    std::stringstream fs;
    if (!printMetaType(typ, fs, tk))
    {
      fs << "Term";
    }
    rec.fields.push_back(fs.str());
  }
  d_embedCtors.push_back(rec);
}

namespace {
/** `text` as a JSON string. */
std::string jsonString(const std::string& text)
{
  std::ostringstream out;
  out << '"';
  for (unsigned char c : text)
  {
    if (c == '"' || c == '\\')
    {
      out << '\\' << c;
    }
    else if (c < 0x20)
    {
      out << "\\u" << std::hex << std::setw(4) << std::setfill('0')
          << unsigned(c) << std::dec;
    }
    else
    {
      out << c;
    }
  }
  out << '"';
  return out.str();
}
}  // namespace

std::string LeanMetaReduce::printEmbeddingTable() const
{
  // version 1 of the table: see the header
  std::ostringstream o;
  o << "{\n  \"version\": 1,\n  \"constructors\": [";
  for (size_t i = 0; i < d_embedCtors.size(); ++i)
  {
    const EmbedCtor& c = d_embedCtors[i];
    o << (i == 0 ? "\n" : ",\n") << "    {\"eo\": " << jsonString(c.sname)
      << ", \"lean\": " << jsonString(c.cname)
      << ", \"type\": " << jsonString(c.type) << ", \"fields\": [";
    for (size_t j = 0; j < c.fields.size(); ++j)
    {
      o << (j == 0 ? "" : ", ") << jsonString(c.fields[j]);
    }
    o << "], \"user_op\": " << (c.userOp ? "true" : "false")
      << ", \"unsupported\": " << jsonString(c.unsupported) << "}";
  }
  o << "\n  ]\n}\n";
  return o.str();
}

void LeanMetaReduce::finalizeDecl(const Expr& e)
{
  // A declaration is a case of the datatypes of the embedding, and those stand
  // above every module that holds a block of the layer, so a native its type
  // names has to be seen from all of them. Said here rather than left to what
  // the last stream set, as SmtMetaReduce::finalizeDecl says it too.
  d_scope = "SmtEval";
  if (!beginFinalizeDecl(e))
  {
    return;
  }
  // first, determine which datatype (if any) this belongs to
  std::stringstream ss;
  ss << e;
  std::string sname = ss.str();
  if (sname == "$eo_pf")
  {
    // the proof of a formula: a node over it, written by hand in the
    // templates (Proof.pf); Proof.Stuck is the stuck term
    EmbedCtor pf;
    pf.sname = sname;
    pf.cname = "pf";
    pf.type = "Proof";
    pf.fields = {"Term"};
    d_embedCtors.push_back(pf);
    EmbedCtor stuck;
    stuck.sname = "$emb_Stuck";
    stuck.cname = "Stuck";
    stuck.type = "Proof";
    d_embedCtors.push_back(stuck);
    return;
  }
  std::stringstream* out = nullptr;
  // get the meta-kind based on its name
  std::string cnamek;
  MetaKind tk = getMetaKind(d_state, e, cnamek);
  // `$eoo_` names carry the overload identity. Keep them mangled so distinct
  // operators such as unary and binary `-` remain distinct Lean constructors.
  std::string cname = cleanSmtId(cnamek);
  recordEmbedCtor(e, sname, cnamek, cname, tk);
  if (tk == MetaKind::EUNOIA)
  {
    out = &d_embedTermDt;
  }
  else if (tk == MetaKind::SMT)
  {
    out = &d_smtDt;
  }
  else if (tk == MetaKind::SMT_TYPE)
  {
    out = &d_smtTypeDt;
  }
  else if (tk == MetaKind::SMT_VALUE)
  {
    out = &d_smtValueDt;
  }
  else if (tk == MetaKind::CHECKER_RULE)
  {
    out = &d_ruleDt;
    d_emittedRules.insert(cname);
  }
  else if (tk == MetaKind::CHECKER_CMD)
  {
    out = &d_cmdDt;
  }
  // A constructor of one of the datatypes the embedding is built over rather
  // than of a term, a type or a value: the map, the sequence, the regular
  // language and the three a datatype declaration is made of. Which of them
  // there are is the target's to declare, so the backend gives an inductive to
  // whatever it is handed, named as the type the constructor returns.
  std::string embedName;
  if (out == nullptr && isEmbedDatatypeKind(tk))
  {
    Expr ce = e;
    Expr dty = d_tc.getType(ce);
    if (dty.getKind() == Kind::FUNCTION_TYPE)
    {
      dty = dty[dty.getNumChildren() - 1];
    }
    std::stringstream tn;
    if (printMetaType(dty, tn, tk))
    {
      embedName = tn.str();
      out = &d_embedDt[embedName];
    }
  }
  if (out == nullptr)
  {
    Trace("lean-meta") << "Do not include " << e << std::endl;
    return;
  }
  Trace("lean-meta") << "Include " << e << std::endl;
  //(*out) << "  /- " << (isEmbedCons(e) ? "smt-cons: " : "user-decl: ") <<
  // cnamek
  //       << " -/" << std::endl;
  Expr c = e;
  Expr ct = d_tc.getType(c);
  // (*out) << "  ; type is " << ct << std::endl;
  Attr attr = d_state.getAttributeKind(e.getValue());
  // (*out) << "  ; attr is " << attr << std::endl;
  size_t nopqArgs = 0;
  Expr retType = ct;
  if (attr == Attr::OPAQUE)
  {
    // opaque symbols are non-nullary constructors
    Assert(ct.getKind() == Kind::FUNCTION_TYPE);
    nopqArgs = ct.getNumChildren() - 1;
    retType = ct[nopqArgs];
  }
  size_t uarity;
  if (tk == MetaKind::SMT && isAtomicSmt(c, cnamek))
  {
    d_smtTOpDt << "  | " << cname << " : SmtTheoryOp" << std::endl;
    return;
  }
  else if (tk == MetaKind::EUNOIA && isAtomicEo(c, cnamek, uarity))
  {
    AlwaysAssert(uarity <= s_maxIndexArity)
        << "The embedding declares $emb_UOp up to " << s_maxIndexArity
        << " indices, and " << e << " takes " << uarity
        << "; declare the wider constructor in eo_desugar_native.eo and raise "
           "s_maxIndexArity to match";
    d_emittedUserOps.insert(std::make_pair(cname, uarity));
    if (d_generateParser)
    {
      // Desugar::finalizeDeclaration passes the value of a quoted parameter
      // to $eo_typeof's helper along with its type. CmdParser requires that
      // type to be ground. Start after the opaque indices, which the parser
      // keeps in the operator head regardless of their type.
      std::vector<Expr> args = retType.getFunctionType().first;
      for (const Expr& arg : args)
      {
        if (arg.getKind() == Kind::QUOTE_TYPE)
        {
          d_parserInspectedTypes.push_back(arg[0].getType());
        }
      }
    }
    std::stringstream& etd = d_embedTOpDt[uarity];
    etd << "  | " << cname << " : UserOp";
    if (uarity>0)
    {
      etd << uarity;
    }
    etd << std::endl;
    return;
  }
  (*out) << "  | " << cname << " : ";
  AlwaysAssert(attr != Attr::AMB && attr != Attr::AMB_DATATYPE_CONSTRUCTOR);
  std::vector<std::string> argTypes;
  for (size_t i = 0; i < nopqArgs; i++)
  {
    // print its type using the utility,
    // which takes into account what the type is in the final embedding
    Expr typ = ct[i];
    if (ct[i].getKind() == Kind::QUOTE_TYPE)
    {
      Expr targ = ct[i][0];
      typ = d_tc.getType(targ);
    }
    std::stringstream sst;
    if (!printMetaType(typ, sst, tk))
    {
      // TODO: never happens?
      sst << "Term";
    }
    argTypes.push_back(sst.str());
    (*out) << sst.str() << " -> ";
    //(*out) << "; Printing datatype argument type " << typ << " gives \"" <<
    // sst.str() << "\" " << termKindToString(tk) << std::endl;
  }
  std::string dtName = embedName;
  if (dtName.empty())
  {
    std::stringstream ssk;
    printMetaTypeKind(tk, ssk);
    dtName = ssk.str();
  }
  (*out) << dtName << std::endl;
  if (tk == MetaKind::EUNOIA)
  {
    d_termCons.emplace_back(cname, argTypes);
  }
  // the ordering key methods are generated in lockstep with the datatypes they
  // order, so that the tag of a constructor is its index in the datatype.
  if (d_ordered.find(dtName) != d_ordered.end())
  {
    printOrderKeyCase(cname, argTypes, d_keyNcons[dtName]++, d_key[dtName]);
  }
}

bool LeanMetaReduce::isEmbedDatatypeKind(MetaKind k)
{
  return k == MetaKind::SMT_MAP || k == MetaKind::SMT_SEQ
         || k == MetaKind::SMT_EMBED;
}

std::string LeanMetaReduce::getOrderKeyMethod(const std::string& t)
{
  // By convention, the key method for a type is named after the type: drop the
  // Smt or native_ prefix, lowercase the first letter and append Key, e.g.
  // SmtDatatypeDecl is ordered by datatypeDeclKey and native_Int by intKey.
  // The methods for the types that are not generated are given by the
  // lean_meta_smt_value_order.lean template, e.g. modelIdKey for ModelId.
  std::string base = t;
  if (t.compare(0, 3, "Smt") == 0)
  {
    base = t.substr(3);
  }
  else if (t.compare(0, 7, "native_") == 0)
  {
    base = t.substr(7);
  }
  base[0] = std::tolower(static_cast<unsigned char>(base[0]));
  return base + "Key";
}

void LeanMetaReduce::printOrderKeyCase(const std::string& cname,
                                       const std::vector<std::string>& argTypes,
                                       size_t tag,
                                       std::ostream& os) const
{
  std::stringstream keys;
  for (size_t i = 0, nargs = argTypes.size(); i < nargs; i++)
  {
    std::string method = getOrderKeyMethod(argTypes[i]);
    if (i > 0)
    {
      keys << ", ";
    }
    keys << method << " x" << (i + 1);
  }
  os << "  | ." << cname;
  for (size_t i = 0, nargs = argTypes.size(); i < nargs; i++)
  {
    os << " x" << (i + 1);
  }
  os << " => node " << tag << " [" << keys.str() << "]" << std::endl;
}

std::string LeanMetaReduce::printTheoryOpDefs() const
{
  static const char* const titles[] = {
      "Ordinary user operators.",
      "User operators with one index.",
      "User operators with two indices.",
      "User operators with three indices.",
      "User operators with four indices.",
      "User operators with five indices."};
  std::stringstream defs;
  bool first = true;
  for (size_t n = 0; n <= s_maxIndexArity; n++)
  {
    const std::string cons = d_embedTOpDt[n].str();
    if (cons.empty())
    {
      continue;
    }
    // the marker stands on a line of its own, so what is written here ends
    // where its last line does and the blank line between two inductives is
    // what the one before it carries
    if (!first)
    {
      defs << std::endl << std::endl;
    }
    first = false;
    std::string name = "UserOp";
    if (n > 0)
    {
      name += std::to_string(n);
    }
    defs << "/-" << std::endl
         << titles[n] << std::endl
         << "-/" << std::endl
         << "inductive " << name << " : Type where" << std::endl
         << cons << std::endl
         << "deriving Repr, DecidableEq, Inhabited";
  }
  return defs.str();
}

std::string LeanMetaReduce::printStrictBuilders() const
{
  std::stringstream os;
  os << "/- Building a term with a stuck part gives the stuck term, as"
     << std::endl
     << "__eo_mk_apply does for an application: an operator's indices, a"
     << std::endl
     << "variable's name and type. -/" << std::endl;
  for (size_t n = 1; n <= s_maxIndexArity; n++)
  {
    if (d_embedTOpDt[n].str().empty())
    {
      continue;
    }
    std::string ty = "UserOp" + std::to_string(n);
    os << "def __eo_mk_uop" << n << " : " << ty;
    for (size_t i = 0; i < n; i++)
    {
      os << " -> Term";
    }
    os << " -> Term" << std::endl;
    for (size_t i = 0; i < n; i++)
    {
      os << "  | _";
      for (size_t j = 0; j < n; j++)
      {
        os << ", " << (i == j ? "Term.Stuck" : "_");
      }
      os << " => Term.Stuck" << std::endl;
    }
    os << "  | op";
    for (size_t i = 0; i < n; i++)
    {
      os << ", x" << (i + 1);
    }
    os << " => Term.UOp" << n << " op";
    for (size_t i = 0; i < n; i++)
    {
      os << " x" << (i + 1);
    }
    os << std::endl << std::endl;
  }
  os << "def __eo_mk_var : Term -> Term -> Term" << std::endl
     << "  | Term.Stuck, _ => Term.Stuck" << std::endl
     << "  | _, Term.Stuck => Term.Stuck" << std::endl
     << "  | s, T => Term.Var s T" << std::endl;
  return os.str();
}

std::string LeanMetaReduce::printUserOpCmps() const
{
  // one per inductive printTheoryOpDefs writes, so the same arities
  std::stringstream os;
  bool first = true;
  for (size_t n = 0; n <= s_maxIndexArity; n++)
  {
    if (d_embedTOpDt[n].str().empty())
    {
      continue;
    }
    if (!first)
    {
      os << std::endl << std::endl;
    }
    first = false;
    std::string name = "UserOp";
    if (n > 0)
    {
      name += std::to_string(n);
    }
    os << "@[expose] def " << getTermCmpMethod(name) << " (a b : " << name
       << ") : Ordering :=" << std::endl
       << "  natCmp a.ctorIdx b.ctorIdx";
  }
  return os.str();
}

std::string LeanMetaReduce::getTermCmpMethod(const std::string& t)
{
  std::string base = t;
  if (base.compare(0, 7, "native_") == 0)
  {
    base = base.substr(7);
  }
  if (!base.empty())
  {
    base[0] = std::tolower(static_cast<unsigned char>(base[0]));
  }
  return base + "Cmp";
}

std::string LeanMetaReduce::printTermCmp() const
{
  // Lexicographic: the constructor index first, then the arguments left to
  // right, each compared by the method its type names. A case compares two
  // terms of the same constructor argument by argument, nesting a match per
  // argument but the last so that the first that differs decides; terms of
  // different constructors are ordered by constructor index.
  std::stringstream os;
  bool first = true;
  for (const auto& c : d_termCons)
  {
    const std::string& cname = c.first;
    const std::vector<std::string>& args = c.second;
    if (!first)
    {
      os << std::endl;
    }
    first = false;
    if (args.empty())
    {
      os << "  | ." << cname << ", b => natCmp (Term.ctorIdx ." << cname
         << ") b.ctorIdx";
      continue;
    }
    os << "  | a@(." << cname;
    for (size_t i = 1; i <= args.size(); i++)
    {
      os << " x" << i;
    }
    os << "), b =>" << std::endl << "    match b with" << std::endl
       << "    | ." << cname;
    for (size_t i = 1; i <= args.size(); i++)
    {
      os << " y" << i;
    }
    os << " =>" << std::endl;
    for (size_t i = 0, nargs = args.size(); i < nargs; i++)
    {
      std::string indent(6 + 2 * i, ' ');
      std::string call = getTermCmpMethod(args[i]) + " x" + std::to_string(i + 1)
                         + " y" + std::to_string(i + 1);
      if (i + 1 == nargs)
      {
        os << indent << call << std::endl;
      }
      else
      {
        os << indent << "match " << call << " with" << std::endl
           << indent << "| .eq =>" << std::endl;
      }
    }
    for (size_t i = args.size() - 1; i > 0; i--)
    {
      os << std::string(6 + 2 * (i - 1), ' ') << "| o => o" << std::endl;
    }
    os << "    | _ => natCmp a.ctorIdx b.ctorIdx";
  }
  return os.str();
}

void LeanMetaReduce::finalizeChecker()
{
  const std::string outPatho = emitResourceFile(
      "plugins/lean_meta/lean_meta_checker_term_order.lean",
      "plugins/lean_meta/lean_meta_checker_term_order_gen.lean",
      {{"$LEAN_EO_USER_OP_CMPS$", printUserOpCmps()},
       {"$LEAN_TERM_CMP$", printTermCmp()}});
  Trace("lean-meta") << "Write lean-defs-term-order " << outPatho << std::endl;
  const std::string outPatht =
      emitResourceFile("plugins/lean_meta/lean_meta_checker_term.lean",
                       "plugins/lean_meta/lean_meta_checker_term_gen.lean",
                       {{"$LEAN_TERM_DEF$", d_embedTermDt.str()},
                        {"$LEAN_EO_THEORY_OP_DEFS$", printTheoryOpDefs()}});
  Trace("lean-meta") << "Write lean-defs-term " << outPatht << std::endl;
  const std::string outPath =
      emitResourceFile("plugins/lean_meta/lean_meta_checker.lean",
                       "plugins/lean_meta/lean_meta_checker_gen.lean",
                       {{"$NATIVE_DEFS$", d_natives.defs("Eo")},
                        {"$LEAN_EO_MK_STRICT$", printStrictBuilders()},
                        {"$LEAN_DEFS$", d_defs.str()},
                        {"$LEAN_DEFS_TOTAL$", d_defsTotal.str()},
                        {"$LEAN_CHECKER_RULE_DEF$", d_ruleDt.str()},
                        {"$LEAN_CHECKER_CMD_DEF$", d_cmdDt.str()},
                        {"$LEAN_CHECKER_DEFS$", d_eoChecker.str()},
                        {"$LEAN_EO_IS_REFUTATION_DEF$", d_eoIsRef.str()}});
  Trace("lean-meta") << "Write lean-defs " << outPath << std::endl;
}

std::string LeanMetaReduce::getParserOpHead(const std::string& surface) const
{
  for (const ParserOp& op : d_parserOps)
  {
    std::string generated = cleanSmtId(op.d_generated);
    if (op.d_surface == surface
        && d_emittedUserOps.find(std::make_pair(generated, 0))
               != d_emittedUserOps.end())
    {
      return "(.uop UserOp." + generated + ")";
    }
  }
  return std::string();
}

size_t LeanMetaReduce::getParserDefn(const std::string& params,
                                     const std::string& body)
{
  std::pair<std::string, std::string> defn(params, body);
  for (size_t i = 0, ndefns = d_parserDefns.size(); i < ndefns; i++)
  {
    if (d_parserDefns[i] == defn)
    {
      return i;
    }
  }
  d_parserDefns.push_back(defn);
  return d_parserDefns.size() - 1;
}

const LeanMetaReduce::ParserOp* LeanMetaReduce::getParserOpForGenerated(
    const std::string& generated) const
{
  for (const ParserOp& op : d_parserOps)
  {
    if (op.d_generated == generated && isEmittedParserOp(op))
    {
      return &op;
    }
  }
  return nullptr;
}

void LeanMetaReduce::printParserOp(const ParserOp& op,
                                   const std::string& name,
                                   std::ostream& ops)
{
  // The head of the operator, as data: Eo.parserHeadTerm gives the term it
  // denotes, of the operator applied to its indices.
  std::string generated = cleanSmtId(op.d_generated);
  std::stringstream head;
  if (op.d_indexArity == 0)
  {
    head << ".uop UserOp." << generated;
  }
  else
  {
    head << ".uop" << op.d_indexArity << " UserOp" << op.d_indexArity << "."
         << generated;
  }

  std::string arity;
  if (op.d_attr == "left-assoc")
  {
    arity = ".leftAssoc";
  }
  else if (op.d_attr == "right-assoc")
  {
    arity = ".rightAssoc";
  }
  else if (op.d_attr == "left-assoc-nil")
  {
    arity = ".leftAssocNil .typed";
  }
  else if (op.d_attr == "right-assoc-nil")
  {
    arity = ".rightAssocNil .typed";
  }
  else if (op.d_attr == "left-assoc-ns-nil")
  {
    arity = ".leftAssocNonSingletonNil .typed";
  }
  else if (op.d_attr == "right-assoc-ns-nil")
  {
    arity = ".rightAssocNonSingletonNil .typed";
  }
  else if (op.d_attr == "arg-list")
  {
    // The unary operator gathers all of its explicit arguments into a list,
    // e.g. `(distinct a b c)` denotes `(distinct (@tlist a b c))`.
    std::string consHead = getParserOpHead(op.d_connector);
    if (!consHead.empty())
    {
      arity = ".argList " + consHead;
    }
  }
  else if (op.d_attr == "chainable" || op.d_attr == "pairwise")
  {
    std::string connectorHead = getParserOpHead(op.d_connector);
    if (!connectorHead.empty())
    {
      arity = "." + op.d_attr + " " + connectorHead;
    }
  }
  // A binder takes its arguments as they are, but its first may instead be a
  // sorted variable list, which Logos.Parser reads into the list its connector
  // builds, as Ethos does, e.g. `(forall ((x Int)) F)` denotes
  // `(forall (eo::List::cons x eo::List::nil) F)` in CPC. The connector and
  // the binder are looked up in the signature, and the list ends in the nil of
  // the connector at the type of the list, which is the type of the binder's
  // first argument. Both are terms of the parser's table of defined terms.
  std::string binder;
  if (op.d_attr == "binder")
  {
    Expr cons = d_state.getVar(op.d_connector);
    Expr b = d_state.getVar(op.d_generated);
    Expr bt = b.isNull() ? b : b.getType();
    Expr listType;
    if (!bt.isNull() && bt.getKind() == Kind::FUNCTION_TYPE)
    {
      listType = bt[0];
      // A binder whose type is not ground is written as a parameterized
      // constant, whose first argument type is then the quote of the parameter
      // that stands for the list and not the type of the list, e.g. `choice`
      // in tests/skolemize-v2.eo. The type of the list is the type of that
      // parameter, which the core requires to be ground. See
      // Desugar::finalizeDeclaration and CmdParser::parseNextCommand.
      if (listType.getKind() == Kind::QUOTE_TYPE)
      {
        listType = listType[0].getType();
      }
    }
    if (!cons.isNull() && !listType.isNull() && listType.isGround())
    {
      std::stringstream consTerm;
      printEmbTerm(cons, consTerm, MetaKind::NONE, false);
      std::stringstream listTypeTerm;
      printEmbTerm(listType, listTypeTerm, MetaKind::NONE, false);
      size_t consDefn = getParserDefn("", consTerm.str());
      size_t nilDefn = getParserDefn("", "(__eo_nil " + consTerm.str() + " "
                                             + listTypeTerm.str() + ")");
      std::stringstream ssb;
      ssb << "{ cons := .defn " << consDefn << ", nil := .defn " << nilDefn
          << " }";
      binder = ssb.str();
      d_parserHasBinder = true;
    }
    else
    {
      Warning() << "Lean parser: could not resolve the list constructor "
                << op.d_connector << " of binder " << name << std::endl;
    }
  }
  if (arity.empty())
  {
    std::stringstream exact;
    exact << ".exact " << op.d_termArity;
    arity = exact.str();
  }
  // `Logos.Parser.Arity` does not model every argument-list attribute. No
  // signature compiled so far uses one of these; warn rather than silently
  // emit Lean that will not compile.
  if (arity.rfind(".leftAssocNil", 0) == 0
      || arity.rfind(".leftAssocNonSingletonNil", 0) == 0
      || arity.rfind(".rightAssocNonSingletonNil", 0) == 0
      || arity.rfind(".pairwise", 0) == 0)
  {
    Warning() << "Lean parser: operator " << name
              << " has argument-list attribute " << op.d_attr
              << ", which Logos.Parser.Arity does not model" << std::endl;
  }

  ops << "  { name := " << quoteLeanString(name) << std::endl;
  ops << "    indexArity := " << op.d_indexArity << std::endl;
  ops << "    arity := " << arity << std::endl;
  if (binder.empty())
  {
    ops << "    head := " << head.str() << " }," << std::endl;
    return;
  }
  ops << "    head := " << head.str() << std::endl;
  ops << "    binder := some " << binder << " }," << std::endl;
}

bool LeanMetaReduce::isEmittedParserOp(const ParserOp& op) const
{
  return d_emittedUserOps.find(
             std::make_pair(cleanSmtId(op.d_generated), op.d_indexArity))
         != d_emittedUserOps.end();
}

void LeanMetaReduce::finalizeParser()
{
  // The operators that the parser template declares itself, which a definition
  // of the same name does not override. Keep in sync with the head of
  // plugins/lean_meta/lean_meta_parser.lean.
  std::set<std::string> opNames = {"Bool", "false", "true", "->", "@list"};
  std::stringstream ops;
  std::set<std::string> seenOps;
  for (const ParserOp& op : d_parserOps)
  {
    if (!isEmittedParserOp(op))
    {
      continue;
    }
    std::stringstream opKey;
    opKey << op.d_surface << "\n" << cleanSmtId(op.d_generated) << "\n"
          << op.d_indexArity << "\n" << op.d_termArity << "\n" << op.d_attr;
    if (!seenOps.insert(opKey.str()).second)
    {
      continue;
    }
    printParserOp(op, op.d_surface, ops);
    opNames.insert(op.d_surface);
  }

  std::stringstream rules;
  std::set<std::string> seenRules;
  bool firstRule = true;
  for (const std::pair<std::string, std::string>& rule : d_parserRules)
  {
    std::string generated = cleanSmtId(rule.second);
    if (d_emittedRules.find(generated) == d_emittedRules.end()
        || !seenRules.insert(rule.first).second)
    {
      continue;
    }
    if (!firstRule)
    {
      rules << "," << std::endl;
    }
    firstRule = false;
    rules << "  (" << quoteLeanString(rule.first) << ", ." << generated << ")";
  }
  if (!firstRule)
  {
    rules << std::endl;
  }

  std::stringstream defMacros;
  finalizeParseDefs(opNames, ops, defMacros);

  std::stringstream inspectedTypes;
  std::set<Expr> seenTypes;
  for (const Expr& type : d_parserInspectedTypes)
  {
    if (seenTypes.insert(type).second)
    {
      inspectedTypes << (seenTypes.size() == 1 ? "" : ", ");
      printEmbTerm(type, inspectedTypes, MetaKind::NONE, false);
    }
  }

  // The variables a binder binds are `(eo::var name type)`; a calculus with no
  // binder is left without them, which is what Logos.Parser defaults to.
  std::string builderVar;
  if (d_parserHasBinder)
  {
    builderVar =
        "  var := some fun name ty => ParserTerm.ofTerm "
        "(Term.Var (Term.String (native_string_lit name)) ty.value)\n";
  }

  // A head for the operators of each number of indices the calculus has, the
  // same check printTheoryOpDefs makes for the constructors of Term.
  std::stringstream headCtors;
  std::stringstream headTerms;
  for (size_t n = 1; n <= s_maxIndexArity; n++)
  {
    if (d_embedTOpDt[n].str().empty())
    {
      continue;
    }
    headCtors << "  /-- An operator of the signature with " << n
              << (n == 1 ? " index" : " indices") << ", `Term.UOp" << n
              << " op`. -/" << std::endl;
    headCtors << "  | uop" << n << " (op : UserOp" << n << ")" << std::endl;
    headTerms << "  | .uop" << n << " op, [";
    for (size_t i = 0; i < n; i++)
    {
      headTerms << (i == 0 ? "" : ", ") << "x" << (i + 1);
    }
    headTerms << "] => some (.UOp" << n << " op";
    for (size_t i = 0; i < n; i++)
    {
      headTerms << " x" << (i + 1);
    }
    headTerms << ")" << std::endl;
  }
  std::stringstream defns;
  for (size_t i = 0, ndefns = d_parserDefns.size(); i < ndefns; i++)
  {
    defns << "  | " << i << ", [" << d_parserDefns[i].first << "] => some "
          << d_parserDefns[i].second << std::endl;
  }

  // Testers and updaters carry a generic datatype operator as their index,
  // which the parser instantiates from the type of their argument. Indices of
  // other arities are terms parsed on their own, so they need no view. A
  // calculus with no one-index operators has no Term.UOp1 constructor, which
  // is the same check printTheoryOpDefs makes.
  std::string indexedView;
  if (!d_embedTOpDt[1].str().empty())
  {
    indexedView =
        "  | .UOp1 op index => .indexed (fun i => .ofTerm (.UOp1 op i.value)) "
        "(.ofTerm index)\n";
  }

  const std::string outPath = emitResourceFile(
      "plugins/lean_meta/lean_meta_parser.lean",
      "plugins/lean_meta/lean_meta_parser_gen.lean",
      {{"$LEAN_PARSER_OPS$", ops.str()},
       {"$LEAN_PARSER_HEAD_CTORS$", headCtors.str()},
       {"$LEAN_PARSER_HEAD_TERMS$", headTerms.str()},
       {"$LEAN_PARSER_DEFNS$", defns.str()},
       {"$LEAN_PARSER_RULES$", rules.str()},
       {"$LEAN_PARSER_MACROS$", defMacros.str()},
       {"$LEAN_PARSER_INSPECTED_TYPES$", inspectedTypes.str()},
       {"$LEAN_PARSER_INDEXED_VIEW$", indexedView},
       {"$LEAN_PARSER_BUILDER_VAR$", builderVar}});
  Trace("lean-meta") << "Write lean parser " << outPath << std::endl;
}

void LeanMetaReduce::finalizeParseDefs(const std::set<std::string>& opNames,
                                       std::ostream& ops,
                                       std::ostream& macros)
{
  // The parser is written over Logos, so a native it names is named from
  // there rather than from a module of its own.
  d_scope = "Eo";
  std::set<std::string> seen;
  for (const std::pair<std::string, Expr>& d : d_parseDefs)
  {
    const std::string& surface = d.first;
    if (!seen.insert(surface).second)
    {
      continue;
    }
    Expr body = d.second;
    std::vector<Expr> params;
    if (body.getKind() == Kind::LAMBDA)
    {
      Assert(body[0].getKind() == Kind::TUPLE);
      for (size_t i = 0, nargs = body[0].getNumChildren(); i < nargs; i++)
      {
        params.push_back(body[0][i]);
      }
      body = body[1];
    }
    // The remaining free variables of the body are the implicit parameters of
    // the definition, which Eunoia determines by unification where it is
    // applied. The parser cannot, so such a definition is not preserved.
    std::vector<Expr> fvs = Expr::getVariables(body);
    bool isImplicit = false;
    for (const Expr& v : fvs)
    {
      if (std::find(params.begin(), params.end(), v) == params.end())
      {
        isImplicit = true;
        break;
      }
    }
    if (isImplicit)
    {
      Trace("lean-meta") << "Lean parser: omit definition " << surface
                         << ", which has an implicit parameter" << std::endl;
      continue;
    }
    if (params.empty() && opNames.find(surface) != opNames.end())
    {
      // The generic parser distinguishes the declarations of a name by their
      // index and argument counts, so a nullary operator cannot shadow an
      // operator of the same name the way a definition does in Eunoia. The
      // declaration of the signature is kept, which agrees with the definition
      // whenever the latter is an alias for it, as it is in practice.
      Trace("lean-meta") << "Lean parser: omit definition " << surface
                         << ", which is also declared as an operator"
                         << std::endl;
      continue;
    }
    if (params.empty() && body.getNumChildren() == 0)
    {
      // A definition that takes no arguments and whose body is a single
      // operator is an alias for that operator. It is declared as one, rather
      // than bound to the term the operator denotes, so that it inherits the
      // operator's indices and the attribute that combines its arguments: for
      // example the alias of an n-ary operator is itself n-ary.
      std::stringstream ssb;
      ssb << body;
      const ParserOp* op = getParserOpForGenerated(ssb.str());
      if (op != nullptr)
      {
        printParserOp(*op, surface, ops);
        continue;
      }
    }
    // Note we do not let-bind the body, since it is printed as the argument of
    // a constructor below.
    std::stringstream bodyTerm;
    printEmbTerm(body, bodyTerm, MetaKind::NONE, false);
    if (params.empty())
    {
      // A definition that takes no arguments denotes its body. It is declared
      // as a nullary operator, which is how the generic parser's tables name a
      // term; as in Eunoia, it may still be applied to arguments.
      ops << "  { name := " << quoteLeanString(surface) << std::endl;
      ops << "    indexArity := 0" << std::endl;
      ops << "    arity := .exact 0" << std::endl;
      ops << "    head := .defn " << getParserDefn("", bodyTerm.str()) << " },"
          << std::endl;
      continue;
    }
    // A definition that takes arguments is a macro, which the parser expands
    // where the definition is applied. Its body is emitted as an operator
    // indexed by the arguments, which is how the generic parser's operator
    // table expresses a term built from given arguments; the macro's body is
    // then just the application of that operator to the macro's parameters.
    std::vector<std::string> binders;
    for (const Expr& v : params)
    {
      std::stringstream ssv;
      ssv << v;
      binders.push_back(cleanSmtId(ssv.str()));
    }
    std::set<std::string> distinct(binders.begin(), binders.end());
    if (distinct.size() < binders.size())
    {
      Warning() << "Lean parser: omit definition " << surface
                << ", whose parameters do not have distinct generated names"
                << std::endl;
      continue;
    }
    const std::string opName = mkParseDefName(surface);
    std::stringstream pattern;
    for (size_t i = 0, nbinders = binders.size(); i < nbinders; i++)
    {
      pattern << (i == 0 ? "" : ", ") << binders[i];
    }
    ops << "  { name := " << quoteLeanString(opName) << std::endl;
    ops << "    indexArity := " << params.size() << std::endl;
    ops << "    arity := .exact 0" << std::endl;
    ops << "    head := .defn " << getParserDefn(pattern.str(), bodyTerm.str())
        << " }," << std::endl;
    macros << "  (" << quoteLeanString(surface) << "," << std::endl;
    macros << "    { params := [";
    std::vector<std::string> args;
    for (size_t i = 0, nparams = params.size(); i < nparams; i++)
    {
      std::stringstream ssa;
      ssa << mkParseDefName("arg") << (i + 1);
      args.push_back(ssa.str());
      macros << (i == 0 ? "" : ", ") << quoteLeanString(args.back());
    }
    macros << "]" << std::endl;
    macros << "      body := .expr [.atom \"_\", .atom "
           << quoteLeanString(opName);
    for (const std::string& a : args)
    {
      macros << ", .atom " << quoteLeanString(a);
    }
    macros << "] })," << std::endl;
  }
}

std::string LeanMetaReduce::printKeys() const
{
  // The ordering key of each, named as getOrderKeyMethod names one and
  // standing in one mutual block.
  std::stringstream keys;
  for (const std::pair<const std::string, std::stringstream>& dt : d_key)
  {
    keys << "@[expose] def " << getOrderKeyMethod(dt.first) << " : "
         << dt.first << " -> Key" << std::endl
         << dt.second.str() << std::endl;
  }
  return keys.str();
}

bool LeanMetaReduce::isSyntaxDatatype(const std::string& name) const
{
  if (name == "SmtType" || name == "SmtTerm")
  {
    return true;
  }
  std::map<std::string, std::stringstream>::const_iterator it =
      d_embedDt.find(name);
  return it != d_embedDt.end()
         && it->second.str().find("SmtValue") == std::string::npos;
}

bool LeanMetaReduce::namesModelType(const Expr& t) const
{
  MetaKind k = getTypeMetaKind(t);
  if (k == MetaKind::EUNOIA)
  {
    // Not a type of the embedding, but what a signature is written with, e.g.
    // an arrow, which holds them.
    for (size_t i = 0, n = t.getNumChildren(); i < n; i++)
    {
      if (namesModelType(t[i]))
      {
        return true;
      }
    }
    return false;
  }
  if (k == MetaKind::SMT_BUILTIN)
  {
    return false;
  }
  std::stringstream name;
  if (isEmbedMetaKind(k))
  {
    name << getEmbedTypeName(getEmbedTypeApp(t));
  }
  else
  {
    printMetaTypeKind(k, name);
  }
  return !isSyntaxDatatype(name.str());
}

std::string LeanMetaReduce::printEmbedDatatypes(bool syntax) const
{
  // One inductive per datatype the target declared the constructors of, in
  // the order the constructors arrived, which is the order the ordering key
  // beside it takes their tags from. They stand in the mutual block with the
  // ones the backend writes for itself, so nothing here has to order them
  // against one another.
  std::stringstream defs;
  for (const std::pair<const std::string, std::stringstream>& dt : d_embedDt)
  {
    if (isSyntaxDatatype(dt.first) != syntax)
    {
      continue;
    }
    defs << "/-" << std::endl
         << "The " << dt.first << " of the embedding." << std::endl
         << "-/" << std::endl
         << "inductive " << dt.first << " : Type where" << std::endl
         << dt.second.str()
         // What holds a value holds a real, whose equality is classical and
         // which has no Repr.
         << (syntax ? "deriving Repr, DecidableEq, Inhabited"
                    : "deriving DecidableEq, Inhabited")
         << std::endl
         << std::endl;
  }
  return defs.str();
}

void LeanMetaReduce::finalizeSmtModel()
{
  std::vector<Replacement> syntaxRepl{{"$LEAN_SMT_TYPE_DEF$", d_smtTypeDt.str()},
                                      {"$LEAN_SMT_TERM_DEF$", d_smtDt.str()}};
  if (optionSmtTheoryOp())
  {
    // NOTE: enabling this option additionally requires adding an
    // `inductive SmtTheoryOp` block carrying $LEAN_SMT_THEORY_OP_DEF$ to
    // lean_meta_smt_syntax.lean, ahead of the mutual block that defines
    // SmtTerm. The template has no such block today, so the tag is only
    // supplied when the option is on, where its absence is reported.
    syntaxRepl.emplace_back("$LEAN_SMT_THEORY_OP_DEF$", d_smtTOpDt.str());
  }
  syntaxRepl.emplace_back("$LEAN_SMT_EMBED_DEFS$", printEmbedDatatypes(true));
  const std::string outPathSyntax =
      emitResourceFile("plugins/lean_meta/lean_meta_smt_syntax.lean",
                       "plugins/lean_meta/lean_meta_smt_syntax_gen.lean",
                       syntaxRepl);
  Trace("lean-meta") << "Write lean-syntax " << outPathSyntax << std::endl;
  const std::string outPathTyping =
      emitResourceFile("plugins/lean_meta/lean_meta_smt_typing.lean",
                       "plugins/lean_meta/lean_meta_smt_typing_gen.lean",
                       {{"$LEAN_SMT_TYPING_DEFS$", d_smtTypingDefs.str()},
                        {"$NATIVE_DEFS$", d_natives.defs("SmtTyping")}});
  Trace("lean-meta") << "Write lean-typing " << outPathTyping << std::endl;
  const std::string outPathDefs =
      emitResourceFile("plugins/lean_meta/lean_meta_smt_model_defs.lean",
                       "plugins/lean_meta/lean_meta_smt_model_defs_gen.lean",
                       {{"$LEAN_SMT_VALUE_DEF$", d_smtValueDt.str()},
                        {"$LEAN_SMT_EMBED_DEFS$", printEmbedDatatypes(false)}});
  Trace("lean-meta") << "Write lean-defs " << outPathDefs << std::endl;
  const std::string outPathOrder =
      emitResourceFile("plugins/lean_meta/lean_meta_smt_value_order.lean",
                       "plugins/lean_meta/lean_meta_smt_value_order_gen.lean",
                       {{"$LEAN_SMT_KEYS$", printKeys()}});
  Trace("lean-meta") << "Write lean-order " << outPathOrder << std::endl;
  const std::string outPath =
      emitResourceFile("plugins/lean_meta/lean_meta_smt_model.lean",
                       "plugins/lean_meta/lean_meta_smt_model_gen.lean",
                       {{"$LEAN_SMT_EVAL_DEFS$", d_smtDefs.str()},
                        {"$LEAN_SMT_EVAL$", d_smt.str()},
                        {"$NATIVE_DEFS$", d_natives.defs("Smtm")}});
  Trace("lean-meta") << "Write lean-defs " << outPath << std::endl;
}

void LeanMetaReduce::finalizeSpec()
{
  // Lean does not parse a `mutual` with nothing in it, which is what a calculus
  // without datatypes would give: only what transforms one is recursive here.
  std::string isObjDefs = d_eoIsObjDefs.str();
  if (!isObjDefs.empty())
  {
    isObjDefs = "mutual\n\n" + isObjDefs + "\n\nend";
  }
  const std::string outPathTranslate = emitResourceFile(
      "plugins/lean_meta/lean_meta_smt_translate.lean",
      "plugins/lean_meta/lean_meta_smt_translate_gen.lean",
      {{"$LEAN_EO_IS_OBJ_DEFS$", isObjDefs},
       {"$LEAN_EO_IS_OBJ_SIMPLE_DEFS$", d_eoIsObjDefsSimple.str()}});
  Trace("lean-meta") << "Write lean-translate " << outPathTranslate
                     << std::endl;
  const std::string outPathCmdTranslation = emitResourceFile(
      "plugins/lean_meta/lean_meta_cmd_translation.lean",
      "plugins/lean_meta/lean_meta_cmd_translation_gen.lean",
      {{"$LEAN_CMD_TRANSLATION_DEFS$", d_cmdTranslation.str()}});
  Trace("lean-meta") << "Write lean-cmd-translation " << outPathCmdTranslation
                     << std::endl;
  const std::string outPath =
      emitResourceFile("plugins/lean_meta/lean_meta_spec.lean",
                       "plugins/lean_meta/lean_meta_spec_gen.lean",
                       {});
  Trace("lean-meta") << "Write lean-defs " << outPath << std::endl;
  emitResourceFile("plugins/lean_meta/lean_meta_case_defs.lean",
                   "plugins/lean_meta/lean_meta_case_defs_gen.lean",
                   {{"$LEAN_CASE_DEFS$", d_caseDefs.str()}});
  // the constructors of the embedding, as data for a consumer that relates
  // a backend's representation of the checker's values to this Lean
  std::string tablePath =
      getOutputPath("plugins/lean_meta/lean_meta_embedding_gen.json");
  std::ofstream table(tablePath);
  if (!table || !(table << printEmbeddingTable()))
  {
    EO_FATAL() << "lean-meta: cannot write " << tablePath;
  }
}

void LeanMetaReduce::readPopRules()
{
  const std::string rulePrefix = "$emb_r.";
  for (const std::pair<Expr, Expr>& p : d_rawProgs)
  {
    if (getName(p.first) != "$eo_cmd_step_pop_proven")
    {
      continue;
    }
    for (size_t i = 0, ncases = p.second.getNumChildren(); i < ncases; i++)
    {
      // ($eo_cmd_step_pop_proven S <rule> ...), the last case of which is of
      // any rule
      const std::string rule = getName(p.second[i][0][2]);
      if (rule.compare(0, rulePrefix.size(), rulePrefix) != 0)
      {
        continue;
      }
      d_popRules.insert(cleanSmtId(rule.substr(rulePrefix.size())));
    }
  }
}

std::string LeanMetaReduce::printRuleCases(bool isPop) const
{
  std::stringstream cases;
  std::set<std::string> handled;
  for (const std::string& r : d_lemmaRules)
  {
    if ((d_popRules.count(r) != 0) == isPop)
    {
      printStepCase(cases, r, isPop);
      handled.insert(r);
    }
  }
  // Lean rejects an alternative that no constructor is left for. A signature
  // with no rule at all has the constructor `none`, which nothing handles.
  if (!d_emittedRules.empty()
      && std::includes(handled.begin(),
                       handled.end(),
                       d_emittedRules.begin(),
                       d_emittedRules.end()))
  {
    const std::string all = cases.str();
    return all.substr(0, all.find_last_not_of('\n') + 1);
  }
  cases << std::endl
        << "  -- Every rule unsupported by "
        << (isPop ? "`step_pop`" : "plain `step`")
        << " reduces definitionally to `Stuck`." << std::endl
        << "  | _ =>" << std::endl
        << "      exact False.elim (hProg rfl)";
  return cases.str();
}

void LeanMetaReduce::finalizeLemmas()
{
  std::stringstream includes;
  for (const std::string& r : d_lemmaRules)
  {
    std::string fileName = r;
    fileName[0] = static_cast<char>(
        std::toupper(static_cast<unsigned char>(fileName[0])));
    includes << "import $EO_CALC$.Proofs.Rules." << fileName << std::endl;
    const std::string resource =
        d_popRules.count(r) != 0 ? "plugins/lean_meta/lean_meta_rule_pop.lean"
                                 : "plugins/lean_meta/lean_meta_rule.lean";
    const std::string outPathRule = emitResourceFile(
        resource,
        "plugins/lean_meta/rules/lean_meta_rule_" + r + "_gen.lean",
        {{"$EO_RULE$", r}},
        true);
    Trace("lean-meta") << "Write lean-defs rule " << outPathRule << std::endl;
  }
  const std::string outPath = emitResourceFile(
      "plugins/lean_meta/lean_meta_rule_lemmas.lean",
      "plugins/lean_meta/lean_meta_rule_lemmas_gen.lean",
      {{"$EO_RULE_LEMMA_INCLUDE$", includes.str()},
       {"$EO_RULE_LEMMA_STEP_CASES$", printRuleCases(false)},
       {"$EO_RULE_LEMMA_STEP_POP_CASES$", printRuleCases(true)}});
  Trace("lean-meta") << "Write lean-defs " << outPath << std::endl;
}

void LeanMetaReduce::finalize()
{
  finalizePrograms();
  // refutation is if the method returns true
  d_eoIsRef << "  | intro (F : CArgList) (c : CCmdList) : " << std::endl;
  d_eoIsRef << "    (__eo_checker_is_refutation F c) = true -> "
               "(eo_is_refutation F c)"
            << std::endl;

  if (d_ruleDt.str().empty())
  {
    d_ruleDt << "  | none : CRule" << std::endl;
  }
#ifdef INFER_TOTAL_DEFS
  d_defsTotal << "end" << std::endl << std::endl;
  if (d_hasDefs)
  {
    d_defs << "end" << std::endl << std::endl;
  }
#endif

  // UserOp is named by the checker whether or not the signature declares an
  // operator of no index, so it is written even when it would be empty, and
  // an inductive with no constructor cannot derive what Term asks of it. The
  // indexed arities are under no such obligation: an arity with no operator
  // is one Term has no constructor for, so nothing names its inductive and
  // printTheoryOpDefs writes none.
  if (d_embedTOpDt[0].str().empty())
  {
    d_embedTOpDt[0] << "  | None : UserOp" << std::endl;
  }
  if (d_generateParser)
  {
    finalizeParser();
  }
  // Every module has now said what of the native layer it names, so where a
  // block of the layer comes out is settled and the modules that hold one can
  // be written. SmtEval is the first of them: it carries no generated text of
  // its own, and is emitted here rather than copied by the driver so that
  // what it holds of the layer is written with the rest.
  emitResourceFile("plugins/lean_meta/lean_meta_smt_eval.lean",
                   "plugins/lean_meta/lean_meta_smt_eval_gen.lean",
                   {{"$NATIVE_DEFS$", d_natives.defs("SmtEval")}});
  // The reals of the model are fixed text, whatever an input reaches.
  emitResourceFile("plugins/lean_meta/lean_meta_smt_real.lean",
                   "plugins/lean_meta/lean_meta_smt_real_gen.lean",
                   {});
  finalizeChecker();
  finalizeSmtModel();
  finalizeSpec();
  readPopRules();
  finalizeLemmas();
}

void LeanMetaReduce::printStepCase(std::ostream& out,
                                   const std::string& prule,
                                   bool isPop) const
{
  std::stringstream thmName;
  thmName << (isPop ? "" : "exact ") << "cmd_step_" << (isPop ? "pop_" : "")
          << prule << "_properties";
  out << "  | " << prule << " =>" << std::endl;
  out << "      exact cmd_step_" << (isPop ? "pop_" : "")
      << "facts_of_rule_properties";
  out << (isPop ? " M hM root tail A premises hsRoot hsRootStable hSuffix "
                : " M hM s premises hs hsStable ")
      << "<|" << (isPop ? "" : " by") << std::endl;
  if (!isPop)
  {
    out << "        intro N hN _hAgree" << std::endl;
  }
  out << "        " << thmName.str() << " ";
  if (isPop)
  {
    out << "A root args premises" << std::endl;
    out << "          hATrans hATy hPremisesTrans hPremisesTy hResultTy"
        << std::endl;
  }
  else
  {
    out << "N hN s args premises" << std::endl;
    out << "          (by simpa using hCmdTrans) hPremisesBool hResultTy"
        << std::endl;
  }
  //  | contra =>
  //      exact cmd_step_facts_of_rule_properties M s premises hs <|
  //        cmd_step_contra_properties M hM s args premises
  //          (by simpa using hCmdTrans) hPremisesBool hProg
  //  | scope =>
  //      exact cmd_step_pop_facts_of_rule_properties root tail A premises <|
  //        cmd_step_pop_scope_properties A root args premises
  //          hATrans hATy hPremisesTrans hPremisesTy hProg
}

bool LeanMetaReduce::echo(const std::string& msg)
{
  if (msg.compare(0, 15, "lean-parser-op ") == 0)
  {
    std::istringstream in(msg.substr(15));
    ParserOp op;
    if (in >> op.d_surface >> op.d_generated >> op.d_indexArity
           >> op.d_termArity >> op.d_attr >> op.d_connector)
    {
      d_parserOps.push_back(op);
    }
    else
    {
      Warning() << "Malformed lean parser operator metadata: " << msg
                << std::endl;
    }
    return false;
  }
  if (msg.compare(0, 17, "lean-parser-rule ") == 0)
  {
    std::istringstream in(msg.substr(17));
    std::string surface;
    std::string generated;
    if (in >> surface >> generated)
    {
      d_parserRules.emplace_back(surface, generated);
    }
    else
    {
      Warning() << "Malformed lean parser rule metadata: " << msg
                << std::endl;
    }
    return false;
  }
  if (msg.compare(0, 10, "lean-meta ") == 0)
  {
    std::string eosc = msg.substr(10);
    size_t pos = eosc.find(' ');
    if (pos != std::string::npos)
    {
      eosc.erase(pos);  // erase from the space to the end
    }
    Expr vv = d_state.getVar(eosc);
    if (vv.isNull())
    {
      EO_FATAL() << "When making Lean theorem, could not find program " << eosc;
    }
    std::string progName = cleanId(eosc);
    ConjectureType ctype = MetaReducePlugin::optionMetaConjectureType();
    if (ctype == ConjectureType::VC)
    {
      const std::string progPrefix = cleanId("$eo_prog_");
      if (progName.compare(0, progPrefix.size(), progPrefix) != 0
          || progName.size() == progPrefix.size())
      {
        EO_FATAL() << "Malformed lean-meta program name " << eosc
                   << "; expected $eo_prog_<rule>";
      }
      std::string prule = progName.substr(progPrefix.size());
      d_lemmaRules.push_back(prule);
    }
    else
    {
      Assert(false) << "Unknown conjecture type";
    }
    return false;
  }
  return true;
}

bool LeanMetaReduce::isProgram(const Expr& t)
{
  return (t.getKind() == Kind::PROGRAM_CONST);
}

MetaKind LeanMetaReduce::getTypeMetaKind(const Expr& typ) const
{
  return getTypeMetaKindFor(typ, MetaKind::EUNOIA, false);
}

MetaKind LeanMetaReduce::getMetaKind(State&,
                                     const Expr& e,
                                     std::string& cname) const
{
  return getMetaKindFor(e, cname);
}

std::string LeanMetaReduce::cleanSmtId(const std::string& id)
{
  if (id == "end" || id == "variable")
  {
    return "__eo_" + id;
  }
  std::string idc = id;
  idc = replace_all(idc, "++", "concat");
  idc = replace_all(idc, "+", "plus");
  idc = replace_all(idc, "-", "neg");
  idc = replace_all(idc, "*", "mult");
  idc = replace_all(idc, "=>", "imp");
  idc = replace_all(idc, "<=", "leq");
  idc = replace_all(idc, "<", "lt");
  idc = replace_all(idc, ">=", "geq");
  idc = replace_all(idc, ">", "gt");
  idc = replace_all(idc, "=", "eq");
  idc = replace_all(idc, "/", "qdiv");
  idc = replace_all(idc, "^", "exp");
  idc = replace_all(idc, ".", "_");
  idc = replace_all(idc, "@", "_at_");
  idc = replace_all(idc, "$", "__");
  return idc;
}

std::string LeanMetaReduce::cleanId(const std::string& id)
{
  std::string idc = id;
  idc = replace_all(idc, "-", "_");
  return cleanSmtId(idc);
}

std::string LeanMetaReduce::quoteLeanString(const std::string& value)
{
  std::stringstream out;
  out << '"';
  for (char c : value)
  {
    switch (c)
    {
      case '\\': out << "\\\\"; break;
      case '"': out << "\\\""; break;
      case '\n': out << "\\n"; break;
      case '\r': out << "\\r"; break;
      case '\t': out << "\\t"; break;
      default: out << c; break;
    }
  }
  out << '"';
  return out.str();
}

}  // namespace ethos
