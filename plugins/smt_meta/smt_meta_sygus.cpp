/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/

#include "smt_meta_sygus.h"

#include <fstream>
#include <sstream>
#include <string>

#include "../std_plugin.h"

namespace ethos {

namespace {

/** Whether the SyGuS grammar is designed to enumerate well-typed terms. */
bool optionSmtMetaSygusGrammarWellTyped() { return true; }

}  // namespace

SmtMetaSygus::SmtMetaSygus(State& s) : StdPlugin(s) {}
SmtMetaSygus::~SmtMetaSygus() {}
void SmtMetaSygus::initializeGrammars()
{
  Trace("smt-meta-sygus") << "INITIALIZE grammars" << std::endl;
  d_gisFinalized = false;
  d_gfun = d_state.mkSymbol(Kind::CONST, "Fun", d_state.mkType());
  d_gsmtTerm = d_state.mkSymbol(Kind::CONST, "SmtTerm", d_state.mkType());
  d_gsmtType = d_state.mkSymbol(Kind::CONST, "SmtType", d_state.mkType());
  SygusGrammar* tmp;
  tmp = allocateGrammar("G_eo.Term", "eo.Term");
#if 0
  // all types that can be meta-kinds of opaque arguments must go here
  allocateGrammar("G_sm.Term", "sm.Term");
  allocateGrammar("G_tsm.Type", "tsm.Type");
  allocateGrammar("G_vsm.Value", "vsm.Value");
  tmp = allocateGrammar("G_msm.Map", "msm.Map");
  tmp->d_rules << "(msm.cons G_vsm.Value G_vsm.Value G_msm.Map) (msm.default "
                  "G_vsm.Value)";
  tmp = allocateGrammar("G_ssm.Seq", "ssm.Seq");
  tmp->d_rules << "(ssm.cons G_vsm.Value G_ssm.Seq) ssm.empty";
#endif
  tmp = allocateGrammar("G_Bool", "Bool");
  tmp->d_rules << "true false";
  tmp = allocateGrammar("G_Int", "Int");
  tmp->d_rules << "0 (- G_Int_C) G_Int_C";
  tmp = allocateGrammar("G_RegLan", "RegLan");
  tmp->d_rules
      << "re.all re.none (str.to_re G_String) (re.union G_RegLan G_RegLan)";
  tmp = allocateGrammar("G_Int_C", "Int");
  tmp->d_rules << "1 (+ G_Int_C 1)";
  tmp = allocateGrammar("G_Rat", "Rat");
  tmp->d_rules << "0.0 (/ G_Int_C G_Int_C) (- (/ G_Int_C G_Int_C))";
  tmp = allocateGrammar("G_String", "String");
  tmp->d_rules << "\"\" (str.++ G_String \"A\") (str.++ G_String \"B\")";
  tmp = allocateGrammar("G_Nat", "Nat");
  tmp->d_rules << "nat.zero (nat.succ G_Nat)";

  d_cnameToKind["Bool"] = Kind::TYPE;
  d_cnameToKind["Boolean"] = Kind::BOOLEAN;
  d_cnameToKind["Numeral"] = Kind::NUMERAL;
  d_cnameToKind["Rational"] = Kind::RATIONAL;
  d_cnameToKind["Binary"] = Kind::BINARY;
  d_cnameToKind["String"] = Kind::STRING;
}

void SmtMetaSygus::finalizeGrammars()
{
  Trace("smt-meta-sygus") << "FINALIZE grammars" << std::endl;
  d_gisFinalized = true;
  std::map<Expr, std::set<Expr>> processed;
  // Resolve all unique references, the generic eo.Term grammar among them.
  //
  // Every grammar a type was allocated for is referenced from that grammar,
  // and getGrammarFor already records each one in d_grefs[d_null] as it
  // allocates it, so the loop below reaches them and nothing has to walk
  // d_grammarTypeAlloc to find them. Walking it is what this used to do, and
  // it is what a run cannot do and stay reproducible: that map is keyed by
  // Expr, whose order is the order of the addresses its values happen to have
  // (see Expr::operator< in src/expr.cpp), so the productions came out in an
  // order that holds on one machine and not on the next. d_grefs holds the
  // same references in the order the signature named them, which is the same
  // order everywhere. See tools/eoc/test/regress.py, which is what says the
  // bytes have not moved.
  //
  // A parked idea went with the old loop: giving the grammar of a
  // function-typed argument, d_gfun, a production for the (partial)
  // application (eo.Apply <that grammar> G_eo.Term).
  for (std::pair<const Expr, std::vector<Expr>>& g : d_grefs)
  {
    SygusGrammar* sg = getGrammarFor(g.first);
    std::set<Expr>& processedForGrammar = processed[g.first];
    for (size_t i = 0, nrefs = g.second.size(); i < nrefs; i++)
    {
      Expr aret = g.second[i];
      if (processedForGrammar.find(aret) != processedForGrammar.end())
      {
        continue;
      }
      processedForGrammar.insert(aret);
      SygusGrammar* sgr = getGrammarFor(aret);
      sg->d_rules << sgr->d_gname << " ";
    }
  }
}

SygusGrammar* SmtMetaSygus::allocateGrammar(const std::string& gn,
                                            const std::string& tn)
{
  Assert(!d_gisFinalized) << "Trying to allocate " << gn << " / " << tn;
  d_glist.push_back(gn);
  SygusGrammar& sg = d_grammar[gn];
  sg.d_gname = gn;
  sg.d_typeName = tn;
  return &sg;
}

SygusGrammar* SmtMetaSygus::getGrammar(const std::string& gn)
{
  std::map<std::string, SygusGrammar>::iterator it = d_grammar.find(gn);
  if (it != d_grammar.end())
  {
    return &it->second;
  }
  return nullptr;
}

Expr SmtMetaSygus::getGrammarTypeApprox(const Expr& e)
{
  Expr cur = e;
  if (cur.getKind() == Kind::QUOTE_TYPE)
  {
    Expr q = cur[0];
    cur = d_tc.getType(q);
  }
  while (cur.getKind() == Kind::APPLY)
  {
    cur = cur[0];
  }
  if (!cur.isGround())
  {
    return d_null;
  }
  Kind ck = cur.getKind();
  if (ck == Kind::APPLY_OPAQUE)
  {
    // opaque type applications, e.g. $native_type_* and $native_embed_*
    // types, are treated as general Eunoia terms
    return d_null;
  }
  if (ck == Kind::FUNCTION_TYPE)
  {
    return d_gfun;
  }
  else if (ck == Kind::TYPE || ck == Kind::BOOL_TYPE)
  {
    return cur;
  }
  else if (ck == Kind::CONST)
  {
    std::stringstream ssc;
    ssc << cur;
    std::string cname = ssc.str();
    if (cname == "$eo_Term")
    {
      // special case: those marked $eo_Term are general Eunoia terms
      return d_null;
    }
    else if (cname == "$smt_Type")
    {
      return d_gsmtType;
    }
    return cur;
  }
  else if (ck == Kind::PROGRAM_CONST)
  {
    // unknown case
    return d_null;
  }
  else
  {
    Assert(false) << "Unknown grammar type " << ck << " " << e;
  }
  return d_null;
}

std::vector<Expr> SmtMetaSygus::getGrammarSigApprox(const Expr& t)
{
  std::vector<Expr> ret;
  Expr ct = t;
  while (ct.getKind() == Kind::FUNCTION_TYPE)
  {
    Assert(ct.getNumChildren() == 2);
    ret.push_back(getGrammarTypeApprox(ct[0]));
    ct = ct[1];
  }
  ret.push_back(getGrammarTypeApprox(ct));
  return ret;
}

SygusGrammar* SmtMetaSygus::getGrammarFor(const Expr& t)
{
  if (t.isNull())
  {
    return getGrammar("G_eo.Term");
  }
  std::map<Expr, SygusGrammar*>::iterator itg = d_grammarTypeAlloc.find(t);
  if (itg != d_grammarTypeAlloc.end())
  {
    return itg->second;
  }
  std::stringstream gname;
  gname << "T_" << t;
  SygusGrammar* sg = allocateGrammar(gname.str(), "eo.Term");
  d_grammarTypeAlloc[t] = sg;
  // add the reference in the main Eunoia grammar
  d_grefs[d_null].push_back(t);
  return sg;
}

void SmtMetaSygus::addGrammarRules(const Expr& e,
                                   const std::string& cname,
                                   MetaKind tk,
                                   const std::string& gbase,
                                   const Expr& t)
{
  Trace("smt-meta-sygus") << "Add grammar rules " << e << " / " << cname
                          << "..." << std::endl;
  std::stringstream grule;
  std::stringstream gruleEnd;
  Expr defaultG;
  if (tk == MetaKind::EUNOIA)
  {
    tk = getSmtLibMetaKind(e);
  }
  else
  {
    // otherwise do not consider non-Eunoia terms
    return;
  }
  if (tk == MetaKind::EUNOIA)
  {
    if (cname == "Stuck" || cname == "DtCons" || cname == "DtSel"
        || cname == "DatatypeType" || cname == "DatatypeTypeRef")
    {
      return;
    }
    if (optionSmtMetaSygusGrammarWellTyped())
    {
      if (cname == "Apply" || cname == "Const")
      {
        return;
      }
    }
  }
  else if (tk == MetaKind::SMT_TYPE)
  {
    // print on both
#if 0
    SygusGrammar* sg = getGrammar("G_tsm.Type");
    sg->d_rules << gbase << " ";
#endif
    // grule << "(eo.SmtType ";
    // gruleEnd << ")";
    defaultG = d_gsmtType;
  }
  else if (tk == MetaKind::SMT)
  {
    // print on both
#if 0
    SygusGrammar* sg = getGrammar("G_sm.Term");
    sg->d_rules << gbase << " ";
#endif
    // grule << "(eo.SmtTerm ";
    // gruleEnd << ")";
    defaultG = d_gsmtTerm;
  }
  else if (tk == MetaKind::SMT_VALUE)
  {
#if 0
    if (cname != "NotValue")
    {
      SygusGrammar* sg = getGrammar("G_vsm.Value");
      sg->d_rules << gbase << " ";
    }
#endif
    return;
  }
  else if (tk == MetaKind::SMT_MAP || tk == MetaKind::SMT_SEQ
           || tk == MetaKind::SMT_EMBED)
  {
    return;
  }
  grule << gbase << gruleEnd.str();
  std::map<std::string, Kind>::iterator itk = d_cnameToKind.find(cname);
  Expr ct;
  if (itk == d_cnameToKind.end())
  {
    ct = t;
  }
  else if (itk->second == Kind::TYPE)
  {
    ct = d_state.mkType();
  }
  else if (itk->second == Kind::BOOLEAN)
  {
    ct = d_state.mkBoolType();
  }
  else
  {
    // ensure it is ground by getting an arbitrary value
    Expr gt = getGroundTermForLiteralKind(itk->second);
    ct = d_tc.getLiteralTypeRule(itk->second, gt.getValue());
  }
  // The names above are fixed while the rules are the input's, so a signature
  // that declares none for this literal kind leaves nothing to read back. A
  // literal of that kind would have failed to type check before reaching here,
  // so this is an absence of type information rather than a bad type: let the
  // default grammar stand for it, as it does for any component below that
  // cannot be narrowed, instead of approximating a type that is not there.
  std::vector<Expr> approxSig;
  if (ct.isNull())
  {
    approxSig.push_back(d_null);
  }
  else
  {
    approxSig = getGrammarSigApprox(ct);
  }
  Assert(!approxSig.empty());
  for (size_t i = 0, nsig = approxSig.size(); i < nsig; i++)
  {
    if (approxSig[i].isNull())
    {
      approxSig[i] = defaultG;
    }
  }
  // the return type of this is now marked as a possible sort
  Expr aret = approxSig[approxSig.size() - 1];
  if (!defaultG.isNull() && !aret.isNull() && aret != defaultG)
  {
    Trace("smt-meta-sygus")
        << "... add return reference " << defaultG << std::endl;
    // ensure its allocated
    getGrammarFor(defaultG);
    d_grefs[defaultG].push_back(aret);
  }
#if 0
  if (approxSig.size()>1)
  {
    Trace("smt-meta-sygus") << "check " << cname << " " << ct << std::endl;
    std::pair<std::vector<Expr>, Expr> ftype = ct.getFunctionType();
    std::vector<Expr>& fargs = ftype.first;
    Assert (approxSig.size()==fargs.size()+1);
    for (size_t i=1, nargs=approxSig.size(); i<nargs; i++)
    {
      if (!approxSig[i-1].isNull())
      {
        continue;
      }
      Trace("smt-meta-sygus") << "maybe " << i << " " << fargs << std::endl;
      std::unordered_set<size_t> eqArgs;
      eqArgs.insert(i-1);
      for (size_t j=i, nargs=fargs.size(); j<nargs; j++)
      {
        if (fargs[i-1]==fargs[j])
        {
          eqArgs.insert(j);
        }
      }
      if (eqArgs.size()>1)
      {
        SygusRuleSchema& srs = d_grammarRuleSchema[e];
        srs.d_cname = grule.str();
        srs.d_approxArgs = approxSig;
        srs.d_eqArgs = eqArgs;
        return;
      }
    }
  }
#endif
  // check if we should make this a schema
  std::string curr = grule.str();
  addRulesForSig(curr, approxSig);
  // separately, if there is a constant rule, add it
  // TODO: remove this??
#if 0
  std::map<std::string, std::string>::iterator it = d_gconstRule.find(cname);
  if (it != d_gconstRule.end())
  {
    // get the grammar for this symbol, e.g. T_BitVec
    SygusGrammar* sgc = getGrammarFor(e);
    sgc->d_rules << it->second << " ";
  }
#endif
}

void SmtMetaSygus::addRulesForSig(const std::string& gbase,
                                  const std::vector<Expr>& approxSig)
{
  std::string curr = gbase;
  // if it is a function
  if (approxSig.size() > 1)
  {
    // print it as a standalone function
    SygusGrammar* sg = getGrammarFor(d_gfun);
    sg->d_rules << curr << " ";
    // then, construct a complete application of the symbol, for the
    // approximation
    for (size_t i = 1, nsig = approxSig.size(); i < nsig; i++)
    {
      SygusGrammar* sga = getGrammarFor(approxSig[i - 1]);
      std::stringstream next;
      next << "(eo.Apply " << curr << " " << sga->d_gname << ")";
      curr = next.str();
    }
  }
  // print the complete application
  Expr aret = approxSig[approxSig.size() - 1];
  SygusGrammar* sgret = getGrammarFor(aret);
  sgret->d_rules << curr << " ";
}

void SmtMetaSygus::printGrammar(const std::string& name,
                                const Expr& t,
                                std::ostream& os)
{
  os << std::endl << "  ((G_Start eo.Term)";
  // start with the appropriate non-terminal
  Expr gt = getGrammarTypeApprox(t);
  // if unknown, it is likely a type parameter, in which case we
  // assume we are looking for an SMT-LIB term
  if (gt.isNull())
  {
    gt = d_gsmtTerm;
  }
  SygusGrammar* sggt = getGrammarFor(gt);
  std::stringstream body;
  body << "  (G_Start eo.Term (" << sggt->d_gname << "))" << std::endl;
  // Only the non-terminals that the start symbol reaches are written. The sort
  // of another may be one the input does not have, e.g. Rat is declared only
  // where the input has rationals.
  std::set<std::string> reached{sggt->d_gname};
  std::vector<std::string> todo{sggt->d_gname};
  while (!todo.empty())
  {
    const std::string rules = d_grammar[todo.back()].d_rules.str();
    todo.pop_back();
    for (size_t i = rules.find_first_not_of("() "); i != std::string::npos;)
    {
      size_t j = rules.find_first_of("() ", i);
      const std::string word = rules.substr(i, j - i);
      if (d_grammar.find(word) != d_grammar.end()
          && reached.insert(word).second)
      {
        todo.push_back(word);
      }
      i = rules.find_first_not_of("() ", j);
    }
  }
  for (const std::string& gn : d_glist)
  {
    if (reached.count(gn) == 0)
    {
      continue;
    }
    SygusGrammar& g = d_grammar[gn];
    os << " (" << g.d_gname << " " << g.d_typeName << ")";
    body << "  (" << g.d_gname << " " << g.d_typeName << " (";
    // just add the constant rule if none exist
    if (g.d_rules.str().empty())
    {
      body << "(Constant " << g.d_typeName << ")";
    }
    else
    {
      body << g.d_rules.str();
    }
    body << "))" << std::endl;
  }
  os << ") (" << std::endl;
  os << body.str();
  os << ")" << std::endl;
}

MetaKind SmtMetaSygus::getSmtLibMetaKind(const Expr& e) const
{
  std::stringstream ss;
  ss << e;
  std::string sname = ss.str();
  // terms starting with @@ are considered Eunoia (not SMT-LIB).
  // all symbols apart from $eo_Term that begin with $eo_ are Eunoia terms,
  // e.g. $eo_Var, $eo_List, etc.
  if (sname.compare(0, 2, "@@") == 0 || sname.compare(0, 4, "$eo_") == 0)
  {
    return MetaKind::EUNOIA;
  }
  else if (sname.compare(0, 5, "$emb_") == 0)
  {
    if (sname == "$emb_Bool")
    {
      return MetaKind::SMT_TYPE;
    }
    else if (sname == "$emb_Boolean" || sname == "$emb_Numeral"
             || sname == "$emb_Rational" || sname == "$emb_String"
             || sname == "$emb_Binary")
    {
      return MetaKind::SMT;
    }
    return MetaKind::EUNOIA;
  }
  // If not a distinguished symbol, it may be an SMT-LIB term or a type.
  // Check the type of e.
  Expr tc = e.getType();
  while (tc.getKind() == Kind::FUNCTION_TYPE)
  {
    tc = tc[tc.getNumChildren() - 1];
  }
  if (tc.getKind() == Kind::TYPE)
  {
    return MetaKind::SMT_TYPE;
  }
  return MetaKind::SMT;
}

}  // namespace ethos
