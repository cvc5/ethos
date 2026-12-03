/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/

#include "desugar_checker.h"

#include <fstream>
#include <sstream>
#include <string>
#include <vector>

#include "state.h"

namespace ethos {

DesugarChecker::DesugarChecker(State& s) : StdPlugin(s)
{
  d_true = d_state.mkTrue();
}

DesugarChecker::~DesugarChecker() {}

void DesugarChecker::finalizeRule(const Expr& v)
{
  std::stringstream invokePat;
  std::stringstream invokeRet;

  Expr tupleVal = d_state.getAttributeTerm(v.getValue());
  Assert(tupleVal.getNumChildren() == 4);
  Expr plCons;
  if (tupleVal[0].getKind() != Kind::ANY)
  {
    plCons = tupleVal[0];
  }
  bool isAssume = tupleVal[1] == d_true;
  // conclusion explicit is compiled away when desugaring proof
  Expr rprog = tupleVal[3];
  Expr rprogType = rprog.getType();
  size_t nargs = 0;
  size_t npremises = 0;
  if (rprogType.getKind() == Kind::PROGRAM_TYPE)
  {
    Expr pfType = d_state.mkProofType();
    for (size_t i = 1, nchild = rprogType.getNumChildren(); i < nchild; i++)
    {
      Expr argType = rprogType[i - 1];
      if (argType == pfType)
      {
        npremises++;
      }
      else
      {
        nargs++;
      }
    }
  }
  // assumption is an ordinary argument
  if (isAssume)
  {
    Assert(nargs > 0);
    nargs--;
  }
  // What the translation side conditions ask of each ordinary argument, as
  // its type says: an EO list is a `list` of terms, a type is a `type`, and
  // anything else is a `term`. See plugins/model_smt/translation_checks.eo.
  // The program's type does not say, since it types its arguments with type
  // variables; the pattern of its one case does, being what the rule says for
  // :args with the parameters it declares. An argument that does not type
  // check is a `term`.
  std::vector<std::string> argKinds;
  Expr rprogDef = d_state.getProgram(rprog.getValue());
  if (!rprogDef.isNull() && rprogDef.getNumChildren() > 0)
  {
    Expr pat = rprogDef[0][0];
    Expr listType = d_state.mkListType();
    Expr typeType = d_state.mkType();
    for (size_t i = 1, nchild = pat.getNumChildren(); i < nchild; i++)
    {
      Expr a = pat[i];
      if (a.getKind() == Kind::PROOF)
      {
        continue;
      }
      Expr at = d_tc.getType(a);
      argKinds.push_back(at == listType   ? "list"
                         : at == typeType ? "type"
                                          : "term");
    }
  }
  // the assumption, which comes after the arguments of the step, is not one
  argKinds.resize(nargs, "term");
  // first, pass the ordinary arguments
  if (nargs > 10)
  {
    EO_FATAL() << "DesugarChecker: proof rule " << v << " has " << nargs
               << " arguments; at most 10 are supported";
  }
  std::string invPatArgs = "$eot_aln";
  for (size_t i = 1; i <= nargs; i++)
  {
    invokeRet << " a" << i;
    std::stringstream ssnext;
    ssnext << "($eot_alc a" << (nargs - i) + 1 << " " << invPatArgs << ")";
    invPatArgs = ssnext.str();
  }
  invokePat << " " << invPatArgs;
  // then, pass the assumption
  if (isAssume)
  {
    invokePat << " A";
    invokeRet << " A";
  }
  // then the premises
  if (!plCons.isNull())
  {
    // combine the premises if :premise-list
    Assert(npremises == 1);
    // The rule gathers its premises by folding plCons over them and closing
    // with plCons' nil, which is what $eo_mk_premise_list does. A nil is what
    // :(left|right)-assoc-(ns-)nil declares, and only that: an operator
    // without one gets no arm of $eo_nil, so the fold has nothing to close
    // with and every step of this rule is stuck. Both halves are in hand
    // here -- the rule asked for the operator, the operator says whether it
    // has a nil -- so say so rather than emit the call and let a backend
    // discover it.
    if (!isListNilAttr(d_state.getAttributeKind(plCons.getValue())))
    {
      EO_FATAL() << "DesugarChecker: proof rule " << v
                 << " gathers its premises with " << plCons
                 << ", which declares no nil; mark " << plCons
                 << " :right-assoc-nil or :left-assoc-nil, or give the rule "
                    "its premises individually";
    }
    invokePat << " premises";
    invokeRet << " ($eo_pf ($eo_mk_premise_list " << plCons << " premises S))";
  }
  else
  {
    if (npremises > 8)
    {
      EO_FATAL() << "DesugarChecker: proof rule " << v << " has " << npremises
                 << " premises; at most 8 are supported";
    }
    std::string invPatPremises = "$eot_iln";
    for (size_t i = 1; i <= npremises; i++)
    {
      invokeRet << " ($eo_pf ($eo_state_proven_nth S n" << i << "))";
      std::stringstream ssnext;
      ssnext << "($eot_ilc n" << (npremises - i) + 1 << " " << invPatPremises
             << ")";
      invPatPremises = ssnext.str();
    }
    invokePat << " " << invPatPremises;
  }
  std::stringstream ssv;
  ssv << v;
  std::string surfaceName = ssv.str();
  std::string vname = surfaceName;
  vname = replace_all(vname, "-", "_");
  std::ostream* rout = isAssume ? &d_ruleInvokesPop : &d_ruleInvokes;
  d_rules << "(echo \"lean-parser-rule " << surfaceName << " " << vname
          << "\")" << std::endl;
  d_rules << "(declare-const $emb_r." << vname << " $eo_Rule)" << std::endl;
  // Said to the eoc driver, which compiles it into the translation side
  // conditions unless the semantics says otherwise with `:args`; a comment,
  // since no stage after this one is to read it. See translation_checks in
  // tools/eoc/driver.py.
  d_rules << "; $eoc-rule-arg-kinds " << vname;
  for (const std::string& k : argKinds)
  {
    d_rules << " " << k;
  }
  d_rules << std::endl;
  (*rout) << "  (($eo_cmd_step_" << (isAssume ? "pop_" : "")
          << "proven S $emb_r." << vname << invokePat.str() << ") ";
  if (!invokeRet.str().empty())
  {
    (*rout) << "(" << rprog << invokeRet.str() << ")";
  }
  else
  {
    (*rout) << rprog;
  }
  (*rout) << ")" << std::endl;
}

void DesugarChecker::output(std::ostream& out)
{
  out << ";; ------------ checker" << std::endl;
  // auto-generate the checker as well
  const std::string templatePath = "plugins/desugar/eo_desugar_checker.eo";
  std::ifstream inec(getResourcePath(templatePath));
  if (!inec.is_open())
  {
    EO_FATAL() << "DesugarChecker: failed to open resource " << templatePath;
  }
  std::ostringstream ssec;
  ssec << inec.rdbuf();
  std::string finalCheckEo = ssec.str();
  replace(finalCheckEo, "$EO_RULE_DEFS$", d_rules.str());
  replace(finalCheckEo, "$EO_INVOKE$", d_ruleInvokes.str());
  replace(finalCheckEo, "$EO_INVOKE_POP$", d_ruleInvokesPop.str());
  out << finalCheckEo;
  out << ";; ------------ checker end" << std::endl;
}

}  // namespace ethos
