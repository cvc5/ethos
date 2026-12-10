/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/

#include "desugar.h"

#include <fstream>
#include <set>
#include <sstream>
#include <string>

#include "../utils.h"
#include "state.h"

namespace ethos {

namespace {

/** Strict VC mode, i.e. we are not debugging completeness. */
bool optionVcUseModelStrict() { return true; }

/** Whether to emit typing for partial applications. */
bool optionEoTypeofHo() { return false; }

/** Whether to combine terms of the same type when defining eo::typeof. */
bool optionEoTypeCanonize() { return true; }

const char* leanParserAttrName(Attr a)
{
  switch (a)
  {
    case Attr::LEFT_ASSOC: return "left-assoc";
    case Attr::RIGHT_ASSOC: return "right-assoc";
    case Attr::LEFT_ASSOC_NIL: return "left-assoc-nil";
    case Attr::RIGHT_ASSOC_NIL: return "right-assoc-nil";
    case Attr::LEFT_ASSOC_NS_NIL: return "left-assoc-ns-nil";
    case Attr::RIGHT_ASSOC_NS_NIL: return "right-assoc-ns-nil";
    case Attr::CHAINABLE: return "chainable";
    case Attr::PAIRWISE: return "pairwise";
    case Attr::ARG_LIST: return "arg-list";
    case Attr::BINDER: return "binder";
    case Attr::OPAQUE: return "opaque";
    default: return "none";
  }
}

}  // namespace

Desugar::Desugar(State& s, bool genVcs) : StdPlugin(s), d_dchecker(s)
{
  // we require santization of the eo::List at this stage
  d_listNil = s.mkListNil();
  Expr lnt = d_tc.getType(d_listNil);
  d_overloadSanVisited[d_listNil] =
      d_state.mkSymbol(Kind::CONST, "$eo_List_nil", lnt);
  d_listCons = s.mkListCons();
  Expr lct = d_tc.getType(d_listCons);
  d_overloadSanVisited[d_listCons] =
      d_state.mkSymbol(Kind::CONST, "$eo_List_cons", lct);
  d_listType = s.mkListType();
  d_overloadSanVisited[d_listType] =
      d_state.mkSymbol(Kind::CONST, "$eo_List", s.mkType());
  Expr pft = s.mkProofType();
  d_overloadSanVisited[pft] =
      d_state.mkSymbol(Kind::CONST, "$eo_Proof", s.mkType());
  d_genVcs = genVcs;
  d_genChecker = !d_genVcs;
  if (d_genVcs)
  {
    d_eoVc << ";; verification conditions" << std::endl << std::endl;
  }
  d_eoDtConsParamCount = 0;

  d_true = d_state.mkTrue();
  // a placeholder
  d_boolType = d_state.mkBoolType();
  Expr ttype = d_state.mkType();
  Expr anyT = allocateTypeVariable();
  Expr anyT2 = allocateTypeVariable();
  Expr modelSatType = d_state.mkProgramType({anyT, d_boolType}, d_boolType);
  d_peoModelSat =
      d_state.mkSymbol(Kind::PROGRAM_CONST, "$eo_model_sat", modelSatType);
  d_peoModelUnsat =
      d_state.mkSymbol(Kind::PROGRAM_CONST, "$eo_model_unsat", modelSatType);
  Expr eoRequireEqType = d_state.mkProgramType({anyT, anyT, anyT2}, anyT2);
  d_peoRequiresEq =
      d_state.mkSymbol(Kind::PROGRAM_CONST, "$eo_requires_eq", eoRequireEqType);
  Expr eoPfType =
      d_state.mkFunctionType({d_state.mkBoolType()}, d_state.mkProofType());
  d_peoPf = d_state.mkSymbol(Kind::CONST, "$eo_pf", eoPfType);
}

Desugar::~Desugar() {}

void Desugar::define(const std::string& name, const Expr& e)
{
  // By convention, a definition whose name begins with "$" is a helper of the
  // signature itself and never occurs in a proof, so it is not preserved.
  if (!name.empty() && name[0] == '$')
  {
    return;
  }
  // We preserve definitions in this stage, see finalizeDefinition. Note that a
  // definition is a macro (Kind::LAMBDA) if it took arguments, and the
  // definition body itself otherwise. Both are remembered, in the position in
  // which they were given, since the body may refer to any symbol declared
  // before it.
  Expr tmp = d_state.mkSymbol(Kind::CONST, name, d_state.mkAny());
  Expr p = d_state.mkPair(tmp, e);
  d_declSeen.emplace_back(p, Kind::LAMBDA);
  // A name may be defined more than once, in which case only the last
  // definition is in scope at the end of the input.
  d_defineLast[name] = e;
}

void Desugar::bind(const std::string& name, const Expr& e)
{
  Kind k = e.getKind();
  if (k == Kind::CONST || k == Kind::PROOF_RULE)
  {
    d_declSeen.emplace_back(e, k);
  }
}

void Desugar::markConstructorKind(const Expr& v, Attr a, const Expr& cons)
{
  d_attrDecl[v] = std::pair<Attr, Expr>(a, cons);
}
void Desugar::defineProgram(const Expr& v, const Expr& prog)
{
  Expr pair = d_state.mkPair(v, prog);
  d_declSeen.emplace_back(pair, Kind::PROGRAM_CONST);
}

void Desugar::finalizeProgram(const Expr& prog,
                              const Expr& progDef,
                              std::ostream& os)
{
  if (isExcluded(prog, Kind::PROGRAM_CONST))
  {
    return;
  }
  std::map<Expr, Expr> typeMap;
  std::vector<std::pair<Expr, Expr>> allDefs;
  allDefs.emplace_back(prog, progDef);
  for (std::pair<Expr, Expr>& d : allDefs)
  {
    Expr p = d.first;
    Expr pdef = d.second;
    Expr pt = d_tc.getType(p);
    std::vector<Expr> pandt{pt, pdef};
    std::vector<Expr> vars = Expr::getVariables(pandt);
    os << "; " << (pdef.isNull() ? "fwd-decl: " : "program: ") << p
       << std::endl;
    os << "(program " << p << " (";
    printParamList(vars, os, false);
    os << ")" << std::endl;
    Assert(pt.getKind() == Kind::PROGRAM_TYPE);
    Assert(pt.getNumChildren() > 1);
    os << "  :signature (";
    size_t pargs = pt.getNumChildren() - 1;
    for (size_t i = 0; i < pargs; i++)
    {
      if (i > 0)
      {
        os << " ";
      }
      Expr ptip = typeMap[pt[i]];
      ptip = ptip.isNull() ? pt[i] : ptip;
      printTerm(ptip, os);
    }
    os << ") ";
    Expr ptrp = typeMap[pt[pargs]];
    ptrp = ptrp.isNull() ? pt[pargs] : ptrp;
    printTerm(ptrp, os);
    os << std::endl;
    if (!pdef.isNull())
    {
      os << "  (" << std::endl;
      for (size_t i = 0, ncases = pdef.getNumChildren(); i < ncases; i++)
      {
        const Expr& c = pdef[i];
        os << "  (";
        printTerm(c[0], os);
        os << " ";
        printTerm(c[1], os);
        os << ")" << std::endl;
      }
      os << "  )" << std::endl;
    }
    os << ")" << std::endl;
  }
}

void Desugar::finalizeDeclaration(const Expr& e, std::ostream& os)
{
  if (isExcluded(e, Kind::CONST))
  {
    return;
  }
  if (d_declProcessed.find(e) != d_declProcessed.end())
  {
    // handles the case where declaration is handled separately e.g. Int
    return;
  }
  d_declProcessed.insert(e);
  Expr c = e;
  Attr cattr = Attr::NONE;
  Expr cattrCons;
  std::map<Expr, std::pair<Attr, Expr>>::iterator it;
  it = d_attrDecl.find(e);
  if (it != d_attrDecl.end())
  {
    cattr = it->second.first;
    cattrCons = it->second.second;
  }
  if (cattr == Attr::LEFT_ASSOC_NIL || cattr == Attr::LEFT_ASSOC_NS_NIL)
  {
    // The list operators this stage defines take lists apart in the right
    // associative direction only, where the evaluator also supports left
    // associative lists. We reject these operators rather than give them a
    // semantics that disagrees with the evaluator.
    EO_FATAL() << "Desugar: the operator " << e << " is declared "
               << (cattr == Attr::LEFT_ASSOC_NIL
                       ? ":left-assoc-nil"
                       : ":left-assoc-non-singleton-nil")
               << ", which is not supported, since left associative lists are "
                  "not modelled by the semantics of the eo:: list operators";
  }
  // Assign the emitted name before generating any attribute-specific cases so
  // every reference below uses the same overload suffix as the declaration.
  std::stringstream cnss;
  printName(c, cnss);
  std::string cname = cnss.str();
  if (cattr == Attr::DATATYPE || cattr == Attr::DATATYPE_CONSTRUCTOR
      || cattr == Attr::AMB_DATATYPE_CONSTRUCTOR)
  {
    finalizeDatatype(e, cattr, cattrCons);
    // also handle it as a normal declaration below
  }
  else if (cattr == Attr::BINDER)
  {
    finalizeBinder(e, cattrCons);
  }
  bool isAmb = (cattr == Attr::AMB || cattr == Attr::AMB_DATATYPE_CONSTRUCTOR);
  bool hasOpaqueArg = (cattr == Attr::OPAQUE || isAmb);
  // check for eo::List
  if (cname.compare(0, 4, "eo::") == 0)
  {
    return;
  }
  // If it is ambiguous, it won't be ambiguous anymore after desugaring, hence
  // we sanitize it to prevent printing "as" when printing terms here.
  if (isAmb)
  {
    Expr cnamb = d_state.mkSymbol(Kind::CONST, cnss.str(), c.getType());
    d_overloadSanVisited[c] = cnamb;
  }
  Expr cto = d_tc.getType(c);
  Expr ct = cto;
  Trace("desugar") << "Finalize declaration " << e << " " << ct << std::endl;
  std::vector<Expr> argTypes;
  Expr retType;
  std::map<Expr, bool> visited;
  std::vector<Expr> params;
  std::stringstream opaqueArgs;
  size_t parserIndexArity = 0;
  if (ct.getKind() == Kind::FUNCTION_TYPE)
  {
    if (cattr == Attr::OPAQUE)
    {
      Expr anum = d_state.getAttributeTerm(e.getValue());
      Assert(anum.getKind() == Kind::NUMERAL);
      Assert(anum.getValue()->asLiteral()->d_int.fitsUnsignedInt());
      size_t novars = anum.getValue()->asLiteral()->d_int.toUnsignedInt();
      parserIndexArity = novars;
      for (size_t i = 0; i < novars; i++)
      {
        Expr v;
        if (ct[i].getKind() == Kind::QUOTE_TYPE)
        {
          v = ct[i][0];
          Assert(v.getKind() == Kind::PARAM)
              << "Bad opaque function variable " << ct << " for " << c;
        }
        else
        {
          // It may be an ordinary argument in which case we reintroduce the
          // parameter corresponding to the opaque argument.
          std::stringstream ssv;
          ssv << "$eo_ov_" << i;
          v = d_state.mkSymbol(Kind::PARAM, ssv.str(), ct[i]);
        }
        std::vector<Expr> vars;
        vars.push_back(v);
        printParamList(vars, opaqueArgs, params, visited, true, true);
      }
      ct = ct[novars];
    }
    std::pair<std::vector<Expr>, Expr> ftype = ct.getFunctionType();
    argTypes = ftype.first;
    retType = ftype.second;
  }
  else
  {
    retType = ct;
  }
  os << "; declare: " << e << std::endl;
  os << "(declare-";
  std::vector<Expr> vars = Expr::getVariables(ct);
  if (!vars.empty() || cattr == Attr::OPAQUE)
  {
    os << "parameterized-const " << cname << " (" << opaqueArgs.str();
    size_t pcount = 0;
    for (size_t i = 0, nargs = argTypes.size(); i < nargs; i++)
    {
      Expr at = argTypes[i];
      if (at.getKind() == Kind::QUOTE_TYPE)
      {
        Expr v = at[0];
        if (v.getKind() == Kind::PARAM)
        {
          std::vector<Expr> varsp;
          varsp.push_back(v);
          bool isOpaque = (isAmb && i == 0);
          printParamList(varsp, os, params, visited, true, isOpaque);
        }
        else
        {
          Assert(false) << "Non-param quote " << ct << " for " << c;
        }
      }
      else
      {
        // otherwise ordinary type
        pcount++;
        std::stringstream ssp;
        ssp << "$eo_x_" << pcount;
        Expr v = d_state.mkSymbol(Kind::PARAM, ssp.str(), at);
        std::vector<Expr> vars;
        vars.push_back(v);
        printParamList(vars, os, params, visited, true);
      }
    }
    os << ") ";
    printTerm(retType, os);
  }
  else
  {
    os << "const " << cname << " ";
    printTerm(ct, os);
  }
  os << ")" << std::endl;

  // Applications in this output are already desugared, so re-emitting the
  // original constructor attributes would desugar them a second time. Echo
  // commands safely carry the small amount of syntax metadata through
  // model-smt and trim-defs to lean-meta instead.
  std::stringstream parserSurface;
  parserSurface << e;
  size_t parserTermArity = argTypes.size();
  if (isAmb && parserTermArity > 0)
  {
    // Ambiguous constants are desugared by turning their first disambiguating
    // type argument into an opaque argument (see the declaration loop above).
    // Lean represents that argument in UserOp1 rather than as Term.Apply.
    ++parserIndexArity;
    --parserTermArity;
  }
  // The index arity is settled here, the ambiguity adjustment included, so
  // this is where the ladder of arities the signature uses is recorded; see
  // d_indexArities, and printUopDecls and printIsClosedUopCases for what the
  // two ends of it are written out as.
  if (parserIndexArity > 0)
  {
    d_indexArities.insert(parserIndexArity);
  }
  // The attributes that combine an operator's arguments into a term take a
  // constructor as their operand: the operator that chains a chainable one, or
  // the one that builds the list of an `:arg-list` or of the variables a
  // `:binder` binds. The first three name it as the surface syntax does. A
  // binder's is named as this stage prints it, since the list may be one the
  // surface syntax has no operator for, e.g. Eunoia's builtin one; lean-meta
  // looks it up in the signature it reads.
  std::string parserConnector = "-";
  if (cattr == Attr::CHAINABLE || cattr == Attr::PAIRWISE
      || cattr == Attr::ARG_LIST)
  {
    std::stringstream ssConnector;
    ssConnector << cattrCons;
    parserConnector = ssConnector.str();
  }
  else if (cattr == Attr::BINDER)
  {
    std::stringstream ssConnector;
    printTerm(cattrCons, ssConnector);
    parserConnector = ssConnector.str();
  }
  d_leanParserMetadata << "(echo \"lean-parser-op " << parserSurface.str()
                       << " " << cname << " " << parserIndexArity << " "
                       << parserTermArity << " " << leanParserAttrName(cattr)
                       << " " << parserConnector << "\")" << std::endl;
  d_declProcessed.insert(e);
  // handle eo_nil
  if (isListNilAttr(cattr))
  {
    d_eoNil << "  (($eo_nil " << cname << " T) ";
    d_eoIsListNil << "  (($eo_is_list_nil " << cname << " ";
    std::vector<Expr> nvars = Expr::getVariables(cattrCons);
    // print the type
    if (!nvars.empty())
    {
      Assert(ct.getKind() == Kind::FUNCTION_TYPE);
      Assert(cattrCons.getKind() == Kind::PARAMETERIZED);
      cattrCons = cattrCons[1];
      // ensure the parameters in the type have been printed, which should
      // be a superset of those in cattrCons
      nvars = Expr::getVariables(ct[0]);
      std::stringstream ngnil;
      ngnil << "$eo_nil_";
      printName(e, ngnil);
      std::string pname = ngnil.str();
      Expr tpTmp = allocateTypeVariable();
      Expr qtt = d_state.mkExpr(Kind::QUOTE_TYPE, {tpTmp});
      Expr progType = d_state.mkProgramType({qtt}, tpTmp);
      Expr prog = d_state.mkSymbol(Kind::PROGRAM_CONST, pname, progType);
      Expr progPat = d_state.mkExpr(Kind::APPLY, {prog, ct[0]});
      Expr progPair = d_state.mkPair(progPat, cattrCons);
      Expr progDef = d_state.mkExpr(Kind::PROGRAM, {progPair});
      finalizeProgram(prog, progDef, d_eoNilNground);
      d_eoNil << "(" << pname << " T)";
      // The nil depends on the type of what it terminates, so saying whether
      // a term is it would need eo::typeof, which this stage does not call.
      // The predicate is written in the signature's own semantics instead,
      // under :is-list-nil, and compiled to a program of this name that stands
      // ahead of the case; what is written here is the call to it. See
      // plugins/desugar/desugar.eos.
      d_eoIsListNil << "nil) ($eo_is_list_nil_" << cname << " nil))"
                    << std::endl;
    }
    else
    {
      // Note that cattrCons may print out as evaluatable, e.g. if it
      // is the empty bitvector (eo::to_bin 0 0). This is ok because it is
      // ground and hence will be evaluated upon parsing.
      printTerm(cattrCons, d_eoIsListNil);
      d_eoIsListNil << ") true)" << std::endl;
      printTerm(cattrCons, d_eoNil);
    }
    d_eoNil << ")" << std::endl;
  }
  // handle eo_typeof
  ct = cto;
  d_eoTypeof << "  ; type-rule: " << e << std::endl;
  bool isHoType = optionEoTypeofHo();
  if (!ct.isGround() || (!isHoType && ct.getKind() == Kind::FUNCTION_TYPE))
  {
    Assert(ct.getKind() == Kind::FUNCTION_TYPE)
        << "Not function type " << ct << " for " << e;
    // We traverse to a position where the type of a partial application
    // of this operator has ground type.
    Expr pattern = e;
    std::vector<Expr> argTypes;
    std::vector<Expr> allVars = Expr::getVariables(ct);
    std::stringstream sslc;
    std::stringstream sslcEnd;
    size_t ngArgs = 0;
    std::stringstream ssngarg;
    std::vector<Expr> ngscope;
    size_t argCount = 0;
    while (ct.getKind() == Kind::FUNCTION_TYPE)
    {
      std::vector<Expr> args;
      args.push_back(pattern);
      size_t nargs = ct.getNumChildren();
      for (size_t i = 1; i < nargs; i++)
      {
        Expr cta = ct[i - 1];
        std::stringstream ssx;
        argCount++;
        ssx << "$eo_x" << argCount;
        Expr arg;
        if (cta.getKind() == Kind::QUOTE_TYPE)
        {
          cta = cta[0];
          // always check type as well
          ngscope.push_back(cta.getType());
          ssngarg << " ($eo_typeof " << ssx.str() << ")";
          Expr tcta = d_tc.getType(cta);
          arg = d_state.mkSymbol(Kind::PARAM, ssx.str(), tcta);
          if (cta.getKind() == Kind::PARAM)
          {
            sslc << "(eo::define ((" << cta << " " << arg << ")) ";
            sslcEnd << ")";
          }
          ssngarg << " " << arg;
        }
        else
        {
          arg = d_state.mkSymbol(Kind::PARAM, ssx.str(), cta);
          if (cta.isGround())
          {
            sslc << "($eo_requires_true ($eo_eq ($eo_typeof " << arg << ") ";
            printTerm(cta, sslc);
            sslc << ") ";
            sslcEnd << ")";
          }
          else if (cta.getKind() == Kind::PARAM)
          {
            sslc << "(eo::define ((" << cta << " ($eo_typeof " << arg << "))) ";
            sslcEnd << ")";
          }
          ssngarg << " ($eo_typeof " << arg << ")";
        }
        ngscope.push_back(cta);
        ngArgs++;
        args.push_back(arg);
        argTypes.push_back(cta);
      }
      Kind ak =
          (hasOpaqueArg && pattern == e) ? Kind::APPLY_OPAQUE : Kind::APPLY;
      pattern = d_state.mkRawExpr(ak, args);
      ct = ct[nargs - 1];
      // maybe we are now fully bound?
      std::vector<Expr> vars = Expr::getVariables(argTypes);
      if (allVars.size() == vars.size() && isHoType)
      {
        break;
      }
    }
    // we now write the pattern matching for the derived pattern.
    d_eoTypeof << "  (($eo_typeof ";
    printTerm(pattern, d_eoTypeof);
    d_eoTypeof << ") ";
    if (ngArgs > 0)
    {
      Expr canonT = mkCanonize(cto);
      std::map<Expr, std::string>::iterator itc =
          d_canonTypeProgName.find(canonT);
      std::string pname;
      if (itc == d_canonTypeProgName.end() || !optionEoTypeCanonize())
      {
        std::stringstream ssng;
        ssng << "$eo_typeof_";
        printName(e, ssng);
        pname = ssng.str();
        // construct the program and print it
        std::vector<Expr> argTypes;
        Expr retType = d_state.mkType();
        for (size_t i = 0, ngsize = ngscope.size(); i < ngsize; i++)
        {
          argTypes.push_back(ngscope[i].getType());
        }
        Expr progType = d_state.mkProgramType(argTypes, retType);
        Expr prog = d_state.mkSymbol(Kind::PROGRAM_CONST, pname, progType);
        std::vector<Expr> pchildren;
        pchildren.push_back(prog);
        pchildren.insert(pchildren.end(), ngscope.begin(), ngscope.end());
        Expr progPat = d_state.mkExpr(Kind::APPLY, pchildren);
        Expr progPair = d_state.mkPair(progPat, ct);
        Expr progDef = d_state.mkExpr(Kind::PROGRAM, {progPair});
        finalizeProgram(prog, progDef, d_eoTypeofNGround);
        d_canonTypeProgName[canonT] = pname;
      }
      else
      {
        pname = itc->second;
      }
      d_eoTypeof << "(" << pname << ssngarg.str() << ")";
    }
    else
    {
      d_eoTypeof << sslc.str();
      printTerm(ct, d_eoTypeof);
      d_eoTypeof << sslcEnd.str();
    }
    d_eoTypeof << ")" << std::endl;
  }
  else
  {
    d_eoTypeof << "  (($eo_typeof " << cname << ") ";
    printTerm(ct, d_eoTypeof);
    d_eoTypeof << ")" << std::endl;
  }
}

void Desugar::printName(const Expr& e, std::ostream& os)
{
  std::map<Expr, size_t>::iterator it = d_overloadId.find(e);
  size_t oid;
  if (it == d_overloadId.end())
  {
    std::stringstream ss;
    ss << e;
    std::string s = ss.str();
    oid = d_overloadCount[s];
    d_overloadId[e] = oid;
    d_overloadCount[s]++;
    if (oid > 0)
    {
      std::stringstream ss;
      ss << "$eoo_" << e << "." << (oid + 1);
      Expr c = e;
      Expr ct = d_tc.getType(c);
      Expr ctov = d_state.mkSymbol(e.getKind(), ss.str(), ct);
      d_overloadSanVisited[e] = ctov;
    }
  }
  else
  {
    oid = it->second;
  }
  if (oid > 0)
  {
    os << "$eoo_" << e << "." << (oid + 1);
  }
  else
  {
    os << e;
  }
}

void Desugar::printTerm(const Expr& e, std::ostream& os)
{
  Expr es = mkSanitize(e);
  os << es;
}

void Desugar::printParamList(const std::vector<Expr>& vars,
                             std::ostream& os,
                             bool useImplicit,
                             bool isOpaque)
{
  std::vector<Expr> params;
  std::map<Expr, bool> visited;
  printParamList(vars, os, params, visited, useImplicit, isOpaque);
}

void Desugar::printParamList(const std::vector<Expr>& vars,
                             std::ostream& os,
                             std::vector<Expr>& params,
                             std::map<Expr, bool>& visited,
                             bool useImplicit,
                             bool isOpaque)
{
  size_t startIndex = params.size();
  // get the parameter list
  getParamList(vars, params, visited);
  // print it on the output stream
  finalizeParamList(os, params, useImplicit, vars, isOpaque, startIndex);
}

void Desugar::getParamList(const std::vector<Expr>& vars,
                           std::vector<Expr>& params,
                           std::map<Expr, bool>& visited)
{
  std::map<Expr, bool>::iterator itv;
  std::vector<Expr> toVisit(vars.begin(), vars.end());
  Expr cur;
  while (!toVisit.empty())
  {
    cur = toVisit.back();
    Assert(cur.getKind() == Kind::PARAM);
    itv = visited.find(cur);
    if (itv != visited.end() && itv->second)
    {
      toVisit.pop_back();
      continue;
    }
    Expr tcur = d_tc.getType(cur);
    if (itv == visited.end())
    {
      visited[cur] = false;
      // ensure the variables in its type has been printed
      Assert(!tcur.isNull());
      std::vector<Expr> tvars = Expr::getVariables(tcur);
      toVisit.insert(toVisit.end(), tvars.begin(), tvars.end());
      continue;
    }
    else if (!itv->second)
    {
      Assert(!itv->second);
      visited[cur] = true;
      params.emplace_back(cur);
      toVisit.pop_back();
    }
  }
}

void Desugar::finalizeParamList(std::ostream& os,
                                const std::vector<Expr>& params,
                                bool useImplicit,
                                const std::vector<Expr>& nimplicit,
                                bool isOpaque,
                                size_t startIndex)
{
  for (size_t i = startIndex, nparams = params.size(); i < nparams; i++)
  {
    if (i > 0)
    {
      os << " ";
    }
    Expr cur = params[i];
    os << "(" << cur << " ";
    Expr tcur = d_tc.getType(cur);
    printTerm(tcur, os);
    if (std::find(nimplicit.begin(), nimplicit.end(), cur) == nimplicit.end())
    {
      if (useImplicit)
      {
        os << " :implicit";
      }
    }
    else if (isOpaque)
    {
      os << " :opaque";
    }
    os << ")";
  }
}

void Desugar::finalizeDefinition(const std::string& name, const Expr& t)
{
  // Only the last definition of a name is in scope at the end of the input.
  std::map<std::string, Expr>::const_iterator itl = d_defineLast.find(name);
  if (itl == d_defineLast.end() || itl->second != t)
  {
    return;
  }
  // The definition was already inlined by the parser, so this command has no
  // effect on the remainder of the generated output. It is emitted, under the
  // parse definition prefix, so that the identifier it introduces can still be
  // resolved when a proof that uses it is parsed. See mkParseDefName.
  bool isMacro = (t.getKind() == Kind::LAMBDA);
  Expr body = isMacro ? t[1] : t;
  std::vector<Expr> vars;
  if (isMacro)
  {
    Assert(t[0].getKind() == Kind::TUPLE);
    for (size_t i = 0, nvars = t[0].getNumChildren(); i < nvars; i++)
    {
      vars.push_back(t[0][i]);
    }
  }
  // A definition whose body mentions an omitted declaration cannot be
  // preserved, since that declaration is not part of the generated output.
  for (Kind k : {Kind::CONST, Kind::PROGRAM_CONST})
  {
    for (const Expr& sub : getSubtermsKind(k, body))
    {
      if (isExcluded(sub, k))
      {
        Trace("desugar") << "Omit definition " << name << ", which depends on "
                         << "the omitted declaration " << sub << std::endl;
        return;
      }
    }
  }
  d_defs << "; define: " << name << std::endl;
  d_defs << "(define " << mkParseDefName(name) << " (";
  // The explicit parameters are printed first, since their order is the order
  // in which the definition takes its arguments. They are followed by the
  // implicit ones, which are the parameters of the types of the explicit ones
  // together with any other free variable of the body.
  std::vector<Expr> params;
  std::map<Expr, bool> visited;
  // one variable at a time, so that their order is preserved
  for (const Expr& v : vars)
  {
    std::vector<Expr> vs{v};
    getParamList(vs, params, visited);
  }
  for (const Expr& v : Expr::getVariables(body))
  {
    std::vector<Expr> vs{v};
    getParamList(vs, params, visited);
  }
  finalizeParamList(d_defs, params, true, vars);
  d_defs << ")" << std::endl;
  d_defs << "  ";
  printTerm(body, d_defs);
  d_defs << ")" << std::endl;
}

void Desugar::finalizeRule(const Expr& e)
{
  if (isExcluded(e, Kind::PROOF_RULE))
  {
    return;
  }
  // if marked sorry, we should never do verification
  if (d_state.isProofRuleSorry(e.getValue()))
  {
    return;
  }
  // pass to the desugaring checker
  d_dchecker.finalizeRule(e);
  Trace("desugar") << "Finalize rule " << e << std::endl;
  Expr tupleVal = d_state.getAttributeTerm(e.getValue());
  Assert(tupleVal.getNumChildren() == 4);
  Expr rprog = tupleVal[3];
  if (!d_genVcs)
  {
    // for nullary proof rules, ensure the definition is preserved
    if (rprog.getKind() != Kind::PROGRAM_CONST)
    {
      d_eoVc << "(define $eo_prog_" << e << " () ";
      printTerm(rprog, d_eoVc);
      d_eoVc << ")" << std::endl;
    }
    // $eo_eq $eo_ite $eo_requires needed for pattern linearization
    d_eoVc << "(echo \"eo-desugar $eo_prog_" << e << " :deps eo-desugar-deps"
           << " \")" << std::endl;
    return;
  }

  Expr progCase;
  if (rprog.getKind() == Kind::PROGRAM_CONST)
  {
    Expr rprogDef = d_state.getProgram(rprog.getValue());
    progCase = rprogDef[0][0];
  }
  else
  {
    progCase = rprog;
  }
  Expr conclusion = progCase;
  std::stringstream pvcname;
  pvcname << "$eovc_" << e;
  Expr unsound = d_true;
  // a stand-in symbol used only for printing; the emitted name resolves to
  // the $smt_Model definition (a $native_embed_smt type) in eo_desugar.eo
  // when the generated program is parsed by the later stages
  Expr modelVarType =
      d_state.mkSymbol(Kind::CONST, "$smt_Model", d_state.mkType());
  Expr modelVar = d_state.mkSymbol(Kind::PARAM, "$eoM", modelVarType);
  // require that the conclusion is not satisfied
  unsound = mkRequiresModelSat(modelVar, false, conclusion, unsound);
  // require that each premise is satisfied
  for (size_t i = 0, nargs = progCase.getNumChildren(); i < nargs; i++)
  {
    size_t ii = nargs - (i + 1);
    if (progCase[ii].getKind() == Kind::PROOF)
    {
      unsound = mkRequiresModelSat(modelVar, true, progCase[ii][0], unsound);
    }
  }
  std::vector<Expr> uvars = Expr::getVariables(unsound);
  Assert(!uvars.empty());
  std::vector<Expr> uargTypes;
  for (const Expr& v : uvars)
  {
    Expr vv = v;
    uargTypes.push_back(d_tc.getType(vv));
  }
  Expr progType = d_state.mkProgramType(uargTypes, d_boolType);
  Expr prog = d_state.mkSymbol(Kind::PROGRAM_CONST, pvcname.str(), progType);
  std::vector<Expr> vcpChildren;
  vcpChildren.push_back(prog);
  vcpChildren.insert(vcpChildren.end(), uvars.begin(), uvars.end());
  Expr progPat = d_state.mkExpr(Kind::APPLY, vcpChildren);
  Expr progPair = d_state.mkPair(progPat, unsound);
  Expr progDef = d_state.mkExpr(Kind::PROGRAM, {progPair});
  finalizeProgram(prog, progDef, d_eoVc);
  // write a command to indicate that we should process the above vc.
  // eo-desugar-vc and eo-desugar-vc-deps are expected to be replaced by the
  // specific use case
  d_eoVc << "(echo \"eo-desugar-vc $eovc_" << e << " :deps eo-desugar-vc-deps"
         << " \")" << std::endl;
}

void Desugar::finalizeDatatype(const Expr& e, Attr a, const Expr& attrCons)
{
  if (!hasFeature("datatypes"))
  {
    std::stringstream ss;
    ss << e;
    reportExcluded("datatypes",
                   "The signature has the datatype symbol " + ss.str());
  }
  Assert(!attrCons.isNull());
  Expr d = e;
  Expr td = d_tc.getType(d);
  std::stringstream& os = a == Attr::DATATYPE ? d_eoDtCons : d_eoDtSel;
  std::string name = a == Attr::DATATYPE ? "constructors" : "selectors";
  os << "  (($eo_dt_" << name << "_main ";
  if (a == Attr::DATATYPE && td.getKind() == Kind::FUNCTION_TYPE)
  {
    os << "(";
    // parametric datatypes
    printName(e, os);
    size_t i = 1;
    std::stringstream argList;
    while (td.getKind() == Kind::FUNCTION_TYPE)
    {
      if (i > d_eoDtConsParamCount)
      {
        d_eoDtConsParam << " (W" << i << " Type)";
        d_eoDtConsParamCount++;
      }
      Assert(td.getNumChildren() == 2);
      argList << " W" << i;
      td = td[1];
      i++;
    }
    os << argList.str() << "))";
    // its constructor list must take into account AMB_DATATYPE_CONSTRUCTOR.
    Expr ac = attrCons;
    // should always have at least one constructor
    Assert(ac.getKind() == Kind::APPLY);
    std::stringstream osEnd;
    while (ac.getKind() == Kind::APPLY)
    {
      os << " (_ ($eo_List_cons ";
      Assert(ac[0].getKind() == Kind::APPLY);
      Expr cc = ac[0][1];
      // should be a constructor
      Attr cca = getAttribute(cc);
      if (cca == Attr::AMB_DATATYPE_CONSTRUCTOR)
      {
        os << "(";
        printName(cc, os);
        os << argList.str() << ")";
      }
      else
      {
        Assert(cca == Attr::DATATYPE_CONSTRUCTOR);
        printName(cc, os);
      }
      os << ")";
      osEnd << ")";
      ac = ac[1];
    }
    os << " ";
    printTerm(ac, os);
    os << osEnd.str() << ")" << std::endl;
    return;
  }
  else
  {
    // note that AMB_DATATYPE_CONSTRUCTOR does not impact this.
    printName(e, os);
  }
  os << ") ";
  printTerm(attrCons, os);
  os << ")" << std::endl;
}

std::string Desugar::printUopDecls() const
{
  // An operator of n indices embeds as $emb_UOp<n>, whose n index arguments
  // are opaque -- an index is not a term -- alongside its n term arguments.
  // $eot_uop<n> is the way the rest of the embedding writes one.
  //
  // Only the arities the signature uses are declared, which is what makes the
  // ladder as long as the calculus and no longer. It is also what makes it as
  // long as the calculus needs: nothing here stops at three, so an operator of
  // four indices costs a rung and no change. What does have a ceiling is the
  // backend, which has to name a UserOp<n> type for each; see
  // LeanMetaReduce::s_maxIndexArity.
  std::stringstream decls;
  bool first = true;
  for (size_t n : d_indexArities)
  {
    if (!first)
    {
      decls << std::endl;
    }
    first = false;
    decls << "(declare-parameterized-const $emb_UOp" << n << std::endl
          << "  ((u ($native_type_0 \"UserOp" << n << "\") :opaque)";
    for (size_t i = 1; i <= n; i++)
    {
      decls << " (t" << i << " $eo_Term :opaque)";
    }
    decls << ") $eo_Term)" << std::endl;
    decls << "(define $eot_uop" << n << std::endl
          << "  ((u ($native_type_0 \"UserOp" << n << "\"))";
    for (size_t i = 1; i <= n; i++)
    {
      decls << " (t" << i << " $eo_Term)";
    }
    decls << ")" << std::endl << "  ($emb_UOp" << n << " u";
    for (size_t i = 1; i <= n; i++)
    {
      decls << " t" << i;
    }
    decls << "))";
  }
  return decls.str();
}

std::string Desugar::printIsClosedUopCases() const
{
  // A term is closed when every subterm of it is, and the subterms of an
  // application of an n-index operator are its n arguments -- the indices are
  // not terms. So the case for arity n recurses into each argument and
  // conjoins the answers, which is what the arities the signature does not use
  // would say about applications it cannot build. They are left unsaid: an
  // arity with no case names no $eot_uop<n>, so nothing names $emb_UOp<n>,
  // so the trimming takes it and the backend gives Term no UOp<n>.
  //
  // The arguments are named as the program's parameter list names them, which
  // is x for the first and x<i> after it.
  std::stringstream cases;
  bool first = true;
  for (size_t n : d_indexArities)
  {
    // the marker stands on a line of its own, so the last case ends where the
    // line does and the ones before it are what carry a newline
    if (!first)
    {
      cases << std::endl;
    }
    first = false;
    cases << "  (($eo_is_closed_rec ($eot_uop" << n << " u";
    std::string body;
    for (size_t i = 1; i <= n; i++)
    {
      std::string arg = i == 1 ? "x" : "x" + std::to_string(i);
      cases << " " << arg;
      std::string ic = "($eo_is_closed_rec " + arg + " env)";
      body = i == 1 ? ic : "(eo::and " + body + " " + ic + ")";
    }
    cases << ") env)";
    // an operator of one index says it on the line it opened, since what it
    // says fits there; the wider ones are what need a line of their own
    cases << (n == 1 ? " " : "\n    ") << body << ")";
  }
  return cases.str();
}

void Desugar::finalizeBinder(const Expr& e, const Expr& attrCons)
{
  d_eoIsClosed << "  (($eo_is_closed_rec (";
  printName(e, d_eoIsClosed);
  d_eoIsClosed
      << " vs x) env) ($eo_is_closed_rec x (eo::list_concat $eo_List_cons vs "
         "env)))"
      << std::endl;
}

void Desugar::finalize()
{
  // ensure all literal types are defined
  std::set<Kind> literalKinds = {
      Kind::NUMERAL, Kind::RATIONAL, Kind::BINARY, Kind::STRING};
  Expr builtinType;
  for (Kind k : literalKinds)
  {
    if (d_ltKindProcessed.find(k) != d_ltKindProcessed.end())
    {
      continue;
    }
    if (builtinType.isNull())
    {
      builtinType =
          d_state.mkSymbol(Kind::CONST, "$eo_Builtin_Type", d_state.mkType());
    }
    setLiteralTypeRule(k, builtinType);
  }

  checkNameCollisions();
  for (std::pair<Expr, Kind>& d : d_declSeen)
  {
    Kind k = d.second;
    Expr e = d.first;
    if (k == Kind::LAMBDA)
    {
      Assert(e.getNumChildren() == 2);
      std::stringstream ss;
      ss << e[0];
      finalizeDefinition(ss.str(), e[1]);
    }
    else if (k == Kind::CONST)
    {
      finalizeDeclaration(e, d_defs);
    }
    else if (k == Kind::PROOF_RULE)
    {
      finalizeRule(e);
    }
    else if (k == Kind::PROGRAM_CONST)
    {
      Assert(e.getNumChildren() == 2);
      finalizeProgram(e[0], e[1], d_defs);
    }
    else
    {
      EO_FATAL() << "Unknown kind: " << k;
    }
  }

  // now, go back and compile *.eo for the proof rules
  std::string finalEo = readResource("plugins/desugar/eo_desugar.eo");

  replace(finalEo, "$EO_LITERAL_TYPE_DECL$", d_litTypeDecl.str());
  replace(finalEo, "$EO_LIT_TYPEOF_DEFS$", d_litTypeProg.str());
  replace(finalEo, "$EO_DEFS$", d_defs.str());
  replace(finalEo, "$EO_IS_LIST_NIL_CASES$", d_eoIsListNil.str());
  replace(finalEo, "$EO_NIL_CASES$", d_eoNil.str());
  replace(finalEo, "$EO_NIL_NGROUND_DEFS$", d_eoNilNground.str());
  replace(finalEo, "$EO_LEAN_PARSER_METADATA$", d_leanParserMetadata.str());
  replace(finalEo, "$EO_TYPEOF_CASES$", d_eoTypeof.str());
  replace(finalEo, "$EO_IS_CLOSED_CASES$", d_eoIsClosed.str());
  replace(finalEo, "$EO_IS_CLOSED_UOP_CASES$", printIsClosedUopCases());
  replace(finalEo, "$EO_TYPEOF_NGROUND_DEFS$", d_eoTypeofNGround.str());
  replace(finalEo, "$EO_DT_CONSTRUCTORS_PARAM$", d_eoDtConsParam.str());
  replace(finalEo, "$EO_DT_CONSTRUCTORS_CASES$", d_eoDtCons.str());
  replace(finalEo, "$EO_DT_SELECTORS_CASES$", d_eoDtSel.str());
  if (d_genChecker)
  {
    std::stringstream ssChecker;
    d_dchecker.output(ssChecker);
    replace(finalEo, "$EO_CHECKER$", ssChecker.str());
  }
  else
  {
    replace(finalEo, "$EO_CHECKER$", "");
  }
  // Verification conditions for *all* proof rules are ready now
  replace(finalEo, "$EO_VC$", d_eoVc.str());
  // Make generated desugar files self-contained within the output tree. The
  // native embedding is the one file of the three that has something to say
  // about the signature at hand -- which rungs of the UserOp ladder it uses --
  // so it is rendered where the others are copied.
  emitResourceFile("plugins/desugar/eo_desugar_native.eo",
                   "plugins/desugar/eo_desugar_native.eo",
                   {{"$EO_UOP_DECLS$", printUopDecls()}});
  copyResourceToOutput("plugins/desugar/native_embed.eo");
  std::string outPath = getOutputPath("plugins/desugar/eo_desugar_gen.eo");
  std::cout << "Write core-defs    " << outPath << std::endl;
  std::ofstream oute(outPath);
  if (!oute.is_open())
  {
    EO_FATAL() << "Desugar: failed to open output " << outPath;
  }
  oute << rtrimLines(finalEo);
  oute << std::endl;
  oute.close();
  if (!oute)
  {
    EO_FATAL() << "Desugar: failed to write output " << outPath;
  }
}

void Desugar::checkNameCollisions() const
{
  std::set<std::string> own;
  for (const char* path : {"plugins/desugar/eo_desugar.eo",
                           "plugins/desugar/eo_desugar_native.eo",
                           "plugins/desugar/eo_desugar_checker.eo",
                           "plugins/desugar/native_embed.eo"})
  {
    const std::set<std::string> names = definedNames(readResource(path));
    own.insert(names.begin(), names.end());
  }
  for (const std::pair<Expr, Kind>& d : d_declSeen)
  {
    const Expr& e = d.first;
    std::stringstream ss;
    if (d.second == Kind::LAMBDA || d.second == Kind::PROGRAM_CONST)
    {
      ss << e[0];
    }
    else
    {
      ss << e;
    }
    if (own.count(ss.str()) != 0)
    {
      EO_FATAL() << "Desugar: the signature defines " << ss.str()
                 << ", which is a name of a definition this stage writes for "
                    "itself; rename it. Names beginning with $eo_ are the "
                    "compiler's.";
    }
  }
}

bool Desugar::echo(const std::string& msg)
{
  const std::string prefix = "eoc-exclude ";
  if (msg.compare(0, prefix.size(), prefix) != 0)
  {
    return true;
  }

  std::istringstream in(msg.substr(prefix.size()));
  std::string kind;
  std::string name;
  std::string trailing;
  if (!(in >> kind >> name) || (in >> trailing))
  {
    EO_FATAL() << "Malformed exclusion directive \"" << msg
               << "\"; expected \"eoc-exclude <rule|method|symbol> <name>\"";
  }
  if (kind == "rule")
  {
    d_excludedRules.insert(name);
  }
  else if (kind == "method")
  {
    d_excludedMethods.insert(name);
  }
  else if (kind == "symbol")
  {
    d_excludedSymbols.insert(name);
  }
  else
  {
    EO_FATAL() << "Unknown exclusion kind \"" << kind
               << "\"; expected rule, method, or symbol";
  }
  return false;
}

bool Desugar::isExcluded(const Expr& e, Kind k) const
{
  std::stringstream ss;
  ss << e;
  const std::string name = ss.str();
  if (k == Kind::PROOF_RULE)
  {
    return d_excludedRules.find(name) != d_excludedRules.end();
  }
  if (k == Kind::PROGRAM_CONST)
  {
    if (d_excludedMethods.find(name) != d_excludedMethods.end())
    {
      return true;
    }
    const std::string ruleProgramPrefix = "$eo_prog_";
    if (name.compare(0, ruleProgramPrefix.size(), ruleProgramPrefix) == 0)
    {
      return d_excludedRules.find(name.substr(ruleProgramPrefix.size()))
             != d_excludedRules.end();
    }
    return false;
  }
  if (k == Kind::CONST)
  {
    return d_excludedSymbols.find(name) != d_excludedSymbols.end();
  }
  return false;
}

Expr Desugar::mkCanonize(const Expr& t)
{
  std::map<Expr, Expr> visited;
  std::vector<Expr> vars = Expr::getVariables(t);
  std::map<Expr, size_t> index;
  for (const Expr& v : vars)
  {
    Expr tv = v.getType();
    Assert(v.getKind() == Kind::PARAM);
    size_t i = index[tv];
    index[tv]++;
    std::vector<Expr>& tvars = d_vars[tv];
    if (tvars.size() == i)
    {
      tvars.push_back(v);
    }
    else
    {
      visited[v] = tvars[i];
      Assert(tvars[i].getKind() == Kind::PARAM);
    }
  }
  return mkSanitize(t, visited);
}

Expr Desugar::mkSanitize(const Expr& t)
{
  // take overloads into account
  std::map<Expr, Expr> visited = d_overloadSanVisited;
  return mkSanitize(t, visited);
}

Expr Desugar::mkSanitize(const Expr& t, std::map<Expr, Expr>& visited)
{
  Assert(!t.isNull());
  std::map<Expr, Expr>::iterator it;
  std::vector<Expr> visit;
  Expr cur;
  visit.push_back(t);
  do
  {
    cur = visit.back();
    it = visited.find(cur);
    Kind k = cur.getKind();
    if (it == visited.end())
    {
      visited[cur] = d_null;
      for (size_t i = 0, nchild = cur.getNumChildren(); i < nchild; i++)
      {
        visit.push_back(cur[i]);
      }
      continue;
    }
    visit.pop_back();
    if (it->second.isNull())
    {
      Expr ret = cur;
      bool childChanged = false;
      std::vector<Expr> children;
      for (size_t i = 0, nchild = cur.getNumChildren(); i < nchild; i++)
      {
        Expr cn = cur[i];
        it = visited.find(cn);
        Assert(it != visited.end());
        Assert(!it->second.isNull());
        childChanged = childChanged || cn != it->second;
        children.push_back(it->second);
      }
      if ((k == Kind::EVAL_DT_CONSTRUCTORS || k == Kind::EVAL_DT_SELECTORS)
          && !hasFeature("datatypes"))
      {
        reportExcluded("datatypes", "The signature has " + kindToTerm(k));
      }
      if (k == Kind::PROOF)
      {
        // "pf" is a kind, we handle it specially here by turning it into an
        // ordinary application.
        ret = d_state.mkRawExpr(Kind::APPLY, {d_peoPf, children[0]});
      }
      else if (childChanged)
      {
        ret = Expr(d_state.mkRawExpr(k, children));
      }
      visited[cur] = ret;
    }
  } while (!visit.empty());
  Assert(visited.find(t) != visited.end());
  Assert(!visited.find(t)->second.isNull());
  return visited[t];
}

Expr Desugar::mkRequiresModelSat(const Expr& m,
                                 bool tgt,
                                 const Expr& test,
                                 const Expr& ret)
{
  if (optionVcUseModelStrict())
  {
    std::vector<Expr> modelSatArgs;
    modelSatArgs.push_back(tgt ? d_peoModelSat : d_peoModelUnsat);
    modelSatArgs.push_back(m);
    modelSatArgs.push_back(test);
    Expr t1 = d_state.mkExpr(Kind::APPLY, modelSatArgs);
    return mkRequiresEq(t1, d_state.mkBool(true), ret);
  }
  else
  {
    std::vector<Expr> modelSatArgs;
    modelSatArgs.push_back(d_peoModelSat);
    modelSatArgs.push_back(m);
    modelSatArgs.push_back(test);
    Expr t1 = d_state.mkExpr(Kind::APPLY, modelSatArgs);
    if (tgt)
    {
      return mkRequiresEq(t1, d_state.mkBool(true), ret);
    }
    Expr rr = mkRequiresEq(t1, d_state.mkBool(tgt), ret);
    Expr isOk = d_state.mkExpr(Kind::EVAL_IS_OK, {test});
    rr = mkRequiresEq(isOk, d_state.mkBool(true), rr);
    return rr;
  }
}

Expr Desugar::mkRequiresEq(const Expr& t1,
                           const Expr& t2,
                           const Expr& ret,
                           bool neg)
{
  std::vector<Expr> children;
  children.push_back(t1);
  children.push_back(t2);
  children.push_back(ret);
  return d_state.mkExpr(Kind::EVAL_REQUIRES, children);
}

Attr Desugar::getAttribute(const Expr& e)
{
  std::map<Expr, std::pair<Attr, Expr>>::iterator it = d_attrDecl.find(e);
  if (it != d_attrDecl.end())
  {
    return it->second.first;
  }
  return Attr::NONE;
}

void Desugar::setLiteralTypeRule(Kind k, const Expr& t)
{
  Assert(d_ltKindProcessed.find(k) == d_ltKindProcessed.end());
  d_ltKindProcessed.insert(k);
  // NOTE: literal definitions cannot use any builtin operators
  // that are desugared in the initial step, e.g. eo::list_*.
  // They can use core eo operators that are desugared later
  // e.g. eo::len.
  std::stringstream eoss;
  switch (k)
  {
    case Kind::NUMERAL: eoss << "Numeral"; break;
    case Kind::RATIONAL: eoss << "Rational"; break;
    case Kind::BINARY: eoss << "Binary"; break;
    case Kind::STRING: eoss << "String"; break;
    case Kind::DECIMAL:
    case Kind::HEXADECIMAL:
      // The semantics of the eo:: operators this stage defines has one kind
      // of rational and one kind of binary, where the evaluator distinguishes
      // decimals from rationals and hexadecimals from binaries. A signature
      // with these literals would be given a semantics that disagrees with
      // the evaluator, hence we reject it.
      EO_FATAL() << "Desugar: "
                 << (k == Kind::DECIMAL ? "<decimal>" : "<hexadecimal>")
                 << " literals are not supported, since they are not modelled by the "
                    "semantics of the eo:: operators";
      break;
    default: EO_FATAL() << "Unknown literal type rule" << k << std::endl; break;
  }
  // declared at the top
  // get the symbols and declare them in the preamble
  std::vector<Expr> syms = getSubtermsKind(Kind::CONST, t);
  for (const Expr& s : syms)
  {
    if (d_ltDeclProcessed.find(s) != d_ltDeclProcessed.end())
    {
      continue;
    }
    d_ltDeclProcessed.insert(s);
    finalizeDeclaration(s, d_litTypeDecl);
  }
  d_litTypeDecl << "; type-rules: " << k << std::endl;
  d_litTypeDecl << "(declare-consts " << literalKindToString(k) << " ";
  printTerm(t, d_litTypeDecl);
  d_litTypeDecl << ")" << std::endl;
  // A literal type may be non-ground if it uses eo::self.
  // For consistency, we always define the program $eo_lit_type_X, even
  // if the type is ground. We additionally always define the nullary type
  // $eo_X, even if the type is non-ground, in which case we arbitrarily
  // instantiate it with getGroundTermForLiteralKind.
  Expr ltinst = t;
  Expr ltg = t;
  if (t.isGround())
  {
    d_litTypeDecl << "; type-rules: " << k << std::endl;
  }
  else
  {
    Expr ty = d_state.mkSymbol(Kind::CONST, "t", d_state.mkAny());
    Expr gt = getGroundTermForLiteralKind(k);
    ltg = d_tc.getLiteralTypeRule(k, gt.getValue());
    ltinst = d_tc.getLiteralTypeRule(k, ty.getValue());
    d_litTypeDecl << "; (approx) type-rules: " << k << std::endl;
  }
  d_litTypeDecl << "(define $eo_" << eoss.str() << " () ";
  printTerm(ltg, d_litTypeDecl);
  d_litTypeDecl << ")" << std::endl;
  d_litTypeProg << "(program $eo_lit_type_" << eoss.str()
                << " ((T Type) (t T))" << std::endl;
  d_litTypeProg << "  :signature (T) Type" << std::endl;
  d_litTypeProg << "  (" << std::endl;
  d_litTypeProg << "  (($eo_lit_type_" << eoss.str() << " t) ";
  printTerm(ltinst, d_litTypeProg);
  d_litTypeProg << ")" << std::endl;
  d_litTypeProg << "  )" << std::endl;
  d_litTypeProg << ")" << std::endl;
  // since $eo_Numeral is used to define the type rules for builtin
  // operators, it must have a ground type. It is ltg rather than t that
  // is defined as $eo_Numeral, and the branch above is what makes it
  // ground where t, using eo::self, is not.
  if (k == Kind::NUMERAL)
  {
    Assert(ltg.isGround()) << "Must have a ground type for <numeral>.";
  }
}

}  // namespace ethos
