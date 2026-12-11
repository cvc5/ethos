/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/

#include "model_smt.h"

#include <algorithm>
#include <fstream>
#include <set>
#include <sstream>
#include <string>
#include <type_traits>

#include "../utils.h"
#include "state.h"

namespace ethos {

static_assert(std::is_constructible<ModelSmt, State&>::value,
              "ModelSmt must support the generic plugin factory");

ModelSmt::ModelSmt(State& s) : ModelSmt(s, "")
{
  // The plugin has no signature of its own to fall back on: which input is
  // being compiled is not its business, so the signature of that input is
  // given to it with --semantics and loadDefs is what says so when it is not. The
  // SMT-LIB signature is the one exception, since it is the target.
}

ModelSmt::ModelSmt(State& s,
                   const std::string& defsFile,
                   const std::string& smtDefsFile)
    : StdPlugin(s), d_defsFile(defsFile), d_smtDefsFile(smtDefsFile)
{
  // What each symbol of a signature means to the model is said by the
  // signatures written in the deep embedding rather than here, see loadDefs
  // and tools/eoc/out/smt_defs.eo.
}

ModelSmt::~ModelSmt() {}

void ModelSmt::bind(const std::string& name, const Expr& e)
{
  if (e.getKind() != Kind::CONST)
  {
    return;
  }
  d_declSeen.emplace_back(name, e);
}

void ModelSmt::setLiteralTypeRule(Kind k, const Expr& t)
{
  // The desugar stage gives a type of its own to a literal the input says
  // nothing about, see Desugar::finalize.
  std::stringstream ss;
  ss << t;
  if (ss.str() != "$eo_Builtin_Type")
  {
    d_literals.insert(k);
  }
}

void ModelSmt::finalizeDecl(const std::string& name)
{
  if (d_defsCovered.count(name) != 0)
  {
    // a symbol one of the signatures written in the deep embedding is of,
    // whose block is what says its meaning, see loadDefs
    return;
  }
  // A name of the desugar stage or of a signature helper rather than a symbol
  // a proof may write, so no model has to say anything about it.
  if (name.compare(0, 1, "$") == 0 || name.compare(0, 2, "@@") == 0)
  {
    return;
  }
  // This assertion is critical for soundness: if we do not know how to
  // interpret the symbol, we cannot claim this verification condition
  // accurately models SMT-LIB semantics.
  EO_FATAL() << "ERROR: no model semantics found for " << name;
}

void ModelSmt::loadDefs()
{
  // The SMT-LIB signature is the target of the compilation, so the plugin
  // ships with one and reads that where it was given no other; --smt-semantics
  // is what gives it another, the way --semantics gives it the input's. The one
  // it ships with is generated from tools/eoc/semantics/smt.eos when
  // ethos-eoc is built, see plugins/CMakeLists.txt, and again before every
  // run of the pipeline, see compile_signatures in tools/eoc/driver.py.
  const std::string smtDefs =
      d_smtDefsFile.empty() ? getResourcePath("tools/eoc/out/smt_defs.eo")
                            : d_smtDefsFile;
  if (!d_smtDefs.read(smtDefs))
  {
    EO_FATAL() << "ModelSmt: could not read the SMT-LIB signature written in"
                  " the deep embedding at "
               << smtDefs;
  }
  if (d_defsFile.empty())
  {
    EO_FATAL() << "ModelSmt: no semantics of the input was given; pass --semantics,"
                  " see tools/eoc/driver.py";
  }
  if (!d_inputDefs.read(d_defsFile))
  {
    EO_FATAL() << "ModelSmt: could not read the signature of the input at "
               << d_defsFile;
  }
  // The two files say which features they were compiled without, and what they
  // leave out the template has to leave out as well, so the stage has to have
  // been told the same.
  for (const DefsFile* defs : {&d_smtDefs, &d_inputDefs})
  {
    for (const std::string& f : defs->getExcludedFeatures())
    {
      if (hasFeature(f))
      {
        EO_FATAL() << "ModelSmt: the semantics was compiled without " << f
                   << ", so this stage has to be given --without=" << f
                   << ", as every stage does; see tools/eoc/driver.py";
      }
    }
  }
  // The blocks the input needs are the ones of a symbol it declares, together
  // with the ones those name, see DefsFile::select.
  std::set<std::string> syms;
  for (const std::pair<std::string, Expr>& d : d_declSeen)
  {
    syms.insert(d.first);
  }
  // What the template names is needed whatever the input declares, e.g. the
  // type Bool, or the program that says which names of a datatype are the
  // calculus's own.
  std::set<std::string> names =
      namesIn(readResource("plugins/model_smt/model_smt.eo"));
  // So is a literal the input declares, since a proof may write one that no
  // symbol of the input names. A literal of the input is the one of the target
  // that it has the name of.
  struct Literal
  {
    Kind d_kind;
    const char* d_macro;
    const char* d_case;
  };
  const std::vector<Literal> literals{
      {Kind::NUMERAL,
       "$sm_Numeral",
       "(($eo_to_smt ($eot_numeral n))     ($sm_Numeral n))"},
      {Kind::RATIONAL,
       "$sm_Rational",
       "(($eo_to_smt ($eot_rational r))    ($sm_Rational r))"},
      {Kind::STRING,
       "$sm_String",
       "(($eo_to_smt ($eot_string s))      ($sm_String s))"},
      {Kind::BINARY,
       "$sm_Binary",
       "(($eo_to_smt ($eot_binary w n))    ($sm_Binary w n))"}};
  for (const Literal& l : literals)
  {
    if (d_literals.count(l.d_kind) != 0)
    {
      names.insert(l.d_macro);
    }
  }
  // The transformation of a symbol names the constructor of what it denotes,
  // which is a block of the other file, so what the one needs of the other is
  // taken as well.
  auto select = [this](const std::set<std::string>& ofSyms,
                       std::set<std::string> ofNames,
                       bool keep = true) {
    std::vector<const DefsBlock*> in = d_inputDefs.select(ofSyms, ofNames);
    const std::set<std::string> uses = d_inputDefs.externalUses(in);
    ofNames.insert(uses.begin(), uses.end());
    std::vector<const DefsBlock*> ret =
        d_smtDefs.select(ofSyms, ofNames, keep);
    ret.insert(ret.end(), in.begin(), in.end());
    return ret;
  };
  // The SMT-LIB semantics is the same for every calculus, so it may say to keep
  // an entry over a feature that this one goes without, which is then not kept.
  // Such an entry needs something that only the feature has a use for, i.e.
  // that the template asks for in the regions of the feature alone.
  const std::map<std::string, std::string> excluded =
      excludedNames("plugins/model_smt/model_smt.eo");
  if (!excluded.empty())
  {
    std::set<std::string> withFeatures =
        namesIn(readWhole("plugins/model_smt/model_smt.eo"));
    withFeatures.insert(names.begin(), names.end());
    const std::vector<const DefsBlock*> without = select(syms, names, false);
    std::set<std::string> ofFeatures;
    for (const std::pair<const std::string, std::string>& e : excluded)
    {
      ofFeatures.insert(e.first);
    }
    for (const DefsBlock* b : select(syms, withFeatures, false))
    {
      if (std::find(without.begin(), without.end(), b) == without.end())
      {
        ofFeatures.insert(b->d_defs.begin(), b->d_defs.end());
      }
    }
    d_smtDefs.forgetKeepOf(ofFeatures);
  }
  const std::vector<const DefsBlock*> blocks = select(syms, names);
  for (const Literal& l : literals)
  {
    for (const DefsBlock* b : blocks)
    {
      if (b->d_defs.count(l.d_macro) != 0)
      {
        d_literalCases << "  " << l.d_case << std::endl;
      }
    }
  }
  // None of them can name what the template has only with a feature that the
  // calculus goes without. What brought one in is a symbol of the input, so
  // that is what the message is about.
  for (const DefsBlock* b : blocks)
  {
    for (const std::string& u : b->d_uses)
    {
      std::map<std::string, std::string>::const_iterator it = excluded.find(u);
      if (it == excluded.end())
      {
        continue;
      }
      auto taken = [b](const std::vector<const DefsBlock*>& of) {
        return std::find(of.begin(), of.end(), b) != of.end();
      };
      std::string sym = b->d_sym;
      std::set<std::string>::const_iterator by = syms.begin();
      while (by != syms.end() && !taken(select({*by}, {})))
      {
        ++by;
      }
      if (by != syms.end() && !taken(select({}, names)))
      {
        sym = *by;
      }
      reportExcluded(it->second, "The semantics of " + sym + " needs " + u);
    }
  }
  // A program has to be defined before it is called, which the order of the
  // files is what gives; a constructor and a case have no such order, since a
  // case matches a head of its own and a constructor names nothing of another
  // symbol. So the two are emitted in the order the *input* declares its
  // symbols, which is the order the generated file has had them in, and a
  // block of a symbol the input does not declare goes just before the one that
  // needs it, e.g. the constructor of uneg before the case for the overloaded
  // minus that names it.
  std::vector<std::string> declarations;
  for (const std::pair<std::string, Expr>& d : d_declSeen)
  {
    declarations.push_back(d.first);
  }
  std::vector<const DefsBlock*> byDecl =
      orderByDeclarations(blocks, declarations);
  // Which markers take the cases of an aggregate, so are written under the
  // aggregate they feed and indented by two, and which take whole programs.
  // Both files declare the same aggregates, since the shape of what is
  // written is one, so either says it.
  for (const DefsAggregate& a : d_smtDefs.getAggregates())
  {
    d_spliced.insert(a.d_into);
  }
  // What a block says about the model, at the markers it is to be written at.
  auto emitAt = [this](const DefsBlock* b) {
    for (const std::pair<const std::string, std::vector<std::string>>& at :
         b->d_at)
    {
      for (const std::string& l : at.second)
      {
        d_at[at.first] << (d_spliced.count(at.first) != 0 ? "  " : "") << l
                       << std::endl;
      }
    }
  };
  // Whether every constructor of what the block builds is the embedding's
  // own, which is what the datatype says of itself: those stand in the order
  // the configuration gives rather than the order a calculus declares its
  // symbols in. See DefsEmbedDatatype::d_own.
  auto isOwn = [](const DefsBlock* b) {
    return b->d_builds != nullptr && b->d_builds->own();
  };
  // The literals stand before the symbols written over them, and in the order
  // the configuration gives rather than the order a calculus declares its own,
  // for the same reason the types and the values do below: what the generated
  // Lean derives from the order of the terms of the embedding is then the same
  // in every generated package.
  for (const DefsBlock* b : blocks)
  {
    if (!b->d_literal)
    {
      continue;
    }
    emitAt(b);
  }
  for (const DefsBlock* b : byDecl)
  {
    if (b->d_literal || isOwn(b))
    {
      // one of the embedding's own, emitted above or below
      continue;
    }
    // A block that says nothing about the model, e.g. one that only gives the
    // nil of an n-ary symbol, leaves that symbol to be compiled as any other.
    // What says something is a constructor, or a case of some aggregate.
    bool saysSomething = b->d_builds != nullptr;
    for (const std::pair<const std::string, std::vector<std::string>>& at :
         b->d_at)
    {
      saysSomething = saysSomething || d_spliced.count(at.first) != 0;
    }
    if (saysSomething)
    {
      d_defsCovered.insert(b->d_sym);
    }
    emitAt(b);
  }
  // The types and the values are the embedding's own, so those that are taken
  // stand in the order the configuration gives them rather than in the order a
  // calculus declares its own. What is derived from that order, e.g. the keys a
  // value is ordered by, then agrees between two packages on what both have,
  // see typeKey and valueKey in the generated SmtValueOrder.
  for (const DefsBlock* b : blocks)
  {
    if (!isOwn(b))
    {
      continue;
    }
    emitAt(b);
  }
  // After what each symbol says of an aggregate go the cases that match more
  // than the symbol, see DefsBlock::d_cases.
  for (const DefsAggregate& a : d_smtDefs.getAggregates())
  {
    d_at[a.d_into] << casesFor(a.d_name, blocks);
  }
  // The programs follow the same order, which they may because each evaluator
  // is forward declared above; a method that is not, having been written
  // beside the symbol it belongs to, is ordered by the file it comes from,
  // which is what puts it before whatever calls it.
  for (const DefsBlock* b : byDecl)
  {
    for (const std::string& f : b->d_helperProgs)
    {
      d_helperProgs << addCases(f, blocks) << std::endl;
    }
    for (const std::string& f : b->d_canonicalAux)
    {
      d_smtCanonicalAux << addCases(f, blocks) << std::endl;
    }
    for (const std::string& f : b->d_eoAux)
    {
      d_eoToSmtAux << addCases(f, blocks) << std::endl;
    }
  }
  // A calculus that keeps no datatype name for itself says nothing of them.
  const std::string reservedName = "$eo_to_smt_reserved_datatype_name";
  if (hasFeature("datatypes") && !d_inputDefs.defines(reservedName))
  {
    d_eoToSmtAux << "(program " << reservedName << " ((s $native_String))"
                 << std::endl
                 << "  :signature ($native_String) $native_Bool" << std::endl
                 << "  (" << std::endl
                 << "  ((" << reservedName << " s) $native_false)" << std::endl
                 << "  )" << std::endl
                 << ")" << std::endl;
  }
}

void ModelSmt::finalize()
{
  // What each symbol of the signatures written in the deep embedding says,
  // which this plugin copies rather than deriving, see loadDefs.
  loadDefs();
  for (std::pair<std::string, Expr>& d : d_declSeen)
  {
    finalizeDecl(d.first);
  }
  // Each placeholder is commented out in the template, which is what lets that
  // template be parsed on its own, see plugins/model_smt/model_smt.eo. The
  // comment is part of what a substitution replaces, so that the generated
  // content takes the whole line.
  auto replacePlaceholder = [](std::string& txt,
                               const std::string& tag,
                               const std::string& replacement) {
    const std::string guarded = ";" + tag;
    auto pos = txt.find(guarded);
    if (pos == std::string::npos)
    {
      EO_FATAL() << "ModelSmt: template is missing placeholder " << tag;
    }
    txt.replace(pos, guarded.length(), replacement);
  };

  // note that the deep embedding is *not* re-incorporated into
  // the final input to smt-meta.

  // now, go back and compile *.eo for the proof rules
  std::string finalSmt = readResource("plugins/model_smt/model_smt.eo");
  // What the signatures said about their symbols, each at the marker the
  // aggregate it belongs to names. A marker no block wrote anything at is
  // written all the same, since the template has to be left with no
  // placeholder in it whatever an input reaches.
  for (const DefsAggregate& a : d_smtDefs.getAggregates())
  {
    replacePlaceholder(finalSmt, a.d_into, d_at[a.d_into].str());
  }
  for (const DefsHelper& h : d_smtDefs.getHelpers())
  {
    replacePlaceholder(finalSmt, h.d_forward, d_at[h.d_forward].str());
  }
  // What the stage says for itself, which no aggregate names: the programs the
  // cases call, and the constructors, which are written where the datatype
  // each builds says. A marker nothing wrote at is written all the same, the
  // template being left with no placeholder in it whatever an input reaches.
  auto marker = [&](const char* at, const std::string& own) {
    replacePlaceholder(finalSmt, at, own + d_at[at].str());
  };
  marker("$SMT_HELPER_PROGS$", d_helperProgs.str());
  marker("$EO_TO_SMT_AUX$", d_eoToSmtAux.str());
  marker("$EO_TO_SMT_LITERAL_CASES$", d_literalCases.str());
  marker("$SMT_CANONICAL_AUX$", d_smtCanonicalAux.str());
  // Each marker once: two datatypes may be written at one, a regular language
  // standing with the values.
  std::set<std::string> written;
  for (const DefsEmbedDatatype& dt : d_smtDefs.getEmbedDatatypes())
  {
    for (const std::string& at : {dt.d_ownInto, dt.d_into})
    {
      if (!at.empty() && written.insert(at).second)
      {
        marker(at.c_str(), "");
      }
    }
  }
  if (finalSmt.find("$eoc_") != std::string::npos)
  {
    EO_FATAL() << "ModelSmt: generated output contains an unexpanded $eoc_ "
                  "name";
  }

  std::string outPath = getOutputPath("plugins/model_smt/model_smt_gen.eo");
  std::ofstream oute(outPath);
  if (!oute.is_open())
  {
    EO_FATAL() << "ModelSmt: failed to open output " << outPath;
  }
  oute << rtrimLines(finalSmt);
  oute.close();
  if (!oute)
  {
    EO_FATAL() << "ModelSmt: failed to write output " << outPath;
  }
}

}  // namespace ethos
