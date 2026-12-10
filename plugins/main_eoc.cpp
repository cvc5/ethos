/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/

/*
 * Driver for ethos-eoc, the ethos core extended with the Eunoia compiler
 * plugins in this directory. It is built as a standalone project (see
 * plugins/CMakeLists.txt) and is typically invoked via tools/eoc/driver.py,
 * e.g.:
 *
 *   ethos-eoc --plugin.desugar <file>
 *   ethos-eoc --plugin.model-smt --semantics=<file> [--smt-semantics=<file>] <file>
 *   ethos-eoc --plugin.lean-meta --lean-config=<file> <file>
 *
 * With no --plugin.* argument, it parses the given file like plain ethos.
 * Unlike the plain ethos binary, it requires a file argument (no stdin mode)
 * and does not print a proof checking verdict; a run is successful iff the
 * exit code is 0.
 */

#include <iostream>
#include <memory>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "base/check.h"
#include "base/output.h"
#include "state.h"

#include "desugar/desugar.h"
#include "lean_meta/lean_meta_reduce.h"
#include "model_smt/model_smt.h"
#include "rust_meta/rust_meta_reduce.h"
#include "smt_meta/smt_meta_reduce.h"
#include "trim_defs/trim_defs.h"

using namespace ethos;

namespace {

// Whether key names an option of ethos that ethos-eoc does not take, however
// it was written: --key and --no-key are the same option to setOption, so they
// are the same option here.
bool isUnsupportedOption(const std::string& key)
{
  // This binary compiles a signature rather than checking a proof, so an
  // option about what a proof has to look like has nothing here to act on.
  // Setting it would quietly do nothing, which is worse than saying it is not
  // an option this binary takes. The usage and build information of ethos are
  // likewise its own and not wired into this binary.
  return key == "require-proof-of-false" || key == "help"
         || key == "show-config";
}

std::unique_ptr<Plugin> createPlugin(const std::string& name,
                                     State& s,
                                     bool generateParser,
                                     const std::string& defsFile,
                                     const std::string& smtDefsFile,
                                     const std::string& leanConfigFile,
                                     const std::set<std::string>& uncached,
                                     const std::set<std::string>& cached)
{
  if (name == "desugar")
  {
    return std::make_unique<Desugar>(s);
  }
  if (name == "desugar-vc")
  {
    return std::make_unique<Desugar>(s, /*genVcs=*/true);
  }
  if (name == "smt-meta")
  {
    return std::make_unique<SmtMetaReduce>(s);
  }
  if (name == "smt-meta-sygus")
  {
    return std::make_unique<SmtMetaReduce>(s, /*sygus=*/true);
  }
  if (name == "lean-meta")
  {
    return std::make_unique<LeanMetaReduce>(
        s, generateParser, leanConfigFile);
  }
  if (name == "rust-meta")
  {
    return std::make_unique<RustMetaReduce>(s, uncached, cached);
  }
  if (name == "trim-defs")
  {
    return std::make_unique<TrimDefs>(s);
  }
  if (name == "model-smt")
  {
    // Naming neither leaves the plugin the SMT-LIB semantics it ships with
    // and no signature of an input, which fails once the stage runs.
    if (defsFile.empty() && smtDefsFile.empty())
    {
      return std::make_unique<ModelSmt>(s);
    }
    return std::make_unique<ModelSmt>(s, defsFile, smtDefsFile);
  }
  EO_FATAL() << "Error: unknown plugin \"" << name
             << "\" (available: desugar, desugar-vc, smt-meta, "
                "smt-meta-sygus, lean-meta, rust-meta, trim-defs, model-smt)";
  return nullptr;
}

}  // namespace

int main(int argc, char* argv[])
{
  Options opts;
  std::string file;
  bool readFile = false;
  std::string pluginName;
  bool generateParser = true;
  std::string defsFile;
  std::string smtDefsFile;
  std::string leanConfigFile;
  std::set<std::string> uncached;
  std::set<std::string> cached;
  // the list of includes and whether they were an include or reference
  std::vector<std::pair<std::string, bool>> includes;
  size_t i = 1;
  size_t nargs = static_cast<size_t>(argc);
  while (i < nargs)
  {
    std::string arg(argv[i]);
    i++;
    if (arg.compare(0, 9, "--plugin.") == 0)
    {
      if (!pluginName.empty())
      {
        EO_FATAL() << "Error: multiple plugins specified, \"" << pluginName
                   << "\" and \"" << arg.substr(9) << "\"";
      }
      pluginName = arg.substr(9);
      continue;
    }
    if (arg == "--no-parser")
    {
      generateParser = false;
      continue;
    }
    if (arg.compare(0, 16, "--smt-semantics=") == 0)
    {
      // The SMT-LIB semantics the input is written against, which the plugin
      // ships with; this is what names another. It is read by the model-smt
      // plugin alone. Tested before --semantics=, which it does not begin
      // with but is easily read as.
      smtDefsFile = arg.substr(16);
      continue;
    }
    if (arg.compare(0, 12, "--semantics=") == 0)
    {
      // The semantics of the input written in the deep embedding, which says
      // what each of its symbols means to the model. It is read by the
      // model-smt plugin alone; no stage before that one sees it.
      defsFile = arg.substr(12);
      continue;
    }
    if (arg.compare(0, 14, "--lean-config=") == 0)
    {
      // What the input signature needs said about its generated Lean that the
      // compiler cannot derive, namely why each of its recursive programs
      // terminates. It is read by the lean-meta plugin alone.
      leanConfigFile = arg.substr(14);
      continue;
    }
    if (arg.compare(0, 10, "--without=") == 0)
    {
      // A feature of the embedding the compilation is to leave out, e.g.
      // datatypes: what the templates of the plugins write for it is not
      // written. The semantics files are what say which, and
      // tools/eoc/driver.py gives every stage of a pipeline the same ones,
      // see tools/eoc/compiler/sem_features.py.
      StdPlugin::excludeFeature(arg.substr(10));
      continue;
    }
    if (arg.compare(0, 16, "--rust-no-cache=") == 0)
    {
      // A program the rust-meta plugin is not to cache the results of,
      // although it would: one whose lookups cost more than they save.
      uncached.insert(arg.substr(16));
      continue;
    }
    if (arg.compare(0, 13, "--rust-cache=") == 0)
    {
      // A program it is to cache the results of, although it would not.
      cached.insert(arg.substr(13));
      continue;
    }
    if (arg.compare(0, 17, "--max-code-point=") == 0)
    {
      // The maximum code point. It decides which escape sequences of the
      // input's string literals are valid and what ground literal operators
      // such as eo::to_str evaluate to, so every stage of a pipeline is to be
      // given the same one. eo::max_code_point itself is left symbolic by
      // every plugin (see below), and the backends define it as this value.
      std::string val = arg.substr(17);
      if (!opts.setMaxCodePoint(val))
      {
        EO_FATAL() << "Error: invalid value for --max-code-point: \"" << val
                   << "\", must be between " << String::minMaxCodePoint()
                   << " and " << String::maxMaxCodePoint() << " (0x"
                   << std::hex << String::maxMaxCodePoint() << ")";
      }
      continue;
    }
    if (arg.compare(0, 23, "--reference-define-fun=") == 0)
    {
      std::string val = arg.substr(23);
      if (!opts.setOptionValue("reference-define-fun", val))
      {
        EO_FATAL() << "Error: invalid value for --reference-define-fun: \""
                   << val << "\", must be quant, ho or macro";
      }
      continue;
    }
    bool isInclude = (arg.compare(0, 10, "--include=") == 0);
    if (isInclude || arg.compare(0, 12, "--reference=") == 0)
    {
      // defer the inclusion until the options are finalized
      size_t first = arg.find_first_of("=");
      std::string ifile = arg.substr(first + 1);
      includes.emplace_back(ifile, isInclude);
      continue;
    }
    // The options of ethos itself, which are what is left that begins with a
    // dash: every option of this binary alone is handled above. One ethos does
    // not have, or has and this binary does not take, is an error here rather
    // than an argument to fall through to, so that it cannot be read as the
    // name of the input file further down.
    if (arg.compare(0, 5, "--no-") == 0 || arg.compare(0, 2, "--") == 0)
    {
      bool val = (arg.compare(0, 5, "--no-") != 0);
      std::string key = arg.substr(val ? 2 : 5);
      if (isUnsupportedOption(key))
      {
        EO_FATAL() << "Error: " << arg << " is not supported by ethos-eoc";
      }
      if (!opts.setOption(key, val))
      {
        EO_FATAL() << "Error: unrecognized option " << arg;
      }
      continue;
    }
    if (arg == "-t")
    {
      if (i >= nargs)
      {
        EO_FATAL() << "Error: Missing trace tag.";
      }
      std::string targ(argv[i]);
      i++;
#ifdef EO_TRACING
      TraceChannel.on(targ);
#else
      EO_FATAL() << "Error: tracing not enabled in this build";
#endif
    }
    else if (arg.compare(0, 1, "-") == 0)
    {
      EO_FATAL() << "Error: unrecognized option " << arg;
    }
    else if (!readFile)
    {
      file = arg;
      readFile = true;
    }
    else
    {
      EO_FATAL() << "Error: multiple files specified, \"" << file << "\" and \""
                 << arg << "\"";
    }
  }
  if (!readFile)
  {
    EO_FATAL() << "Error: no input specified.";
  }
  if (!generateParser && pluginName != "lean-meta" && pluginName != "rust-meta")
  {
    EO_FATAL() << "Error: --no-parser requires --plugin.lean-meta or "
                  "--plugin.rust-meta";
  }
  if (!defsFile.empty() && pluginName != "model-smt")
  {
    EO_FATAL() << "Error: --semantics requires --plugin.model-smt";
  }
  if (!smtDefsFile.empty() && pluginName != "model-smt")
  {
    EO_FATAL() << "Error: --smt-semantics requires --plugin.model-smt";
  }
  if (!leanConfigFile.empty() && pluginName != "lean-meta")
  {
    EO_FATAL() << "Error: --lean-config requires --plugin.lean-meta";
  }
  if ((!uncached.empty() || !cached.empty()) && pluginName != "rust-meta")
  {
    EO_FATAL() << "Error: --rust-no-cache and --rust-cache require "
                  "--plugin.rust-meta";
  }
  // A compiled signature refers to the maximum code point rather than to the
  // value it has here, so that what it compiles to is what says the maximum.
  // Each plugin hence sees eo::max_code_point as a constant of its own, which
  // does not evaluate.
  opts.d_symbolicMaxCodePoint = !pluginName.empty();
  // options are finalized, now initialize the state and the plugin
  Stats stats;
  State s(opts, stats);
  std::unique_ptr<Plugin> plugin;
  if (!pluginName.empty())
  {
    plugin =
        createPlugin(pluginName, s, generateParser, defsFile, smtDefsFile,
                     leanConfigFile, uncached, cached);
    // note the plugin must be set before any file is included, so that it
    // receives callbacks during parsing
    s.setPlugin(plugin.get());
  }
  for (size_t j = 0, nincludes = includes.size(); j < nincludes; j++)
  {
    const std::string& ifile = includes[j].first;
    bool isInclude = includes[j].second;
    // cannot provide reference
    Expr refNf;
    if (!s.includeFile(ifile, isInclude, !isInclude, refNf))
    {
      EO_FATAL() << "Error: cannot include file " << ifile;
    }
  }
  // whether it is a signature is determined by file extension *.eo.
  bool isSignature = (file.size() >= 3 && file.substr(file.size() - 3) == ".eo");
  if (!s.includeFile(file, isSignature))
  {
    EO_FATAL() << "Error: cannot include file " << file;
  }
  if (plugin != nullptr)
  {
    plugin->finalize();
  }
  if (opts.d_stats)
  {
    std::cout << stats.toString(s, opts.d_statsCompact, opts.d_statsAll);
  }
  // exit immediately, which avoids deleting all expressions which can take time
  exit(0);
  return 0;
}
