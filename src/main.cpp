/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/

#include <unistd.h>
#include <iomanip>
#include <iostream>

#include "base/check.h"
#include "base/output.h"
#include "parser.h"
#include "state.h"

using namespace ethos;

int main( int argc, char* argv[] )
{
  Options opts;
  // read the options
  size_t i = 1;
  std::string file;
  bool readFile = false;
  bool showConfig = false;
  size_t nargs = static_cast<size_t>(argc);
  // the list of includes and whether they were an include or reference
  std::vector<std::pair<std::string, bool>> includes;
  while (i<nargs)
  {
    std::string arg(argv[i]);
    i++;
    if (arg.compare(0, 5, "--no-") == 0)
    {
      if (opts.setOption(arg.substr(5), false))
      {
        continue;
      }
    }
    else if (arg.compare(0, 2, "--") == 0)
    {
      if (opts.setOption(arg.substr(2), true))
      {
        continue;
      }
    }
    if (arg.compare(0, 17, "--max-code-point=") == 0)
    {
      // a decimal value, or a hexadecimal value prefixed by 0x
      std::string val = arg.substr(17);
      if (!opts.setMaxCodePoint(val))
      {
        EO_FATAL() << "Error: invalid value for --max-code-point: \"" << val
                   << "\", must be between " << String::minMaxCodePoint()
                   << " and " << String::maxMaxCodePoint()
                   << " (0x" << std::hex << String::maxMaxCodePoint() << ")";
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
      std::string file = arg.substr(first + 1);
      includes.emplace_back(file, isInclude);
      continue;
    }
    if (arg == "--help")
    {
      std::stringstream out;
      out << "        --include=X: includes the file specified by X." << std::endl;
      out << "             --help: displays this message." << std::endl;
      out << " --max-code-point=X: sets the maximum code point of string characters to X (default 196607, at most 1114111, i.e. 0x10FFFF)." << std::endl;
      out << "    --normalize-num: treat numeral literals as syntax sugar for rational literals." << std::endl;
      out << " --no-normalize-dec: do not treat decimal literals as syntax sugar for rational literals." << std::endl;
      out << " --no-normalize-hex: do not treat hexadecimal literals as syntax sugar for binary literals." << std::endl;
      out << "     --no-parse-let: do not treat let in reference files as a builtin symbol for specifying terms having shared subterms." << std::endl;
      out << "  --parse-signature: allow the input file to be a signature file (*.eo)." << std::endl;
      out << "     --no-print-dag: do not dagify the output of terms in error messages and trace messages." << std::endl;
      out << "--no-rule-sym-table: do not use a separate symbol table for proof rules and declared terms." << std::endl;
      out << "      --reference=X: includes the file specified by X as a reference file." << std::endl;
      out << "--reference-define-fun=X: in reference files, interpret define-fun and define-const as reference assertions, where a define-fun with arguments is (forall (x) (= (f x) t)) if X is quant (the default) or (= f (lambda (x) t)) if X is ho, or, if X is macro, as definitions that are expanded, where an expansion that would capture a variable, or a use other than as the head of an application to one argument per parameter, is an error." << std::endl;
      out << "--require-proof-of-false: require the last proof step at level zero to prove false." << std::endl;
      out << "      --show-config: displays the build information for this binary." << std::endl;
      out << "            --stats: enables detailed statistics." << std::endl;
      out << "        --stats-all: enables all available statistics." << std::endl;
      out << "    --stats-compact: print statistics in a compact format." << std::endl;
      out << "           -t <tag>: enables the given trace tag (requires debug build)." << std::endl;
      out << "                 -v: verbose mode, enable all standard trace messages (requires debug build)." << std::endl;
      std::cout << out.str();
      // exit immediately
      exit(0);
      return 0;
    }
    else if (arg=="--show-config")
    {
      showConfig = true;
      break;
    }
    else if (arg=="-t")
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
      EO_FATAL() << "Error: tracing not enabled in this build" << std::endl;
#endif
    }
    else if (arg=="-v")
    {
// enable all traces
#ifdef EO_TRACING
      TraceChannel.on("expr_parser");
      TraceChannel.on("state");
      TraceChannel.on("step");
      TraceChannel.on("type_checker");
#else
      EO_FATAL() << "Error: tracing not enabled in this build";
#endif
    }
    else if (!readFile)
    {
      file = arg;
      readFile = true;
    }
    else
    {
      // maybe one of these is a wrong option
      for (size_t i=0; i<2; i++)
      {
        std::string oarg(i==0 ? file : arg);
        if (oarg.compare(0, 2, "--")==0)
        {
          EO_FATAL() << "Error: unrecognized option " << oarg;
        }
      }
      EO_FATAL() << "Error: mulitple files specified, \"" << file << "\" and \"" << arg << "\"";
    }
  }
  // options are finalized, now initialize the state and run the includes
  Stats stats;
  State s(opts, stats);
  std::unique_ptr<Plugin> plugin = createPlugin(s);
  if (showConfig)
  {
    std::stringstream out;
    out << "This is ethos version 0.2.5." << std::endl;
    out << std::endl;
    size_t w = 15;
    out << std::setw(w) << "tracing : ";
#ifdef EO_TRACING
    out << "yes";
#else
    out << "no";
#endif
    out << std::endl;
    if (plugin != nullptr)
    {
      plugin->printConfig(out);
    }
    std::cout << out.str();
    // exit immediately
    exit(0);
    return 0;
  }
  if (plugin != nullptr)
  {
    s.setPlugin(plugin.get());
  }
  for (size_t i=0, nincludes=includes.size(); i<nincludes; i++)
  {
    std::string file = includes[i].first;
    bool isInclude = includes[i].second;
    // cannot provide reference
    Expr refNf;
    if (!s.includeFile(file, isInclude, !isInclude, refNf))
    {
      EO_FATAL() << "Error: cannot include file " << file;
    }
  }
  if (!readFile)
  {
    // no file, either std::in is piped, or the user forgot to provide an input
    if (isatty(fileno(stdin)))
    {
      EO_FATAL() << "Error: no input specified.";
    }
    // parse from std::cin.
    // we assume this is a proof (not signature, not reference)
    Parser p(s, false, false);
    p.setStreamInput(std::cin);
    // parse commands until finished
    while (p.parseNextCommand())
    {
    }
  }
  else
  {
    // whether it is a signature is determined by file extension *.eo.
    bool isSignature = (file.size() >= 3 && file.substr(file.size()-3)==".eo");
    // signature files are only read on request, so that a proof given a *.eo
    // name is not silently treated as a signature.
    if (isSignature && !opts.d_parseSignature)
    {
      EO_FATAL() << "Error: \"" << file
                 << "\" is a signature file (*.eo), which is read only with "
                    "--parse-signature. Proofs should not be named *.eo.";
    }
    // include the file
    if (!s.includeFile(file, isSignature))
    {
      EO_FATAL() << "Error: cannot include file " << file;
    }
  }
  if (opts.d_requireProofOfFalse
      && !s.lastStepProvesFalseAtLevelZero())
  {
    EO_FATAL() << "Error: the last proof step did not prove false at "
                  "assumption level zero.";
  }
  bool wasIncomplete = false;
  std::map<const ExprValue*, RuleStat>& rs = stats.d_rstats;
  for (const std::pair<const ExprValue* const, RuleStat>& r : rs)
  {
    if (s.isProofRuleSorry(r.first))
    {
      wasIncomplete = true;
      break;
    }
  }
  if (wasIncomplete)
  {
    std::cout << "incomplete" << std::endl;
  }
  else
  {
    std::cout << "correct" << std::endl;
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
