/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/
#include "parser.h"

namespace ethos {

Parser::Parser(State& s, bool isSignature, bool isReference)
    // always lex let in reference files, which are SMT-LIB, and in proofs
    // only if enabled, since let is not used by proofs by default. Only lex
    // Type if signature.
    : d_lex(isReference || (!isSignature && s.getOptions().d_parseLet),
            isSignature),
      d_state(s),
      d_eparser(d_lex, d_state, isSignature, isReference),
      d_cmdParser(d_lex, d_state, d_eparser, isSignature, isReference)
{
}

void Parser::setFileInput(const std::string& filename)
{
  d_input = Input::mkFileInput(filename);
  d_lex.initialize(d_input.get(), filename);
}

void Parser::setStreamInput(std::istream& input)
{
  d_input = Input::mkStreamInput(input);
  d_lex.initialize(d_input.get(), "stream");
}

void Parser::setStringInput(const std::string& input)
{
  d_input = Input::mkStringInput(input);
  d_lex.initialize(d_input.get(), "string");
}

bool Parser::parseNextCommand()
{
  return d_cmdParser.parseNextCommand();
}

Expr Parser::parseNextExpr()
{
  return d_eparser.parseExpr();
}

}  // namespace ethos
