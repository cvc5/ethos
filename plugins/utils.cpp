/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/

#include "utils.h"

#include <algorithm>
#include <sstream>
#include <utility>
#include <vector>

#include "base/check.h"

namespace ethos {

std::string metaKindToString(MetaKind k)
{
  std::stringstream ss;
  switch (k)
  {
    case MetaKind::EUNOIA: ss << "EUNOIA"; break;
    case MetaKind::PROOF: ss << "PROOF"; break;
    case MetaKind::SMT: ss << "SMT"; break;
    case MetaKind::SMT_BUILTIN: ss << "SMT_BUILTIN"; break;
    case MetaKind::SMT_TYPE: ss << "SMT_TYPE"; break;
    case MetaKind::SMT_VALUE: ss << "SMT_VALUE"; break;
    case MetaKind::SMT_MAP: ss << "SMT_MAP"; break;
    case MetaKind::SMT_SEQ: ss << "SMT_SEQ"; break;
    case MetaKind::CHECKER_RULE: ss << "CHECKER_RULE"; break;
    case MetaKind::CHECKER_CMD: ss << "CHECKER_CMD"; break;
    case MetaKind::EO_EMBED: ss << "EO_EMBED"; break;
    case MetaKind::SMT_EMBED: ss << "SMT_EMBED"; break;
    case MetaKind::CHECKER_EMBED: ss << "CHECKER_EMBED"; break;
    case MetaKind::NONE: ss << "NONE"; break;
    default: ss << "?MetaKind"; break;
  }
  return ss.str();
}
std::string metaKindToPrefix(MetaKind k)
{
  std::stringstream ss;
  switch (k)
  {
    // Note the cases below must cover every prefix registered in the
    // d_prefixToMetaKind maps of the backends, see
    // MetaReducePlugin::prefixToMetaKind, of which this method is the inverse.
    case MetaKind::EUNOIA: ss << "eo."; break;
    case MetaKind::SMT: ss << "sm."; break;
    case MetaKind::SMT_TYPE: ss << "tsm."; break;
    case MetaKind::SMT_VALUE: ss << "vsm."; break;
    case MetaKind::SMT_MAP: ss << "msm."; break;
    case MetaKind::SMT_SEQ: ss << "ssm."; break;
    case MetaKind::CHECKER_RULE: ss << "r."; break;
    case MetaKind::CHECKER_CMD: ss << "cmd."; break;
    // builtin symbols have no prefix of their own; they are marked so that
    // they are recognizable if they ever reach the generated output
    case MetaKind::SMT_BUILTIN: ss << "?"; break;
    default:
      EO_FATAL() << "No prefix for meta-kind " << metaKindToString(k);
      break;
  }
  return ss.str();
}
bool isSmtMetaKind(MetaKind k)
{
  return k == MetaKind::SMT_BUILTIN
         || k == MetaKind::SMT || k == MetaKind::SMT_TYPE
         || k == MetaKind::SMT_VALUE || k == MetaKind::SMT_MAP
         || k == MetaKind::SMT_SEQ || k == MetaKind::SMT_EMBED;
}
bool isCheckerMetaKind(MetaKind k)
{
  return k == MetaKind::CHECKER_RULE || k == MetaKind::CHECKER_CMD
         || k == MetaKind::CHECKER_EMBED;
}
bool isEmbedMetaKind(MetaKind k)
{
  return k == MetaKind::EO_EMBED || k == MetaKind::SMT_EMBED
         || k == MetaKind::CHECKER_EMBED;
}

const std::string& getParseDefPrefix()
{
  static const std::string prefix = "$parse_";
  return prefix;
}

std::string dropResourceNotes(const std::string& text)
{
  std::string out;
  out.reserve(text.size());
  size_t line = 0;
  while (line <= text.size())
  {
    size_t end = text.find('\n', line);
    size_t next = end == std::string::npos ? text.size() : end + 1;
    // A blank line ends at its newline, which is not a blank, so a note is
    // never read off the line below an empty one.
    size_t at = text.find_first_not_of(" \t", line);
    if (at == std::string::npos || (text.compare(at, 4, "-- $") != 0
                                    && text.compare(at, 3, "; $") != 0))
    {
      out.append(text, line, next - line);
    }
    if (end == std::string::npos)
    {
      break;
    }
    line = end + 1;
  }
  return out;
}

std::string selectFeatures(const std::string& text,
                           const std::set<std::string>& excluded,
                           const std::string& name)
{
  std::string out;
  out.reserve(text.size());
  // the open regions, each with whether what stands in it is kept
  std::vector<std::pair<std::string, bool>> open;
  size_t line = 0;
  while (line < text.size())
  {
    size_t end = text.find('\n', line);
    size_t next = end == std::string::npos ? text.size() : end + 1;
    const std::string content = text.substr(line, next - line);
    line = next;
    std::istringstream words(content);
    std::string comment, mark, feature, trailing;
    const bool isMark =
        (words >> comment >> mark)
        && (comment == ";" || comment == "--" || comment == "//")
        && (mark == "$begin" || mark == "$else" || mark == "$end");
    if (!isMark)
    {
      if (std::all_of(
              open.begin(),
              open.end(),
              [](const std::pair<std::string, bool>& r) { return r.second; }))
      {
        out.append(content);
      }
      continue;
    }
    if (!(words >> feature) || (words >> trailing))
    {
      EO_FATAL() << name << ": a region is written `" << comment << " " << mark
                 << " <feature>`";
    }
    if (mark == "$begin")
    {
      open.emplace_back(feature, excluded.count(feature) == 0);
      continue;
    }
    if (open.empty() || open.back().first != feature)
    {
      EO_FATAL() << name << ": `" << mark << " " << feature
                 << "` stands in no region of " << feature;
    }
    if (mark == "$else")
    {
      open.back().second = excluded.count(feature) != 0;
      continue;
    }
    open.pop_back();
  }
  if (!open.empty())
  {
    EO_FATAL() << name << ": `$begin " << open.back().first
               << "` is never closed";
  }
  return out;
}

std::set<std::string> definedNames(const std::string& text)
{
  std::set<std::string> ret;
  std::istringstream lines(text);
  std::string line;
  while (std::getline(lines, line))
  {
    std::istringstream words(line);
    std::string form, name;
    if ((words >> form >> name)
        && (form == "(program" || form == "(define" || form == "(declare-const"
            || form == "(declare-parameterized-const"))
    {
      ret.insert(name);
    }
  }
  return ret;
}

std::string rtrimLines(const std::string& text)
{
  std::string out;
  out.reserve(text.size());
  size_t line = 0;
  while (line <= text.size())
  {
    size_t end = text.find('\n', line);
    const bool last = end == std::string::npos;
    size_t stop = last ? text.size() : end;
    while (stop > line && (text[stop - 1] == ' ' || text[stop - 1] == '\t'))
    {
      stop--;
    }
    out.append(text, line, stop - line);
    if (last)
    {
      break;
    }
    out.push_back('\n');
    line = end + 1;
  }
  return out;
}

bool isParseDefName(const std::string& name)
{
  const std::string& prefix = getParseDefPrefix();
  return name.compare(0, prefix.size(), prefix) == 0;
}
std::string mkParseDefName(const std::string& name)
{
  return getParseDefPrefix() + name;
}
std::string getParseDefSurfaceName(const std::string& name)
{
  Assert(isParseDefName(name));
  return name.substr(getParseDefPrefix().size());
}

}  // namespace ethos
