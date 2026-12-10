/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/
#ifndef STD_PLUGIN_H
#define STD_PLUGIN_H

#include <map>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#include "plugin.h"
#include "state.h"
#include "type_checker.h"

namespace ethos {

class State;
class TypeChecker;

/**
 * The purpose of this plugin is to do things that are common to multiple
 * plugins. For example, tracking the dependencies for literal types.
 */
class StdPlugin : public Plugin
{
 public:
  /** A (tag, replacement) pair used when rendering a resource file. */
  using Replacement = std::pair<std::string, std::string>;

  StdPlugin(State& s);
  ~StdPlugin();

  /**
   * Leave a feature of the embedding out of every template this process
   * reads, see readResource. It is a setting of the process, as the paths of
   * the resources are, and has to be made before a plugin is created. Every
   * stage of a pipeline is given the same ones.
   */
  static void excludeFeature(const std::string& name);

 protected:
  /** Allocate a fresh type variable */
  Expr allocateTypeVariable();
  /** Get ground term for kind */
  Expr getGroundTermForLiteralKind(Kind k);
  /** Does t have subterm s? */
  static bool hasSubterm(const Expr& t, const Expr& s);
  /** Get the subterms of a kind */
  std::vector<Expr> getSubtermsKind(Kind k, const Expr& t);
  /** Get the name of the literal kind k, e.g. "<numeral>" for NUMERAL. */
  static std::string literalKindToString(Kind k);
  /** Replace the first occurrence of tag in txt by replacement. */
  static void replace(std::string& txt,
                      const std::string& tag,
                      const std::string& replacement);
  /** Replace all occurrences of from in str by to and return the result. */
  static std::string replace_all(std::string str,
                                 const std::string& from,
                                 const std::string& to);
  /** the state */
  State& d_state;
  /** the type checker */
  TypeChecker& d_tc;
  /** type variable counter */
  size_t d_typeVarCounter;
  /**
   * The root directory containing the plugin resource files, i.e. the
   * templates a plugin reads. Taken from ETHOS_PLUGIN_ROOT if set, else from
   * the compile-time definition ETHOS_PLUGIN_SOURCE_DIR supplied by the build.
   */
  static std::string s_plugin_path;
  /**
   * The root directory where generated artifacts are written. Taken from
   * ETHOS_PLUGIN_OUTPUT_DIR if set, else from the compile-time definition of
   * the same name supplied by the build.
   */
  static std::string s_plugin_output_path;
  /** Determine the root containing the plugin resources */
  static std::string initializePluginPath();
  /** Determine the default directory for generated artifacts */
  static std::string initializePluginOutputPath();
  /** Get a path relative to the source resource root */
  static std::string getResourcePath(const std::string& relativePath);
  /** Get a path relative to the generated output root */
  static std::string getOutputPath(const std::string& relativePath);
  /** Whether a feature of the embedding is left in, see excludeFeature. */
  static bool hasFeature(const std::string& name);
  /**
   * Fail, saying of the input what said does, e.g. "The signature has X", and
   * that this is of a feature its semantics leaves out.
   */
  static void reportExcluded(const std::string& feature,
                             const std::string& said);
  /**
   * Read a template, without the regions of the features left out, see
   * selectFeatures. Every template is read through this, so that one that
   * marks a region is never read with the region in by mistake.
   */
  static std::string readResource(const std::string& relativePath);
  /**
   * The names that a template defines only where a feature that is left out is
   * kept, each with that feature.
   */
  static std::map<std::string, std::string> excludedNames(
      const std::string& relativePath);
  /** The text of a template as it stands, marks and all. */
  static std::string readWhole(const std::string& relativePath);
  /** The features left out, see excludeFeature. */
  static std::set<std::string> s_excludedFeatures;
  /** Copy a static resource into the generated output tree */
  static void copyResourceToOutput(const std::string& relativePath);

  /**
   * Render the template resource file resourcePath by applying the given
   * replacements and write the result to outputPath. If replAll is true,
   * every occurrence of each tag is replaced, otherwise only the first. A tag
   * that does not occur in the template is a no-op, which we warn about since
   * it is always a mistake. What the resource says to whoever edits it is
   * dropped, see dropResourceNotes. Returns the full path of the written
   * file.
   */
  std::string emitResourceFile(const std::string& resourcePath,
                               const std::string& outputPath,
                               const std::vector<Replacement>& replacements,
                               bool replAll = false) const;
};

}  // namespace ethos

#endif /* STD_PLUGIN_H */
