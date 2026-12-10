/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/

#ifndef PLUGINS__MODEL_SMT__DEFS_READER_H
#define PLUGINS__MODEL_SMT__DEFS_READER_H

#include <map>
#include <set>
#include <string>
#include <vector>

namespace ethos {

/**
 * One aggregate of the deep embedding, as the head of a generated signature
 * declares it:
 *
 *   ; $eoc-aggregate <name> <case> <into> [whole]
 *
 * A symbol says one case of an aggregate and the compiler writes a program for
 * it, named <case> and then the symbol; this says which aggregate that program
 * feeds and where what is taken from it is written. Nothing here knows any
 * aggregate by name: the lines are compiled from
 * plugins/model_smt/model_smt.eos, which is where one is to be changed or
 * added, and adding one asks nothing of this stage.
 */
struct DefsAggregate
{
  /**
   * The aggregate the cases are spliced into, i.e. what the head of a case is
   * rewritten to; where the program is emitted whole, the name it comes out
   * under.
   */
  std::string d_name;
  /** What a symbol's case is named, up to the symbol. */
  std::string d_case;
  /** The marker of the template what is taken from it is written at. */
  std::string d_into;
};

/**
 * The programs written over values that the cases of an aggregate hand their
 * work to, as the head declares them:
 *
 *   ; $eoc-helper <case> <forward>
 *
 * One stands with the other helpers, and is forward declared at <forward>,
 * ahead of the aggregate, since a case of one may name another whichever of
 * them the file writes first.
 */
struct DefsHelper
{
  /** What one is named, up to the symbol. */
  std::string d_case;
  /** The marker of the template the forward declarations are written at. */
  std::string d_forward;
};

/**
 * One datatype of the embedding, i.e. one of the things a value is built over
 * rather than one of the values: a regular language is one. What a constructor
 * of it is called and where its declarations are written is what the head of
 * the file says, so this stage knows none of them by name and adding one asks
 * nothing of it. Declared in plugins/model_smt/model_smt.eos.
 */
struct DefsEmbedDatatype
{
  /** The constant a constructor of it is declared as, up to the name. */
  std::string d_cons;
  /** The macro that applies it, up to the name. */
  std::string d_macro;
  /** The marker the embedding's own constructors of it are written at. */
  std::string d_ownInto;
  /**
   * The marker a signature's constructors of it are written at, empty where
   * the embedding builds every one. The two are apart because they stand in
   * different orders; see the note on the datatypes in
   * plugins/model_smt/model_smt.eos.
   */
  std::string d_into;
  /**
   * Whether it is a shape a value is built over, e.g. a sequence, rather than
   * the terms, the types or the values themselves. The constructors of a shape
   * are taken together, see DefsSelection.
   */
  bool d_shape = false;
  /** Whether the embedding builds every constructor of it. */
  bool own() const { return d_into.empty(); }
};

/**
 * One case of a program that matches a constructor of the embedding, as far as
 * taking blocks is concerned, see DefsSelection.
 */
struct DefsCase
{
  /** The types, values and terms its pattern is built of. */
  std::set<std::string> d_matches;
  /** Every name it uses, in its pattern or in what it returns. */
  std::set<std::string> d_uses;
};

/**
 * What one symbol of a signature contributes to the generated file, i.e. the
 * block a `; -- X` line opens in a definitions file, see
 * tools/eoc/out/smt_defs.eo and the signature of the input given with
 * --semantics, e.g. tools/eoc/out/user_defs.eo.
 *
 * A block is read as *text* rather than as terms. What it says is copied into
 * the generated file as it stands, which is what keeps the definitions of the
 * embedding it names, e.g. $vsm_bool, from being expanded on the way; a term
 * would have to be printed back, and printing expands them.
 */
struct DefsBlock
{
  /** The symbol the block is of, as its `; -- X` line names it. */
  std::string d_sym;
  /** The names it defines. */
  std::set<std::string> d_defs;
  /** The names it uses that it does not define. */
  std::set<std::string> d_uses;
  /**
   * Those of them it cannot do without, i.e. all but what only a case that
   * matches a constructor names, together with the natives it calls. See
   * DefsSelection.
   */
  std::set<std::string> d_needs;
  /** Its cases that match a constructor of the embedding. */
  std::vector<DefsCase> d_cases;
  /**
   * Whether it declares no constant of its own, but a macro over those of
   * others, which is what a type that says :alias compiles to.
   */
  bool d_alias = false;
  /**
   * Those of d_uses that only the cases of d_last name. Those cases are
   * written after every block's, so what they name is placed where the rest
   * of the input places it rather than ahead of this block, and the cases of
   * the other aggregates stand in the order they would without them. See
   * orderByDeclarations.
   */
  std::set<std::string> d_lastUses;
  /**
   * Whether the block stands whether or not the input declares its symbol,
   * which `(echo "eoc-keep symbol X")` is what says. A few symbols are the
   * embedding's own rather than any one calculus's -- ite and =, which the
   * hand-written proofs about the generated Lean are written over -- and a
   * calculus trimmed to a handful of rules would otherwise leave one out.
   * See DefsSelection.
   */
  bool d_keep = false;
  /**
   * Whether the block is of a term the embedding builds itself -- a literal,
   * i.e. one built over a native rather than over terms -- rather than of a
   * symbol of the signature written over them. A block of one is named after
   * the constructor it declares, which is what says so: `$emb_sm.Binary`
   * rather than a symbol's own name. Its constructor stands with the terms of
   * the embedding, before the symbols, so that the order of them is the same
   * whatever a calculus declares, see ModelSmt::finalize.
   */
  bool d_literal = false;
  /**
   * The datatype of the embedding the block declares a constructor of, or
   * nullptr where it declares none. What it is says where the declarations
   * are written -- they are in d_at, under the marker the datatype names --
   * and whether they stand in the order the configuration gives them.
   */
  const DefsEmbedDatatype* d_builds = nullptr;
  /**
   * Whether what the block declares is the embedding's own rather than a
   * signature's, which is what a block named after the constant it declares
   * is. It says which of the datatype's two markers the declarations go to
   * and which order they stand in.
   */
  bool d_own = false;
  /**
   * The auxiliary programs the block holds, i.e. what its cases call rather
   * than what they contribute, in the order the block writes them. They are
   * one stream because they are one dependency graph: the evaluator of a
   * sequence asks for the type of one, and the type of a sequence value is
   * worked out over the values it holds, so neither family can be said to come
   * first. What orders them is the signature itself, which writes a program
   * after the ones it calls; see $SMT_HELPER_PROGS$ in
   * plugins/model_smt/model_smt.eo.
   */
  std::vector<std::string> d_helperProgs;
  /** The same, for the programs written over the transformation. */
  std::vector<std::string> d_eoAux;
  /**
   * The programs that say whether a value of a shape is canonical, which stand
   * with $smtx_value_canonical rather than with the other helpers: they call
   * $smtx_type_default and $smtx_is_finite_type, which are written after
   * those. A program whose name ends in `_canonical` is one.
   */
  std::vector<std::string> d_canonicalAux;
  /**
   * What the block contributes to the aggregates, keyed by the marker of the
   * template it is written at, see DefsAggregate. A case has its head
   * rewritten from the name of the per-symbol program to the name of the
   * aggregate it feeds; a program the head declares whole, and a forward
   * declaration of a helper, stand as they are.
   *
   * Which markers there are is read off the file rather than known here, so a
   * signature that declares one more aggregate contributes to one more marker
   * and nothing in this stage says which.
   */
  std::map<std::string, std::vector<std::string>> d_at;
  /**
   * The cases the block gives an aggregate by a program of that aggregate's
   * own name, keyed by the aggregate's marker as d_at is. They are written
   * after the cases every block contributes, so a case that matches more than
   * a symbol applied to its arguments, e.g. any application of a certain
   * shape, is tried only once every symbol's own case has been.
   */
  std::map<std::string, std::vector<std::string>> d_last;
};

/**
 * A definitions file, i.e. a signature written directly in the deep embedding.
 * Reading one gives the blocks it holds and says which block defines what, so
 * that the blocks a signature needs can be taken and the rest left, see
 * DefsSelection.
 */
class DefsFile
{
 public:
  /**
   * Read the file at path. Returns false if it could not be read or contained
   * no definition blocks.
   */
  bool read(const std::string& path);
  /** The aggregates the head of the file declares. */
  const std::vector<DefsAggregate>& getAggregates() const
  {
    return d_aggregates;
  }
  /** The datatypes the head of the file declares, see DefsEmbedDatatype. */
  const std::vector<DefsEmbedDatatype>& getEmbedDatatypes() const
  {
    return d_embedDatatypes;
  }
  /** Whether a block of the file defines name. */
  bool defines(const std::string& name) const
  {
    return d_owner.find(name) != d_owner.end();
  }
  /**
   * The features of the embedding the file was compiled without, which its
   * head says as `; $eoc-exclude feature <name>`.
   */
  const std::set<std::string>& getExcludedFeatures() const
  {
    return d_excludedFeatures;
  }
  /** The programs written over values it declares, see DefsHelper. */
  const std::vector<DefsHelper>& getHelpers() const { return d_helpers; }
  /** The block that defines name, or nullptr. */
  const DefsBlock* ownerOf(const std::string& name) const;
  /**
   * What of the embedding the native called name names in its own text, which
   * the head says as `; $eoc-native <op> <name>...`. A native is text of a
   * backend, so what it builds is in no block.
   */
  const std::set<std::string>& namedByNative(const std::string& name) const;
  /** The datatype a name is a constructor of, or nullptr. */
  const DefsEmbedDatatype* embedDatatypeOf(const std::string& name) const;
  /** The blocks, in the order the file gives them. */
  const std::vector<DefsBlock>& getBlocks() const { return d_blocks; }

 private:
  /** Read one block from text, having already taken its symbol. */
  void addBlock(const std::string& sym, const std::string& text);
  /** Add what one form of a block cannot do without, see DefsBlock::d_needs. */
  void addNeeds(DefsBlock& b, const std::string& f) const;
  /** Read what the head of the file declares, i.e. everything above the
   * first block. */
  void readHead(const std::string& head);
  /**
   * The aggregate a per-symbol program belongs to, or nullptr where the name
   * is of no aggregate. The longest case a name begins with is the one it
   * belongs to, which is what lets $eoc_transform_type_ stand beside
   * $eoc_transform_ whatever order the head declares them in.
   */
  const DefsAggregate* aggregateOf(const std::string& name) const;
  /** Whether name is the name of an aggregate itself, e.g. $eo_to_smt. */
  bool isAggregate(const std::string& name) const;
  /** The same, for a program written over values. */
  const DefsHelper* helperOf(const std::string& name) const;
  /**
   * Put one form of a block into the stream its name says. It is what a
   * program is classified by, and what a helper written as a define rather
   * than as a program is classified by too, since neither is a constructor of
   * any family.
   */
  void classifyProgram(DefsBlock& b,
                       const std::string& f,
                       const std::string& name);
  std::vector<DefsBlock> d_blocks;
  /** What the head declares, longest case first, see aggregateOf. */
  std::vector<DefsAggregate> d_aggregates;
  /** The datatypes the head declares, see DefsEmbedDatatype. */
  std::vector<DefsEmbedDatatype> d_embedDatatypes;
  /** The same, for the programs written over values. */
  std::vector<DefsHelper> d_helpers;
  /** See namedByNative. */
  std::map<std::string, std::set<std::string>> d_nativeNames;
  /** See getExcludedFeatures. */
  std::set<std::string> d_excludedFeatures;
  /** The block that defines each name. */
  std::map<std::string, size_t> d_owner;
};

/**
 * The blocks of the definitions files that a signature needs.
 *
 * A block is needed where its symbol is one the signature declares, where it
 * says `eoc-keep`, and where what is needed names something it defines: the
 * value of div is the value of div_total away from zero, so div needs
 * div_total, and the transformation of - in the file of the input names the
 * constructor of uneg, which the SMT-LIB file defines.
 *
 * Matching on a type or on a value is not needing it. A case that matches a
 * regular language is taken where something else of the signature brings in
 * the regular languages; where nothing does there is no value the case could
 * match, and it is left out, see prune. So equality, which says of two regular
 * languages that they are equal when they accept the same words, does not
 * bring them into a calculus that only has Booleans, and no theory is in what
 * is written for a calculus that does not use it.
 *
 * The constructors of a shape, e.g. the two a sequence is built of, are the
 * exception: matching one needs it, so that they stand together, since a
 * native may build any of them.
 */
class DefsSelection
{
 public:
  /**
   * Take what is needed by syms, the symbols the signature declares, and by
   * names, which is whatever else names a definition of the files.
   */
  DefsSelection(const std::vector<const DefsFile*>& files,
                const std::set<std::string>& syms,
                const std::set<std::string>& names);
  /** The blocks taken, file by file and in the order each gives them. */
  const std::vector<const DefsBlock*>& getBlocks() const { return d_blocks; }
  /**
   * The block that b, which is taken, is there for: the one of a symbol the
   * signature declares, or another that no block had to ask for.
   */
  const DefsBlock* firstNeeding(const DefsBlock* b) const;
  /** Whether the block that defines name is taken. */
  bool takes(const std::string& name) const;
  /**
   * A program or a case of a block that is taken, without the cases that match
   * something that is not. The text of a case that goes is empty.
   */
  std::string prune(const std::string& form) const;

 private:
  /** The block that defines name in one of the files, or nullptr. */
  const DefsBlock* ownerOf(const std::string& name) const;
  /** Whether a value or a type built by name can exist, see prune. */
  bool available(const std::string& name) const;
  /** Whether a case matching names can ever apply. */
  bool applies(const std::set<std::string>& names) const;
  const std::vector<const DefsFile*> d_files;
  std::set<const DefsBlock*> d_taken;
  /** The block that each was taken for, or nullptr, see firstNeeding. */
  std::map<const DefsBlock*, const DefsBlock*> d_neededBy;
  std::vector<const DefsBlock*> d_blocks;
};

/**
 * Every dollar-prefixed name that text uses, outside its comments, and every
 * native it calls.
 */
std::set<std::string> namesIn(const std::string& text);

/**
 * Order blocks by the input declaration order. Before each declared block,
 * recursively place any dependency block whose symbol is not itself declared.
 */
std::vector<const DefsBlock*> orderByDeclarations(
    const std::vector<const DefsBlock*>& blocks,
    const std::vector<std::string>& declarations);

}  // namespace ethos

#endif
