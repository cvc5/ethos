/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/
#ifndef PLUGIN_LEAN_META_REDUCE_H
#define PLUGIN_LEAN_META_REDUCE_H

#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

#include "../meta_reduce_plugin.h"
#include "../native_layer.h"

namespace ethos {

class State;
class TypeChecker;

/**
 * Plugin that lowers generated EO into a Lean meta-theory file.
 *
 * The Lean meta-reduction stage consumes the desugared/model_smt EO layer and
 * emits Lean definitions for the deep embedding used by proof-rule checking:
 * Eunoia terms and proofs, SMT terms/types/values, checker commands, rules,
 * and the generated programs that connect them.  It follows the naming
 * conventions introduced by desugar and model_smt to classify expressions by
 * `MetaKind`, then prints each EO expression as a Lean term of the
 * corresponding embedded datatype.
 *
 * This stage is the Lean analogue of smt_meta_reduce: instead of producing an
 * SMT-LIB conjecture, it writes Lean definitions, specifications, checker
 * infrastructure, and lemmas that Lean can typecheck and prove terminating.
 */
class LeanMetaReduce : public MetaReducePlugin
{
 public:
  /**
   * Construct the Lean meta reducer and its meta-kind tables.
   *
   * If generateParser is false, omit the signature-specific Logos parser
   * configuration while still emitting every other Lean artifact.
   */
  LeanMetaReduce(State& s,
                 bool generateParser = true,
                 const std::string& configFile = "");
  /** Destroy the Lean meta reducer. */
  ~LeanMetaReduce() override;
  /** Remember a program definition for later Lean emission. */
  void defineProgram(const Expr& v, const Expr& prog) override;
  /** Convert supported define commands into program definitions. */
  void define(const std::string& name, const Expr& e) override;
  /** Emit the generated Lean meta-theory file. */
  void finalize() override;
  /** Interpret Lean-meta control echo commands. */
  bool echo(const std::string& msg) override;

  /** Print the Lean type corresponding to EO type t. */
  bool printMetaType(const Expr& t,
                     std::ostream& os,
                     MetaKind tctx = MetaKind::NONE);
  /** Print the Lean type name corresponding to a meta-kind. */
  bool printMetaTypeKind(MetaKind k, std::ostream& os) const;
  /**
   * Print the case of the ordering-key method for a constructor of one of the
   * deeply embedded datatypes, which is used to generate SmtValueOrder. The
   * case maps the constructor named cname, whose index in its datatype is tag
   * and whose argument types (as printed by printMetaType) are argTypes, to
   * (node tag [k1 x1, ..., kn xn]), where ki is the key method for the i^th
   * argument type.
   * @param cname The (already cleaned) name of the constructor.
   * @param argTypes The printed Lean types of its arguments.
   * @param tag The index of the constructor in its datatype.
   * @param os The output stream.
   */
  void printOrderKeyCase(const std::string& cname,
                         const std::vector<std::string>& argTypes,
                         size_t tag,
                         std::ostream& os) const;
  /** Return the name of the ordering-key method for Lean type t. */
  static std::string getOrderKeyMethod(const std::string& t);
  using MetaReducePlugin::getName;
  using MetaReducePlugin::isEmbedCons;
  /**
   * Return the "meta-kind" of a type typ, based on its naming convention
   * introduced in the model_smt layer. In other words, we return the datatype
   * that typ represents if applicable, SMT_BUILTIN if typ refers to a
   * builtin SMT-LIB type, or EUNOIA otherwise.
   * @param typ The given type.
   * @return The meta-kind of typ, or EUNOIA otherwise.
   */
  MetaKind getTypeMetaKind(const Expr& typ) const;
  /**
   * Get the meta kind of the type of expression e.
   * In other words, we return the datatype that e is a constructor of in the
   * final embedding, SMT_BUILTIN if e is a builtin SMT-LIB application, or
   * EUNOIA otherwise.
   * @param s Unused, retained so callers read as state-directed.
   * @param e The given expression.
   * @param cname Updated to the root name of the constructor.
   * @return The meta-kind of the type of e, or EUNOIA otherwise.
   */
  MetaKind getMetaKind(State& s, const Expr& e, std::string& cname) const;

 private:
  /** Whether to emit the signature-specific Logos parser configuration. */
  bool d_generateParser;
  /** Return true if sname denotes a Lean meta symbol supplied by templates. */
  bool isBuiltinMetaSymbol(const std::string& sname) const override;
  /** Print an atomic EO expression in the Lean embedding. */
  void printEmbAtomicTerm(const Expr& c, std::ostream& os);
  /** Print an EO expression as a Lean embedded term. */
  void printEmbTerm(const Expr& c,
                    std::ostream& os,
                    MetaKind tinit = MetaKind::NONE,
                    bool maybeLetify = true);
  /** Recursive implementation of printEmbTerm with let-binding state. */
  void printEmbTermInternal(const Expr& c,
                            std::ostream& os,
                            MetaKind tinit,
                            std::map<const ExprValue*, size_t>& lbind);
  /** Emit all remembered program definitions. */
  void finalizePrograms();
  /**
   * Writes, for the program `v` with the cases `prog` as they were written,
   * one function per case to d_caseDefs:
   *
   *   def <name>.case_<i> : T1 -> ... -> Option R
   *     | <pattern> => if x = x2 then some (<result>) else none
   *     | _ => none
   *
   * where the pattern is the case's, made linear, and the `if`s are the
   * equalities a repeated parameter stood for. This is the case as a
   * backend that tries a program's cases in order and treats a failed
   * equality as "no match" computes it (rust-meta does), in the terms of
   * this backend; the definitions written for the program itself say the
   * same in another shape, since there a failed equality is a requirement
   * of the result or a call of a continuation.
   */
  void printCaseDefs(const Expr& v, const Expr& prog);
  /**
   * Writes a case of printCaseDefs whose pattern has rules (constants of
   * CRule) at the arguments `rulePos`, as
   *
   *   def <name>.case_<i> : T1 -> ... -> Option R :=
   *     fun <params> => if __eo_r<j> = CRule.<rule> then
   *       (match <the other arguments> with
   *       | <their patterns> => if x = x2 then some (<result>) else none
   *       | _ => none) else none
   *
   * The rule is tested first, as a backend that compares the rule before
   * it looks at the other arguments does (rust-meta does), and the match
   * is over the other arguments only. A match with the rule in its
   * pattern takes cases over the whole rule type (hundreds of
   * constructors), whose equation lemmas and splitter a proof about the
   * case then pays for. The test needs DecidableEq CRule, which the
   * template of the cases derives.
   */
  void printRuleCaseDef(const Expr& hd,
                        const std::vector<Expr>& conds,
                        const std::string& ret,
                        const std::vector<size_t>& rulePos,
                        MetaKind tmk);
  /**
   * Write program definition to d_defs. For consistency this is also called
   * for define commands.
   * @param v The program variable.
   * @param prog The program definition.
   * @param isDefine True iff this program definition originated from a
   * define command.
   */
  void finalizeProgram(const Expr& v, const Expr& prog, bool isDefine = false);
  /** Emit a declaration into the appropriate Lean embedded datatype. */
  void finalizeDecl(const Expr& e) override;
  /**
   * Is a constructor of this meta-kind one of a datatype the embedding is
   * built over -- the map, the sequence, and the ones declared as an embedded
   * SMT-LIB datatype -- rather than of a term, a type or a value?
   */
  static bool isEmbedDatatypeKind(MetaKind k);
  /** Return whether t is a program type or program constant. */
  static bool isProgram(const Expr& t);
  /**
   * The UserOp inductives, as the text of the $LEAN_EO_THEORY_OP_DEFS$ hole:
   * one per index arity that got a constructor, and nothing for the arities
   * that did not. An arity with no operator has no Term.UOp<n> either -- the
   * embedding constructor it would name is unreachable and the trimming took
   * it -- so an inductive for it would be a type nothing mentions.
   *
   * The exception is UserOp itself, which the checker names whether or not
   * the signature has an operator of no index, and which therefore carries a
   * placeholder constructor when it would otherwise be empty: an inductive
   * with no constructor cannot derive the classes Term asks of it.
   */
  std::string printTheoryOpDefs() const;
  /**
   * The generated parts of LogosTermOrder: the comparison of each UserOp
   * inductive printTheoryOpDefs writes, as the text of the
   * $LEAN_EO_USER_OP_CMPS$ hole, and the cases of termCmp, one per
   * constructor of Term in d_termCons, as the text of $LEAN_TERM_CMP$.
   */
  std::string printUserOpCmps() const;
  /**
   * The strict builders of a term with parts other than an application's:
   * __eo_mk_uop<n> for an operator with n indices, and __eo_mk_var. Each
   * gives the stuck term if a part is stuck, as __eo_mk_apply does.
   */
  std::string printStrictBuilders() const;
  std::string printTermCmp() const;
  /**
   * The comparison a term-order case calls for an argument of Lean type t:
   * the type with any native_ prefix dropped, its first letter lowered and
   * Cmp appended, e.g. intCmp for native_Int and userOp1Cmp for UserOp1.
   */
  static std::string getTermCmpMethod(const std::string& t);
  /**
   * The inductives of the datatypes the target declared the constructors of,
   * as the text of the $LEAN_SMT_EMBED_DEFS$ hole of SmtSyntax if syntax and
   * of SmtModelDefs otherwise, see d_embedDt and isSyntaxDatatype.
   */
  std::string printEmbedDatatypes(bool syntax) const;
  /**
   * Whether name is SmtType, SmtTerm or a datatype of d_embedDt no value is
   * held by, i.e. one that stands in SmtSyntax rather than SmtModelDefs.
   */
  bool isSyntaxDatatype(const std::string& name) const;
  /**
   * Whether the signature t names a value or a model, which is what puts an
   * SMT-LIB definition in SmtModel rather than the static interface the
   * checker is built on, SmtTyping. Lean reports a definition that reaches
   * past what its signature says.
   */
  bool namesModelType(const Expr& t) const;
  /**
   * The ordering keys of the datatypes the configuration says are ordered, as
   * the text of the $LEAN_SMT_KEYS$ hole, see d_key.
   */
  std::string printKeys() const;
  /** Emit the Lean checker definitions. */
  void finalizeChecker();
  /** Emit the generated, signature-specific Logos parser configuration. */
  void finalizeParser();
  /**
   * Emit the parser tables for the definitions of the input, see d_parseDefs.
   *
   * @param opNames The names already declared as operators, either by the
   * signature or by the parser template.
   * @param ops The stream of the operators of the signature, to which each
   * definition that takes no arguments is appended as a nullary operator, and
   * each definition that takes arguments as an operator indexed by them.
   * @param macros The stream for the identifiers introduced by a definition
   * that takes arguments, which are bound to a macro that expands to an
   * application of the corresponding operator in ops.
   */
  void finalizeParseDefs(const std::set<std::string>& opNames,
                         std::ostream& ops,
                         std::ostream& macros);
  /** Emit Lean definitions for the SMT syntax, typing and model layers. */
  void finalizeSmtModel();
  /** Emit Lean definitions for the translation and the specification. */
  void finalizeSpec();
  /** Emit Lean lemma scaffolding for generated specifications. */
  void finalizeLemmas();
  /**
   * Return the Lean symbol name for an embedded SMT operator, and note that
   * the module now being written names it, see NativeLayer::use.
   */
  std::string getEmbedName(const Expr& oApp, MetaKind ctx = MetaKind::EUNOIA);
  /** Print the case of the rule str in the dispatcher of its kind of step. */
  void printStepCase(std::ostream& out,
                     const std::string& str,
                     bool isPop) const;
  /**
   * The cases of the dispatcher over the rules that discharge an assumption,
   * if isPop is true, or over the others. They are followed by one for every
   * rule that is not among them, unless they are all the rules there are.
   */
  std::string printRuleCases(bool isPop) const;
  /**
   * Read off the checker which rules discharge an assumption, i.e. have a case
   * in $eo_cmd_step_pop_proven, and what the premises of a rule are gathered
   * with.
   */
  void readRuleCases();
  /** Write text to path, relative to the output root. */
  static void writeTable(const std::string& path, const std::string& text);
  /** Return true if c can be printed as an atomic Eunoia term. */
  bool isAtomicEo(const Expr& c, const std::string& cname, size_t& uarity);
  /** Return true if c can be printed as an atomic SMT term. */
  bool isAtomicSmt(const Expr& c, const std::string& cname);
  /**
   * Read the termination clauses of a file into d_terminatingBy. Lean cannot
   * see for itself why some generated definitions terminate, and no measure
   * this plugin could derive would do, so the clause is stated as the Lean
   * text it is and appended to the definition of the program named.
   *
   * A block runs from a line naming one or more programs, written
   * `-- $name ...`, to the next such line; what lies between is the clause.
   * A line `-- ordered Name` instead puts the datatype Name in d_ordered. The
   * files read are generated from what a semantics configuration says under
   * :lean and :ordered, see tools/eoc/out/smt_termination.lean.
   */
  void readTerminationClauses(const std::string& path);
  /** The scope of the module the text written to os comes out in. */
  std::string scopeOf(const std::ostream* os) const;
  /**
   * The native layer of this backend, i.e. what
   * tools/eoc/compiler/sem_compile.py compiled plugins/lean_meta/lean.eos to.
   * Its four homes are the modules that carry a $NATIVE_DEFS$: SmtEval, which
   * every module sees, Logos, SmtTyping and SmtModel.
   */
  NativeLayer d_natives;
  /**
   * The scope of the module now being written, which is where a native named
   * while writing it has to be seen from: `Eo` for Logos, `SmtTyping` for
   * SmtTyping and SmtTranslate, `Smtm` for SmtModel and the modules below it,
   * and SmtEval, which every module sees, for the rest. See scopeOf.
   */
  std::string d_scope = "SmtEval";
  /** Generated Lean definitions for programs. */
  std::stringstream d_defs;
  /** Generated mutually recursive total Lean definitions. */
  std::stringstream d_defsTotal;
  /**
   * The cases of the programs as they are written, before their patterns
   * are linearized: one function per case (see printCaseDefs).
   */
  std::stringstream d_caseDefs;
  /**
   * A constructor of a datatype of the embedding, as recorded by
   * finalizeDecl for printEmbeddingTable: its EO name, its Lean name, the
   * Lean name of its datatype and those of its fields. A user operator of
   * the signature is recorded with `userOp` (the Lean constructor of
   * UserOp); `unsupported` says why a constructor has no encoding as data.
   */
  struct EmbedCtor
  {
    std::string sname;
    std::string cname;
    std::string type;
    std::vector<std::string> fields;
    bool userOp = false;
    /** How many indices a user operator takes. */
    size_t indices = 0;
    std::string unsupported;
  };
  std::vector<EmbedCtor> d_embedCtors;
  /** Records the constructor `e` for printEmbeddingTable. */
  void recordEmbedCtor(const Expr& e,
                       const std::string& sname,
                       const std::string& cnamek,
                       const std::string& cname,
                       MetaKind tk);
  /**
   * The constructors of the embedding's datatypes, in the order they were
   * declared, as JSON (lean_meta_embedding_gen.json, version 1):
   *
   *   {"version": 1, "constructors": [{"eo": "$emb_s.cons",
   *     "lean": "cons", "type": "CState", "fields": ["CStateObj", "CState"],
   *     "user_op": false, "unsupported": ""}, ...]}
   *
   * `type` and `fields` are Lean type names as this backend prints them.
   * A consumer that stores the checker's values otherwise (rust-meta's
   * runtime) relates its store to this Lean with it.
   */
  std::string printEmbeddingTable() const;
  /**
   * What the generated Lean has, as JSON, for whoever installs it
   * (lean_meta_contents_gen.json, published as lean-contents.json, version 1):
   *
   *   {"version": 1, "excluded_features": ["datatypes"],
   *     "types": ["None", "Bool", ...], "values": ["NotValue", ...],
   *     "operators": {"0": ["and", ...], "1": ["extract", ...]},
   *     "step_rules": ["contra", ...], "step_pop_rules": ["scope"],
   *     "premise_list_operators": ["and"]}
   *
   * `types` and `values` are the constructors of SmtType and SmtValue, and
   * `operators` those of UserOp, UserOp1, ..., by the number of indices. Each
   * rule is of one of the two kinds of step; those of the second discharge an
   * assumption. The last are the operators that some rule gathers its premises
   * with.
   */
  std::string printContents() const;
  /** The programs as they were defined, in order, for printCaseDefs. */
  std::vector<std::pair<Expr, Expr>> d_rawProgs;
  /** Whether any generated definitions have been seen. */
  bool d_hasDefs;
  /** Generated helper definitions for Eunoia-object membership. */
  std::stringstream d_eoIsObjDefs;
  /** As above, for programs with simple (non-recursive) definitions. */
  std::stringstream d_eoIsObjDefsSimple;
  /**
   * The translation side conditions of a proof, i.e. the programs
   * $eo_translatable_* of plugins/model_smt/translation_checks.eo. They are
   * over both the checker's commands and the translation, so they come out in
   * a module of their own that imports both.
   */
  std::stringstream d_cmdTranslation;
  /** Eunoia term embedding */
  std::stringstream d_embedTermDt;
  /**
   * The constructors of Term in d_embedTermDt, in order, each with the Lean
   * types of its arguments; what printTermCmp writes its cases from.
   */
  std::vector<std::pair<std::string, std::vector<std::string>>> d_termCons;
  /**
   * The datatypes of the embedding the target declares the constructors of,
   * i.e. what a value is built over rather than a value: the map, the
   * sequence, the regular language and the three a datatype declaration is
   * made of. Each gets an inductive of its own, named as the type its
   * constructors return, and they are kept by that name rather than one to a
   * member because which of them there are is the target's to say.
   */
  std::map<std::string, std::stringstream> d_embedDt;
  /**
   * The datatypes the configuration says are ordered, by the name of their
   * Lean inductive, e.g. SmtValue, see readTerminationClauses. Each of them,
   * and nothing else, is given an ordering key.
   */
  std::set<std::string> d_ordered;
  /** The ordering-key cases of each of d_ordered, see printOrderKeyCase. */
  std::map<std::string, std::stringstream> d_key;
  /** How many constructors each has so far, which is the tag of the next. */
  std::map<std::string, size_t> d_keyNcons;
  /**
   * The greatest number of indices an operator may take, i.e. the length of
   * the UserOp ladder the embedding declares. It is the embedding that fixes
   * it: $emb_UOp<n> is declared for n up to this in eo_desugar_native.eo, and
   * a signature whose operator takes more indices than that has nothing to
   * compile to. What a signature *uses* is a separate and usually smaller
   * number; see printTheoryOpDefs.
   */
  static const size_t s_maxIndexArity = 5;
  /**
   * Eunoia operator embedding, one entry per index arity: [0] holds the
   * operators that take no index and [n] those that take n. An entry left
   * empty is an arity the signature does not use, and printTheoryOpDefs
   * writes no inductive for it.
   */
  std::stringstream d_embedTOpDt[s_maxIndexArity + 1];
  /** Eunoia is refutation prop */
  std::stringstream d_eoIsRef;
  /** Generated Lean checker body. */
  std::stringstream d_eoChecker;
  /** SMT definitions of the model. */
  std::stringstream d_smtDefs;
  /** SMT definitions of the static interface. */
  std::stringstream d_smtTypingDefs;
  /** Generated Lean SMT helper definitions. */
  std::stringstream d_smt;
  /** SMT term datatype cases. */
  std::stringstream d_smtDt;
  /** SMT theory-operator datatype cases. */
  std::stringstream d_smtTOpDt;
  /** SMT type datatype cases. */
  std::stringstream d_smtTypeDt;
  /** SMT value datatype cases. */
  std::stringstream d_smtValueDt;
  /** Checker command datatype cases. */
  std::stringstream d_cmdDt;
  /** Checker rule datatype cases. */
  std::stringstream d_ruleDt;
  /** The rules to write a lemma for, in order. */
  std::vector<std::string> d_lemmaRules;
  /** The rules that discharge an assumption, see readRuleCases. */
  std::set<std::string> d_popRules;
  /** What some rule gathers its premises with, see readRuleCases. */
  std::set<std::string> d_premiseListOps;
  /** List of program definitions */
  std::vector<Expr> d_progDefs;
  /** Map from each program symbol to its definition. */
  std::map<Expr, Expr> d_progToDef;
  /** Programs that originated from define commands. */
  std::set<Expr> d_progIsDefine;
  /** Programs inferred to require total definitions. */
  std::set<Expr> d_totalDefProgs;
  /** Programs inferred to require partial (stuck-extended) definitions. */
  std::set<Expr> d_partialDefProgs;
  /** Programs whose definitions depend only on themselves and simple programs. */
  std::set<Expr> d_simpleDefProgs;
  /** Return a Lean-safe version of an SMT-LIB identifier. */
  static std::string cleanSmtId(const std::string& id);
  /** Return a Lean-safe version of a general generated identifier. */
  static std::string cleanId(const std::string& id);
  /** Quote a string as a Lean string literal. */
  static std::string quoteLeanString(const std::string& value);

  /** Surface syntax for an operator, preserved by the desugar stage. */
  struct ParserOp
  {
    /** The name of the operator in the surface (user) syntax. */
    std::string d_surface;
    /** The name of the operator in the generated signature. */
    std::string d_generated;
    /** Its number of indices (opaque arguments). */
    size_t d_indexArity;
    /** Its number of ordinary term arguments. */
    size_t d_termArity;
    /** Its syntactic attribute, e.g. "right-assoc-nil", or "none" if none. */
    std::string d_attr;
    /**
     * The constructor operand of `d_attr`: the operator that chains a chainable
     * one, or the one that builds the list of an `arg-list`. "-" if the
     * attribute takes no operand.
     */
    std::string d_connector;
  };
  /** Whether an operator emitted into the parser is a binder. */
  bool d_parserHasBinder = false;
  /** Parser operator records received through desugaring echo metadata. */
  std::vector<ParserOp> d_parserOps;
  /** Surface/generated proof-rule names received through echo metadata. */
  std::vector<std::pair<std::string, std::string>> d_parserRules;
  /**
   * The definitions preserved by the desugar stage, as pairs of the name in
   * the input and the definition, which is a Kind::LAMBDA if the definition
   * takes arguments and its body otherwise. See getParseDefPrefix.
   */
  std::vector<std::pair<std::string, Expr>> d_parseDefs;
  /** Return true if the Lean backend emitted the operator of the record op. */
  bool isEmittedParserOp(const ParserOp& op) const;
  /**
   * Emit the operator declaration for the record op under the given name, which
   * is op.d_surface unless the operator is being declared under an alias
   * introduced by a definition, see finalizeParseDefs.
   */
  void printParserOp(const ParserOp& op,
                     const std::string& name,
                     std::ostream& ops);
  /**
   * Return the Lean term for the nullary operator whose name in the surface
   * syntax is surface, e.g. the operator that chains a chainable one or that
   * builds a gathered list. Empty if the Lean backend did not emit it.
   */
  std::string getParserOpTerm(const std::string& surface) const;
  /**
   * Return a record in d_parserOps for the operator whose name in the generated
   * signature is generated and that the Lean backend emitted, or null if there
   * is none.
   */
  const ParserOp* getParserOpForGenerated(const std::string& generated) const;
  /** UserOp constructors actually emitted by the Lean backend. */
  std::set<std::pair<std::string, size_t>> d_emittedUserOps;
  /** CRule constructors actually emitted by the Lean backend. */
  std::set<std::string> d_emittedRules;
  // TEMPORARY
  /** Programs excluded from partial-definition generation, by name. */
  std::unordered_set<std::string> d_partialExc;
  /**
   * Maps program names to the termination annotation and proof that is
   * appended to their generated definition, as read by
   * readTerminationClauses.
   */
  std::map<std::string, std::string> d_terminatingBy;
};

}  // namespace ethos

#endif
