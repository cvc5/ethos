/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/
#ifndef STATE_H
#define STATE_H

#include <map>
#include <set>
#include <string>
#include <unordered_map>

#include "attr.h"
#include "plugin.h"
#include "expr.h"
#include "expr_info.h"
#include "expr_trie.h"
#include "literal.h"
#include "stats.h"
#include "type_checker.h"
#include "util/filesystem.h"

namespace ethos {

/**
 * A cache for State::getFreeVars, which keeps the terms it has computed the
 * free variables of alive.
 */
class FreeVarCache
{
 public:
  /** The free variables of each term */
  std::unordered_map<const ExprValue*, std::vector<const ExprValue*>> d_fvs;
  /** Keeps the terms of d_fvs alive */
  std::vector<Expr> d_terms;
  /** Is the cache empty? */
  bool empty() const { return d_fvs.empty(); }
  /** Clear the cache */
  void clear()
  {
    d_fvs.clear();
    d_terms.clear();
  }
};

/**
 * How a define-fun or define-const in a reference file is interpreted, see
 * Options::d_referenceDefineFun.
 */
enum class ReferenceDefineFun
{
  /**
   * A reference assertion, which for a define-fun with parameters is the
   * quantified formula (forall (x1 ... xn) (= (f x1 ... xn) t)).
   */
  QUANT,
  /**
   * A reference assertion, which for a define-fun with parameters is the
   * higher-order equality (= f (lambda (x1 ... xn) t)).
   */
  HO,
  /**
   * A macro, which is expanded in the remainder of the file and is not a
   * reference assertion. An expansion that would capture a variable is an
   * error.
   */
  MACRO
};

class Options
{
 public:
  Options();
  /**
   * @return true if the option was successfully set.
   */
  bool setOption(const std::string& key, bool val);
  /**
   * Set an option whose value is not Boolean, given as a string. This is
   * currently only reference-define-fun.
   * @return true if the option was successfully set.
   */
  bool setOptionValue(const std::string& key, const std::string& val);
  bool d_printDag;
  /**
   * 'let' is lexed as the SMT-LIB syntax for a dag term specified by a let in
   * reference files. It is never lexed in proofs or signatures.
   */
  bool d_parseLet;
  bool d_stats;
  bool d_statsAll;
  bool d_statsCompact;
  bool d_ruleSymTable;
  /** Require the last proof step at level zero to prove false. */
  bool d_requireProofOfFalse;
  /**
   * Allow the input file to be a signature (*.eo) file. Without it, an input
   * file named *.eo is rejected, so that a proof is not mistaken for a
   * signature because of its name.
   */
  bool d_parseSignature;
  bool d_normalizeDecimal;
  bool d_normalizeHexadecimal;
  /** Treat numerals as rational literals */
  bool d_normalizeNumeral;
  /**
   * How define-fun and define-const in reference files are interpreted: as
   * reference assertions, where a define-fun with parameters is a quantified
   * formula (quant, the default) or a higher-order equality (ho), or as
   * macros (macro).
   */
  ReferenceDefineFun d_referenceDefineFun;
  /**
   * The maximum code point of string characters. This impacts which escape
   * sequences in string literals are valid and the semantics of eo::to_str,
   * and is the value of eo::max_code_point.
   */
  uint32_t d_maxCodePoint;
  /**
   * If true, eo::max_code_point is not replaced by its value when parsed, and
   * instead stands for a constant whose value is not known, which does not
   * evaluate. This is used when compiling a signature, so that what is
   * compiled refers to the maximum code point rather than its value here.
   */
  bool d_symbolicMaxCodePoint;
  /**
   * Set the maximum code point from its value given as a string, which is a
   * decimal numeral or a hexadecimal numeral prefixed by 0x.
   * @return true if the value was valid and set.
   */
  bool setMaxCodePoint(const std::string& val);
};

/**
 * The state class which manages both the parsing state and the expression database.
 */
class State
{
  friend class TypeChecker;
  friend class ExprValue;

 public:
  State(Options& opts, Stats& stats);
  ~State();
  //--------------------------------------
  /**
   * Reset, which removes all declarations and definitions.
   * @param inReference Whether the (reset) command is in a reference file.
   * If false, the command is in the top-level proof file, since resets are
   * not permitted in signatures. In this case, this also forgets the
   * included files and disables reference checking, since the symbols they
   * declared have been removed. If true, we
   * only discard the reference assertions collected so far.
   */
  void reset(bool inReference = false);
  /** Push scope */
  void pushScope();
  /** Pop scope */
  void popScope();
  /** Push assumption scope */
  void pushAssumptionScope();
  /** Pop assumption scope */
  void popAssumptionScope();
  /** include file, if not already done, return false if error */
  bool includeFile(const std::string& s, bool isSignature);
  /** include file, possibly as a reference */
  bool includeFile(const std::string& s, bool isSignature, bool isReference, const Expr& referenceNf);
  /** add assumption */
  bool addAssumption(const Expr& a);
  /**
   * Add reference assert. This is ignored if the reference file has already
   * had its query, since the assertion is then not part of the query.
   */
  void addReferenceAssert(const Expr& a);
  /**
   * Discard all reference assertions, as e.g. done by the smt2 command
   * reset-assertions. This is ignored if the reference file has already had
   * its query.
   */
  void clearReferenceAsserts();
  /**
   * Called when a query, i.e. check-sat or check-sat-assuming, is parsed in a
   * reference file, after the assumptions of the query are added as reference
   * assertions. A reference file must have exactly one query: this returns
   * false if it already had one. The commands after the query are parsed as
   * usual, but have no effect on the reference assertions.
   */
  bool markReferenceQuery();
  /** Has the reference file had its query? */
  bool hasReferenceQuery() const;
  /**
   * Set type rule for literal kind k to t, returns false if the type rule for
   * k was already set to a different type.
   */
  bool setLiteralTypeRule(Kind k, const Expr& t, std::ostream* out = nullptr);
  /** */
  bool bind(const std::string& name, const Expr& e);
  /** 
   * Mark constructor kind.
   * @param v The function symbol we are marking.
   * @param a The constructor kind we are marking v with.
   * @param cons The constructor associated with v, e.g. the nil terminator
   * if a is right associative with nil.
   */
  bool markConstructorKind(const Expr& v, Attr a, const Expr& cons);
  /** Define program, where v is PROGRAM_CONST and prog is PROGRAM. */
  void defineProgram(const Expr& v, const Expr& prog);
  /** Define, called when a define command is parsed.
   * @param name The name of the define.
   * @param e The expression name is defined to be.
   */
  void define(const std::string& name, const Expr& e);
  /** Echo, called when an echo command is parsed.
   * @param msg The message of the echo command.
   */
  void echo(const std::string& msg);
  //--------------------------------------
  /** Type */
  Expr mkType();
  /** Make type constant (-> Type ... Type Type) */
  Expr mkTypeConstant(const std::string& name, size_t arity);
  /** (-> <type>+ <type>) */
  Expr mkFunctionType(const std::vector<Expr>& args, const Expr& ret);
  /** (-> <type>+ <type>) */
  Expr mkProgramType(const std::vector<Expr>& args, const Expr& ret);
  /** Bool */
  Expr mkBoolType();
  /** eo::List */
  Expr mkListType();
  /** eo::List::cons */
  Expr mkListCons();
  /** eo::List::nil */
  Expr mkListNil();
  /** The Proof type, which is an ordinary simple type */
  Expr mkProofType();
  /** (pf <proven>), where <proven> is a formula. */
  Expr mkProof(const Expr& proven);
  /** (Quote <term>) */
  Expr mkQuoteType(const Expr& t);
  /** */
  Expr mkSymbol(Kind k, const std::string& name, const Expr& type);
  /** (eo::requires <pair>+ <type>) */
  Expr mkRequires(const std::vector<Expr>& args, const Expr& ret);
  /** (eo::requires <arg1> <arg2> <type>) */
  Expr mkRequires(const Expr& a1, const Expr& a2, const Expr& ret);
  /** */
  Expr mkSelf() const;
  /** Make pair */
  Expr mkPair(const Expr& t1, const Expr& t2);
  /**
   * Makes expression with given kind and childen. This method will apply
   * desugaring based on the attributes of the operator head, i.e. the first
   * expression in children.
   */
  Expr mkExpr(Kind k, const std::vector<Expr>& children);
  /** Same as above, without desugaring */
  Expr mkRawExpr(Kind k, const std::vector<Expr>& children);
  /** make true */
  Expr mkTrue() const;
  /** make false */
  Expr mkFalse() const;
  /** make Boolean value */
  Expr mkBool(bool val) const;
  /** Make any */
  Expr mkAny() const;
  /**
   * Create a literal from a string.
   * @param s The string representation of the literal, may represent an
   *          integer (e.g., "123").
   * @return A constant
   */
  Expr mkLiteral(Kind k, const std::string& s);
  /**
   * Make parameterized with given parameters
   */
  Expr mkParameterized(const ExprValue* hd, const std::vector<Expr>& params);
  /**
   * Make (eo::List::Cons <args>) if args is non-empty or eo::List::nil
   * otherwise.
   */
  Expr mkList(const std::vector<Expr>& args);
  /**
   * Make disambiguated type. This constructs the type of a symbol which we
   * expect to be written as (as <symbol> <type>), which is parsed as an
   * opaque application of that symbol to that type as its first argument. This
   * method returns a type of the form (-> (Quote x) ($eo_disamb_type_<name> x))
   * where $eo_disamb_type_<name> is a program defined by this method, and x
   * has type Type.
   *
   * @param disambPat The pattern which is expected as the second argument to
   *                  "as" above.
   * @param ret The return type, whose free parameters are a subset of the free
   *            parameters of disambPat. This is typically either disambPat,
   *            or a function type whose return type is disambPat.
   * @param name The name of the symbol we are disambiguating.
   */
  Expr mkDisambiguatedType(const Expr& disambPat,
                           const Expr& ret,
                           const std::string& name);
  //--------------------------------------
  /**
   * Get the constructor kind for symbol v. This is one of the types listed in
   * attr.h which impact how the symbol v is parsed on interpreted.
   */
  Attr getAttributeKind(const ExprValue* v) const;
  /**
   * Get the attribute term for symbol v. Along with getAttributeKind, this
   * term impacts how the symbol v is parsed on interpreted.
   */
  Expr getAttributeTerm(const ExprValue* v) const;
  /**
   * If t is the application of a binder, i.e. ((f vl) body) where f is marked
   * :binder, return the list vl of the variables it binds in body. If
   * inclLetBinder is true, this is also the case if f is marked :let-binder,
   * where vl is the list of its bindings. Otherwise, return nullptr.
   */
  const ExprValue* getBinderList(const ExprValue* t, bool inclLetBinder) const;
  /**
   * Get the free variables of t, where the variables of binders (functions
   * marked :binder) are bound in their body. Applications of :let-binder are
   * conservatively treated as not binding anything. The parameters in t, which
   * are never bound, are included. Uses and updates the cache c.
   */
  const std::vector<const ExprValue*>& getFreeVars(const ExprValue* t,
                                                   FreeVarCache& c);
  /**
   * Mark that lam is the macro for name defined by a define-fun in a
   * reference file, see ReferenceDefineFun::MACRO. Unlike other macros,
   * expanding it checks that no variable is captured, see
   * checkMacroCapture.
   */
  void markReferenceMacro(const Expr& lam, const std::string& name);
  /**
   * Return the error if expanding a macro marked by markReferenceMacro
   * captured a variable since the last call to this method, or the empty
   * string otherwise. The caller is responsible for reporting the error.
   */
  std::string takeMacroCaptureError();
  /** make binder list */
  Expr mkBinderList(const ExprValue* ev, const std::vector<Expr>& vs);
  /** */
  Expr mkLetBinderList(const ExprValue* ev, const std::vector<std::pair<Expr, Expr>>& lls);
  /** Get the variable with the given name or nullptr if it does not exist */
  Expr getVar(const std::string& name) const;
  /**
   * Get the bound variable with the given type. This method always returns the
   * same variable for the same name and type.
   */
  Expr getBoundVar(const std::string& name, const Expr& type);
  /** Get the proof rule with the given name or nullptr if it does not exist */
  Expr getProofRule(const std::string& name) const;
  /**
   * Notify assume, called when an assume command is parsed.
   * @param name The name of the assumption.
   * @param proven The formula that it assumes.
   * @param isPush true iff the assumption was from an assume-push command.
   */
  void notifyAssume(const std::string& name, Expr& proven, bool isPush);
  /**
   * Notify step, called when a step command is parsed.
   * This method determines the argument list to a proof rule in a step or
   * step-pop and computes the result of what the step proves. This takes into
   * account whether the rule was marked :premise-list, :conclusion-explicit,
   * or :assumption (for step-pop commands), or whether the plugin can provide
   * the result.
   * Note that result may be a term that is not of type Bool. This check is
   * instead done in the parser.
   * @param name The name of the step.
   * @param rule The proof rule being applied.
   * @param proven The conclusion of the proof rule, if provided.
   * @param premises The provided premises of the proof rule.
   * @param args The provided arguments of the proof rule.
   * @param isPop Whether we were a step-pop.
   * @param result The result proven by the step.
   * @param err If provided, details on errors are printed to this stream.
   * @return true if we successfully computed result. Otherwise, a proof
   * checking error should be thrown.
   */
  bool notifyStep(const std::string& name,
                  Expr& rule,
                  Expr& proven,
                  std::vector<Expr>& premises,
                  std::vector<Expr>& args,
                  bool isPop,
                  Expr& result,
                  std::ostream* err = nullptr);
  /** Did the last checked step prove false at assumption level zero? */
  bool lastStepProvesFalseAtLevelZero() const;
  /** Get the program */
  Expr getProgram(const ExprValue* ev);
  /** */
  size_t getAssumptionLevel() const;
  /** */
  std::vector<Expr> getCurrentAssumptions() const;
  /** Get hash for expression */
  size_t getHash(const ExprValue* ev);
  /**
   * Lookup type, returns the type of e if it has been computed, or nullptr
   * otherwise.
   *
   * @param e The term whose type we want to lookup.
   * @return the type of e if it has been computed already.
   */
  ExprValue* lookupType(const ExprValue* e) const;
  /** Have we already run a reference command? */
  bool hasReference() const;
  /** Mark e as a proof rule with :sorry */
  void markProofRuleSorry(const ExprValue * e);
  /** Does e refer to a proof rule marked :sorry? */
  bool isProofRuleSorry(const ExprValue* e) const;
  //--------------------------------------
  /** Get the type checker */
  TypeChecker& getTypeChecker();
  /** Get options */
  Options& getOptions();
  /** Get stats */
  Stats& getStats();
  /** Set the plugin */
  void setPlugin(Plugin* p);
  /** Get plugin */
  Plugin* getPlugin();

 private:
  /** Common constants */
  Expr d_null;
  Expr d_type;
  Expr d_boolType;
  Expr d_true;
  Expr d_false;
  Expr d_self;
  Expr d_any;
  Expr d_fail;
  Expr d_listType;
  Expr d_listNil;
  Expr d_listCons;
  /** The proof type */
  Expr d_proofType;
  /** Mark that file s was included */
  bool markIncluded(const Filepath& s);
  /** mark deleted */
  void markDeleted(ExprValue* e);
  /**
   * Make (<APPLY> children) based on attribute. Returns the null term if the
   * attribute does not impact how to build the application.
   * @param ai The attribute of the head.
   * @param vchildren The children, including the head term.
   * @param consTerm The computed constructor term correspond to the
   * application.
   * @return The application of vchildren based on ai, or the null term if
   * the default construction should be used to construct the application.
   */
  Expr mkApplyAttr(AppInfo* ai,
                   const std::vector<ExprValue*>& vchildren,
                   const Expr& consTerm);
  /** Make (<APPLY> children), curried. */
  ExprValue* mkApplyInternal(const std::vector<ExprValue*>& children);
  /**
   * Beta-reduce the application of a lambda, children[0], to the remaining
   * children. Returns the null expression if the number of arguments does
   * not match the number of variables of the lambda.
   */
  Expr mkBetaReduceInternal(const std::vector<ExprValue*>& children);
  /**
   * Return the error if beta-reducing children, the application of a macro
   * marked by markReferenceMacro, captures a variable, or the empty string
   * otherwise. A variable is captured if it is free in an argument and bound
   * in the body by a binder in whose scope the corresponding parameter
   * occurs. Applications of :let-binder are conservatively treated as binding
   * every variable in their list of bindings.
   */
  std::string checkMacroCapture(const std::vector<ExprValue*>& children);
  /**
   * Constructs a new expression from k and children, or returns a
   * previous one if the same call to mkExprInternal was made previously.
   */
  ExprValue* mkExprInternal(Kind k, const std::vector<ExprValue*>& children);
  /** Constructs a symbol-like expression with the given kind, name and type. */
  ExprValue* mkSymbolInternal(Kind k,
                              const std::string& name,
                              const Expr& type);
  /** Make literal internal */
  ExprValue* mkLiteralInternal(Literal& l);
  /**
   * Get overload internal. This determines which one of the operators
   * in overloads (if any) should be applied in the Kind::APPLY we are
   * constructing with the given children.
   * @param overloads The candidate operators.
   * @param children The children of the Kind::APPLY we are trying to
   * construct. This includes a head operator.
   * @param retType If non-null, this is required return type of the
   * application.
   * @param retApply If true, we return the application of the
   * appropriate overloaded constructor to children; otherwise we return the
   * overloaded constructor itself.
   * @return If possible, one of the elements of overloads that meets
   * the above requirements. If multiple are possible, we return the
   * first only. If none are possible, we return the null expression.
   */
  Expr getOverloadInternal(const std::vector<Expr>& overloads,
                           const std::vector<Expr>& children,
                           const ExprValue* retType = nullptr,
                           bool retApply = false);
  /** Get the internal data for expression e. */
  AppInfo* getAppInfo(const ExprValue* e);
  const AppInfo* getAppInfo(const ExprValue* e) const;
  /** Bind builtin */
  void bindBuiltin(const std::string& name, Kind k, Attr ac = Attr::NONE);
  /** Bind builtin */
  void bindBuiltin(const std::string& name, Kind k, Attr ac, const Expr& t);
  /** Bind builtin eval */
  void bindBuiltinEval(const std::string& name, Kind k, Attr ac = Attr::NONE);
  //--------------------- parsing state
  /** The symbol table, mapping symbols */
  std::map<std::string, Expr> d_symTable;
  /** The symbols bound by the constructor, which are restored on reset */
  std::map<std::string, Expr> d_builtinSymTable;
  /** Symbol table for proof rules, if using separate table */
  std::map<std::string, Expr> d_ruleSymTable;
  /**
   * The list of declared symbols in the order they were bound.
   */
  std::vector<std::string> d_decls;
  /**
   * The list of declared symbols that were overloaded when they
   * were bound. This is a sublist of d_decls. For example if
   *   d_decls = { "A", "B", "A", "C", "A", "B" }
   * then
   *   d_overloadedDecls = { "A", "A", "B" }.
   */
  std::vector<std::string> d_overloadedDecls;
  /**
   * Maps symbols that are bound to >= 2 terms to the list of all terms bound
   * to that symbol. Each vector in the range of this map has size >=2.
   */
  std::map<std::string, std::vector<Expr>> d_overloads;
  /**
   * Context size, which is the size of d_decls at the time of when each
   * current pushScope was called.
   */
  std::vector<size_t> d_declsSizeCtx;
  /** All free assumptions */
  std::vector<Expr> d_assumptions;
  /** Context size */
  std::vector<size_t> d_assumptionsSizeCtx;
  //--------------------- expression info
  /** Map from expressions to constructor info */
  std::map<const ExprValue*, AppInfo> d_appData;
  /** Map from expressions to hash */
  std::map<const ExprValue*, size_t> d_hashMap;
  /** Mapping expressions to types */
  std::map<const ExprValue*, Expr> d_typeCache;
  /** Hash counter */
  size_t d_hashCounter;
  /** The database of created expressions */
  std::map<Kind, ExprTrie> d_trie;
  //--------------------- literals
  /** Cache for literals */
  std::unordered_map<Rational, Expr, RationalHashFunction> d_litRatMap[2];
  std::unordered_map<String, Expr, StringHashFunction> d_litStrMap;
  std::unordered_map<Integer, Expr, IntegerHashFunction> d_litIntMap;
  std::unordered_map<BitVector, Expr, BitVectorHashFunction> d_litBvMap[2];
  // -------------------- symbols
  /** Cache for symbols */
  // std::map<std::tuple<Kind, std::string, const ExprValue *>, Expr> d_symcMap;
  //--------------------- includes
  /** input file */
  Filepath d_inputFile;
  /** The proof rules marked :sorry */
  std::unordered_set<const ExprValue*> d_pfrSorry;
  /** Cache of files included */
  std::set<Filepath> d_includes;
  /** Have we parsed a reference file to check assumptions? */
  bool d_hasReference;
  /** The reference normalization function, if it exists */
  Expr d_referenceNf;
  /** Reference asserts */
  std::unordered_set<const ExprValue*> d_referenceAsserts;
  /** Reference assert list */
  std::vector<Expr> d_referenceAssertList;
  /** Has the reference file had its query? */
  bool d_referenceHasQuery;
  //--------------------- garbage collection
  /** The current set of expression values to delete */
  std::vector<ExprValue*> d_toDelete;
  /** Are we in garbage collection? */
  bool d_inGarbageCollection;
  /** Whether the last checked step proved false at assumption level zero. */
  bool d_lastStepProvesFalseAtLevelZero;
  /** The macros marked by markReferenceMacro, and their names */
  std::unordered_map<const ExprValue*, std::pair<Expr, std::string>>
      d_refMacros;
  /** The first capture error from expanding a macro in d_refMacros, if any */
  std::string d_macroCaptureError;
  //--------------------- utilities
  /** Options */
  Options& d_opts;
  /** Stats */
  Stats& d_stats;
  /** Type checker */
  TypeChecker d_tc;
  /** Plugin, if using one */
  Plugin* d_plugin;
};

}  // namespace ethos

#endif /* STATE_H */
