module

public import Logos.Parser
import all Logos.Parser
public import $EO_CALC$.Logos
import all $EO_CALC$.Logos

public section


namespace Eo

open SmtEval

/--
The head of an operator of the parser's table (`parserOps`): what the operator
denotes, as data.  A `Logos.Parser.Builder` makes it a term of the
representation it builds; `parserHeadTerm` gives the term of this calculus it
denotes.
-/
inductive ParserHead where
  /-- The builtins of the parser template. -/
  | bool | boolFalse | boolTrue | funType | listCons | listNil
  /-- An operator of the signature, `Term.UOp op`. -/
  | uop (op : UserOp)
$LEAN_PARSER_HEAD_CTORS$  /-- The `i`-th term the signature defines, as a function of its indices (`parserDefn`). -/
  | defn (i : Nat)
deriving Repr, DecidableEq, Inhabited

/--
The terms the signature defines, as functions of their indices: the body of
each `define` a proof may use, and the list constructor and nil of each binder.
-/
def parserDefn : Nat → List Term → Option Term
$LEAN_PARSER_DEFNS$  | _, _ => none

/-- The term a head denotes, given its indices; `none` if it does not take those indices. -/
def parserHeadTerm : ParserHead → List Term → Option Term
  | .bool, [] => some .Bool
  | .boolFalse, [] => some (.Boolean false)
  | .boolTrue, [] => some (.Boolean true)
  | .funType, [] => some .FunType
  | .listCons, [] => some .__eo_List_cons
  | .listNil, [] => some .__eo_List_nil
  | .uop op, [] => some (.UOp op)
$LEAN_PARSER_HEAD_TERMS$  | .defn i, idxs => parserDefn i idxs
  | _, _ => none

private def parserLiteral : Logos.Parser.Literal → Option Term
  | .numeral n => some (.Numeral n)
  | .rational num den => some (.Rational (native_mk_rational num den))
  -- A string literal is its code points, surrogates included, as SMT-LIB's alphabet is.
  | .string codes => some (.String codes)
  | .binary width value => some (.Binary width value)

/-- The operators of the signature, as the parser reads them. -/
def parserOps : List (Logos.Parser.OpDecl ParserHead) := [
  { name := "Bool", arity := .exact 0, head := .bool },
  { name := "false", arity := .exact 0, head := .boolFalse },
  { name := "true", arity := .exact 0, head := .boolTrue },
  { name := "->", arity := .rightAssoc, head := .funType },
  { name := "@list", arity := .rightAssocNil (.fixed .listNil), head := .listCons },
$LEAN_PARSER_OPS$]

/--
The macros introduced by a `define` with parameters in the Eunoia signature.
Eunoia inlines a definition, so it has no counterpart in the calculus itself; a
proof may nevertheless use it, which is why it is recorded here.  The body of
each is an application of the operator of `parserOps` generated for that
definition, indexed by the macro's parameters: indices are how an operator
declaration builds a term out of given arguments.  A `define` without
parameters needs no macro and is a nullary operator of `parserOps` instead.
-/
def parserMacros : List (String × Logos.Parser.Macro) := [
$LEAN_PARSER_MACROS$]

/-- The proof rules of the calculus, by their name in the Eunoia signature. -/
private def parserRules : List (String × CRule) := [
$LEAN_PARSER_RULES$]

private def parserRuleMap : Std.HashMap String CRule := .ofList parserRules

private def parserRule (name : String) : Option CRule := parserRuleMap[name]?

/-!
## Building terms

The parser builds the terms of this calculus with their types (`ParserTerm`),
each computed at most once, from the types of the parts of a term
(`Logos.Parser.Typed`).
-/

/-- A term of the calculus as the parser builds it, with its type. -/
abbrev ParserTerm := Logos.Parser.Typed Term

/--
The types of the lists of variables that binders take, whose value typing
inspects (`Logos.Parser.Typing.inspects`).
-/
private def parserListTypes : List Term :=
  ((parserOps.filterMap (·.binder)).filterMap fun b =>
    (parserHeadTerm b.nil []).map __eo_typeof).eraseDups

/--
How terms are typed.  An argument is replaced by a constant of its type in the
skeleton of an application unless it is a type or a variable list, whose value
typing inspects; `scripts/check-parser-tables.py` checks that CPC's typing
inspects no others.
-/
def parserTyping : Logos.Parser.Typing Term where
  typeOf := __eo_typeof
  apply := .Apply
  inspects ty := ty == .Type || parserListTypes.contains ty
  placeholder := .UConst 0

/-- A term built as it is, typed at most once. -/
def ParserTerm.ofTerm (t : Term) : ParserTerm := Logos.Parser.Typed.ofTerm parserTyping t

/-- How the parser builds the terms of this calculus. -/
def parserBuilder : Logos.Parser.Builder Id ParserHead ParserTerm where
  head h idxs := (parserHeadTerm h (idxs.map (·.value))).map ParserTerm.ofTerm
  nil op seed := ParserTerm.ofTerm (__eo_nil op.value (match seed with
    | some seed => seed.type.get
    | none => .Type))
  app f args := args.foldl (Logos.Parser.Typed.app parserTyping) f
  literal l := (parserLiteral l).map ParserTerm.ofTerm
  type := ParserTerm.ofTerm .Type
  isType t := t.value == .Type
  usort i := ParserTerm.ofTerm (.USort i)
  uconst _ i ty := ParserTerm.ofTerm (.UConst i ty.value)
$LEAN_PARSER_BUILDER_VAR$
/--
The nil a list of the operator `op` ends in, whose first element is `seed`
(`Logos.Parser.Arity.rightAssocNil`), as the parser builds it.
-/
def parserNil (nil : Logos.Parser.Nil ParserHead) (op : Term) (seed : Option Term) : Option Term :=
  match nil with
  | .typed => some (__eo_nil op (match seed with
    | some seed => __eo_typeof seed
    | none => .Type))
  | .fixed h => parserHeadTerm h []

/--
The list of `ts` that the operator `conn` builds, as the parser builds the
argument of an `:arg-list` operator or the steps of a chainable one.
-/
def parserGather (conn : ParserHead) (ts : List Term) : Option Term :=
  (Id.run (parserBuilder.gather conn (ts.map .ofTerm))).map (·.value)

/-!
The datatype terms of the calculus, as Logos.Parser views them.  Each
`parser*View` function and its `parser*Build` counterpart must stay exact
inverses, e.g. `(parserTermBuild (parserTermView t)).value = t.value`, so a
change to one side must be made to the other.
-/

-- $begin datatypes
private def parserConsView : DatatypeCons → List ParserTerm
  | .unit => []
  | .cons t c => ParserTerm.ofTerm t :: parserConsView c

private def parserDatatypeView : Datatype → List (List ParserTerm)
  | .null => []
  | .sum c d => parserConsView c :: parserDatatypeView d

private def parserDeclView : DatatypeDecl → Logos.Parser.DatatypeBlock ParserTerm native_String
  | .nil => []
  | .cons s d dd => (s, parserDatatypeView d) :: parserDeclView dd

private def parserConsBuild : List ParserTerm → DatatypeCons
  | [] => .unit
  | t :: c => .cons t.value (parserConsBuild c)

private def parserDatatypeBuild : List (List ParserTerm) → Datatype
  | [] => .null
  | c :: d => .sum (parserConsBuild c) (parserDatatypeBuild d)

private def parserDeclBuild : Logos.Parser.DatatypeBlock ParserTerm native_String → DatatypeDecl
  | [] => .nil
  | (s, d) :: dd => .cons s (parserDatatypeBuild d) (parserDeclBuild dd)
-- $end datatypes

private def parserTermView (t : ParserTerm) :
    Logos.Parser.DatatypeTermView Id ParserTerm native_String :=
  match t.value with
  | .Apply f a => .apply (.ofTerm f) (.ofTerm a)
  -- $begin datatypes
  | .DatatypeTypeRef p => .ref p
  | .DatatypeType s dd => .datatype s (parserDeclView dd)
  | .DtcAppType t u => .constructorType (.ofTerm t) (.ofTerm u)
  | .DtCons s dd i => .constructor s (parserDeclView dd) i
  | .DtSel s dd i j => .selector s (parserDeclView dd) i j
  -- $end datatypes
$LEAN_PARSER_INDEXED_VIEW$
  | _ => .atom t

private def parserTermBuild :
    Logos.Parser.DatatypeTermView Id ParserTerm native_String → ParserTerm
  | .apply f a => .ofTerm (.Apply f.value a.value)
  -- $begin datatypes
  | .ref p => .ofTerm (.DatatypeTypeRef p)
  | .datatype s dd => .ofTerm (.DatatypeType s (parserDeclBuild dd))
  | .constructorType t u => .ofTerm (.DtcAppType t.value u.value)
  | .constructor s dd i => .ofTerm (.DtCons s (parserDeclBuild dd) i)
  | .selector s dd i j => .ofTerm (.DtSel s (parserDeclBuild dd) i j)
  -- $else datatypes
  -- The calculus has no datatypes, so what a proof that declares one builds is
  -- no term of it, and the checker accepts nothing about what is none.
  | .ref _ | .datatype _ _ | .constructorType _ _ | .constructor _ _ _
  | .selector _ _ _ _ => .ofTerm .Stuck
  -- $end datatypes
  | .indexed rebuild index => rebuild index
  | .atom t => t

def parserDatatypeTerms : Logos.Parser.DatatypeTerms Id ParserTerm where
  Name := native_String
  nameBEq := inferInstance
  name := native_string_lit
  view := parserTermView
  build := parserTermBuild
  typeOf t := .ofTerm t.type.get
  stuck := .ofTerm .Stuck

/-- The proof commands of the calculus. -/
def parserCommands : Logos.Parser.Commands ParserTerm CRule CCmd CCmdList where
  rule := parserRule
  assumePush t := .assume_push t.value
  step rule args premises :=
    .step rule (args.foldr (fun t rest => .cons t.value rest) .nil)
      (premises.foldr (fun i rest => .cons (Int.ofNat i) rest) .nil)
  stepPop rule args premises :=
    .step_pop rule (args.foldr (fun t rest => .cons t.value rest) .nil)
      (premises.foldr (fun i rest => .cons (Int.ofNat i) rest) .nil)
  checkProven := some fun t => .check_proven t.value
  cmdList := (·.foldr .cons .nil)

def parserConfig : Logos.Parser.Config Id ParserHead ParserTerm CRule CCmd CCmdList where
  ops := parserOps
  macros := parserMacros
  builder := parserBuilder
  commands := parserCommands
  datatypeTerms := some parserDatatypeTerms

def parseProof (proof : String) : Except String (List Term × CCmdList) :=
  match Id.run (Logos.Parser.parseProof parserConfig proof).run with
  | .ok (assums, cmds) => .ok (assums.map (·.value), cmds)
  | .error e => .error e

/--
Parse a proof against a reference input (`Logos.Parser.parseProofWithReference`).
Returns the reference's assertions, the proof's assumptions and its commands.
-/
def parseProofWithReference (reference : List Logos.Sexp) (proof : String) :
    Except String (List Term × List Term × CCmdList) :=
  match Id.run (Logos.Parser.parseProofWithReference parserConfig reference proof).run with
  | .ok (refs, assums, cmds) => .ok (refs.map (·.value), assums.map (·.value), cmds)
  | .error e => .error e

end Eo
