#!/usr/bin/env python3
"""Compiles the selected semantics configurations into the
signatures written directly in the deep embedding, i.e.

  semantics/smt.eos  ->  tools/eoc/out/smt_defs.eo
                      what each SMT-LIB symbol means to the model
  test/semantics.eos  ->  tools/eoc/out/user_defs.eo
                      how each symbol of the input transforms into the
                      SMT-LIB one

It also compiles the native layers, including the definitions of the selected
semantics, and the aggregates of the deep embedding,
plugins/model_smt/model_smt.eos, which is written into the head of each of the
two files above and says how the stage that reads them is to take them apart.

Each set has a central file, the one named above, which declares the shape of
what the set compiles to -- its aggregates, its constructor and its shapes, see
sem_decl.py -- and then says what it compiles to and which files it is made of.
Nothing else is read while a set is compiled, so a form belongs to one
signature by the set it stands in and by nothing else.

What is left here is the reading of s-expressions, the four levels and the
naming conventions of the embedding; everything about what a set compiles to is
said by the set. The language the sets are written in is documented in full in
eunoia's tools/sapheneia/docs/eos.md.

  usage: sem_compile.py [--out-dir DIR] [--check] [--semantics CONFIG]
                        [--smt-semantics CONFIG] [CONFIG...]

The eoc pipeline runs this before the model-smt stage, see
compile_signatures in tools/eoc/driver.py, so the generated files are current
whenever that stage reads them. A file is written only when its text changes,
so a run with nothing to do leaves the tree alone.

With --check nothing is written: the ordering constraint of a definitions
file is checked instead, see check_order, and each generated file is compared
with what compiling would write, which is what says whether it is current.
"""

import argparse
import collections
import itertools
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import report  # noqa: E402
import sem_features  # noqa: E402
import sem_target  # noqa: E402
from sem_lang import (CASE_OF, applied, counts, declared_type,  # noqa: E402
                      defined_names, die, excluded_features, excludes,
                      given_cases, lean_clauses,
                      program_signatures, read_config, read_macros, read_text,
                      read_vocabulary, rule_args, smt_type, write_text)

# The project directory of the compiler, tools/eoc: the semantics it ships
# and the files a run writes are its, not this file's directory.
EOC = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOT = os.path.dirname(os.path.dirname(EOC))
SEM = os.path.join(EOC, 'semantics')

# Where the two signatures the model-smt stage reads are written. Neither is
# said by a configuration: the SMT-LIB one is the target of the compilation and
# so is fixed, and the stage reads one signature of the input whichever input a
# run compiles, so there is one file for that too.
OUT = os.path.join(EOC, 'out')
SMT_TARGET = os.path.join(OUT, 'smt_defs.eo')
INPUT_TARGET = os.path.join(OUT, 'user_defs.eo')
# Where what a set says the generated Lean is to be told is written. The
# lean-meta stage reads the first for itself, since the programs of the deep
# embedding are compiled through whichever the input is, and is given the
# second with --lean-config.
SMT_LEAN_TARGET = os.path.join(OUT, 'smt_termination.lean')
INPUT_LEAN_TARGET = os.path.join(OUT, 'user_termination.lean')
# What a set says to the *desugar* stage, which is a stage earlier than the one
# the two files above are read by. Only a signature of an input says anything
# to it, so only an input set writes one; see Config.desugar_target and
# plugins/desugar/desugar.eos.
INPUT_DESUGAR_TARGET = os.path.join(OUT, 'user_desugar.eo')
# The shipped target and the small input fixture used by plugin regressions.
# Full CPC semantics are supplied by Logos: install/defs/Cpc.eos for the input,
# with install/defs/smt.eos named by --smt-semantics in place of the first.
CONFIGS = (os.path.join(SEM, 'smt.eos'),
           os.path.join(EOC, 'test', 'semantics.eos'))

# The sets the tool ships with, each with its role: whether it is the SMT-LIB
# signature, which is the target of the compilation, rather than the signature
# of an input. The two compile to different things, so a run has to know which
# a set is before it reads a line, and the role is what says so: for these two
# it is fixed here, and for any other set it is said by the option that names
# it, --smt-semantics for a target and --semantics for an input -- never by
# what a file is called.
SHIPPED = ((CONFIGS[0], True), (CONFIGS[1], False))

# The natives of the embedding: what a signature written in it may call that no
# compiler writes, and what each argument of one is. The desugar layer carries a
# declaration of each, which is what says one exists and what it takes; that
# declaration is written from this set rather than by hand, see render_natives.
# What a native *does* is said by a backend, in a native layer of its own, see
# LAYERS; the two are apart because a backend may implement a native the
# embedding does not have, and the embedding may have one a backend gets from
# its own language.
NATIVES_CONFIG = os.path.join(ROOT, 'plugins', 'desugar', 'natives.eos')
NATIVE_DEFS_TARGET = os.path.join(OUT, 'native_defs.eo')
# The same natives written as Eunoia, which is the native layer of the eo-meta
# backend: a signature desugared and then written back this way is stated over
# the primitives that set names and no others. A native it does not name keeps
# the body every other backend gives it, which no Eunoia evaluates.
EO_CONFIG = os.path.join(ROOT, 'plugins', 'eo_meta', 'eo.eos')
EO_DEFS_TARGET = os.path.join(OUT, 'native_eo_defs.eo')

# The aggregates of the deep embedding: which programs a symbol contributes a
# case to, and where the model-smt stage writes them. It is one set and a fixed
# one -- the shape of what is written is not something a run may name another
# of -- so it stands in the plugin that reads what it compiles to, as a native
# layer does, and is read whatever a run compiles. What it compiles to is no
# file of its own: it is written into the head of each generated signature,
# which is the file it is about.
AGGREGATE_CONFIG = os.path.join(ROOT, 'plugins', 'model_smt', 'model_smt.eos')
# The same, for the desugar stage. An aggregate declared here is written out as
# one program per symbol into the file above rather than being spliced into a
# template of the model, which is what makes it a stage-5 obligation rather
# than a stage-6 one; see plugins/desugar/desugar.eos.
DESUGAR_CONFIG = os.path.join(ROOT, 'plugins', 'desugar', 'desugar.eos')
# The template of that stage, which is where the markers an entry names have
# to be for the cases to reach the generated file.
AGGREGATE_TEMPLATE = os.path.join(ROOT, 'plugins', 'model_smt', 'model_smt.eo')
DESUGAR_TEMPLATE = os.path.join(ROOT, 'plugins', 'desugar', 'eo_desugar.eo')

# The layers start with the built-in primitives. The selected semantics
# contribute named definitions over those primitives for this run.
NATIVE_CONFIG = os.path.join(ROOT, 'plugins', 'lean_meta', 'lean.eos')
NATIVE_TARGET = os.path.join(OUT, 'lean_native.lean')
VC_CONFIG = os.path.join(ROOT, 'plugins', 'smt_meta', 'smt-vc.eos')
VC_TARGET = os.path.join(OUT, 'smt_vc_native.smt2')

# Where the vocabulary of the embedding is defined. A file of the configuration
# names a native in quotes and a type of the embedding without its $smt_, and
# the compiler puts the name back, so this is what says one exists, what it
# takes, and what each of its places is of.
VOCAB_FILES = (os.path.join(ROOT, 'plugins', 'desugar', 'native_embed.eo'),
               os.path.join(ROOT, 'plugins', 'desugar', 'eo_desugar.eo'),
               os.path.join(ROOT, 'plugins', 'desugar', 'eo_desugar_native.eo'),
               os.path.join(ROOT, 'plugins', 'model_smt', 'model_smt.eo'))

# Where the constructors of the embedding are declared together with the macros
# that apply them. A file of the configuration writes the macro, so this is
# what lets writing the constructor instead be answered with the name to use.
MACRO_FILES = (os.path.join(ROOT, 'plugins', 'model_smt', 'model_smt.eo'),)

GENERATED = """\
; GENERATED FILE -- do not edit.
;
; Compiled from %s by tools/eoc/compiler/sem_compile.py,
; which is where a symbol is to be changed or added. The eoc pipeline runs it
; before the model-smt stage, so this file is current whenever that stage reads
; it; to run it by hand:
;
;   python3 tools/eoc/compiler/sem_compile.py            to write this file
;   python3 tools/eoc/compiler/sem_compile.py --check    to say whether it is current
;
"""


DESUGAR_GENERATED = """\
; GENERATED FILE -- do not edit.
;
; Compiled from %s by tools/eoc/compiler/sem_compile.py.
;
; What a signature of an input says to the *desugar* stage: for each n-ary
; symbol whose nil depends on the type of what it terminates, the predicate
; that says whether a term is that nil. The stage cannot write one -- it may
; not call eo::typeof -- and asks for the program of a symbol by name, so each
; stands here as a program of its own. See plugins/desugar/desugar.eos.
;
; The stage reads this where the `(include "user_desugar.eo")` of
; plugins/desugar/eo_desugar.eo names it, which the driver answers with this
; file: after the signature's own declarations, and ahead of the cases that
; call these.
;
"""


LEAN_GENERATED = """\
-- GENERATED FILE -- do not edit.
--
-- Compiled from %s by tools/eoc/compiler/sem_compile.py,
-- which is where a clause is to be changed or added: it is what a method of
-- that set says under :lean. The eoc pipeline runs the compiler before the
-- lean-meta stage, so this file is current whenever that stage reads it.
--
-- Lean has to be told why a recursive definition terminates whenever it cannot
-- see this for itself, and no measure a compiler could guess would do for the
-- programs below. So the clause is said as the Lean text it is, and the
-- lean-meta plugin appends it verbatim to the definition of the program named,
-- see LeanMetaReduce::readTerminationClauses.
--
-- A block runs from a line naming one or more programs, written `-- $name ...`,
-- to the next comment line. Naming several programs in one block gives them
-- all the same clause; prose may be written between blocks, since a clause is
-- Lean text and holds no comment of its own.
--
-- A line `-- ordered Name` says instead that values are ordered over the
-- datatype of the embedding Name, so the lean-meta plugin writes it an
-- ordering key. It is what the declare-embed-datatype entry of that datatype
-- says under :ordered, and it comes out in the file of the deep embedding
-- only.
--
-- A clause may not name the native layer. It is appended to a generated
-- definition rather than written into a resource, so it is not one of the
-- blocks that layer is trimmed by and a name it gave would keep nothing
-- alive. Every native type abbreviates a Lean type, which is what a clause
-- writes instead. See LeanMetaReduce::useNative.
--
%s"""

# What each of the two Lean files is for, which is what the set it comes from
# is: the programs of the deep embedding are compiled through whichever the
# input is, so the stage reads that file for itself and is given the other.
# Written as it is to be read, since text a run wraps for itself is text a run
# could wrap differently. Keyed by whether the set is the target.
LEAN_WHICH = {
    True: """\
-- This file is for the programs of the deep embedding, which every input is
-- compiled through. A program of an input signature is named in a file of its
-- own, which the compiler is given with --lean-config.""",
    False: """\
-- This file is for the programs of one input signature, and is what
-- --lean-config names. The programs of the deep embedding are in
-- tools/eoc/out/smt_termination.lean.""",
}


def render_lean(config):
  """What a set says the generated Lean is to be told, as the file the
  lean-meta stage reads.

  Methods that stand together and say the same thing come out under one
  heading, which is what naming several programs in one is for: the four
  helpers regular expression inclusion descends through share a measure.
  """
  out = [LEAN_GENERATED % (named(config.path), LEAN_WHICH[config.is_target])]
  blocks = []
  for name, doc, text in config.clauses:
    if blocks and not doc and blocks[-1][1] == text:
      blocks[-1][0].append(name)
    else:
      blocks.append(([name], text, doc))
  for names, text, doc in blocks:
    if doc:
      out.append('\n'.join(('-- ' + d).rstrip() for d in doc))
    out.append('-- %s\n%s' % (' '.join(names), text))
  # The datatypes of the embedding are the target's, so it is the file of the
  # target that says which of them are ordered.
  if config.is_target:
    for dt in read_embed_datatypes().values():
      if dt.ordered:
        out.append('-- ordered %s' % dt.name)
  # A blank line between blocks, which is what ends one for the stage that
  # reads them and what a paragraph of prose stands apart by.
  return '\n\n'.join(out) + '\n'


def summary(config):
  """How much of each thing a set holds, in the words of its kinds."""
  c = config.counts
  # The kinds a set holds, in the order its shape gives them, and last the
  # programs, which are what a set holds beside its entities.
  nouns = [shape.noun + 's' for shape in config.decls.shapes] + ['programs']
  kinds = ['%d %s' % (c[k], k if c[k] != 1 else k[:-1])
           for k in nouns if c[k]]
  said = ['%d %s' % (c[k], w) for k, w in (('keep', 'kept'),
                                           ('exclude', 'left out'),
                                           ('args', 'with argument kinds'),
                                           ('lean', 'annotated')) if c[k]]
  return ', '.join(kinds) + ('; ' + ', '.join(said) if said else '')


def named(path):
  """A path as a generated file names one, i.e. from the root and with the one
  separator, whatever the machine underneath spells one with."""
  return os.path.relpath(path, ROOT).replace(os.sep, '/')


def header(config):
  """What the generated file says for itself: how it came about, and then what
  the central file of its set says about the set."""
  rel = named(config.path)
  return GENERATED % rel + ''.join(l + '\n' for l in config.doc)


class Ctx:
  """What one configuration set knows while its blocks are rendered.

  A symbol never says which helper it reaches for: the compiler notes what a
  block came to name and then checks that some file of the same set writes it
  out, which is what keeps the two halves from leaning on each other silently.
  """

  def __init__(self, blocks, what, vocab, macros, decls):
    self.written = defined_names(blocks)
    # The programs an entry may give a case, and the cases given, see
    # Symbol._given.
    self.signatures = program_signatures(blocks, decls)
    self.given = given_cases(blocks, self.signatures)
    self.what = what
    self.vocab = vocab
    self.macros = macros
    self.decls = decls
    # Whether a name in quotes the embedding does not have is an operator of
    # the value layer or a misspelling, which is read off whether the set has a
    # value layer at all. See Decls.raw_operators.
    self.raw_operators = decls.raw_operators
    self.missing = []

  def given_params(self, name):
    """What the cases that entries give a program bind."""
    return [declared_type(p, entry, self)
            for entry, binders in self.given.get(name, ())
            for p in binders.items]

  def need(self, name, who, why='names'):
    if name not in self.written:
      self.missing.append('%s: %s %s, which no file of %s writes out'
                          % (who, why, name, self.what))

  def check(self):
    if self.missing:
      die('\n            '.join(self.missing))


class Config:
  """One set: the file it stands in, the role it was given, and the shape of
  what it writes."""

  def __init__(self, path, decls, files, doc, is_target):
    self.path = path
    self.decls = decls          # the shape of what it writes
    self.files = files          # the file it stands in
    self.doc = doc              # what the central file says about the set
    # Whether the set is the SMT-LIB signature, which is the target of the
    # compilation, rather than the signature of an input. This is the role the
    # run gave the set, see SHIPPED.
    self.is_target = is_target
    # What compiling it came to beside its blocks: what its methods say the
    # generated Lean is to be told, what the compilation has no place for, and
    # how much of each thing it holds.
    self.clauses = []
    self.excludes = []
    # What its proof rules ask of their arguments, see rule_args.
    self.rule_args = []
    self.counts = {}
    # The blocks it writes for the desugar stage, which are rendered beside the
    # ones above and kept here because they go to a file of their own; see
    # desugar_target and compile_config.
    self.desugar_blocks = []

  @property
  def name(self):
    return name_of(self.path)

  @property
  def target(self):
    """The signature in the deep embedding it compiles to.

    Where a set compiles to is said by its role and by nothing else, so the
    file has one name whatever the set is called and wherever it stands: a run
    compiles one set of each role, and the stages read the two files those
    wrote. Nothing checks them in; what is kept is the configuration.
    """
    return SMT_TARGET if self.is_target else INPUT_TARGET

  @property
  def lean_target(self):
    """Where what its methods say the generated Lean is to be told is written,
    on the same terms."""
    return SMT_LEAN_TARGET if self.is_target else INPUT_LEAN_TARGET

  @property
  def desugar_target(self):
    """Where what it says to the desugar stage is written, or None where it
    says nothing to it.

    Only a signature of an input does: what the stage wants is the nil
    predicate of an n-ary symbol *of the input*, and the symbols of the target
    are the embedding's own. So the target set writes no such file rather than
    writing an empty one.
    """
    return None if self.is_target else INPUT_DESUGAR_TARGET


def same_file(a, b):
  """Whether two paths name one file, which neither has to exist to answer:
  a set is compared with the ones the tool ships with before anything is
  written."""
  return os.path.realpath(a) == os.path.realpath(b)


def name_of(path):
  """The set a file is of, which is what it is called."""
  return os.path.splitext(os.path.basename(path))[0]


def role_of(path):
  """The role of a set the tool ships with, or None for any other.

  Which shape a set compiles to is said by the role a run gives it, never by
  what its file is called: for the shipped sets the role is fixed, see
  SHIPPED, and any other is given one by the option that names it.
  """
  for c, is_target in SHIPPED:
    if same_file(path, c):
      return is_target
  return None


# -----------------------------------------------------------------------------
# The natives of the embedding
# -----------------------------------------------------------------------------

NATIVES_GENERATED = """\
; GENERATED FILE -- do not edit.
;
; The natives of the embedding, compiled from %s by
; tools/eoc/compiler/sem_compile.py, which is where one is to be changed or
; added. Each is a name a signature written in the embedding may call, declared
; as the operator it forwards to; what one *does* is said by a backend, see
; plugins/lean_meta/lean.eos and plugins/smt_meta/smt-vc.eos.
;
; The desugar stage puts this file where the `(include "native_defs.eo")` of
; plugins/desugar/native_embed.eo stands, see Pipeline.desugar in
; tools/eoc/driver.py.
;
"""


def read_natives(path=NATIVES_CONFIG):
  """Read the natives set, in the order it gives its entries.

  The set declares the primitive types of the embedding and then the natives
  written over them, so what comes back is the two in that order: the types
  have to be declared before the natives that name them, both in the file and
  in what it compiles to.

  The type of each argument is named the way a type is named everywhere in the
  configuration, i.e. a native in quotes, and is checked against the types this
  set declares. Nothing else is a type a native may be of: a native is written
  over the embedding's own primitives and none of them over a native.
  """
  types, natives = [], []
  for b in read_config([path], sem_target.NATIVE_DECL_SET):
    for e in b.entries():
      if e.decls is sem_target.NATIVE_TYPE_DECLS:
        types.append(e)
      else:
        natives.append(e)
  declared = {t.name: native_type_name(t) for t in types}
  out = []
  for e in natives:
    what = 'natives: ' + e.name
    argtypes = []
    for v, node in zip(e.params, e.types):
      if node is None:
        die('%s: %s says the type it is of, written the way a type is, '
            'e.g. (%s "<numeral>")' % (what, v, v))
      if node.kind == 'sym' and not node.val.startswith('<'):
        # A name that is not in angle brackets is a type variable, and a native
        # written over one is of every type at once. Only a native the backends
        # implement polymorphically may say it, since what stands here is what
        # their implementation is declared as.
        argtypes.append(node.val)
        continue
      if node.kind != 'sym':
        die('%s: %s says the type it is of: a primitive of the embedding in '
            'angle brackets, e.g. (%s <numeral>), or a bare name for a '
            'variable' % (what, v, v))
      if node.val not in declared:
        die('%s: there is no type called %s; the set declares %s'
            % (what, node.val, ', '.join(sorted(declared))))
      argtypes.append('$native_' + declared[node.val])
    out.append((e, argtypes))
  return types, out


def read_eo_impls(path=EO_CONFIG):
  """What each native is, said as Eunoia, keyed by the native it is of."""
  out = {}
  for b in read_config([path], sem_target.NATIVE_SET):
    for e in b.entries():
      if not e.has('eo-impl'):
        die('%s: %s says what it is under :eo-impl' % (named(path), e.name))
      out[e.name] = e.get('eo-impl').val
  return out


def escape_eo(text):
  """A string of a set, written as the signature language writes one.

  The two languages escape a quote differently -- a set writes `\\"`, since a
  set holds the Lean an implementation is written as, and Eunoia writes `""`,
  as SMT-LIB does -- so what a set says has to be re-escaped where it is
  written out. Nothing else differs, and an operator that holds no quote is
  itself either way, which is all but the ones that forward to a string.
  """
  return text.replace('"', '""')


def render_native_types(types):
  """The primitive types of the embedding, as the file a stage reads.

  A type is a name of the embedding standing for a name of the target, which
  is what :op says: `<numeral>` is what a configuration calls it and `Int` is
  what a backend implements. The two are apart because neither follows the
  other -- `<nat>` and `<char>` name no SMT-LIB sort, and `Int` names one that
  is not what the embedding means by it, since a width and an identifier are
  of it as much as a numeral is.

  Only a configuration is written in the first of the two names. What the
  macro is called in Eunoia is the second, since that is also what the
  generated encodings carry: the backend reads the name off the string this
  writes rather than off the symbol, see getEmbedName in
  plugins/lean_meta/lean_meta_reduce.cpp, and a macro called something else
  than the name it stands for would be one name too many.
  """
  out = []
  for e in types:
    doc = '\n'.join(e.doc) + '\n' if e.doc else ''
    out.append('%s(define $native_%s () ($native_type_0 "%s"))'
               % (doc, native_type_name(e), escape_eo(native_type_name(e))))
  return out


def native_type_name(e):
  """What a native type is called outside the configuration, i.e. the name
  :op gives it, which is the Eunoia macro's name and the backend's both."""
  return e.get('op').val if e.has('op') else e.name


def render_native_body(node, spellings, what):
  """What :is says, as the Eunoia it stands for.

  A body is written in the vocabulary every body of the configuration is
  written in: a native in quotes and everything else as itself, which here is
  a parameter of the native being defined. So `("zplus" x1 ("zneg" x2))`
  is what the embedding writes ($native_zplus x1 ($native_zneg x2)).
  """
  if node.kind == 'str':
    return '$native_' + spellings.get(node.val, node.val)
  if node.kind in ('sym', 'int'):
    return node.raw
  if node.kind != 'list' or not node.items:
    die('%s: what :is says is a name, a native in quotes, or an application '
        'of one; got %s' % (what, node.raw))
  return '(%s)' % ' '.join(
      render_native_body(i, spellings, what) for i in node.items)


def render_natives(natives, types=(), impls=None):
  """The natives as the file a stage reads.

  A native is declared as the operator it forwards to, which is its own name
  unless :op says another: the embedding names the numeral zero $native_z_zero
  and forwards it as "0". Where `impls` gives one a body of its own, that body
  stands there instead, which is what the eo-meta backend is: the same
  declarations, written as Eunoia.
  """
  out = [(EO_GENERATED if impls is not None else NATIVES_GENERATED)
         % named(EO_CONFIG if impls is not None else NATIVES_CONFIG)]
  out.extend(render_native_types(types))
  spellings = {t.name: native_type_name(t) for t in types}
  for e, argtypes in natives:
    name = '$native_' + e.name
    op = e.get('op').val if e.has('op') else e.name
    doc = '\n'.join(e.doc) + '\n' if e.doc else ''
    # A type variable is written before the arguments and worked out from
    # them, which is what :implicit says, so the variables come first and each
    # once. See read_natives for what makes one.
    vs, seen = [], set()
    for t in argtypes:
      if not t.startswith('$') and t not in seen:
        seen.add(t)
        vs.append('(%s Type :implicit)' % t)
    ps = ' '.join(vs + ['(%s %s)' % (v, t)
                        for v, t in zip(e.params, argtypes)])
    body = ((impls or {}).get(e.name)
            or (render_native_body(e.get('is'), spellings,
                                   'natives: ' + e.name) if e.has('is') else None)
            or '($native_apply_%d "%s"%s)' % (
                len(argtypes), escape_eo(op), ''.join(' ' + v for v in e.params)))
    if not argtypes:
      out.append('%s(define %s () %s)' % (doc, name, body))
    else:
      out.append('%s(define %s (%s)\n  %s)' % (doc, name, ps, body))
  return '\n\n'.join(out) + '\n'


# -----------------------------------------------------------------------------
# The aggregates of the embedding
# -----------------------------------------------------------------------------

AGGREGATE_MANIFEST = """\
; What each name below is, and where the model-smt stage is to put it. The
; case a symbol says of an aggregate is written under <case>, and the stage
; writes those cases at <into>, which is a marker of its template.
; A $eoc-helper line names the programs
; written over values that the cases of an aggregate hand their work to,
; together with where they are declared ahead of it.
;
; Compiled from plugins/model_smt/model_smt.eos, which is where an aggregate
; is to be changed or added. See DefsFile::read.
;
"""


# What a block of a signature says to a stage rather than to the model, which
# the head of the generated file is what carries: the compiler knows both, and
# a stage that had to read them out of the blocks would be taking the file
# apart a second way. See Pipeline.defs_head in tools/eoc/driver.py.
#
# The parameters a program of a block declares, and a name in head position.
# What is left when the second has the first taken out of it is what the block
# names, which over-approximates the symbols of the input it depends on: a name
# that is of no symbol has no definition to keep alive and is discarded by the
# stage, see resolveDependencies in plugins/trim_defs/trim_defs.cpp.
DEPENDS_PARAMS = re.compile(r'\(\((?:[^()]|\([^()]*\))*\)\)')
DEPENDS_HEAD = re.compile(r'\(([A-Za-z@_][^\s()]*)')
# A directive the block gives to a stage, which says nothing about the model
# and so names nothing.
DEPENDS_DIRECTIVE = re.compile(r'\(echo\s+"[^"]*"\)')


def depends(sym, text):
  """The symbols of the input one block names.

  A block may name a symbol of the input, as the transformation of
  @quantifiers_skolemize names forall in the pattern it matches. Trimming the
  input to one proof rule has to keep such a symbol, or the case the model-smt
  stage emits for the block would name something the trimmed signature no
  longer declares.

  One is a name in head position that no program of the block binds and that is
  neither of the embedding, which is written with a leading dollar, nor of
  Eunoia, which is written eo::.
  """
  body = DEPENDS_DIRECTIVE.sub('', text)
  body = re.sub(r';[^\n]*', '', body)
  bound = {sym, 'program', 'define', 'declare-const',
           'declare-parameterized-const'}
  for params in DEPENDS_PARAMS.findall(body):
    bound.update(DEPENDS_HEAD.findall(params))
  heads = set(DEPENDS_HEAD.findall(body))
  return sorted(h for h in heads - bound if not h.startswith('eo::'))


def head_lines(config, blocks):
  """What the head of a generated signature says to the stages beside the
  aggregates: what the compilation has no place for, and what each block names
  of the input.

  A set says the first on the entity itself -- a symbol, a method or a proof
  rule that says :exclude -- so it is taken from there rather than read back
  out of what was written for it. The second is of a signature of an input
  alone: the symbols of the target are the embedding's own and are trimmed by
  nothing.

  Every block a set writes is asked, the ones that go to the desugar stage as
  much as the ones that stay here: a nil predicate names the nil it is about,
  as the one for str.++ names seq.empty, and the desugar stage splices the
  block of a symbol the trimmed signature declares, see inline_called_blocks in
  tools/eoc/driver.py. Its head is the only place the trimming is told, so what
  the two files say has to be said in the one head; a block that goes elsewhere
  would otherwise be spliced into a signature that no longer declares what it
  names.
  """
  out = []
  # A feature is left out of everything the run compiles whichever set said
  # so, so each file says it.
  for name in sem_features.excluded():
    out.append('; $eoc-exclude feature %s' % name)
  for name, kind in config.excludes:
    out.append('; $eoc-exclude %s %s' % (kind, name))
  # What a proof rule asks of its arguments, which is said to the eoc driver
  # rather than to a stage: it is compiled into the translation side
  # conditions, which stand after the checker, see translation_checks in
  # tools/eoc/driver.py.
  for name, kinds in config.rule_args:
    out.append('; $eoc-rule-args %s %s' % (name, ' '.join(kinds)))
  # The programs the natives name in their own text, e.g. the lookup in a map,
  # which the driver has the trimming keep, see Pipeline.lean_deps.
  called = {n for names in native_names().values() for n in names
            if n.startswith('$smtx_')}
  out.append('; $eoc-native-calls %s' % ' '.join(sorted(called)))
  if not config.is_target:
    for sym, text in list(blocks) + config.desugar_blocks:
      named = depends(sym, text)
      if named:
        out.append('; $eoc-depends %s %s' % (sym, ' '.join(named)))
  return out


EO_GENERATED = """\
; GENERATED FILE -- do not edit.
;
; The natives of the embedding written as Eunoia, compiled from %s
; by tools/eoc/compiler/sem_compile.py. This is the native layer of the eo-meta
; backend: a signature desugared with this in place of native_defs.eo is
; stated over the Eunoia primitives that set names and no others, which is a
; smaller proof language than the one that went in.
;
; A native that set does not name keeps the body it has for every other
; backend, an application of $native_apply_N, which no Eunoia evaluates.
;
"""


class AggregateEntry:
  """One entry of the aggregate set, i.e. what this compiler and the model-smt
  stage agree on about one aggregate. How a case of it is *written* is no part
  of that and is said in sem_target.py, see sem_target.bind."""

  def __init__(self, name, case, into, helper, forward, stage):
    self.name = name
    self.case = case            # what a symbol's case is named, up to the symbol
    self.into = into            # the marker of the template the cases go at
    self.helper = helper        # the programs written over values, if any
    self.forward = forward      # where those are declared, ahead of the aggregate
    # Which stage the aggregate is of, which is said by the set that declares
    # it. An aggregate of the model has its cases spliced into a marker of
    # plugins/model_smt/model_smt.eo; one of the desugar stage is written out
    # as a program per symbol, since that stage asks for the program of a
    # symbol by name. See DESUGAR_CONFIG.
    self.stage = stage

  @property
  def is_model(self):
    return self.stage == 'model'

  def lines(self):
    """The entry as the model-smt stage reads it.

    An aggregate of another stage says nothing here: the manifest is what that
    stage is told, and it is told only about what it splices.
    """
    if not self.is_model:
      return []
    out = ['; $eoc-aggregate %s %s %s' % (self.name, self.case, self.into)]
    if self.helper is not None:
      out.append('; $eoc-helper %s %s' % (self.helper, self.forward))
    return out


class EmbedDatatype:
  """One datatype of the embedding, as the stage reads it.

  It is not an aggregate -- nothing is spliced into it -- so what it says is
  only where the constructors that build one are written and what they are
  called. See the declare-embed-datatype entries of
  plugins/model_smt/model_smt.eos.
  """

  def __init__(self, name, cons, macro, own_into, into, ordered=False):
    self.name = name            # named as a type is, e.g. SmtRegLan
    self.cons = cons            # the constant a constructor is declared as
    self.macro = macro          # the macro that applies it
    self.own_into = own_into    # where the embedding's own are written
    self.into = into            # where a signature's are, or None
    # Whether values are ordered over it, and so it has an ordering key.
    self.ordered = ordered

  @property
  def own(self):
    """Whether every constructor of it is the embedding's own, which is what
    saying where a signature's go and nothing else amounts to."""
    return self.into is None

  @property
  def type(self):
    """The type a constructor of it returns, which is the datatype itself."""
    return smt_type(self.name)

  def lines(self):
    return ['; $eoc-embed-datatype %s %s %s%s'
            % (self.cons, self.macro, self.own_into,
               '' if self.own else ' ' + self.into)]


def read_embed_datatypes(path=AGGREGATE_CONFIG):
  """The datatypes the embedding declares, keyed by name.

  Read from the same set as the aggregates and checked the same way: a marker
  has to be one the template has, and a name has to be a type of the embedding,
  since that is what a constructor of one returns.
  """
  template = read_text(AGGREGATE_TEMPLATE)
  out = {}
  for b in read_config([path], sem_target.AGGREGATE_SET):
    for e in b.entries():
      if e.decls is not sem_target.EMBED_DATATYPES:
        continue
      what = 'semantics/' + name_of(path) + ': ' + e.name
      for a in ('cons', 'macro', 'own-into'):
        if not e.has(a):
          die('%s: a datatype of the embedding says :%s' % (what, a))
      entry = EmbedDatatype(e.name, e.get('cons').val, e.get('macro').val,
                            e.get('own-into').val,
                            e.get('into').val if e.has('into') else None,
                            e.has('ordered'))
      if entry.type is None:
        die('%s: a datatype of the embedding is named as a type of it is, '
            'e.g. SmtRegLan for $smt_RegLan' % what)
      for marker in (entry.own_into, entry.into):
        if marker is not None and marker not in template:
          die('%s: %s names %s, which %s does not have'
              % (what, e.name, marker, named(AGGREGATE_TEMPLATE)))
      if e.name in out:
        die('%s: %s is declared twice' % (what, e.name))
      out[e.name] = entry
  return out


# The aggregate sets, each with the template its markers have to be in and the
# stage it is of. A stage that takes cases has a template to take them into; the
# desugar stage writes the programs out whole, so what its template is checked
# for is nothing, and it is named only so that a message can say which file an
# entry was read from.
AGGREGATE_SETS = ((AGGREGATE_CONFIG, AGGREGATE_TEMPLATE, 'model'),
                  (DESUGAR_CONFIG, DESUGAR_TEMPLATE, 'desugar'))


def read_aggregates(sets=AGGREGATE_SETS):
  """Read the aggregate sets, in the order they give their entries.

  A marker an entry names has to be one the template of its stage has, since a
  case written at a marker that is not there would be compiled and then
  dropped without a word; and two entries may not share a name or a case,
  across the sets as well as within one, since the longest case a name begins
  with is what says which aggregate it belongs to.

  An aggregate of the desugar stage takes no marker and no case name. Its
  programs are written out one to a symbol under the name of the entry, since
  what asks for one asks by that name, so there is nothing for a case name to
  be and nowhere for a marker to point.
  """
  out, cases, markers = {}, {}, {}
  for path, template_path, stage in sets:
    template = read_text(template_path)
    model = stage == 'model'
    for b in read_config([path], sem_target.AGGREGATE_SET):
      for e in b.entries():
        if e.decls is sem_target.EMBED_DATATYPES:
          continue
        what = 'semantics/' + name_of(path) + ': ' + e.name
        for a in ('case', 'into'):
          if model and not e.has(a):
            die('%s: an aggregate of the model says :%s' % (what, a))
          if not model and e.has(a):
            die('%s: an aggregate of the desugar stage is written out whole, '
                'one program to a symbol under its own name, so it says '
                'neither :case nor :into; :%s says where cases go, and it has '
                'none' % (what, a))
        if e.has('helper') != e.has('forward'):
          die('%s: a program written over values is declared ahead of the '
              'aggregate, so :helper and :forward are said together' % what)
        entry = AggregateEntry(
            e.name,
            e.get('case').val if model else e.name,
            e.get('into').val if model else None,
            e.get('helper').val if e.has('helper') else None,
            e.get('forward').val if e.has('forward') else None,
            stage)
        for marker in (entry.into, entry.forward):
          if marker is not None and marker not in template:
            die('%s: %s names %s, which %s does not have'
                % (what, e.name, marker, named(template_path)))
        if e.name in out:
          die('%s: %s is declared twice' % (what, e.name))
        if entry.case in cases:
          die('%s: %s and %s are both written under %s, so a case of one '
              'would be read as a case of the other'
              % (what, cases[entry.case], e.name, entry.case))
        if entry.into is not None and entry.into in markers:
          die('%s: %s and %s are both written at %s, which is one place in '
              'one program: an aggregate is written at a marker of its own'
              % (what, markers[entry.into], e.name, entry.into))
        out[e.name], cases[entry.case] = entry, e.name
        if entry.into is not None:
          markers[entry.into] = e.name
  return out


# What reading the natives set gives: the natives with the type of each
# argument resolved, the two files they compile to, and the primitive types the
# set declares.
Natives = collections.namedtuple('Natives', 'entries defs eo_defs types')

_NATIVES = None

# What of the embedding each native names, see native_names.
_NATIVE_NAMES = None


def native_spellings():
  """What a set calls each primitive type, and what the embedding calls it.

  A set writes `<numeral>` and the embedding writes $native_Int, so this is
  what the two readers of a set -- the one that reads the type of a native's
  argument and the one that reads a name standing in a body -- put between
  them. See Vocab.spellings.
  """
  return [(t.name, native_type_name(t)) for t in natives().types]


def natives():
  """The natives set, read once, and what it compiles to.

  The types an entry names are the aliases the hand-written files declare, so
  the vocabulary is read from those first and the natives are checked against
  it; what they compile to then joins it, which is what puts them in reach of
  every set the run compiles.
  """
  global _NATIVES
  if _NATIVES is None:
    types, read = read_natives()
    # The types the set declares, the natives written over them, and the two
    # files those compile to: as the operator each forwards to, which is what
    # every backend but one reads, and as Eunoia, which is what the eo-meta
    # backend reads. See render_natives.
    _NATIVES = Natives(read, render_natives(read, types),
                       render_natives(read, types, read_eo_impls()), types)
  return _NATIVES


_AGGREGATES = None


def aggregates():
  """The aggregate set, read once and joined onto what sem_target.py writes.

  Every shape is read against it, so the two halves of an aggregate are known
  to be there before a line of a signature is compiled.
  """
  global _AGGREGATES
  if _AGGREGATES is None:
    # The datatypes first: a constructor that says which it builds is read
    # against them, so they have to be known before a line is compiled.
    sem_target.bind_embed_datatypes(read_embed_datatypes())
    _AGGREGATES = read_aggregates()
    sem_target.bind(_AGGREGATES)
  return _AGGREGATES


def read_config_file(path, is_target):
  """Read the file a set stands in, in the role the run gave it.

  A set is one file. What it compiles to is fixed by the tool, see
  Config.target, and so is the shape of what it writes, see sem_target.py, so
  the file holds nothing but the theories themselves; which of the two shapes
  is written is what `is_target` says, see role_of.
  """
  # The heading of the file, which is what the generated file says about
  # itself: the two describe the same signature.
  doc = list(itertools.takewhile(lambda l: l.startswith(';'),
                                 read_text(path).split('\n')))
  aggregates()
  return Config(path, sem_target.of(is_target), [path], doc, is_target)


def is_config(path):
  """True if the file is a set rather than a signature written out.

  What tells them apart is that a set says what its symbols mean, which a
  signature written out never does: it is written in the embedding throughout.
  """
  try:
    return any(line.startswith(('(define-symbol ', '(declare-native '))
               for line in read_text(path).split('\n'))
  except OSError:
    return False


def compile_config(config, blocks, vocab, macros):
  """Render every block one set holds, in the order its files give them.

  A block whose whole of what it says reaches another file is no block of this
  one and is left out, which a method that only says :lean is.
  """
  ctx = Ctx(blocks, 'semantics/' + config.name, vocab, macros,
            config.decls)
  out = [(b.name, with_needs(t))
         for b, t in ((b, b.render(ctx)) for b in blocks) if t]
  # The same blocks again, for what they say to the desugar stage. A block says
  # something to at most one of the two, so this is a partition of what a set
  # holds rather than a second reading of it.
  config.desugar_blocks = [
      (b.name, t) for b, t in ((b, b.render(ctx, 'desugar')) for b in blocks)
      if t]
  ctx.check()
  config.clauses = lean_clauses(blocks)
  config.excludes = excludes(blocks)
  config.rule_args = rule_args(blocks)
  config.counts = counts(blocks)
  return out


def check_distinct(configs):
  """A run compiles one set of each role, and no more, and no set has two.

  Where a set compiles to is said by its role, see Config.target, so two of
  one role would write one file and what was written first would be read as
  what was written last. The run refuses instead.

  One set given both roles is the same thing said the other way round: it
  would compile twice, once to each shape, and what came back for it would be
  whichever of the two was compiled last. Which role a set has is said by the
  option that names it and by nothing about the file itself, so this is the
  only thing that stops one file from being named under both.
  """
  seen = {}
  roles = set()
  for config in configs:
    t = config.target
    if t in seen:
      die('%s and %s are both the %s, and a run compiles one of each: they '
          'would both write %s'
          % (seen[t], config.name,
             'SMT-LIB semantics' if config.is_target else 'input semantics',
             report.rel(t)))
    seen[t] = config.name
    where = os.path.realpath(config.path)
    if where in roles:
      die('%s is both the SMT-LIB semantics and the semantics of an input, '
          'and a set is one or the other: name it with --smt-semantics or '
          'with --semantics, not with both' % config.name)
    roles.add(where)


def compile_run(sets):
  """Compile the target first. The input sees its vocabulary, including its
  local natives. Neither set can change the vocabulary of a later run.
  """
  vocab = read_vocabulary(VOCAB_FILES,
                          [(NATIVE_DEFS_TARGET, natives().defs)],
                          native_spellings())
  macros = read_macros(MACRO_FILES)
  configs = [read_config_file(p, t) for p, t in sets]
  check_distinct(configs)
  # Even an input compiled on its own is written against the shipped target.
  ordered = sorted(configs, key=lambda c: not c.is_target)
  if not ordered or not ordered[0].is_target:
    ordered.insert(0, read_config_file(CONFIGS[0], True))
  compiled = {}
  for config in ordered:
    blocks = read_config(config.files, config.decls)
    vocab = vocab.extended(blocks)
    if config in configs:
      compiled[config] = compile_config(config, blocks, vocab, macros)
  layers = [(layer, compile_native(layer)) for layer in LAYERS]
  add_local_natives(vocab, layers)
  return [(c, compiled[c]) for c in configs], layers


def compile_all(sets):
  """The compiled signatures in the order the caller named them."""
  return compile_run(sets)[0]


# -----------------------------------------------------------------------------
# Checking what a compiled set has to satisfy
# -----------------------------------------------------------------------------

DEF_RE = re.compile(r'\((?:program|define|declare-const|'
                    r'declare-parameterized-const) (\S+)')
USE_RE = re.compile(r'[\$@][\w.@$+*/<>=^!?-]+|\b[\w.]+\b')
# A program that holds a case an entry gives another, the one it names.
GIVEN_RE = re.compile(r'^\(program %s(\S+) .*?^\)$' % re.escape(CASE_OF),
                      re.M | re.S)
# A program the target's template declares without a body, which is the whole
# of the line: a name and what the program takes and gives back.
FWD_RE = re.compile(r'^\(program (\S+) \(\) :signature \([^)]*\) [^\s()]+\)[ \t]*$',
                    re.M)


def template_forward_decls(path):
  """The programs the target's template forward declares.

  The template is what the stage writes the compiled blocks into, and a
  program it declares without a body stands ahead of every one of them: that
  is what forward declaring one is for, and it is how the template names a
  helper whose body the configuration writes. See the forward declarations in
  plugins/model_smt/model_smt.eo.
  """
  return set(FWD_RE.findall(read_text(path)))


def check_order(blocks, name, exempt=(), declared=()):
  """Every name a block uses must be defined by that block or an earlier one.

  This is what the ordering of a definitions file is for, and the only thing
  the configuration has to give up in exchange for not stating it: the compiler
  emits in the order the files read and then checks the constraint holds.

  Two things are exempt, which is what `exempt` names. A program written over
  values, since the stage forward declares every one of them before it defines
  any, see DefsBlock::d_evalFwd; and the constructor of an entity and its
  macro, since the stage writes every constructor before it writes any case, so
  the default of a type may name the value it is whichever block comes first.

  `declared` names what the template forward declares, which stands ahead of
  every block; see template_forward_decls.
  """
  # A case that an entry gives a program stands in that program, so it is there
  # that what it names has to be defined, see Symbol._given. An aggregate is of
  # the template and stands after every block.
  given = collections.defaultdict(str)

  def take(m):
    given[m.group(1)] += m.group(0)
    return ''
  blocks = [(sym, GIVEN_RE.sub(take, text)) for sym, text in blocks]
  owner = {d: -1 for d in declared}
  for i, (_sym, text) in enumerate(blocks):
    for d in DEF_RE.findall(text):
      owner.setdefault(d, i)
  bad = 0
  for i, (sym, text) in enumerate(blocks):
    # A name in a comment is not a use: what the block says about itself may
    # well name a block that comes after it.
    text += ''.join(given[d] for d in DEF_RE.findall(text) if d in given)
    body = DEPENDS_DIRECTIVE.sub('', DEF_RE.sub('', text))
    body = re.sub(r';[^\n]*', '', body)
    for u in sorted(set(USE_RE.findall(body))):
      if any(u.startswith(p) for p in exempt):
        continue
      if u in owner and owner[u] > i:
        report.error('%s: block %s uses %s, which block %s defines later'
                     % (name, sym, u, blocks[owner[u]][0]))
        bad += 1
  return bad


def check_current(text, path):
  """Whether the file at path holds what compiling writes.

  This is what says a generated file is current, which a tree where the
  configuration changed after the last run is not; the fix either way is to
  run the compiler. A file that is not there at all has simply never been
  written, which a fresh checkout has none of, so it is said apart rather
  than read.
  """
  if not os.path.exists(path):
    state, bad = 'missing', 1
  elif read_text(path) == text:
    state, bad = 'current', 0
  else:
    state, bad = 'stale', 1
  return state, bad


def written(blocks, config):
  """What compiling one set writes, in the order it is written: the signature
  in the deep embedding that the model-smt stage reads, the clauses the
  lean-meta stage appends to the Lean it writes, and what the desugar stage is
  told, where the set tells it anything."""
  out = [(render(blocks, config), config.target, '%d blocks' % len(blocks)),
         (render_lean(config), config.lean_target,
          '%d clauses' % len(config.clauses))]
  if config.desugar_target is not None:
    out.append((render_desugar(config), config.desugar_target,
                '%d programs' % len(config.desugar_blocks)))
  return tuple(out)


def render_desugar(config):
  """What a set says to the desugar stage, as the file that stage reads."""
  return (DESUGAR_GENERATED % named(config.path)
          + '\n' + '\n\n'.join(t for _, t in config.desugar_blocks) + '\n')


def render(blocks, config):
  # The aggregates first and the datatypes after, which is the order the
  # stage asks about a name in: a constructor is not a case of anything.
  aggregates()
  head = ['\n'.join(l for e in aggregates().values() for l in e.lines())
          + '\n' + '\n'.join(l for e in read_embed_datatypes().values()
                              for l in e.lines())]
  said = head_lines(config, blocks)
  if said:
    head.append('\n'.join(said))
  return (header(config) + AGGREGATE_MANIFEST + '\n;\n'.join(head)
          + '\n\n'
          + '\n\n'.join(t for _, t in blocks) + '\n')


def write_if_changed(text, path):
  """Write the file only when its text changes.

  The pipeline compiles the configuration before every run, so a run that has
  nothing to do has to leave the tree as it found it.
  """
  if os.path.exists(path) and read_text(path) == text:
    return False
  d = os.path.dirname(path)
  if d:
    os.makedirs(d, exist_ok=True)
  write_text(path, text)
  return True


NATIVE_GENERATED = """\
GENERATED FILE -- do not edit.

Compiled from %s by tools/eoc/compiler/sem_compile.py, which is where a
definition of the layer is to be changed or added.

The layer contains the primitives and local definitions used by generated
%s. A block runs from its `$native` line to the next one
and is the unit the %s stage keeps or drops.

The line says everything the stage has to know about the block:

  $native <name> <needs> <calls>...

<name> is what the block defines and what a signature may reach; whatever
else its text defines has no name here and so is private to it. <needs> is
the narrowest scope the block can come out in, which is the one its own text
names. <calls> is the rest of the layer its text names, which is what the
stage takes the closure over, so that it is given the edges rather than the
text to find them in.

One further line, `$native-keep <name>...`, names the blocks kept whatever an
input reaches, which are the ones the resources of the stage name themselves.
See ethos::NativeLayer.
"""


def render_native(layer, config):
  """The native layer as the file its stage reads.

  A block is what one entry says under the layer's implementation attribute,
  under the name it declares, opened by a line that carries what the stage has
  to know about it: the name, the scope it needs, and what it calls. What is
  kept whatever an input reaches is a line of its own, since it is about the
  layer rather than about a block. See NATIVE_GENERATED.
  """
  say = lambda text: '\n'.join((layer.comment + ' ' + l).rstrip()
                               for l in text.split('\n'))
  out = [say(NATIVE_GENERATED % (named(config.path), layer.lang, layer.stage))]
  kept = [n for e in config.natives if e.keep for n in e.names]
  if kept:
    out.append('%s $native-keep %s' % (layer.comment, ' '.join(kept)))
  for e in config.natives:
    doc = '\n'.join((layer.comment + ' ' + d).rstrip() for d in e.doc)
    # The comment an entry carries stands under the line that opens the block
    # rather than over it, so that everything under that line is the block and
    # a block that is dropped takes what is said about it with it.
    out.append('%s $native %s %s%s\n%s%s'
               % (layer.comment,
                  ' '.join(e.names),
                  e.needs,
                  ''.join(' ' + d for d in e.deps),
                  doc + '\n' if doc else '',
                  e.text))
  return '\n\n'.join(out) + '\n'


class Native:
  """One entry of the native layer: what it defines, what it needs in scope,
  the Lean it is, and whether it is kept whatever an input reaches."""

  def __init__(self, names, needs, text, doc, keep):
    self.names = names
    self.needs = needs
    self.text = text
    self.doc = doc
    self.keep = keep
    # What this entry calls, which native_deps fills in once every name is
    # known: an entry is written before what it calls is read.
    self.deps = []


# A type of the SMT-LIB value embedding as the Lean backend spells it, which
# is the only part of the embedding that layer names today.
SMTM_NAME = re.compile(r"\bSmt[A-Z][A-Za-z0-9_]*")

# A datatype of the embedding as the SMT-LIB backend spells one: the sorts
# that plugins/smt_meta/smt_meta.smt2 declares together, under the prefix each
# level of the embedding is written with.
EMBED_NAME = re.compile(r"\b(eo|sm|tsm|vsm|msm|ssm)\.")

# A name as Lean writes one. The trailing characters are the ones that layer
# uses -- native_re_prefix_match_len? -- so a name cut short here would be an
# edge the stage never hears about.
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_'?!]*")

# A symbol as SMT-LIB writes one, which is what the names of that layer are
# spelled with: int.to_nat, nat.+, str.++.
SMT_NAME = re.compile(r"[A-Za-z0-9~!@%^&*_+=<>.?/-]+")


def lean_needs(text):
  """The narrowest scope a block of the Lean layer can come out in.

  A block that names a type of the SMT-LIB value embedding cannot be written
  above the module that declares them, and one that names none of them wants
  nothing but Lean itself. That is what its Lean says, so it is read off the
  text rather than declared beside it: an annotation can drift from the text
  it is about, and the text cannot drift from itself.
  """
  return 'Smtm' if SMTM_NAME.search(text) else 'SmtEval'


def vc_needs(text):
  """The narrowest scope a block of the SMT-LIB layer can come out in.

  A verification condition is one file rather than a tree of modules, but it
  declares the datatypes of the embedding partway down it, so a block that
  names one of them cannot stand above that point and a block that names none
  of them can stand where SMT-LIB alone is what is in scope. Read off the
  text for the same reason as above.
  """
  return 'Embed' if EMBED_NAME.search(text) else 'Vc'


def native_deps(layer, natives, start=0):
  """Fill in what each entry of the layer calls.

  The text an entry is says what it calls by naming it, so the edges are read
  off that text -- there is nowhere else they are written -- and reading them
  here is what leaves the stage the closure rather than the text. A name the
  layer does not declare is one of the language's own and is no edge.
  """
  declared = {n for e in natives for n in e.names}
  for e in natives[start:]:
    # A name inside a local string literal is data, never a dependency.
    text = re.sub(r'"[^"]*"', '', e.text) if start else e.text
    named = declared.intersection(layer.token.findall(text))
    e.deps = sorted(named.difference(e.names))


class Layer:
  """One native layer: the set that says what a backend's generated text is
  allowed to call and no compiler writes, and how the file its stage reads is
  written.

  The two are the same thing said twice, in Lean and in SMT-LIB, so what is
  said about a block -- the scope it needs, what it calls, whether it is kept
  -- is worked out the same way for both and only the language differs. What
  differs is here: which attribute the text stands under, how a comment and a
  name are spelled, and where a block can come out.
  """

  def __init__(self, path, target, attr, comment, lang, stage, spell, needs,
               token):
    # The set, and what it compiles to.
    self.path, self.target = path, target
    # The attribute the text of a block stands under, and the language it is.
    self.attr, self.lang, self.stage = attr, lang, stage
    # What opens a comment in that language, which is what a line the stage
    # reads is written behind.
    self.comment = comment
    # How the generated text spells the name an entry declares.
    self.spell = spell
    # The narrowest scope a block can come out in, read off its text.
    self.needs = needs
    # What a name looks like in that language, see native_deps.
    self.token = token


LAYERS = (
    # The Lean backend names a native with the prefix the embedding gives it,
    # which an entry is written without: `ite` here is what `"ite"` names in a
    # set and what the compiler answers with native_ite.
    Layer(NATIVE_CONFIG, NATIVE_TARGET, 'lean-impl', '--', 'Lean',
          'lean-meta', lambda n: 'native_' + n, lean_needs, LEAN_NAME),
    # The SMT-LIB backend forwards the name itself, so an entry is written
    # under the name a set names it by.
    Layer(VC_CONFIG, VC_TARGET, 'smt-impl', ';', 'SMT-LIB', 'smt-meta',
          lambda n: n, vc_needs, SMT_NAME),
)


def compile_native(layer):
  """Read a native layer, which compiles to its own language and nothing
  else."""
  path = layer.path
  config = Config(path, sem_target.NATIVE_SET, [path],
                  list(itertools.takewhile(lambda l: l.startswith(';'),
                                           read_text(path).split('\n'))),
                  False)
  config.natives = []
  for b in read_config([path], config.decls):
    for e in b.entries():
      if not e.has(layer.attr):
        die('%s: a native says what it is under :%s' % (path, layer.attr))
      text = e.get(layer.attr).val
      # Where a block comes out is what an input reaches, so its text is read
      # by whoever reads the SMT-LIB side as readily as by whoever reads the
      # Eunoia one and may not name either side.
      if 'Eunoia' in text:
        die('%s: the native %s names Eunoia, which a block may not: it comes '
            'out wherever the compilation of an input reaches it'
            % (path, e.name))
      config.natives.append(Native([layer.spell(e.name)],
                                   layer.needs(text),
                                   text,
                                   [d[1:].strip() for d in e.doc],
                                   e.has('keep')))
  native_deps(layer, config.natives)
  return config


# Unlike a backend implementation, a local native is a typed expression.
# Argument types come from natives.eos. These are the result types and Lean
# spellings of the primitive operators available in such expressions.
NATIVE_RESULTS = {
    'str.++': ('String', 'str_concat'),
    'str.from_int': ('String', 'str_from_int'),
    'nat.to_int': ('Int', 'nat_to_int'),
}
NativeExpr = collections.namedtuple('NativeExpr', 'sort lean smt')


def native_literal(op, what):
  """A literal accepted by both backends. In particular an operator name or
  a fragment of backend code is never a literal."""
  if op in ('true', 'false'):
    return NativeExpr('Bool', op, op)
  if re.fullmatch(r'0|[1-9][0-9]*', op):
    return NativeExpr('Int', op, op)
  if (len(op) >= 2 and op[0] == op[-1] == '"'
      and all(' ' <= c <= '~' and c not in '"\\' for c in op[1:-1])):
    return NativeExpr('String', '(native_string_lit %s)' % op, op)
  die('%s: expected a native literal, got %s' % (what, op))


def native_expr(node, env, shared, local, what):
  """Expand shared :is definitions, but keep references to named locals."""
  if node.is_sym() and node.val in env:
    return env[node.val]
  head, args = ((node.head(), node.items[1:]) if node.kind == 'list'
                else (node, []))
  if head is None or head.kind != 'str':
    die('%s: expected a parameter or native, got %s' % (what, node.raw))
  name = head.val
  if name in local:
    types, result = local[name]
    lean = op = name
  elif name in shared:
    entry, types = shared[name]
    op = entry.get('op').val if entry.has('op') else name
  else:
    die('%s: unknown native %s' % (what, name))
  if len(args) != len(types):
    die('%s: %s takes %d arguments, got %d' % (what, name, len(types), len(args)))
  values = [native_expr(a, env, shared, local, what) for a in args]
  for t, value in zip(types, values):
    if value.sort != t:
      die('%s: %s expects %s, got %s' % (what, name, t, value.sort))
  if name in shared:
    if entry.has('is'):
      return native_expr(entry.get('is'), dict(zip(entry.params, values)),
                         shared, local, what)
    if op not in NATIVE_RESULTS:
      if not args:
        return native_literal(op, what)
      die('%s: no native result type for %s' % (what, name))
    result, lean = NATIVE_RESULTS[op]
  return NativeExpr(result, applied('native_' + lean, [v.lean for v in values]),
                    applied(op, [v.smt for v in values]))


def add_local_natives(vocab, layers):
  """Compile both definitions together, in declaration order. Only earlier
  declarations are available to a body, so there are no recursive aliases."""
  if not vocab.local:
    return
  shared = {e.name: (e, [t.removeprefix('$native_') for t in ts])
            for e, ts in natives().entries}
  local = {}
  for name, e in vocab.local.items():
    what = 'declare-native ' + name
    if name in native_names() or name in vocab.ops or name in (
        'as', 'exists', 'forall', 'let', 'match', 'par'):
      die('%s: already defined in the native layer' % what)
    if len(e.params) > 5:
      die('%s: the embedding supports at most five arguments' % what)
    types = []
    for t in e.types:
      if t is None or not t.is_sym() or t.val not in vocab.spellings:
        die('%s: expected a native parameter type' % what)
      types.append(vocab.spellings[t.val])
    params = [('_arg%d' % i, t) for i, t in enumerate(types)]
    if set(e.attrs) == {'op'} and not params and e.get('op').kind == 'str':
      body = native_literal(e.get('op').val, what)
    elif set(e.attrs) == {'is'}:
      env = {v: NativeExpr(t, x, x) for v, (x, t) in zip(e.params, params)}
      body = native_expr(e.get('is'), env, shared, local, what)
    else:
      die('%s: use :op with a nullary literal or :is with a native expression'
          % what)
    local[name] = types, body.sort
    for layer, config in layers:
      if layer.attr == 'lean-impl':
        binders = ''.join(' (%s : native_%s)' % p for p in params)
        text = 'def native_%s%s : native_%s := %s' % (
            name, binders, body.sort, body.lean)
      else:
        binders = ' '.join('(%s %s)' % p for p in params)
        text = '(define-fun %s (%s) %s %s)' % (name, binders, body.sort, body.smt)
      config.natives.append(Native([layer.spell(name)], layer.needs(''),
                                   text, [], False))
  # The shared layer cannot depend on a local definition, even if its
  # implementation happens to use the same word as a parameter.
  for layer, config in layers:
    native_deps(layer, config.natives, len(config.natives) - len(local))


# A name of the embedding as the text of a native spells it: a constructor or a
# program in Lean, and a constructor in SMT-LIB, where the sort of each level is
# written the same way and is no constructor.
LEAN_EMBEDDED = re.compile(r'\b(Smt[A-Z]\w*)\.(\w+)|\b__(smtx_\w+)')
VC_EMBEDDED = re.compile(r'\b((?:sm|tsm|vsm|msm|ssm))\.'
                         r'(?!(?:Term|Type|Value|Map|Seq)\b)(\w+)')

def native_names():
  """What of the embedding the text of each native names, by the native.

  A native is text of a backend, so what it builds is in no block: a string is
  packed into a sequence of `SmtValue.Char` by a native, and no set says so.
  What a native calls counts as its own. Both layers are read, since a block is
  compiled once for every backend.
  """
  global _NATIVE_NAMES
  if _NATIVE_NAMES is None:
    aggregates()
    macro = {n: dt.macro for n, dt in sem_target.embed_datatypes().items()}
    _NATIVE_NAMES = {}
    for layer in LAYERS:
      entries = {n: e for e in compile_native(layer).natives for n in e.names}
      for spelled, entry in entries.items():
        seen, todo, names = set(), [entry], set()
        while todo:
          e = todo.pop()
          if e.names[0] in seen:
            continue
          seen.add(e.names[0])
          todo.extend(entries[d] for d in e.deps)
          names.update('$' + p if p else macro[t] + c
                       for t, c, p in LEAN_EMBEDDED.findall(e.text)
                       if p or t in macro)
          names.update('$%s_%s' % m for m in VC_EMBEDDED.findall(e.text))
        op = spelled[len(layer.spell('')):]
        _NATIVE_NAMES.setdefault(op, set()).update(names)
  return _NATIVE_NAMES


# A native a block calls, under the name it has or as the operator it is.
NATIVE_USE = re.compile(r'\$native_(?:apply_\d+ "([^"]+)"|([^\s()]+))')


def with_needs(text):
  """A block with what the natives it calls name, as a directive to the
  model-smt stage, which takes the blocks a block names and sees only the names
  that are in it. See DefsFile::addBlock."""
  body = re.sub(r';[^\n]*', '', text)
  named = set().union(*(native_names().get(op or name, ())
                        for op, name in NATIVE_USE.findall(body)))
  if not named:
    return text
  head, rest = text.split('\n', 1)
  return '%s\n(echo "eoc-needs %s")\n%s' % (head, ' '.join(sorted(named)), rest)


def use_features(sets, without=()):
  """Say what the run goes without: what its sets say, and `without` as well.

  Nothing is compiled differently for it: what is written is the whole of each
  set, whose head says what to go without, and the stages act on that.
  """
  names = list(without)
  for path, _is_target in sets:
    names.extend(excluded_features(path))
  wrong = sem_features.use(names)
  if wrong is not None:
    die(wrong)


def compile_to_files(sets=SHIPPED, out_dir=None, without=()):
  """Compile each set and write what it compiles to, where it changed.

  This is what tools/eoc/driver.py calls before the model-smt stage. `sets` is
  (path, is_target) pairs, see compile_all. It gives back what each set
  compiled to, in the order `written` gives them -- its signature in the deep
  embedding, its termination clauses, and what it says to the desugar stage
  where it says anything -- so the caller need not know the layout. `without`
  is the features to leave out beside those the sets say, which a caller that
  reads a signature already compiled without some has to give.
  """
  use_features(sets, without)
  compiled, layers = compile_run(sets)
  out = {}
  # The natives of the embedding, which every set is compiled against and no
  # option names another of.
  for text, target in zip((natives().defs, natives().eo_defs),
                          (NATIVE_DEFS_TARGET, EO_DEFS_TARGET)):
    if out_dir is not None:
      target = os.path.join(out_dir, os.path.basename(target))
    write_if_changed(text, target)
  for layer, ncfg in layers:
    target = layer.target
    if out_dir is not None:
      target = os.path.join(out_dir, os.path.basename(target))
    write_if_changed(render_native(layer, ncfg), target)
  for config, blocks in compiled:
    paths = []
    for text, target, _what in written(blocks, config):
      if out_dir is not None:
        target = os.path.join(out_dir, os.path.basename(target))
      write_if_changed(text, target)
      paths.append(target)
    out[config.path] = tuple(paths)
  return out


def main():
  ap = argparse.ArgumentParser(
      description='Compile the configuration of the model-smt signatures.')
  ap.add_argument('configs', nargs='*', metavar='CONFIG',
                  help='a set the tool ships with; both by default')
  ap.add_argument('--semantics', action='append', default=[],
                  metavar='CONFIG',
                  help='the central file of the semantics of an input')
  ap.add_argument('--smt-semantics', action='append', default=[],
                  metavar='CONFIG',
                  help='the central file of an SMT-LIB semantics, i.e. of a '
                       'set that is the target of the compilation')
  ap.add_argument('--out-dir', default=None,
                  help='write the generated files here instead')
  ap.add_argument('--check', action='store_true',
                  help='say whether the generated files are current rather '
                       'than writing them')
  a = ap.parse_args()
  # Which shape a set compiles to is said by the role a run gives it, and the
  # option that names a set is what gives it one; a set named on its own has
  # none to be given, so only the shipped ones, whose roles are fixed, may be.
  sets = []
  for p in a.configs:
    role = role_of(p)
    if role is None:
      die('%s is not a set the tool ships with, so which shape it compiles to '
          'has to be said: name it with --semantics or --smt-semantics' % p)
    sets.append((p, role))
  sets += [(p, False) for p in a.semantics]
  sets += [(p, True) for p in a.smt_semantics]
  sets = sets or list(SHIPPED)
  use_features(sets)
  compiled, layers = compile_run(sets)
  # What the sets are named by in a line of the log: the directory they share
  # where they share one, so that a line names the file rather than the way to
  # it, see report.rel.
  home = os.path.commonpath(
      [os.path.dirname(os.path.abspath(p)) for p, _ in sets])
  named_sets = [report.rel(p, home) for p, _ in sets]
  width = max(len(n) for n in named_sets)
  if a.check:
    report.step('Checking the generated signatures against %s'
                % report.rel(home))
    bad, done = 0, []
    for config, blocks in compiled:
      bad += check_order(blocks, report.rel(config.target),
                         config.decls.helper_prefixes()
                         + config.decls.constructor_prefixes(),
                         template_forward_decls(AGGREGATE_TEMPLATE))
      for text, target, what in written(blocks, config):
        state, wrong = check_current(text, target)
        done.append((report.rel(target), state, None if wrong else what))
        bad += wrong
    entries, text, eo_text = natives()[:3]
    for what, target in ((text, NATIVE_DEFS_TARGET), (eo_text, EO_DEFS_TARGET)):
      state, wrong = check_current(what, target)
      done.append((report.rel(target), state,
                   None if wrong else '%d natives' % len(entries)))
      bad += wrong
    for layer, ncfg in layers:
      state, wrong = check_current(render_native(layer, ncfg), layer.target)
      done.append((report.rel(layer.target), state,
                   None if wrong else '%d natives' % len(ncfg.natives)))
      bad += wrong
    at = max(len(n) for n, _, _ in done)
    for name, state, what in done:
      report.state(name, state, what, width=at)
      if what is None:
        report.error('%s is %s; run %s to write it'
                     % (name, state, report.rel(__file__)))
    sys.exit(1 if bad else 0)
  report.step('Compiling semantics under %s' % report.rel(home))
  entries, text, eo_text = natives()[:3]
  for what, target, src in ((text, NATIVE_DEFS_TARGET, NATIVES_CONFIG),
                            (eo_text, EO_DEFS_TARGET, EO_CONFIG)):
    ntarget = (os.path.join(a.out_dir, os.path.basename(target))
               if a.out_dir is not None else target)
    changed = write_if_changed(what, ntarget)
    report.item(named(src), report.rel(ntarget),
                '%d natives%s' % (len(entries),
                                  '' if changed else ', unchanged'),
                width=width)
  for layer, ncfg in layers:
    ntarget = (os.path.join(a.out_dir, os.path.basename(layer.target))
               if a.out_dir is not None else layer.target)
    nchanged = write_if_changed(render_native(layer, ncfg), ntarget)
    report.item(report.rel(layer.path), report.rel(ntarget),
                '%d natives%s' % (len(ncfg.natives),
                                  '' if nchanged else ', unchanged'),
                width=width)
  for (config, blocks), name in zip(compiled, named_sets):
    for text, target, what in written(blocks, config):
      if a.out_dir is not None:
        target = os.path.join(a.out_dir, os.path.basename(target))
      changed = write_if_changed(text, target)
      report.item(name, report.rel(target),
                  what if changed else '%s, unchanged' % what, width=width)
    report.step(summary(config), 2)


if __name__ == '__main__':
  main()
