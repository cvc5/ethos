#!/usr/bin/env python3
"""Says whether the pipeline still writes what it wrote.

A run compiles the signatures that stand in this tree and takes the digest of
every file it leaves behind, stage files and published artifacts alike, and
compares that with what is checked in. What it guards is the one property a
refactor of the compiler has to have and nothing else here checks: that the
bytes did not move. `sem_compile.py --check` says the configuration is
compiled; the smoke tests of CI say a run finishes; this says it finished the
same way.

  python3 tools/eoc/test/regress.py            say whether the bytes moved
  python3 tools/eoc/test/regress.py --update   take what this run wrote as what
                                               is to be written from now on

A digest says the bytes did not move; it does not say they are well formed.
For the two runs that write a file for a solver, cvc5 reads back what they
wrote -- `--parse-only`, and `--lang=sygus` for the synthesis query -- which is
what catches a verification condition that names a symbol it never declares,
and the only check there is on one. A run uses whatever cvc5 is on PATH and
goes without if there is none, so that a checkout without one still says
whether the bytes moved; --require-cvc5 says a run without it is not a run,
which is what CI passes.

What is checked in is the digest of each file rather than the file, since the
tree checks in no generated artifact at all -- see the `tools/eoc/out/` line of
.gitignore, and `88097405`, which took the artifacts out. A digest says the
same thing in a line apiece, and a run that changed something says which files
it changed; what they now hold is a `--final-out-dir` away.

The digests are of what the pipeline wrote *for these signatures under these
semantics*, so a change to `semantics/smt.eos` or to `test/semantics.eos`
moves them, and rightly: a run that means to change the model is a run that
means to change these. Say so with --update, and what the diff of expected.txt
then shows is how much of the output that change reached.

Five signatures are compiled, each for one rule, and what each wrote stands
under a directory of its own so that they do not write over one another; see
INPUTS for what each is there for. The last two are covered entirely by
semantics of their own, so they are also compiled whole, see WHOLE_RUNS; no
other signature here is one the semantics covers entirely, and `lean --all`
over one stops at the first symbol the semantics says nothing about.

What the compiler has to refuse is checked by what it says, see REFUSED, and
what it has to take whatever the order of a signature by its taking it, see
GIVEN. Lean is not run, so what it is known to reject is looked for in the text
of what was written, see undefined and ill_formed.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'compiler'))

import report  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
DRIVER = os.path.join(ROOT, 'tools', 'eoc', 'driver.py')
EXPECTED = os.path.join(HERE, 'expected.txt')

# The semantics a signature here is compiled under, where it has none of its
# own.
SEMANTICS = os.path.join(HERE, 'semantics.eos')
PROPOSITIONAL = os.path.join(HERE, 'propositional.eos')
INTEGERS = os.path.join(HERE, 'integers.eos')

# The signatures a run compiles, the rule each is compiled for and the
# semantics. One rule of one signature is what the trimming leaves the stages
# the most to do with the least to check in.
#
# The second is here for the one thing the first cannot reach. The desugar
# stage writes the nil predicate of an n-ary symbol itself where the nil is
# ground, and asks the input's semantics for it where it is not; every
# :right-assoc-nil that tests/Booleans-rules.eo reaches is ground, so a run
# over that signature alone leaves inline_called_blocks in tools/eoc/driver.py
# with nothing to keep and says nothing about what it does when there is. The
# nil of str.++ is the empty sequence of the element type, which is not ground,
# so a rule that names it is what asks the other branch of that question.
#
# The third names eo::max_code_point, which every stage keeps as a constant
# rather than its value, so that each target refers to the maximum code point
# its native layer says (z_max_code_point in plugins/desugar/natives.eos)
# rather than to the value it has when the signature is compiled.
#
# The fourth is a propositional calculus, whose semantics leaves out the
# datatypes, which is every feature there is; the others leave out none. A
# template that names what a feature writes outside the region of that feature
# is what it finds.
#
# The fifth has the type of the integers and their literals, and no symbol over
# them, so a literal is all there is to say that it needs them. See REACHED for
# what these two say together.
INPUTS = ((os.path.join(ROOT, 'tests', 'Booleans-rules.eo'), 'and_intro',
           SEMANTICS),
          (os.path.join(HERE, 'nary-nil.eo'), 'str_concat_lprefix', SEMANTICS),
          (os.path.join(HERE, 'max-code-point.eo'), 'str_code_point_inv',
           SEMANTICS),
          (os.path.join(HERE, 'propositional.eo'), 'or_elim', PROPOSITIONAL),
          (os.path.join(HERE, 'integers.eo'), 'int_refl', INTEGERS))

# What a run does: the subcommand, the arguments it takes after the ones they
# share, and whether it is compiled for one rule or for the whole signature.
RUNS = (('vc', (), True),
        ('sygus', ('--sygus',), True),
        ('lean', (), True),
        ('eo', ('--natives=eo',), False))

# The runs over the whole of a signature, which only one whose semantics covers
# it entirely can be given.
WHOLE_RUNS = (('lean', ('--all',)), ('rust', ()))
WHOLE = frozenset(('propositional', 'integers'))

# The types and the values that the Lean of a whole signature has, which are
# the ones of the embedding itself and of the theories the signature uses, and
# of no other theory. The digests say it too, though not so that a theory that
# came in where it is not used would be seen in their diff.
REACHED = {
    'propositional': {
        'SmtType': 'None Bool USort FunType',
        'SmtValue': 'NotValue Boolean Fun UValue'},
    'integers': {
        'SmtType': 'None Bool Int Datatype TypeRef USort FunType DtcAppType',
        'SmtValue': 'NotValue Boolean Numeral Fun UValue DtCons Apply'}}

# What the Lean of a whole signature has although no rule of these two calls it,
# and a builtin that it goes without since none does.
UNCALLED = ('__eo_translatable_proof', '__eo_state_proven_nth')
TRIMMED = '__eo_list_concat'

# What the compiler has to refuse: a signature, its semantics, what that says
# beside, and what the error has to say. A calculus without datatypes declares
# none and means nothing by one, and a name the desugar stage writes a
# definition of is not the signature's to define, even one it then excludes: the
# rule would call the definition of that stage.
REFUSED = (
    ('(declare-datatypes ((L 0)) (((nl) (cns (hd Bool) (tl L)))))\n'
     '(declare-rule r ((F Bool)) :premises (F) :conclusion F)\n',
     PROPOSITIONAL, '', 'the semantics says the calculus has no datatypes'),
    ('(declare-const T Type)\n'
     '(declare-rule r ((F Bool)) :premises (F) :conclusion F)\n',
     PROPOSITIONAL, '(define-symbol T () :type (Datatype "str_at_sign" $dd_nil))\n',
     'The semantics of T needs '),
    ('(program $eo_list_nth ((F Bool))\n'
     '  :signature (Bool) Bool\n'
     '  ((($eo_list_nth F) F)))\n'
     '(declare-rule r ((F Bool)) :premises (F)'
     ' :conclusion ($eo_list_nth F))\n',
     PROPOSITIONAL, '', 'the signature defines $eo_list_nth'),
    ('(echo "eoc-exclude method $eo_eq")\n'
     '(program $eo_eq ((F Bool) (G Bool))\n'
     '  :signature (Bool Bool) Bool\n'
     '  ((($eo_eq F G) true)))\n'
     '(declare-rule r ((F Bool) (G Bool)) :premises (F G)'
     ' :requires ((($eo_eq F G) true)) :conclusion F)\n',
     PROPOSITIONAL, '', 'the signature defines $eo_eq'))

# A type that gives two programs a case each, one of which has none of its own,
# and what is put beside PROPOSITIONAL to say so. The case of the second calls
# a program that calls the first, so that one goes between the two, whether it
# stands in the block of the type or in its own. The signature declares the
# type after the symbol that calls the second, so its order is not the one the
# programs need.
GIVEN = (
    '(declare-const p (-> Bool Bool))\n'
    '(declare-const T Type)\n'
    '(declare-rule r ((F Bool)) :premises ((p F)) :conclusion F)\n')
GIVEN_SEMANTICS = """
(program $eo_to_smt_first ((U SmtType))
  :signature (SmtType) SmtTerm
  ()
)
%s
(define-symbol T ()
  :type Bool
  :case () ($eo_to_smt_first Bool) true
  :case () ($eo_to_smt_second Bool) ($eo_to_smt_between Bool))
(program $eo_to_smt_between ((U SmtType))
  :signature (SmtType) SmtTerm
  (
  (($eo_to_smt_between U) ($eo_to_smt_first U))
  )
)
(section "What calls them")
(program $eo_to_smt_second ((U SmtType))
  :signature (SmtType) SmtTerm
  (
  (($eo_to_smt_second U) ($eo_to_smt_first U))
  )
)
(define-symbol p (x)
  :term (and x ($eo_to_smt_second Bool)))
"""


# What is put beside the SMT-LIB semantics to say that a program over datatypes is
# kept. That semantics is the same for every calculus, so one without datatypes
# is compiled as if it did not say so.
SMT_SEMANTICS = os.path.join(ROOT, 'tools', 'eoc', 'semantics', 'smt.eos')
KEPT = """
(program $smtx_dt_is_null ((c SmtDatatypeCons) (d SmtDatatype))
  :keep
  :signature (SmtDatatype) <bool>
  (
  (($smtx_dt_is_null $dt_null) "true")
  (($smtx_dt_is_null d) "false")
  )
)
"""


# What the driver calls each of them, where that is not the name above: the
# eo-meta backend is the desugar stage answering the natives another way, and
# sygus is the same verification condition asked as a synthesis query.
SUBCOMMAND = {'sygus': 'vc', 'eo': 'desugar'}

# The runs that write a file for a solver, which is what there is for cvc5 to
# read: the other two write Eunoia and Lean, which it has nothing to say about.
SOLVER_RUNS = frozenset(('vc', 'sygus'))


def name_of(signature):
  """What a signature is called, which is what the tree of what it wrote is
  named after."""
  return os.path.splitext(os.path.basename(signature))[0]


def run(what, extra, signature, target, semantics, build_dir, out_dir, cvc5):
  """Compile one signature one way, saying nothing unless it fails.

  `target` is the rule to compile it for, or None where the run is over the
  whole of it. `cvc5` is the one to read back what a run wrote, or None to go
  without. It is named rather than left to the driver to find so that a run
  says which it used, and it is passed only to the runs that write something
  for it.
  """
  read_back = (['--cvc5', cvc5] if cvc5 is not None and what in SOLVER_RUNS
               else ['--skip-cvc5'])
  cmd = [sys.executable, DRIVER, SUBCOMMAND.get(what, what),
         '--build-dir', build_dir, '--final-out-dir', out_dir,
         '--no-build', *read_back, '--semantics', semantics,
         *extra, signature, *([target] if target is not None else [])]
  done = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
  if done.returncode != 0:
    sys.stdout.write(done.stdout)
    sys.stderr.write(done.stderr)
    report.error('%s failed; the digests say nothing about a run that did not '
                 'finish' % what)
    sys.exit(1)


def compiled(text, semantics, more, build_dir, smt_more=None):
  """Compile a signature given as its text to Lean, under a semantics and what
  is said beside it, and beside the SMT-LIB semantics if anything is: whether
  that finished, what it said, and the Lean it wrote."""
  with tempfile.TemporaryDirectory() as temp:
    signature = os.path.join(temp, 'given.eo')
    given = os.path.join(temp, 'given.eos')
    with open(signature, 'w', encoding='utf-8') as fh:
      fh.write(text)
    shutil.copyfile(semantics, given)
    with open(given, 'a', encoding='utf-8') as fh:
      fh.write(more)
    smt = []
    if smt_more is not None:
      smt = ['--smt-semantics', os.path.join(temp, 'given_smt.eos')]
      shutil.copyfile(SMT_SEMANTICS, smt[1])
      with open(smt[1], 'a', encoding='utf-8') as fh:
        fh.write(smt_more)
    out = os.path.join(temp, 'out')
    done = subprocess.run(
        [sys.executable, DRIVER, 'lean', '--build-dir', build_dir,
         '--final-out-dir', out, '--no-build',
         '--skip-cvc5', '--semantics', given, *smt, '--all', signature],
        cwd=ROOT, capture_output=True, text=True)
    lean = os.path.join(out, 'lean')
    return (done.returncode == 0,
            ' '.join((done.stdout + done.stderr).split()),
            lean_text(lean) if done.returncode == 0 else '')


def refused(build_dir):
  """What of REFUSED the compiler took, or refused saying something else."""
  wrong = []
  for text, semantics, more, message in REFUSED:
    taken, said, _ = compiled(text, semantics, more, build_dir)
    if taken or message not in said:
      wrong.append((message, 'was accepted' if taken
                    else 'was refused saying something else'))
  return wrong


def misordered(build_dir):
  """What the compiler says of GIVEN, where it does not take it."""
  wrong = []
  for where, mark in (('the block of the type', '; -- T'),
                      ('a block of its own', '')):
    taken, said, _ = compiled(GIVEN, PROPOSITIONAL, GIVEN_SEMANTICS % mark,
                              build_dir)
    if not taken:
      wrong.append((where, said[-300:]))
  return wrong


def miskept(build_dir):
  """What is wrong with how KEPT is compiled, if anything: it is kept in a
  calculus with datatypes, and not in one without."""
  with open(PROPOSITIONAL, encoding='utf-8') as fh:
    semantics = fh.read()
  exclude = '(define-feature datatypes :exclude)'
  assert exclude in semantics
  with tempfile.TemporaryDirectory() as temp:
    with_datatypes = os.path.join(temp, 'with.eos')
    with open(with_datatypes, 'w', encoding='utf-8') as fh:
      fh.write(semantics.replace(exclude, ''))
    for given, want in ((PROPOSITIONAL, False), (with_datatypes, True)):
      taken, said, lean = compiled(GIVEN.replace('(p F)', 'F'), given,
                                   '(define-symbol p (x) :term x)\n'
                                   '(define-symbol T () :type Bool)\n',
                                   build_dir, KEPT)
      if not taken:
        return 'was refused: ' + said[-300:]
      if ('__smtx_dt_is_null' in lean) != want:
        return 'is %s a calculus with%s datatypes' % (
            ('not in', '') if want else ('in', 'out'))
      if not want and 'SmtDatatype' in lean:
        return 'brings datatypes into a calculus without them'
  return None


def undefined(out_dir):
  """The names of the embedding a Lean output uses and does not define.

  Lean is not run here, and a digest says nothing of a file that names what was
  trimmed away. Every name of these families is a definition, written by the
  pipeline or by a template of it, so one that is used is defined in the same
  output. So is a constructor of a type of the embedding. It is told by the
  text: a definition is what follows one of the keywords, and a comment is no
  use of a name.
  """
  bad = []
  for path, _dirs, _files in os.walk(out_dir):
    if os.path.basename(path) != 'lean':
      continue
    text = lean_text(path)
    family = r'((?:native_|__smtx_|__eo_(?:to_smt|prog_|typeof))\w*)'
    used = set(re.findall(r'(?<![\w.])' + family, text))
    defined = set(re.findall(
        r'\b(?:def|abbrev|inductive|structure|theorem|opaque|notation|macro)\s+'
        + family, text))
    defined.update(re.findall(r'"' + family + r'"', text))
    defined.update(re.findall(r'`\(' + family, text))
    built = {t + '.' + c for t, cs in constructors(text).items() for c in cs}
    spaces = set(re.findall(r'(?m)^namespace (\S+)', text))
    used |= {t + '.' + c for t, c in re.findall(
        r'(?<![\w.])(Smt[A-Z]\w*)\.([A-Za-z_]\w*)', text) if t not in spaces}
    defined |= built
    bad.extend((path, name) for name in sorted(used - defined))
  return bad


def lean_text(path):
  """The Lean that one output directory holds, without its comments."""
  text = ''
  for f in sorted(os.listdir(path)):
    if f.endswith('.lean'):
      with open(os.path.join(path, f), encoding='utf-8') as fh:
        text += re.sub(r'--.*', '', re.sub(r'(?s)/-.*?-/', '', fh.read()))
  return text


def constructors(text):
  """The constructors of each type of the embedding that Lean declares."""
  return {m[1]: re.findall(r'(?m)^  \| (\S+)', m[2])
          for m in re.finditer(r'(?ms)^inductive (Smt[A-Z]\w*) .*?where\n'
                               r'(.*?)^\s*$', text)}


def ill_formed(out_dir):
  """What is said of a Lean output that Lean rejects and no name tells: a
  `mutual` with nothing in it, and a dispatcher over the rules that has a case
  for the rest of them where there is none."""
  bad = []
  for path, _dirs, _files in os.walk(out_dir):
    if os.path.basename(path) != 'lean':
      continue
    text = lean_text(path)
    if re.search(r'(?m)^mutual\s+end$', text):
      bad.append((path, 'has an empty mutual block'))
    rules = set(re.findall(r'(?m)^  \| (\S+) : CRule$', text))
    with open(os.path.join(path, 'Proofs', 'RuleLemmas.lean'),
              encoding='utf-8') as fh:
      dispatchers = fh.read().split('  cases r with\n')[1:]
    for cases in dispatchers:
      given = set(re.findall(r'(?m)^  \| (\S+) =>', cases))
      if ('_' in given) == (rules <= given):
        bad.append((path, 'has a dispatcher over the rules whose last case is '
                    + ('not needed' if '_' in given else 'missing')))
  return bad


def miscounted(out_dir):
  """Where lean-contents.json does not say what the Lean beside it has."""
  bad = []
  for path, _dirs, _files in os.walk(out_dir):
    if os.path.basename(path) != 'lean':
      continue
    text = lean_text(path)
    found = constructors(text)
    ops = {m[1] or '0': re.findall(r'(?m)^  \| (\S+) : UserOp', m[2])
           for m in re.finditer(r'(?ms)^inductive UserOp(\d*) .*?where\n'
                                r'(.*?)^\s*$', text)}
    pops = re.search(r'(?ms)^def __eo_cmd_step_pop_proven .*?^$', text)[0]
    want = {
        'types': found['SmtType'],
        'values': found['SmtValue'],
        'operators': {n: cs for n, cs in ops.items() if cs != ['None']},
        'step_pop_rules': re.findall(r'CRule\.(\w+)', pops),
        'excluded_features':
            [] if 'SmtDatatype' in found else ['datatypes'],
        'premise_list_operators': sorted(set(re.findall(
            r'__eo_mk_premise_list \(Term\.UOp UserOp\.(\w+)\)', text)))}
    contents = os.path.join(os.path.dirname(path), 'lean-contents.json')
    with open(contents, encoding='utf-8') as fh:
      said = json.load(fh)
    bad.extend((contents, 'says %s is %s, where the Lean has %s'
                % (key, said[key], cs))
               for key, cs in want.items() if said[key] != cs)
  return bad


def unreached(out_dir):
  """Where a whole signature has other types or values than REACHED says, or
  other definitions than UNCALLED and TRIMMED do."""
  bad = []
  for name, want in REACHED.items():
    path = os.path.join(out_dir, name, 'whole', 'lean')
    text = lean_text(path)
    found = constructors(text)
    bad.extend('the Lean of %s lacks %s' % (name, d) for d in UNCALLED
               if 'def %s ' % d not in text)
    if 'def %s ' % TRIMMED in text:
      bad.append('the Lean of %s has %s, which nothing there calls'
                 % (name, TRIMMED))
    for t, cs in want.items():
      if found.get(t) != cs.split():
        bad.append('the Lean of %s has the %s constructors "%s", where it '
                   'uses "%s"' % (name, t, ' '.join(found.get(t, ())), cs))
  return bad


def digests(out_dir):
  """What every file the run left behind holds, keyed by its path under the
  output tree and named the way a log names one, i.e. with the one separator
  whatever the machine underneath spells one with.

  A Rust crate is left out: most of it is the runtime, copied as it stands, and
  what is written of it is checked by compiling it, see
  plugins/rust_meta/test/run.py. The run over one is here to say it finishes.
  """
  out = {}
  for path, dirs, files in os.walk(out_dir):
    if 'rust' in dirs:
      dirs.remove('rust')
    for f in files:
      full = os.path.join(path, f)
      with open(full, 'rb') as fh:
        out[os.path.relpath(full, out_dir).replace(os.sep, '/')] = \
            hashlib.sha256(fh.read()).hexdigest()
  return out


def read_expected():
  """What is checked in, written the way sha256sum writes one so that a line
  can be checked by hand."""
  out = {}
  if not os.path.exists(EXPECTED):
    return out
  with open(EXPECTED, encoding='utf-8') as fh:
    for line in fh:
      line = line.strip()
      if not line or line.startswith('#'):
        continue
      digest, _, path = line.partition('  ')
      out[path] = digest
  return out


def write_expected(found):
  with open(EXPECTED, 'w', encoding='utf-8') as fh:
    fh.write('# The digest of every file the pipeline writes for the runs in\n'
             '# regress.py, under a directory named for the signature each\n'
             '# compiled. This is what says the bytes have not moved; run that\n'
             '# file with --update to write this one.\n')
    for path in sorted(found):
      fh.write('%s  %s\n' % (found[path], path))


def compare(found, want):
  """What moved, as three lists: what the run no longer writes, what it writes
  that it did not, and what it writes differently."""
  gone = sorted(p for p in want if p not in found)
  new = sorted(p for p in found if p not in want)
  changed = sorted(p for p in found if p in want and found[p] != want[p])
  return gone, new, changed


def main():
  ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
  ap.add_argument('--build-dir', default=os.path.join(ROOT, 'build-eoc'),
                  help='the build directory ethos-eoc stands in')
  ap.add_argument('--out-dir', default=None,
                  help='write the run here instead of in a temporary tree, '
                       'to look at what it wrote')
  ap.add_argument('--update', action='store_true',
                  help='take what this run wrote as what is to be written')
  ap.add_argument('--require-cvc5', action='store_true',
                  help='a run without cvc5 is not a run, rather than one that '
                       'checks the solver files by their digest alone')
  a = ap.parse_args()
  build_dir = os.path.abspath(a.build_dir)
  if not os.path.isfile(os.path.join(build_dir, 'ethos-eoc')):
    report.error('ethos-eoc is not in %s; build it, or name the directory it '
                 'is in with --build-dir' % report.rel(build_dir))
    return 1
  cvc5 = shutil.which('cvc5')
  if cvc5 is None and a.require_cvc5:
    report.error('cvc5 is not on PATH, and --require-cvc5 says a run without '
                 'it is not a run: put one there, or drop the option')
    return 1
  keep = a.out_dir is not None
  out_dir = os.path.abspath(a.out_dir) if keep else tempfile.mkdtemp()
  try:
    report.step('Compiling %s'
                % ', '.join('%s for %s' % (report.rel(s), t)
                            for s, t, _ in INPUTS))
    if cvc5 is None:
      report.step('no cvc5 on PATH; the solver files are checked by their '
                  'digest alone', 1)
    else:
      report.step('cvc5 reads back what the solver runs write: %s' % cvc5, 1)
    for signature, target, semantics in INPUTS:
      # Each signature writes under a directory of its own: what a run
      # publishes stands at a fixed place under the output tree -- `lean/`,
      # `eo.eo` -- so two signatures sharing one would each be checked against
      # what the other left.
      where = os.path.join(out_dir, name_of(signature))
      for what, extra, one_rule in RUNS:
        run(what, extra, signature, target if one_rule else None, semantics,
            build_dir, where, cvc5)
      if name_of(signature) in WHOLE:
        for what, extra in WHOLE_RUNS:
          run(what, extra, signature, None, semantics, build_dir,
              os.path.join(where, 'whole'), cvc5)
    found = digests(out_dir)
    missing = [(os.path.relpath(p, out_dir), n) for p, n in undefined(out_dir)]
    extra = unreached(out_dir)
    extra += ['%s %s' % (os.path.relpath(p, out_dir), what)
              for p, what in ill_formed(out_dir) + miscounted(out_dir)]
  finally:
    if not keep:
      subprocess.run(['rm', '-rf', out_dir], check=False)
  for where, name in missing:
    report.error('%s uses %s, which nothing there defines' % (where, name))
  for said in extra:
    report.error(said)
  if missing or extra:
    return 1
  wrong = refused(build_dir)
  for message, what in wrong:
    report.error('what has to be refused with "%s" %s' % (message, what))
  order = misordered(build_dir)
  for where, said in order:
    report.error('a case that calls a program in %s was refused: %s'
                 % (where, said))
  kept = miskept(build_dir)
  if kept is not None:
    report.error('a program over datatypes that says :keep ' + kept)
  if wrong or order or kept is not None:
    return 1
  if a.update:
    write_expected(found)
    report.item(report.rel(EXPECTED), None, '%d files' % len(found))
    return 0
  want = read_expected()
  if not want:
    report.error('%s holds nothing; run with --update to write it'
                 % report.rel(EXPECTED))
    return 1
  gone, new, changed = compare(found, want)
  for paths, said in ((changed, 'differs'), (new, 'is new'),
                      (gone, 'was not written')):
    for path in paths:
      report.state(path, said, width=max(len(p) for p in want))
  if gone or new or changed:
    report.error('the pipeline no longer writes what it wrote: %d file(s) '
                 'differ, %d new, %d missing; run with --update if that is '
                 'the change you meant to make'
                 % (len(changed), len(new), len(gone)))
    return 1
  report.step('%d files, all as checked in' % len(found), 1)
  return 0


if __name__ == '__main__':
  raise SystemExit(main())
