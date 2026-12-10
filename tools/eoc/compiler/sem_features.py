"""The SMT-LIB features, i.e. the parts of its language a run may go without.

A feature is a part of the SMT-LIB language itself that a proof may use on its
own, whatever its signature declares. Datatypes are one, and the only one so
far: a proof may say declare-datatypes, and checking what it declares takes
machinery of the embedding, such as what a datatype is and how one is
constructed, selected from and tested. A calculus whose proofs use none of it
says so in its semantics,

  (define-feature datatypes :exclude)

and nothing is written for it, at any stage. It is never worked out from what a
signature declares, since the proof is what would use it: where the machinery is
left out, a proof that declares a datatype is one the checker does not accept.

A theory is not a feature, and no file of the compiler names one. What there is
of a theory is the symbols, the types and the values its semantics defines, and
a run takes those that the calculus reaches, see DefsSelection in
plugins/model_smt/defs_reader.h.

What belongs to a feature is marked where it is written, in the semantics files
and in the templates of the plugins alike: the lines between

  ; $begin datatypes
  ; $end datatypes

are of it, the comment being written as the file writes one. What stands after
a `$else datatypes` there is written where the feature is left out instead. The
marks may stand inside a form, and regions nest. They reach no generated file,
so a run that excludes nothing writes what it would write without them. The
plugins read the same marks, see selectFeatures in plugins/utils.h, and are
told what is left out with --without=.
"""

import re

# The features, and what each is.
FEATURES = {
    'datatypes': 'declare-datatypes, and the constructors, selectors and '
                 'testers of what it declares',
}

# The comment of each language a region is marked in, then the mark itself.
MARK = re.compile(r'^\s*(?:;|--|//)\s+\$(begin|else|end)(?:\s+(.*?))?\s*$')

# What this run goes without, see use.
_EXCLUDED = frozenset()


def excluded():
  """The features this run goes without, in the order they are listed here."""
  return [f for f in FEATURES if f in _EXCLUDED]


def use(names):
  """Say which features this run goes without, all of them at once.

  It is a setting of the run, as which files the compiler reads is: every file
  is read without them, see select. What comes back is None, or what is wrong
  with the choice.
  """
  global _EXCLUDED
  for f in names:
    if f not in FEATURES:
      return ('there is no feature called %s; the features are %s'
              % (f, ', '.join(FEATURES)))
  _EXCLUDED = frozenset(names)
  return None


def select(text, without=None):
  """The text with the regions of what is left out taken away.

  It comes back as the text and, for each line of it, the number of the line
  of the file it was, so that a message about one names the right line. A mark
  that is wrong is a ValueError.
  """
  without = _EXCLUDED if without is None else without
  out, numbers, regions = [], [], []
  for i, line in enumerate(text.split('\n'), 1):
    m = MARK.match(line)
    if m is None:
      if all(kept for _, _, kept in regions):
        out.append(line)
        numbers.append(i)
      continue
    what, feature = m.groups()
    if feature not in FEATURES:
      raise ValueError('%d: a region is marked `$%s <feature>`, the features '
                       'being %s' % (i, what, ', '.join(FEATURES)))
    if what == 'begin':
      regions.append((feature, i, feature not in without))
    elif not regions or regions[-1][0] != feature:
      raise ValueError('%d: `$%s %s` stands in no region of %s'
                       % (i, what, feature, feature))
    else:
      _, start, _ = regions.pop()
      if what == 'else':
        regions.append((feature, start, feature in without))
  if regions:
    feature, start, _ = regions[-1]
    raise ValueError('%d: `$begin %s` is never closed' % (start, feature))
  return '\n'.join(out), numbers
