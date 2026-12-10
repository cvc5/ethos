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
a run takes those that the calculus reaches, see DefsFile::select in
plugins/model_smt/defs_reader.h.

Nothing in a semantics file belongs to a feature: what is there of datatypes is
taken by need, like a theory, and is not needed where the embedding has none.
What the embedding itself has of one is marked in the templates of the plugins,
which the plugins read, see selectFeatures in plugins/utils.h. The sets say what
to go without, the head of what each compiles to carries it, and the driver
gives it to every stage with --without=.
"""

# The features, and what each is.
FEATURES = {
    'datatypes': 'declare-datatypes, and the constructors, selectors and '
                 'testers of what it declares',
}

# What this run goes without, see use.
_EXCLUDED = frozenset()


def excluded():
  """The features this run goes without, in the order they are listed here."""
  return [f for f in FEATURES if f in _EXCLUDED]


def use(names):
  """Say which features this run goes without, all of them at once.

  It is a setting of the run, since either set may say it and both compile to a
  file that does. What comes back is None, or what is wrong with the choice.
  """
  global _EXCLUDED
  for f in names:
    if f not in FEATURES:
      return ('there is no feature called %s; the features are %s'
              % (f, ', '.join(FEATURES)))
  _EXCLUDED = frozenset(names)
  return None
