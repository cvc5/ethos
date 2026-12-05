; not a regression, to be used by reference commands
; The commands after the check-sat are parsed, but do not impact the
; reference assertions, which are those of the query.
(set-logic ALL)
(declare-const p0 Bool)
(declare-const p1 Bool)
(assert p0)
(check-sat)
(assert p1)
(define-fun p2 () Bool p1)
(reset-assertions)
(reset)
(get-model)
(exit)
