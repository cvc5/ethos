; not a regression, to be used by let-binder-capture-reference-fail.eo
; The :let-binder L binds x, which is free in the term y is bound to.
(set-logic ALL)
(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (let ((y (P x))) (L ((x 0)) y))))
(check-sat)
