; The let-bound symbol y is used in the scope of a binder of x, which is free
; in the term y is bound to.
(set-logic ALL)
(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (let ((y (P x))) (forall ((x Int)) y))))
(check-sat)
