(set-logic ALL)
(define-fun P ((y Int)) Bool (forall ((x Int)) (= x y)))
; (P x) could be resolved to the definition of P and capture x
(declare-fun P (Bool) Bool)
(assert (forall ((x Int)) (P x)))
(check-sat)
