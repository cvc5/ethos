(set-logic ALL)
(declare-fun P (Bool) Bool)
; P is overloaded by its definition
(define-fun P ((y Int)) Bool (forall ((x Int)) (= x y)))
(assert (forall ((x Int)) (P (= x 0))))
(check-sat)
