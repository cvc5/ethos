(set-logic ALL)
(define-fun P ((y Int)) Bool (forall ((x Int)) (= x y)))
; expanding P would capture x
(assert (forall ((x Int)) (P x)))
(check-sat)
