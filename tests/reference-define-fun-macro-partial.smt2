(set-logic HO_ALL)
(define-fun Q ((z Int) (y Int)) Bool (forall ((x Int)) (= x y)))
(define-fun g ((h (-> Int Bool))) Bool (forall ((x Int)) (h x)))
; (Q 0) would be applied in the body of g, where expanding it captures x
(assert (g (Q 0)))
(check-sat)
