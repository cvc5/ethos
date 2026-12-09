(set-logic HO_ALL)
(define-fun P ((y Int)) Bool (forall ((x Int)) (= x y)))
(define-fun g ((h (-> Int Bool))) Bool (forall ((x Int)) (h x)))
; P would be applied in the body of g, where expanding it captures x
(assert (g P))
(check-sat)
