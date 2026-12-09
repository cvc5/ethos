(set-logic ALL)
; the variables bound by forall are given by the parameter L
(define-fun M ((L @List) (y Int)) Bool (forall L (= y 0)))
; expanding M would capture x, which is in the argument for L
(assert (forall ((x Int)) (M (@list x) x)))
(check-sat)
