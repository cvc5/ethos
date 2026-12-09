(set-logic ALL)
; x is bound in both arguments of C, as in set.comprehension
(define-fun M ((y Int)) Bool (C ((x Int)) true y))
(assert (forall ((z Int)) (M z)))
; expanding M would capture x in the last argument of C
(assert (forall ((x Int)) (M x)))
(check-sat)
