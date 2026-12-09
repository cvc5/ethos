(set-logic ALL)
(define-fun P ((y Int)) Bool (forall ((x Int)) (= x y)))
; the body of S is P expanded, which binds x in the scope of w
(define-fun S ((w Int)) Bool (P w))
; expanding S would capture x
(assert (forall ((x Int)) (S x)))
(check-sat)
