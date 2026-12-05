; not a regression, to be used by let-no-capture-reference.eo
; Uses of let that do not capture a variable.
(set-logic ALL)
(declare-fun P (Int) Bool)
(declare-fun a () Int)
; the let-bound term has no free variables
(assert (let ((y (P a))) (forall ((x Int)) y)))
; the free variable x is bound outside the let, not inside it
(assert (forall ((x Int)) (let ((y (P x))) y)))
; the binder inside the let binds a variable other than x
(assert (forall ((x Int)) (let ((y (P x))) (forall ((z Int)) (= y (P z))))))
; the symbol x is shadowed by the inner binder, so it does not refer to the let
(assert (let ((x a)) (forall ((x Int)) (P x))))
; the let-bound term binds x itself, so x is not free in it
(assert (let ((y (forall ((x Int)) (P x)))) (forall ((x Int)) (= y (P x)))))
(assert (let ((a!1 (forall ((x Int)) (P x)))) (= a!1 (forall ((x Int)) (= x a)))))
; eo::define is a macro, which is not checked: here, y captures x
(assert (forall ((x Int)) (eo::define ((y (P x))) (forall ((x Int)) y))))
(check-sat)
