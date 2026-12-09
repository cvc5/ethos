(set-logic ALL)
(define-fun P ((y Bool)) Bool y)
; the reset forgets P, and the symbols of the signature
(reset)
(set-logic ALL)
; P is no longer bound, thus may be declared
(declare-fun P (Bool) Bool)
(assert (P true))
(check-sat)
