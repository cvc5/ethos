; not a regression, to be used by define-reference-fail.eo
(set-logic ALL)
(declare-fun P (Int) Bool)
(define c () (P 0))
(assert c)
(check-sat)
