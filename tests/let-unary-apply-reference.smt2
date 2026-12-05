; not a regression, to be used by let-unary-apply-reference-fail.eo
; The let term g is an application with a single child.
(set-logic ALL)
(assert (let ((y g)) y))
(check-sat)
