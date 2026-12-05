; not a regression, to be used by reference commands
; The commands after the check-sat are not part of the query and are ignored,
; including those that are otherwise not supported in reference files.
(set-logic ALL)
(declare-const p0 Bool)
(declare-const p1 Bool)
(assert p0)
(check-sat)
(assert p1)
(reset-assertions)
(push 1)
(define-fun-rec f ((x Bool)) Bool (f x))
(get-model)
(exit)
