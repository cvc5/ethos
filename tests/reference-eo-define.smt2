; not a regression, to be used by reference-eo-define-fail.eo
(set-logic ALL)
(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (eo::define ((y (P x))) y)))
(check-sat)
