; not a regression, to be used by eo-reference-fail.eo
(set-logic ALL)
(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (eo::define ((y (P x))) y)))
(check-sat)
