; not a regression, to be used by reference-eo-symbol-fail.eo
(set-logic ALL)
(declare-fun P (Int) Bool)
(assert (P (|eo::add| 1 2)))
(check-sat)
