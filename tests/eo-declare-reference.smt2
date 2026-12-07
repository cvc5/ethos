; not a regression, to be used by eo-declare-reference-fail.eo
(set-logic ALL)
(declare-const eo::x Bool)
(assert eo::x)
(check-sat)
