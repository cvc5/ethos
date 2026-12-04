; The assertion after the last check-sat is not part of any query.
(set-logic ALL)
(declare-const p0 Bool)
(declare-const p1 Bool)
(assert p0)
(check-sat)
(assert p1)
