; not a regression, to be used by reference commands
(declare-const a Bool)
(assert a)
(check-sat)
(reset-assertions)
(check-sat-assuming (a))
