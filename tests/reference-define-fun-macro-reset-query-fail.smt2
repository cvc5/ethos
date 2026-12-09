(set-logic ALL)
(define-fun P ((y Int)) Bool (= y 0))
(check-sat)
; a reset after the query is ignored, thus P remains the definition
(reset)
(declare-fun P (Int) Bool)
