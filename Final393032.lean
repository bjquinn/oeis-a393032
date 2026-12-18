module
public import LastFromTables393032
import CompletedLowerA393032
import CompletedLowerB393032
import CompletedLowerC393032
import CompletedUpper
import CompleteLow393032
import PilotForEven
import PilotForOdd
import DoneFor528
import DoneFor600
import DoneFor648
import DoneFor720
import DoneFor744
import DoneFor840
import DoneFor168
import DoneFor180
import DoneFor300
import DoneFor324
import DoneFor384
import OddTable264
import EvenTable264
import OddTable276
import EvenTable276
import OddTable348
import EvenTable348
import OddTable360
import EvenTable360
import OddTable444
import EvenTable444
import OddTable552
import EvenTable552
import OddTable576
import EvenTable576
import OddTable672
import EvenTable672
import OddTable792
import EvenTable792
import OddTable816
import EvenTable816
import OddTable864
import EvenTable864
import OddTable888
import EvenTable888
import CompleteGrid396
import CompleteGrid420
import CompleteGrid432
import CompleteGrid456
import CompleteGrid468
import CompleteGrid480
import CompleteGrid504
import CompleteGrid624
import CompleteGrid696
import CompleteGrid768

namespace OMA.Walk393032
open OMA.S_oeis_a393032 OMA.R_oeis_a393032_R1 OMA.Linear393032 OMA.LowerSplit393032
set_option maxHeartbeats 0
set_option maxRecDepth 65536

public theorem lastTerm :
    ways 2879 = 5 ∧ ∀ n : ℕ, ways n = 5 → n ≤ 2879 :=
  lastFromTables
    canonicalFirst canonicalMiddle canonicalLast canonicalUpper lowComplete393032 checkEven
    checkOdd highFor528 highFor600 highFor648 highFor720 highFor744
    highFor840 highFor168 highFor180 highFor300 highFor324 highFor384
    haveOdd264 haveEven264 haveOdd276 haveEven276 haveOdd348 haveEven348
    haveOdd360 haveEven360 haveOdd444 haveEven444 haveOdd552 haveEven552
    haveOdd576 haveEven576 haveOdd672 haveEven672 haveOdd792 haveEven792
    haveOdd816 haveEven816 haveOdd864 haveEven864 haveOdd888 haveEven888
    covered396 covered420 covered432 covered456 covered468 covered480
    covered504 covered624 covered696 covered768

#print axioms lastTerm
end OMA.Walk393032
