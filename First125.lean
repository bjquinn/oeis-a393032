import Mathlib.Analysis.MeanInequalities
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/- A393032. A standalone proof of the complete list through 2,879.
Run with Lean 4.33.1 and Mathlib. The upper exclusion is proved separately
in the modular proof. Definitions Rep and ways are from the statement by
@JeremyDevs at lefttosolve2/open-math-agents, statements/oeis-a393032.lean.
The proof uses increasing bases and decreasing exponents. A digit of a
weighted sum counts all lists with a given total, with a bound on the
number of candidates preventing carries between digits. -/

namespace OMA.S_oeis_a393032

/-- L is an admissible way of writing n. -/
def Rep (n : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  L ≠ [] ∧ L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) ∧ (∀ a ∈ L, 0 < a.1 ∧ 1 < a.2) ∧
    (L.map (fun a => a.1 ^ a.2)).sum = n ∧
    (∀ x : ℕ, L = [(1, x)] → x = 2) ∧
    ∀ (x : ℕ) (b : ℕ × ℕ) (M : List (ℕ × ℕ)), L = (1, x) :: b :: M → x = b.2 + 1

/-- The number of admissible ways of writing n. -/
noncomputable def ways (n : ℕ) : ℕ := Set.ncard {L : List (ℕ × ℕ) | Rep n L}

end OMA.S_oeis_a393032

namespace OMA.Five393032
open OMA.S_oeis_a393032
set_option maxHeartbeats 9000000
set_option maxRecDepth 65536
abbrev Terms := List (ℕ × ℕ)
def ordered (L : Terms) := L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2)
def value (L : Terms) := (L.map (fun a => a.1^a.2)).sum

def bound (e : ℕ) : ℕ :=
  match e with
  | 2 => 53
  | 3 => 14
  | 4 => 7
  | 5 => 4
  | 6 | 7 => 3
  | _ => 2

theorem fits {e b : ℕ} (lo : 2≤e) (hi : e≤11) (ok : b^e≤2879) :
    b < bound e+1 := by
  have t : ∀ j ∈ List.range 12, 2≤j → 2879 < (bound j+1)^j := by decide +kernel
  have h := t e (List.mem_range.mpr (by omega)) lo
  by_contra! lt
  exact (Nat.not_lt_of_ge ok) (h.trans_le (Nat.pow_le_pow_left lt e))

def unit (L : Terms) : Terms :=
  match L with
  | [] => [(1,2)]
  | p::ps => (1,p.2+1)::p::ps

end OMA.Five393032

namespace OMA.Sequence393032
open OMA.Five393032 OMA.S_oeis_a393032
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 65536

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def eval (r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, b => eval r k b + total (fun x =>
      if b ≤ x then r^(x^(k+2)) * eval r k (x+1) else 0) (bound (k+2)+1)

def packed (r : ℕ) := (1+r) * eval r 10 2
def radix : ℕ := 262144

theorem size : packed 1 = 187454 := by decide +kernel
#print axioms size

end OMA.Sequence393032

namespace OMA.Sequence393032
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 65536

def words : ℕ := 0x140015000640011000740020000600016000580017000840029000b8002c0006c001100044001800070001a0006c00210007c00130005400190007400170006c002f00090000e0002800140008c0026000a000320009400150004400170008c001e00074002100098001c00048001c00098002300084002200070001300024000b000580021000880025000a000170002800170007800170006400210007c001a00054001500080002600078001c00070001200038000f00064001f0008c0039000c4001f0007400100005c00180005c002400068000d0002400110009c0027000b00042000b800160003c001300098001b0004000180006c001200040001a0008c00250009400210005c001500034000b000540021000b00035000b000150002000190009c001800054001d0005c0010000580019000880026000a800310008c00170004800120007c001a0004c001f00070001500044001200080001c000800035000a0001200028000d00074001e00078002b0007800150005c001f000cc00290008000240007400120004800130005c001b00064001b00060001200028000a0008000270006c001f00074000e0001c001a000880012000680032000a000190005c001100064002100060002000098001400034000f0007800230007c002c0009c001e0007000110005c00190006000200005c000d000340017000900024000a400380008c000c00038001400098001d0004000220009800150003800110005c001100080002600054001200028000d000780022000740027000c8001d00024001400058000f0006000240007000140004c001b0008c0027000c0002d00074001000034001200060001700070002500078001200038000f0006c001a00074002a00088001100024000e0007000220008c002b0008000120003c001300084001b00050001c0007800130003800170008400220008c002100070001700028000a00070002400054001b00098001700028001300064001100070002800074001500044001800084001f00078002100060000d0004c00140004c0011000740038000d0001e00058000f00064001500028001f0006800090001c000b00080002b00098002e00098001700044001500088001400040001b0007c00140003800130005c00190008c002700058001100038000d00054001e000740029000b8001600024001900094001c00070002200058000f0005000170007c001b0009000300008800150004c00150007000190004c001900054000b00020000d00088001e00058002900080000d00024000e0007c001f00064002300064001900070001700078001900074002500094001800018000e00078001e00094002600054000b00020000f00090002400058002200090001200018001600074000f0005c001f0006000190004c001000078001900050002000078000f00028000b0005400180006c0032000b0001700054000f0004c00100002c00200006c000c0003800130008400220008c002b00078001000044001500054000c000500026000a000160001c000d0006c001700084002d0006800100002800090004c0018000680027000b8001a00024001400074001800058001600034000c00034001200068001c0009000270007c001000030001500064001400060002400070000c00028000a0005c001b00060002500070000d00028000e0005c00180007c002600078001900040001500088001800050001c0009400190003400160006c001700064001e00064001100020000b00060002200074001d0008000130001c000f0006400150006800180004000130004800150007400190006000230005c000600034001100044000e0006c0034000c0001a00048000d00050001300054002b00074000a0001c000900060001c00074002e00090001400044001200060001000038001800064000f0004000190007c001800050001c0005c000e00024000600050001d0007400260008c00150002c00190009400190006c001f00048000e0004000110006c001d00084002f0009400100002c00110005c00110003c001e00064000c0002c000b00068001a0005000220007800110002c00100005c001000064002000044001400054001000070001d0007000220008800130002c00170007c00170004800140003c000c00024000c00074001d0007400230005c000e00020001300078001300058002200064001400048001000054001300054002000074000d00028000c0004c001900068002b000ac001800048000b0004c001200038001b0004c00090002000100006000170007800260005c000a00040001300068001500048001d0006c001000020000d0006800160005c00230007400100001c000600044001a0007400250009c00150001800140006c00130007000220004800090002c001300064001600060002000078000d00028000e0003c001500070001e00064000f00024000800054001800050001f0005c000b0001c00100004c000f0007000240006000130004400120008000180003800130007800170003400150005c001300054001d00070001000018000700044001c00068001e0008c00150001c00070003c000f00064001d00038000c0003c001400068001a00068001b00050000700028000e00030000f00058002a000b0001700040000d0004c00110002800150004c00090001800110006000180009800340007c000c0003c000f00050001000030000b00034000f00030000f0006c001b00050001e0007c00110002000050004400190006000210008000130002000120007800150007000220003c00080002c001000058001300058001e00060000b00030000f0004400120004000150004c000e00028000900068001600034002300078000f0003000110005000100007800200004400130005400110006000160005800170005c001100030000e0005000140004c001f0005c000d0002000070005c001b00058001c00060000c00010001000064000e0003c001800050001100038000b0005c00170003800140005c000b0001c00070002c001400060002700094001400040000a0005c00140001800190005c000700018000f0005800160007c002400058000d0003c001000058001100040001d0006c000f00028000a0004400130007000250005c000c0001c00040003400140005800240008c00100001400120006c000f00040001200038000d00028000f00064001a00058001900064000d00028000c0003800120006400180003c000b00024000800034000d00044001f00064000f00024000f0004c00100006800220006c00110003000100006c001300028001400078001600048001700064001700034000f0004000070000c000400030001700064001600074001700014000900054001100038001100038000c00030000f00068001d00058001a00054000500018000e0004800100004c002100078001300044000c0004800110003000180004c00080001400080003c001600064002600090001100028000c00054001100040001600044000900034001100060001800040001400044000900018000600038001300058001d0007400130002000110006c001200044001a00058000e00028000900038000f0005c002500074000a00024000f0005800140002c000d00044000f0001c000500050001100038001b00058000e00020000b0005400140003c00160004c000f0003c00090004c001400050001f00078001200034001000050001000038000f0002000080001c00080004c001800054001700060000d0000c000f00060000c00018001200054001300038000f00074001800038001a00070000a00018000a00030000e00050001f0007400130003800060003c000f00020001000030000400014000b00058001c00060001a00050000e00038000b00044000e00038001f00070000b0001800070003c001100058001b00048000900010000600030001300054001f00088001000018000e0006000120003000150004c000d00028000d0005c00170004c001400064000f00020000c00040000f0004c001800048000a00018000500030000e0002400140004c000800014000d0004c001200054001d00068000f00028000d0005c000f0002c00120005c001200028000f0005800130003c00160004c00070000400010002400130004000140007c001600020000b0003c000f00054001900044000a00024000f00070001a00040000f00030000500024000d00030000800034001a0006c00110003000090003c00100002000160004c00040001c000b0005000180006800270007c00110002c000900038000a00038001000030000b0002c000b0004400110002c00110004800090001000050003800120003c001a00068000d0001c001000050000f0005c001d00048000e00028000900048000e00034001700060000d00028000d00048000e00028001800060000b0001400020004000110001000110004c00080001c001100064001000050001700038001100038000a00044000c0003c001a00070001400028000d00034000700030001500038000600010000400048001700048001e0006c00090000c000d00058000e00034000e00028000d00024000a00050001200038001300054000b00018000700024000a00048002300074000c0002000050003c00100001c00170005000040001800090004000140005400190004c000f00040000e00038000800038001a00054000b00018000600034000e00038001a0004c00040000c00050003c00100002c001600068000d00014000e0005400120005000130002c000b00024000b00048001300040001000054000e00020000900028000a0004c001e0005400070000c00030002000090001400140005800080000c000900034000b00044001d0006c000e0001c000b0004800090001c00100005400100003400120004c000d0003000100003800070000800020003000130005400190006c001200010000900034000b0004400120002c000800018000b00044001200048001000028000400024000b0002c000900020001700070000f00024000600030000c00028001700040000500014000700034000d00038001e0006c000d0002800080002c00080003400150003c000800024000d00040000d00020000d00038000500008000500040001300044001500048000b00014000d00050000d00038001600038000a0002000080003400090002800150005c000d0002c000c0003c000c00028001400048000900010000000034000e0002400130003400040000c000800044001100030000b00024000a00028000900034000800034001e00070000e0002c000e0003400090002800110003800080001000030002c00110005000180005c000c0000c000800040000b00020000d0002c000900018000700028000900034001400048000700014000600030000e0002c001600060000b0000c000100034000d00010001200040000200010000900034001100038001300040000b00038000900028000700028001800054000800010000500024000a0003c001300030000400004000300038001000024001200068000f0000c000800030000900030000e0002c000c00024000900038000f00030000a0003000090001c000700020000b0003c001000030000800010000100020000900008001100048000300008000600030000e00044001a0004c000a00020000700030000700018000d00040000b0002c001000038000c00034000c00038000b0000c00010001c000c0002c000e0005c00110000c00050002400060003400170003800050000c00050002400100004000090001800040001800070002c000900010000e0004c000d00024000400034000e0001000100003800030000c000500028000a0003c001900048000b00028000900038000900018000d0003800080001c000800018000700028000f0003400050000800010002c001200030000e0003000060000c00070002800070003c00140003000080001800070002c000800028000e00034000a00024000800028000b00020000f0004400090000c000000024000a00018000e0002800020000c000500034001100030000b00020000a00028000700028000500024001600058000c00024000a0002000050001c000f00030000500008000000030001100020000b0003c000800004000600020000300018000b0002c000900018000600028000c00038000e0002c000600008000200020000a0002000130004c000700010000200028000a0000c000d0003000050001c000500014000a00028000d00034000e0003400080002c00060001000140005000050000c000500010000600038000d0001000010000400000002c000d00014000c0004c000c00008000400028000a0002000090002800090001800080002c000d00034000c00028000500014000500020000800018000d0003000050001400030001c00070001400110004400070000c00010001c000c00020000d0003c000a0001400050003000070000800090003400080001c000a0002800090002c000c00014000300010000100018000b00024000a0004c00110001400040001c000500010000e00034000600018000700024000a0002400090002800050000c000400024000700008000c0003c00080001400020001800060002000140003400040001800040001c000b0001800080002c00090001400040003000080000c00100005000090001c00060000c000500024000900014000300004000000020000d0002c000e0002c00040000800050001c000600010000a0003000090001c000700028000600014000900030000800018000500024000b00010000900038000700008000100014000500018001000030000200014000600028000e0001400020001000090001c00030002400060000c00130005800070000800050002000050001c000a0001c00040000400000001c000a0001400080003400090001000060001800030000c00090002c000b0002400050001800080001c000b0003000050000800020001c000600010000900028000600010000200024000900004000e0003800020001400040001400090001400030001c000d00024000400024000600008000f0004000030000800040001c00070001c00080001400030000c00020001c000800004000800044000b0000800010001c00080001400090002400070001800030001000090002800070001000040001000040001c000700014000a0002c000400010000300018000600004000d0003c00050000c00020001800080001000080002c00080001400040002400060000c00050002400090001400080002000050001400080001800020000800010001800090000c000600034000900008000300014000300014000b0002400060001c00050001000060002400050001000060001400040001000040000400060002c000600008000100014000500008000c0003000040001400040001000040000c00050001800080001400030001c00040000c00090002c000600018000600008000400010000500018000300004000000020000a0001000080002000020000400050001c00050001400090001c00040000c00030000c00030002400080001800050001000040001000050000c00080002800040000800010001c000700008000a0002400030001400050001000030000c00040001000090001c00030001c00040000c000b0002c00030000400040001400020000400040001000020000400000001c00090000c00040002000080001400050001800030001000070001000030000c00040000c000400024000c0002000020000800010000800020000400060001800030000c00010001c000700004000b0003000050001400020000800040001000040001000060001000020000c000100008000a0002800020000c00040001c00060000800050000c00010000800010001800070000800050002800090000c00010001000040000c00050001000010000800060001400040001800070001000000000800030000400030001400080001c00010000400010001400050000800090002400050000c00010000800030000c00040001400030000800030001000020000400050002000040000c00040000c00020000800050001000010000400010000c00040001000060001c00070000c00020000c00010000400040001000010000400050001000010000800050001400020001000030000400020001000060001000010000000000001400050000c00080001800020000800020000400010000400020000c00010000000020001400030000000060002000020000c00040000c00030000c00040000800000000000000000c00030000c00040001000050000c00030000800010000400030000c00000000000030001800030000000070002000010000400010000400030001000030000400000000000000001400050000800050001400030000400010000400020000800030001000010000000010000800010000000060002400040000400010000c00020000400030000800000000000000000800020000400040001c00060000800010000800020000400020000800000000000010001000030000000040001000000000000000000c00050000c00020000400000000000000000c00030000000020001000030000400000000400030000800030000c00000000000000000400010000000030001800040000400000000400020000400010000800010000000000000800020000000010001000040000400000000000020000800020000800000000000000000800020000000010000800010000000000000400030000800020000800000000000000000400010000000010000c00020000000000000000010000400020000c00010000000000000000000000000010000c0002000000000000000000000000001000080001000000000000040001000000000000040001

theorem computed : packed radix % radix^2880 = words := by decide +kernel
#print axioms computed

def terms : List ℕ := [108, 161, 162, 164, 165, 192, 213, 228, 229, 241, 242, 246, 266, 274, 281, 288, 292, 293, 299, 309, 314, 322, 330, 351, 352, 382, 383, 397, 414, 415, 428, 432, 443, 444, 446, 458, 471, 474, 479, 484, 485, 495, 498, 502, 507, 509, 523, 524, 527, 530, 535, 544, 555, 571, 585, 603, 605, 607, 624, 630, 643, 652, 654, 667, 671, 676, 677, 686, 691, 702, 713, 716, 727, 743, 752, 764, 767, 777, 790, 791, 803, 807, 808, 814, 815, 816, 835, 846, 848, 861, 862, 864, 904, 908, 916, 926, 968, 990, 1014, 1016, 1022, 1102, 1135, 1215, 1222, 1224, 1247, 1248, 1315, 1343, 1350, 1382, 1447, 1478, 1520, 1567, 1574, 1631, 1702, 1759, 1776, 1791, 1855, 1990, 2879]

def hasFive (n : ℕ) : Bool := decide ((words >>> (18*n)) % radix = 5)

theorem filtered : (List.range 2880).filter hasFive = terms := by decide +kernel
#print axioms filtered

theorem length : terms.length = 125 := by decide +kernel
#print axioms length

end OMA.Sequence393032

namespace OMA.Sequence393032
open OMA.Five393032 OMA.S_oeis_a393032
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def bases (k b : ℕ) := (Finset.range (bound (k+2)+1)).filter fun x => b ≤ x

def lists : ℕ → ℕ → Finset Terms
  | 0, _ => {[]}
  | k+1, b => lists k b ∪ (bases k b).biUnion fun x =>
      (lists k (x+1)).image fun L => (x,k+2)::L

def plain := lists 10 2
def family := plain ∪ plain.image unit

theorem criterion (k b : ℕ) (L : Terms) :
    L ∈ lists k b ↔ ordered L ∧
      ∀ a ∈ L, b ≤ a.1 ∧ 2 ≤ a.2 ∧ a.2 ≤ k+1 ∧ a.1 ≤ bound a.2 := by
  induction k generalizing b L with
  | zero =>
    cases L with
    | nil => simp [lists,ordered]
    | cons p ps =>
      rw [lists, Finset.mem_singleton]
      exact ⟨fun h => by contradiction, fun h => by
        have z := h.2 p List.mem_cons_self
        omega⟩
  | succ k ih =>
    rw [lists, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (m | ⟨x,hx,mem⟩)
      · obtain ⟨o,g⟩ := (ih _ _).mp m
        exact ⟨o,fun a ha => by have := g a ha; exact ⟨this.1,this.2.1,by omega,this.2.2.2⟩⟩
      obtain ⟨T,m,rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨o,g⟩ := (ih _ _).mp m
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
      have h3 := Finset.mem_range.mp h1
      constructor
      · apply List.pairwise_cons.mpr
        refine ⟨?_,o⟩
        intro a ha
        have := g a ha
        exact ⟨this.1,Nat.lt_succ_of_le this.2.2.1⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · exact ⟨h2,by simp,le_rfl,Nat.le_of_lt_succ h3⟩
      have := g a h
      exact ⟨by omega,this.2.1,by omega,this.2.2.2⟩
    rintro ⟨o,g⟩
    by_cases all : ∀ a ∈ L, a.2 ≤ k+1
    · left
      apply (ih _ _).mpr
      exact ⟨o,fun a ha => ⟨(g a ha).1,(g a ha).2.1,all a ha,(g a ha).2.2.2⟩⟩
    right
    cases L with
    | nil => simp at all
    | cons p T =>
      obtain ⟨h,t⟩ := List.pairwise_cons.mp o
      obtain ⟨x,e⟩ := p
      have hx := g (x,e) List.mem_cons_self
      have he : e=k+2 := by
        by_contra ne
        apply all
        intro a ha
        rcases List.mem_cons.mp ha with rfl|m
        · dsimp at hx ⊢; omega
        have ht := (h a m).2
        dsimp at hx ht
        omega
      subst e
      refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hx.2.2.2),hx.1⟩,
        Finset.mem_image.mpr ⟨T,(ih _ _).mpr ⟨t,?_⟩,rfl⟩⟩
      intro a ha
      have u := g a (List.mem_cons_of_mem _ ha)
      exact ⟨(h a ha).1,u.2.1,Nat.le_of_lt_succ (h a ha).2,u.2.2.2⟩

theorem full (L : Terms) : L ∈ plain → ∀ a ∈ L, 2 ≤ a.1 ∧ 1 < a.2 := by
  intro m a ha
  have h := ((criterion 10 2 L).mp m).2 a ha
  exact ⟨h.1,h.2.1⟩

theorem member {L : Terms} (o : ordered L) (s : value L ≤ 2879)
    (g : ∀ p ∈ L, 2 ≤ p.1 ∧ 1 < p.2) : L ∈ plain := by
  apply (criterion 10 2 L).mpr
  refine ⟨o,?_⟩
  intro p hp
  obtain ⟨b,e⟩ := g p hp
  have lim : p.1^p.2 ≤ value L :=
    List.single_le_sum (by intros; omega) _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have hi : p.2 ≤ 11 := by
    by_contra! bad
    have too : 4096 ≤ value L := calc
      4096 = 2^12 := by decide
      _ ≤ p.1^12 := Nat.pow_le_pow_left b _
      _ ≤ p.1^p.2 := Nat.pow_le_pow_right (by omega) bad
      _ ≤ value L := lim
    omega
  exact ⟨b,e,hi,Nat.le_of_lt_succ (fits e hi (lim.trans s))⟩

theorem no_unit (L : Terms) (m : L ∈ plain) : unit L ∉ plain := by
  intro h
  cases L with
  | nil => exact absurd (full _ h (1,2) List.mem_cons_self).1 (by simp)
  | cons p T => exact absurd (full _ h (1,p.2+1) List.mem_cons_self).1 (by simp)

theorem unit_inj : Function.Injective unit := by
  intro L M e
  have t : ∀ X, (unit X).tail = X := by intro X; cases X <;> rfl
  rw [← t L, e, t]

theorem chosen (n : ℕ) (lo : 0 < n) (hi : n ≤ 2879) (L : Terms) :
    Rep n L ↔ L ∈ family ∧ value L = n := by
  constructor
  · rintro ⟨ne,o,pos,s,one,next⟩
    change value L = n at s
    refine ⟨Finset.mem_union.mpr ?_,s⟩
    cases L with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨h,t⟩ := List.pairwise_cons.mp o
      have a := pos p List.mem_cons_self
      by_cases hp : p.1=1
      · right
        obtain ⟨x,k⟩ := p
        change x=1 at hp
        subst x
        change 1^k + value ps = n at s
        rw [one_pow] at s
        have m : ps ∈ plain := by
          apply member t (by omega)
          intro q hq
          exact ⟨(h q hq).1,(pos q (List.mem_cons_of_mem _ hq)).2⟩
        refine Finset.mem_image.mpr ⟨ps,m,?_⟩
        cases ps with
        | nil => rw [one k rfl]; rfl
        | cons q qs => rw [next k q qs rfl]; rfl
      left
      apply member o (by omega)
      intro q hq
      refine ⟨?_,(pos q hq).2⟩
      rcases List.mem_cons.mp hq with rfl|m
      · omega
      have := (h q m).1
      omega
  rintro ⟨m,s⟩
  rcases Finset.mem_union.mp m with m|m
  · obtain ⟨o,g⟩ := (criterion 10 2 L).mp m
    refine ⟨?_,o,?_,s,?_,?_⟩
    · rintro rfl
      change 0 = n at s
      omega
    · intro a ha
      have := g a ha
      exact ⟨by omega,this.2.1⟩
    · rintro k rfl
      exact absurd (g (1,k) List.mem_cons_self).1 (by simp)
    · rintro k b M rfl
      exact absurd (g (1,k) List.mem_cons_self).1 (by simp)
  obtain ⟨T,t,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨o,g⟩ := (criterion 10 2 T).mp t
  cases T with
  | nil => rw [← s]; norm_num [Rep,unit,value,List.pairwise_cons]; intro x a b M _ e; cases e
  | cons p M =>
    have hp := g p List.mem_cons_self
    change Rep n ((1,p.2+1)::p::M)
    refine ⟨by simp,List.pairwise_cons.mpr ⟨?_,o⟩,?_,s,by simp,?_⟩
    · intro a ha
      refine ⟨(g a ha).1,?_⟩
      rcases List.mem_cons.mp ha with rfl|h
      · exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt ((List.pairwise_cons.mp o).1 a h).2
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · exact ⟨by simp,by dsimp; omega⟩
      have := g a h
      exact ⟨by omega,this.2.1⟩
    · intro k b T e
      simp only [List.cons.injEq,Prod.mk.injEq] at e
      rw [← e.1.2, ← e.2.1]

theorem counting (n : ℕ) (lo : 0 < n) (hi : n ≤ 2879) :
    ways n = (family.filter (fun L => value L = n)).card := by
  have eq : {L | Rep n L} = (↑(family.filter (fun L => value L = n)) : Set Terms) := by
    ext L
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    exact chosen n lo hi L
  rw [ways,eq,Set.ncard_coe_finset]

#print axioms counting
end OMA.Sequence393032

namespace OMA.Sequence393032
open OMA.Five393032 OMA.S_oeis_a393032
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 65536

lemma total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Finset.sum_range_succ]

theorem formula (r k b : ℕ) :
    ∑ L ∈ lists k b, r^(value L) = eval r k b := by
  induction k generalizing b with
  | zero => simp [lists,eval,value]
  | succ k ih =>
    let t (x : ℕ) := (lists k (x+1)).image fun L => (x,k+2)::L
    have dx : (↑(bases k b) : Set ℕ).PairwiseDisjoint t := by
      intro x _ y _ ne
      apply Finset.disjoint_left.mpr
      intro L hx hy
      obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨S,_,eq⟩ := Finset.mem_image.mp hy
      simp only [List.cons.injEq,Prod.mk.injEq] at eq
      exact ne eq.1.1.symm
    have d : Disjoint (lists k b) ((bases k b).biUnion t) := by
      apply Finset.disjoint_left.mpr
      intro L h m
      obtain ⟨x,_,mx⟩ := Finset.mem_biUnion.mp m
      obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp mx
      have lt := (((criterion _ _ _).mp h).2 (x,k+2) List.mem_cons_self).2.2.1
      dsimp at lt
      omega
    rw [lists,Finset.sum_union d,ih,Finset.sum_biUnion dx,eval,total_eq]
    congr 1
    unfold bases
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro x _
    unfold t
    have inj : Function.Injective (fun L : Terms => (x,k+2)::L) := by
      intro a b h
      exact (List.cons.inj h).2
    rw [Finset.sum_image inj.injOn,← ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro L _
    exact pow_add r (x^(k+2)) (value L)

theorem add_unit (r : ℕ) (s : Finset Terms) (d : Disjoint s (s.image unit)) :
    (∑ L ∈ s ∪ s.image unit, r^(value L)) = (1+r)*(∑ L ∈ s, r^(value L)) := by
  have hu : ∀ L : Terms, value (unit L) = 1 + value L := by
    intro L
    cases L <;> simp [value,unit]
  rw [Finset.sum_union d,Finset.sum_image unit_inj.injOn,add_mul,one_mul,Finset.mul_sum]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro L _
  rw [hu,pow_add,pow_one]

theorem sum_family (r : ℕ) : ∑ L ∈ family, r^(value L) = packed r := by
  have d : Disjoint plain (plain.image unit) := by
    apply Finset.disjoint_left.mpr
    intro L h m
    obtain ⟨T,t,rfl⟩ := Finset.mem_image.mp m
    exact no_unit T t h
  exact (add_unit r plain d).trans (congrArg ((1+r) * ·) (formula r 10 2))

theorem few : family.card < radix := by
  have h (s : Finset Terms) : s.card = ∑ L ∈ s, (1:ℕ)^(value L) := by simp
  exact lt_of_eq_of_lt ((h family).trans ((sum_family 1).trans size))
    (show 187454 < radix by decide)

/-- Lower powers give a remainder strictly below one unit of the requested
    place. Higher powers vanish after extraction of that digit. -/
theorem digit (s : Finset Terms) (r n : ℕ) (hr : 1 < r) (h : s.card < r) :
    (∑ L ∈ s, r^(value L)) / r^n % r = (s.filter fun L => value L = n).card := by
  let small := s.filter fun L => value L < n
  let rest := s.filter fun L => ¬ value L < n
  let cnt := (rest.filter fun L => value L = n).card
  let big := rest.filter fun L => ¬ value L = n
  have rem : (∑ L ∈ small, r^(value L)) < r^n := by
    cases n with
    | zero => simp [small]
    | succ k =>
      have u := Finset.sum_le_card_nsmul small (fun L => r^(value L)) (r^k)
        (fun L m => Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (Finset.mem_filter.mp m).2))
      rw [nsmul_eq_mul] at u
      rw [pow_succ']
      exact lt_of_le_of_lt u (Nat.mul_lt_mul_of_pos_right
        ((Finset.card_filter_le _ _).trans_lt h) (by positivity))
  have high : ∃ t, (∑ L ∈ big, r^(value L)) = r^n * (r*t) := by
    have dv : r^(n+1) ∣ ∑ L ∈ big, r^(value L) := by
      apply Finset.dvd_sum
      intro L m
      obtain ⟨mr,ne⟩ := Finset.mem_filter.mp m
      have := (Finset.mem_filter.mp mr).2
      exact pow_dvd_pow r (by omega)
    obtain ⟨t,e⟩ := dv
    exact ⟨t,by rw [e,pow_succ,mul_assoc]⟩
  obtain ⟨t,ht⟩ := high
  have mid : (∑ L ∈ rest.filter (fun L => value L = n), r^(value L)) = cnt * r^n := by
    unfold cnt
    calc
      _ = ∑ _L ∈ rest.filter (fun L => value L = n), r^n :=
        Finset.sum_congr rfl (fun L m => by rw [(Finset.mem_filter.mp m).2])
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  have eq : rest.filter (fun L => value L = n) = s.filter (fun L => value L = n) := by
    ext L
    simp only [rest,Finset.mem_filter]
    exact ⟨fun m => ⟨m.1.1,m.2⟩, fun m => ⟨⟨m.1,by rw [m.2]; omega⟩,m.2⟩⟩
  have all : (∑ L ∈ s, r^(value L)) =
      (∑ L ∈ small, r^(value L)) + (cnt + r*t) * r^n := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun L => value L < n)]
    change _ + (∑ L ∈ rest, r^(value L)) = _
    rw [← Finset.sum_filter_add_sum_filter_not rest (fun L => value L = n),mid]
    change _ + (_ + (∑ L ∈ big, r^(value L))) = _
    rw [ht,add_mul,mul_comm (r^n)]
  rw [all,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt rem,zero_add,
      Nat.add_mul_mod_self_left]
  unfold cnt
  rw [eq,Nat.mod_eq_of_lt ((Finset.card_filter_le _ _).trans_lt h)]

theorem counts (n : ℕ) (lo : 0 < n) (hi : n ≤ 2879) :
    ways n = (words >>> (18*n)) % radix := by
  have d := digit family radix n (by decide) few
  rw [sum_family] at d
  have trim : (packed radix % radix^2880) / radix^n % radix = packed radix / radix^n % radix := by
    rw [← Nat.mod_mul_right_div_self,← pow_succ,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow radix (show n+1 ≤ 2880 by omega)),
        pow_succ,Nat.mod_mul_right_div_self]
  rw [computed] at trim
  rw [counting n lo hi,← d,← trim,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem bounded (n : ℕ) (lo : 0 < n) (hi : n ≤ 2879) :
    ways n = 5 ↔ n ∈ terms := by
  rw [counts n lo hi,← filtered,List.mem_filter]
  simp [hasFive,List.mem_range.mpr (show n < 2880 by omega)]

#print axioms counts
#print axioms bounded
end OMA.Sequence393032

namespace OMA.Sequence393032
open OMA.S_oeis_a393032
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

theorem zero : ways 0 = 0 := by
  have emp : {L | Rep 0 L} = ∅ := by
    ext L
    simp only [Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
    rintro ⟨ne,_,pos,s,_⟩
    cases L with
    | nil => contradiction
    | cons p T =>
      have h := (pos p List.mem_cons_self).1
      have hp : 0 < p.1 ^ p.2 := Nat.pow_pos h
      change p.1^p.2 + _ = 0 at s
      omega
  rw [ways,emp,Set.ncard_empty]

theorem in_range {n : ℕ} (h : n ∈ terms) : 0 < n ∧ n ≤ 2879 := by
  rw [← filtered,List.mem_filter,List.mem_range] at h
  have z : hasFive 0 = false := by decide +kernel
  have hn : n ≠ 0 := by rintro rfl; rw [z] at h; simp at h
  omega

theorem allSmall (n : ℕ) (hi : n ≤ 2879) : ways n = 5 ↔ n ∈ terms := by
  by_cases h : n = 0
  · subst n
    exact iff_of_false (by rw [zero]; decide) (fun m => by have := (in_range m).1; omega)
  exact bounded n (by omega) hi

theorem size125 : terms.toFinset.card = 125 := by
  have nd : terms.Nodup := by rw [← filtered]; exact List.nodup_range.filter _
  rw [List.toFinset_card_of_nodup nd,length]


theorem first125 :
    {n : ℕ | n ≤ 2879 ∧ ways n = 5} = (↑terms.toFinset : Set ℕ) ∧
    Set.ncard {n : ℕ | n ≤ 2879 ∧ ways n = 5} = 125 := by
  have eq : {n : ℕ | n ≤ 2879 ∧ ways n = 5} = (↑terms.toFinset : Set ℕ) := by
    ext n
    change (n ≤ 2879 ∧ ways n = 5) ↔ n ∈ terms.toFinset
    rw [List.mem_toFinset]
    exact ⟨fun m => (allSmall n m.1).mp m.2,
      fun m => ⟨(in_range m).2,(allSmall n (in_range m).2).mpr m⟩⟩
  exact ⟨eq,by rw [eq,Set.ncard_coe_finset,size125]⟩

theorem at2879 : ways 2879 = 5 := (allSmall 2879 le_rfl).mpr (by decide +kernel)

#print axioms first125
#print axioms at2879
end OMA.Sequence393032
