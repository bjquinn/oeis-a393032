module
public import Final393032
public import FullSequence393032
public import CountFullSix
/- Statement and definitions of the five-way question by @JeremyDevs, from
   lefttosolve2/open-math-agents, statements/oeis-a393032.lean.
   The declaration below supplies the proof directly. -/

namespace OMA.S_oeis_a393032
open OMA.Sequence393032

public theorem main : ways 2879 = 5 ∧ ∀ n : ℕ, ways n = 5 → n ≤ 2879 :=
  OMA.Walk393032.lastTerm

public theorem both :
    (∀ n : ℕ, ways n = 5 ↔ n ∈ terms) ∧
    (∀ n : ℕ, ways n = 6 ↔ n ∈ sixTerms) ∧
    Set.ncard {n : ℕ | ways n = 5} = 125 ∧
    Set.ncard {n : ℕ | ways n = 6} = 103 ∧
    IsGreatest {n : ℕ | ways n = 5} 2879 ∧
    IsGreatest {n : ℕ | ways n = 6} 2447 ∧
    ∀ n : ℕ, 2447 < n → n ≠ 2879 → 7 ≤ ways n := by
  refine ⟨?_,exactSix.1,exactSequence.2,exactSix.2.1,answer.2.1,
    exactSix.2.2.2.2,fun n lo => except2879 n lo⟩
  intro n
  change n ∈ {x : ℕ | ways x = 5} ↔ _
  rw [exactSequence.1,Finset.mem_coe,List.mem_toFinset]

#print axioms main
#print axioms both
end OMA.S_oeis_a393032
