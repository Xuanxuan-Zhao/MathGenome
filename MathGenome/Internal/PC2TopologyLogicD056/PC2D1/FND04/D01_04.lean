import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D01_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D01_03

namespace PC2D1.FND04.Realizability
open Arithmetic FOL Deductions PairData Function
local notation "Fm" => HA.Form []

private theorem closedRealizer {A : Fm} (hc : A.fv = ∅) (h : HA.HA ∅ A) :
    ∃ e, realizes true (fun _ => 0) e A := by
  have empty : {B : Fm | ∃ i : Nat, (i, B) ∈ ([] : Context (lang []) true)} = ∅ := by
    ext
    simp
  obtain ⟨e, he⟩ := uniformArithmetic [] A (by simp [Distinct]) (by rwa [empty])
    [] (by simp [hc]) (by simp)
  obtain ⟨v, _, hv⟩ := he true (fun _ => 0) (fun _ => 0) (by simp)
  exact ⟨v, hv⟩

/-- Retain the actual supporting context and deduction tree when switching
from the total numeral environment to the displayed finite substitution. -/
private theorem instanceProof {A : Fm} {ρ : Nat → Nat} {e : Nat}
    (r : realizes true ρ e A) (σ : Nat → Tm [])
    (h : ∀ z ∈ A.fv, numeral (ρ z) = σ z) : HA.HA ∅ (A.subst σ) := by
  rw [realizes.eq_def] at r
  obtain ⟨Γ, hg, ⟨⟨d, hd, check⟩⟩⟩ := r.1 rfl
  exact ⟨Γ, hg, ⟨⟨d, hd, .alpha check (SubProof.congruence A A _ σ rfl h)⟩⟩⟩

private theorem closedProof {A : Fm} {e : Nat} (r : realizes true (fun _ => 0) e A)
    (hc : A.fv = ∅) : HA.HA ∅ A := by
  simpa only [SubProof.identity] using
    instanceProof r FirstOrder.Language.Term.var (by simp [hc])

theorem provableDisjunct : provableDisjunctExpected := by
  intro B C hc h
  obtain ⟨e, he⟩ := closedRealizer hc h
  rw [realizes.eq_def] at he
  rw [Formula.fv] at hc
  rcases he.2 with ⟨_, hb⟩ | ⟨_, hd⟩
  · exact Or.inl (closedProof hb (Finset.eq_empty_of_forall_notMem fun z hz => by
      have := Finset.mem_union_left C.fv hz
      simp [hc] at this))
  · exact Or.inr (closedProof hd (Finset.eq_empty_of_forall_notMem fun z hz => by
      have := Finset.mem_union_right B.fv hz
      simp [hc] at this))

theorem provableNumeral : provableNumeralExpected := by
  intro y A hc h
  obtain ⟨e, he⟩ := closedRealizer hc h
  rw [realizes.eq_def] at he
  refine ⟨fstT e, instanceProof he.2 (single y (numeral (fstT e))) ?_⟩
  intro z hz
  by_cases hy : z = y
  · simp [single, hy]
  have hm : z ∈ (Formula.ex y A).fv := Finset.mem_erase.mpr ⟨hy, hz⟩
  simp [hc] at hm

theorem recursiveWitness : recursiveWitnessExpected := by
  intro x y A hc h
  obtain ⟨e, he⟩ := closedRealizer hc h
  rw [realizes.eq_def] at he
  choose v hv rv using he.2
  have univ : Partrec₂ Kleene.app := Kleene.universal
  have cv : Computable v := (univ.comp (Computable.const e) Computable.id).of_eq_tot hv
  refine ⟨fun n => fstT (v n), Pair.fstT_pr.to_comp.comp cv, ?_⟩
  intro n
  have rn := rv n
  rw [realizes.eq_def] at rn
  apply instanceProof rn.2
  intro z hz
  by_cases hy : z = y
  · simp [hy]
  by_cases hx : z = x
  · rw [update_of_ne hy, update_of_ne hy]
    simp [single, hx]
  have hm : z ∈ (Formula.all x (.ex y A)).fv :=
    Finset.mem_erase.mpr ⟨hx, Finset.mem_erase.mpr ⟨hy, hz⟩⟩
  simp [hc] at hm

end PC2D1.FND04.Realizability
