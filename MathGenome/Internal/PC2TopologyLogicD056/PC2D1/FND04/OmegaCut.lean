import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaCut
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OmegaInvert
import Mathlib.SetTheory.Ordinal.Arithmetic

namespace PC2D1.FND04.OmegaCut
open OmegaCalc OmegaStructural
open scoped Classical
universe u

theorem orient (C : Closed) : Oriented C ∨ Oriented (dual C) := by
  cases C with
  | eq s a b => cases s <;> by_cases h : a = b <;> simp [Oriented, dual, h]
  | pred s a | bin s a b | quant s a => cases s <;> simp [Oriented, dual]

variable {P : Option Progression} {r : Nat} {α β : Ordinal.{u}}
  {Γ Δ : Sequent} {C : Closed}

private theorem extend {a : Closed} (sub : Δ ⊆ insert C Γ) :
    insert a Δ ⊆ insert C (insert a Γ) := by
  rw [Finset.insert_comm C]
  exact Finset.insert_subset_insert _ sub

private theorem auxiliary {a : Closed} (D : Deriv P r β (insert (dual C) Γ)) :
    Deriv P r β (insert (dual C) (insert a Γ)) :=
  weaken D (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
    le_rfl le_rfl (fun _ e => e)

private theorem positive {n : Nat} (o : Oriented C) (sub : Δ ⊆ insert C Γ)
    (h : atomX true n ∈ Δ) : atomX true n ∈ Γ := by
  apply (Finset.mem_insert.mp (sub h)).resolve_left
  rintro rfl
  simp [Oriented, atomX] at o

/-- Only the first tree is traversed. The inclusion lets the new
context retain an auxiliary occurrence even when it coincides with C. -/
private theorem reduceSub (o : Oriented C) (rk : rank C = r)
    (D : Deriv P r α Δ) (sub : Δ ⊆ insert C Γ)
    (E : Deriv P r β (insert (dual C) Γ)) : Deriv P r (β + α) Γ := by
  induction D generalizing Γ with
  | initial h =>
    rcases h with ⟨s,m,n,h,e⟩ | ⟨n,h,g⟩
    · rcases Finset.mem_insert.mp (sub h) with eq | mem
      · subst C
        exact False.elim (o (by simpa using e))
      · exact .initial (.inl ⟨s,m,n,mem,e⟩)
    · have hp := positive o sub h
      rcases Finset.mem_insert.mp (sub g) with eq | mem
      · subst C
        exact weaken E (Finset.insert_subset hp (Finset.Subset.refl Γ))
          le_self_add le_rfl (fun _ e => e)
      · exact .initial (.inr ⟨n,hp,mem⟩)
  | @conj α Δ A I f h c bs lt _ ih =>
    have ha : A ∈ Γ := by
      apply (Finset.mem_insert.mp (sub h)).resolve_left
      rintro rfl
      cases c <;> simp [Oriented] at o
    exact .conj ha c (fun i => β + bs i)
      (fun i => (add_lt_add_iff_left β).2 (lt i))
      (fun i => ih i (extend sub) (auxiliary E))
  | @disj α Δ A I f γ h c j lt _ ih =>
    have smaller := (add_lt_add_iff_left β).2 lt
    have left : Deriv P r (β + γ) (insert (f j) Γ) :=
      ih (extend sub) (auxiliary E)
    rcases Finset.mem_insert.mp (sub h) with eq | mem
    · subst A
      obtain ⟨dc, low⟩ := components c
      exact .cut (f j) ((low j).trans_eq rk) smaller
        (lt_of_le_of_lt le_self_add smaller) left (OmegaInvert.invert dc E j)
    · exact .disj mem c j smaller left
  | cut a low l k _ _ ih ij =>
    exact .cut a low ((add_lt_add_iff_left β).2 l) ((add_lt_add_iff_left β).2 k)
      (ih (extend sub) (auxiliary E)) (ij (extend sub) (auxiliary E))
  | prog useP hn h bs lt _ ih =>
    exact .prog useP hn (positive o sub h) (fun m => β + bs m)
      (fun m => (add_lt_add_iff_left β).2 (lt m))
      (fun m => ih m (extend sub) (auxiliary E))

theorem reduceCut (o : Oriented C) (rk : rank C = r)
    (D : Deriv P r α (insert C Γ)) (E : Deriv P r β (insert (dual C) Γ)) :
    Deriv P r (β + α) Γ :=
  reduceSub o rk D (Finset.Subset.refl _) E

end PC2D1.FND04.OmegaCut
