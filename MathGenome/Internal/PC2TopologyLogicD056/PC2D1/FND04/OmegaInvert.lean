import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaInvert
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OmegaStructural

namespace PC2D1.FND04.OmegaInvert
open OmegaCalc
open scoped Classical
universe u

variable {P : Option Progression} {r : Nat} {α : Ordinal.{u}} {Γ Δ : Sequent}
  {C : Closed} {I : Type} {f : I → Closed}

private theorem matchComponent {J : Type} {g : J → Closed}
    (c : Components true C I f) (d : Components true C J g) (j : I) :
    ∃ i, g i = f j := by
  cases c <;> cases d <;> exact ⟨j, rfl⟩

private theorem extend {a : Closed} (sub : Δ ⊆ insert C Γ) :
    insert a Δ ⊆ insert C (insert a Γ) := by
  rw [Finset.insert_comm C]
  exact Finset.insert_subset_insert _ sub

private theorem keep {a : Closed} (sub : Δ ⊆ insert C Γ) (ha : a ∈ Δ)
    (ne : a ≠ C) : a ∈ Γ :=
  (Finset.mem_insert.mp (sub ha)).resolve_left ne

/-- The target may keep any auxiliary formula, even C itself. -/
private theorem replaceConj (c : Components true C I f) (j : I)
    (D : Deriv P r α Δ) (sub : Δ ⊆ insert C Γ) (hj : f j ∈ Γ) :
    Deriv P r α Γ := by
  induction D generalizing Γ with
  | initial h =>
    apply Deriv.initial
    rcases h with ⟨s,m,n,h,e⟩ | ⟨n,h,g⟩
    · exact Or.inl ⟨s,m,n,keep sub h (by rintro rfl; cases c),e⟩
    · exact Or.inr ⟨n,keep sub h (by rintro rfl; cases c),
        keep sub g (by rintro rfl; cases c)⟩
  | @conj α Δ A J g h d bs lt _ ih =>
    by_cases eq : A = C
    · subst A
      obtain ⟨i, hi⟩ := matchComponent c d j
      have si : insert (g i) Δ ⊆ insert C Γ := by
        rw [hi]
        exact Finset.insert_subset (Finset.mem_insert_of_mem hj) sub
      exact OmegaStructural.weaken (ih i si hj) (Finset.Subset.refl Γ)
        (lt i).le le_rfl (fun _ e => e)
    · exact .conj (keep sub h eq) d bs lt
        (fun i => ih i (extend sub) (Finset.mem_insert_of_mem hj))
  | disj h d i lt _ ih =>
    exact .disj (keep sub h (by rintro rfl; cases d <;> cases c)) d i lt
      (ih (extend sub) (Finset.mem_insert_of_mem hj))
  | cut a low l k _ _ ih ij =>
    exact .cut a low l k
      (ih (extend sub) (Finset.mem_insert_of_mem hj))
      (ij (extend sub) (Finset.mem_insert_of_mem hj))
  | prog useP hn h bs lt _ ih =>
    exact .prog useP hn (keep sub h (by rintro rfl; cases c)) bs lt
      (fun i => ih i (extend sub) (Finset.mem_insert_of_mem hj))

theorem invert (c : Components true C I f) (D : Deriv P r α (insert C Γ))
    (j : I) : Deriv P r α (insert (f j) Γ) :=
  replaceConj c j D (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
    (Finset.mem_insert_self _ _)

end PC2D1.FND04.OmegaInvert
