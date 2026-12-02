import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GeneratedSubuniverses
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Centers

/-! Diagonal exclusion for squares generated from a center and one outside point. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u

variable {S : Signature.{s}} {A : Type u} [Finite A]
variable {M : Algebra S A} {w : S.Symbol} {C : Set A} {a : A}

/-- Generators with at least one central coordinate cannot produce the outside diagonal. -/
theorem IsCenter.diagonal_not_mem_generated (hC : IsCenter M w C) (_hCne : C.Nonempty)
    (ha : a ∉ C) :
    (a, a) ∉ generatedSubuniverse (M.prod M)
      (C ×ˢ C ∪ ({a} ×ˢ C) ∪ (C ×ˢ {a})) := by
  classical
  obtain ⟨hM, _, B, _, _, N, R, _, hNoAbsorber, hR, hsub, rfl⟩ := hC
  let F : Set B := {b | (a, b) ∈ R}
  have hFclosed : IsSubuniverse N F := by
    intro σ z hz
    have hp := hR σ (fun i => (a, z i)) hz
    change (M.op σ (fun _ => a), N.op σ z) ∈ R at hp
    rw [hM σ a] at hp
    exact hp
  have hFne : F.Nonempty := ((isSubdirect_iff R).mp hsub).1 a
  intro hdiag
  obtain ⟨n, t, v, hv, ht⟩ := mem_generatedSubuniverse_iff_finite_term.mp hdiag
  have hfirst : t.eval M (fun i => (v i).1) = a :=
    ((Hom.prodFst M M).map_eval v t).symm.trans (congrArg Prod.fst ht)
  have hsecond : t.eval M (fun i => (v i).2) = a :=
    ((Hom.prodSnd M M).map_eval v t).symm.trans (congrArg Prod.snd ht)
  have eval_mem_row (x : Fin n → A) (y : Fin n → B)
      (hx : t.eval M x = a) (hxy : ∀ i, (x i, y i) ∈ R) :
      t.eval N y ∈ F := by
    let z : Fin n → A × B := fun i => (x i, y i)
    have hp := hR.eval_mem t z hxy
    have heval : t.eval (M.prod N) z = (t.eval M x, t.eval N y) :=
      Prod.ext ((Hom.prodFst M N).map_eval z t) ((Hom.prodSnd M N).map_eval z t)
    rw [heval, hx] at hp
    exact hp
  have hslot (i : Fin n) :
      ((v i).1 = a ∧ (v i).2 ∈ fullRows R) ∨
        ((v i).1 ∈ fullRows R ∧ ((v i).2 = a ∨ (v i).2 ∈ fullRows R)) := by
    have hi := hv i
    simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff] at hi
    rcases hi with (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₁, Or.inr h₂⟩
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₁, Or.inl h₂⟩
  -- The first exceptional slots receive input 0. All second exceptional slots receive input 1.
  let f (i : Fin n) : Fin 2 := if (v i).1 = a then 0 else 1
  have hFabsorbs : IsBinaryAbsorber N F := by
    refine (isBinaryAbsorber_iff N F).2 ⟨hFclosed, hFne, t.rename f, ?_⟩
    intro b hb c
    change (a, b) ∈ R at hb
    simp only [Term.eval_rename]
    constructor
    · apply eval_mem_row (fun i => (v i).1) _ hfirst
      intro i
      rcases hslot i with ⟨hi, _⟩ | ⟨hi, _⟩
      · simpa [f, hi] using hb
      · exact hi _
    · apply eval_mem_row (fun i => (v i).2) _ hsecond
      intro i
      rcases hslot i with ⟨_, hi⟩ | ⟨hi, hj | hj⟩
      · exact hi _
      · have hne : (v i).1 ≠ a := fun h => ha (h ▸ hi)
        simpa [f, hne, hj] using hb
      · exact hj _
  apply ha
  intro b
  show b ∈ F
  rw [hNoAbsorber F hFabsorbs]
  exact Set.mem_univ b

/-- The two cross sets alone also generate a relation omitting the outside diagonal. -/
theorem IsCenter.diagonal_not_mem_generated_cross (hC : IsCenter M w C) (hCne : C.Nonempty)
    (ha : a ∉ C) :
    (a, a) ∉ generatedSubuniverse (M.prod M) (({a} ×ˢ C) ∪ (C ×ˢ {a})) := by
  intro hdiag
  apply hC.diagonal_not_mem_generated hCne ha
  refine generatedSubuniverse_mono (M.prod M) ?_ hdiag
  exact Set.union_subset (Set.subset_union_right.trans Set.subset_union_left) Set.subset_union_right

end TopicsUA.CSP
