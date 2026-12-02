import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.CenterDiagonal

/-! Binary absorbing subalgebras meet nonempty centers. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u

/-- A binary absorbing subalgebra and a nonempty center of the same finite algebra intersect. -/
theorem IsBinaryAbsorber.inter_nonempty_of_isCenter
    {S : Signature.{s}} {A : Type u} [Finite A]
    {M : Algebra S A} {w : S.Symbol} {D C : Set A}
    (hD : IsBinaryAbsorber M D) (hC : IsCenter M w C) (hCne : C.Nonempty) :
    (D ∩ C).Nonempty := by
  classical
  obtain ⟨hDclosed, hDne, t, ht⟩ := (isBinaryAbsorber_iff M D).mp hD
  obtain ⟨c, hc⟩ := hCne
  by_contra hdisjoint
  let H (b : A) := generatedSubuniverse M (C ∪ {b})
  have hHclosed (b : A) : IsSubuniverse M (H b) :=
    generatedSubuniverse_isSubuniverse M _
  have hCH (b : A) : C ⊆ H b :=
    Set.subset_union_left.trans (subset_generatedSubuniverse M _)
  obtain ⟨a, ha, hmin⟩ :=
    Set.exists_min_image D (fun b => (H b).ncard) (Set.toFinite D) hDne
  have haH : a ∈ H a :=
    subset_generatedSubuniverse M _ (Or.inr (Set.mem_singleton a))
  have hHleast (b : A) {U : Set A} (hU : IsSubuniverse M U) (hCU : C ⊆ U) (hb : b ∈ U) :
      H b ⊆ U :=
    generatedSubuniverse_least hU (Set.union_subset hCU (Set.singleton_subset_iff.mpr hb))
  have hHmin {b : A} (hbD : b ∈ D) (hbH : b ∈ H a) :
      H b = H a :=
    Set.eq_of_subset_of_ncard_le (hHleast b (hHclosed a) (hCH a) hbH)
      (hmin b hbD) (Set.toFinite (H a))
  let G := generatedSubuniverse (M.prod M) (({a} ×ˢ C) ∪ (C ×ˢ {a}))
  have hG : IsSubuniverse (M.prod M) G := generatedSubuniverse_isSubuniverse _ _
  have hleft {x : A} (hx : x ∈ C) : (a, x) ∈ G :=
    subset_generatedSubuniverse _ _ (Or.inl ⟨Set.mem_singleton a, hx⟩)
  have hright {x : A} (hx : x ∈ C) : (x, a) ∈ G :=
    subset_generatedSubuniverse _ _ (Or.inr ⟨hx, Set.mem_singleton a⟩)
  have hGH : G ⊆ H a ×ˢ H a := by
    apply generatedSubuniverse_least
    · intro σ z hz
      exact ⟨hHclosed a σ (fun i => (z i).1) (fun i => (hz i).1),
        hHclosed a σ (fun i => (z i).2) (fun i => (hz i).2)⟩
    · rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨(Set.mem_singleton_iff.mp hx).symm ▸ haH, hCH a hy⟩
      · exact ⟨hCH a hx, (Set.mem_singleton_iff.mp hy).symm ▸ haH⟩
  let v : Fin 2 → A × A := ![(a, c), (c, a)]
  have hv : ∀ i, v i ∈ G :=
    Fin.forall_fin_two.mpr ⟨hleft hc, hright hc⟩
  have hfst : (fun i => (v i).1) = ![a, c] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have hsnd : (fun i => (v i).2) = ![c, a] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have heval : t.eval (M.prod M) v = (t.eval M ![a, c], t.eval M ![c, a]) :=
    Prod.ext (((Hom.prodFst M M).map_eval v t).trans (congrArg (t.eval M) hfst))
      (((Hom.prodSnd M M).map_eval v t).trans (congrArg (t.eval M) hsnd))
  have hp : (t.eval M ![a, c], t.eval M ![c, a]) ∈ G := heval ▸ hG.eval_mem t v hv
  obtain ⟨hxD, hyD⟩ := ht a ha c

  -- The right neighbors of D contain both C and the second coordinate of the term value.
  let V := rightNeighbors G D
  have hV : IsSubuniverse M V := by
    intro σ y hy
    change ∀ i, ∃ x ∈ D, (x, y i) ∈ G at hy
    choose x hxD hxy using hy
    exact ⟨M.op σ x, hDclosed σ x hxD, hG σ (fun i => (x i, y i)) hxy⟩
  have hCV : C ⊆ V := fun _ hb => ⟨a, ha, hleft hb⟩
  have hyV : t.eval M ![c, a] ∈ V := ⟨_, hxD, hp⟩
  have hHV : H a ⊆ V :=
    hHmin hyD (hGH hp).2 ▸ hHleast _ hV hCV hyV
  obtain ⟨b, hbD, hba⟩ : a ∈ V := hHV haH

  -- The fiber over a contains C and the witness b from D.
  let U : Set A := {x | (x, a) ∈ G}
  have hU : IsSubuniverse M U := by
    intro σ x hx
    have h := hG σ (fun i => (x i, a)) hx
    change (M.op σ x, M.op σ (fun _ => a)) ∈ G at h
    rw [hC.1 σ a] at h
    exact h
  have hHU : H a ⊆ U :=
    hHmin hbD (hGH hba).1 ▸ hHleast b hU (fun _ hb => hright hb) hba
  exact hC.diagonal_not_mem_generated_cross ⟨c, hc⟩ (fun haC => hdisjoint ⟨a, ha, haC⟩)
    (hHU haH)

end TopicsUA.CSP
