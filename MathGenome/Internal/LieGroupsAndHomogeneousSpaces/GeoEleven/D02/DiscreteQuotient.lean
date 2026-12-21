import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.QuotientLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DiscreteQuotient
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup

open Function Set
open scoped ContDiff Manifold

namespace GeoEleven.D02

open Specs.GeoEleven.DiscreteQuotient

/-- A smooth map with a local homeomorphism chart and a smooth section through
each point has smooth inverses on smaller charts. -/
private theorem localDiffeomorph_of_sections
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hLocal : IsLocalHomeomorph f)
    (hSection : ∀ x : M, ∃ (V : Set N) (s : N → M),
      IsOpen V ∧ f x ∈ V ∧ ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ s V ∧
      s (f x) = x ∧ ∀ y ∈ V, f (s y) = y) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := by
  intro x
  obtain ⟨e, hx, he⟩ := hLocal x
  obtain ⟨V, s, hV, hxV, hs, hsx, hfs⟩ := hSection x
  let W := V ∩ s ⁻¹' e.source
  have hW : IsOpen W := hs.continuousOn.isOpen_inter_preimage hV e.open_source
  have hxW : f x ∈ W := ⟨hxV, by simpa only [mem_preimage, hsx] using hx⟩
  let U := e.source ∩ f ⁻¹' W
  let P : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞ :=
    { toFun := f
      invFun := s
      source := U
      target := W
      map_source' := fun _ hy => hy.2
      map_target' := fun y hy => ⟨hy.2, by
        change f (s y) ∈ W
        rw [hfs y hy.1]
        exact hy⟩
      left_inv' := fun y hy => by
        apply e.injOn hy.2.2 hy.1
        rw [← he, hfs (f y) hy.2.1]
      right_inv' := fun y hy => hfs y hy.1
      open_source := e.open_source.inter (hW.preimage hf.continuous)
      open_target := hW
      contMDiffOn_toFun := hf.contMDiffOn
      contMDiffOn_invFun := hs.mono inter_subset_left }
  exact ⟨P, ⟨hx, hxW⟩, fun _ _ => rfl⟩

theorem discreteCentralQuotient : discreteCentralQuotientType := by
  intro E L _ _ _ _ _ _ _ _ _ _ _ Γ hcentral hdisc
  let := Γ.normal_of_le_center hcentral
  let Q := L ⧸ Γ
  let p : L →* Q := QuotientGroup.mk' Γ
  let : IsTopologicalGroup L := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hclosed : IsClosed (Γ : Set L) := Γ.isClosed_of_isDiscrete hdisc
  have hcover : IsCoveringMap (p : L → Q) := (Γ.isQuotientCoveringMap hdisc).isCoveringMap
  obtain ⟨tQ, sQ, _, B, _, _, _, d, _, mQ, _, lQ, _, hp, _, dp, _, hdp, _, _, _, _⟩ :=
    exists_quotientLieExactSequence (E := E) Γ hclosed
  let := tQ
  let := sQ
  let := d
  let := mQ
  let := lQ
  have hlocal : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ (p : L → Q) :=
    localDiffeomorph_of_sections hp.1 hcover.isLocalHomeomorph (cosetLocalSection Γ hp)
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := L)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := L)
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := B) (G := Q)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := B) (G := Q)
  have hbij : Bijective dp := by
    let D := hlocal.mfderivToContinuousLinearEquiv (by simp) (1 : L)
    let T := tangentSpaceCast 𝓘(ℝ, B) (p 1) 1
    have heq : (dp : GroupLieAlgebra 𝓘(ℝ, E) L → GroupLieAlgebra 𝓘(ℝ, B) Q) =
        T ∘ D := by
      funext v
      exact (hdp v).trans (groupHomDifferential_apply (E := E) (F := B) p v)
    rw [heq]
    exact T.bijective.comp D.bijective
  exact ⟨hclosed, tQ, sQ, B, d, mQ, lQ, hp.1, hcover, QuotientGroup.mk_surjective,
    hlocal, LieEquiv.ofBijective dp hbij, hdp⟩

end GeoEleven.D02
