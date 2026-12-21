import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactPerfect
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CommutatorNeighborhood
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.BiInvariantMetric
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold

namespace GeoEleven.CompactPerfect

open Specs.GeoEleven.CompactPerfect
open Specs.GeoEleven.C06.BiInvariantMetric (AdInvariant)

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra I G

open private adjointLinear_differential from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint

set_option backward.isDefEq.respectTransparency false in
private theorem mem_center_of_adjoint_fixed (v : 𝔤)
    (hv : ∀ g : G, adjointLinear (E := E) g v = (show E from v)) :
    letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    v ∈ LieAlgebra.center ℝ 𝔤 := by
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  apply (LieModule.mem_maxTrivSubmodule ℝ 𝔤 𝔤 v).2
  intro X
  let J := 𝓘(ℝ, E →L[ℝ] E)
  let A : G → E →L[ℝ] E := adjointLinear (E := E)
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  have hA : MDifferentiableAt I J A (1 : G) :=
    contMDiff_adjointLinear.mdifferentiableAt (by simp)
  have hD := (ev.hasFDerivAt.hasMFDerivAt.comp (1 : G) hA.hasMFDerivAt).mfderiv
  have hconst : (ev ∘ A) = fun _ : G => (show E from v) := funext hv
  change mfderiv I I (ev ∘ A) (1 : G) = ev.comp (mfderiv I J A (1 : G)) at hD
  rw [hconst, mfderiv_const] at hD
  exact (adjointLinear_differential X v).symm.trans (DFunLike.congr_fun hD X).symm

private noncomputable def adjointDifferenceRange (g : G) : Submodule ℝ E :=
  LinearMap.range (ContinuousLinearMap.id ℝ E - adjointLinear (E := E) g).toLinearMap

set_option backward.isDefEq.respectTransparency false in
private theorem adjointDifferenceRange_iSup_eq_top [CompactSpace G] :
    letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    LieAlgebra.center ℝ 𝔤 = ⊥ → (⨆ g : G, adjointDifferenceRange (E := E) g) = ⊤ := by
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro hcenter
  obtain ⟨m, hleft, hright⟩ :=
    C06.BiInvariantMetric.exists_biInvariantMetric (E := E) (G := G)
  let b : E →L[ℝ] E →L[ℝ] ℝ := m.inner 1
  have hinv : AdInvariant (G := G) b :=
    (C06.BiInvariantMetric.rightInvariant_iff_adInvariant
      (E := E) (G := G) m hleft).mp hright
  let B : LinearMap.BilinForm ℝ E := b.toLinearMap₁₂
  let W : Submodule ℝ E := ⨆ g : G, adjointDifferenceRange (E := E) g
  have hpos (v : E) (hv : v ≠ 0) : 0 < B v v := m.pos 1 v hv
  have hrefl : B.IsRefl := fun x y h => (m.symm 1 y x).trans h
  have hnondeg : (B.restrict W).Nondegenerate := by
    constructor
    · intro v hv
      apply Subtype.ext
      by_contra hn
      exact (hpos v hn).ne' (hv v)
    · intro v hv
      apply Subtype.ext
      by_contra hn
      exact (hpos v hn).ne' (hv v)
  apply B.eq_top_of_restrict_nondegenerate_of_orthogonal_eq_bot hrefl hnondeg
  apply eq_bot_iff.mpr
  intro v hv
  have horth : ∀ g : G, ∀ x : E, B x v = B (adjointLinear (E := E) g x) v := by
    intro g x
    have hx : x - adjointLinear (E := E) g x ∈ W :=
      le_iSup (fun g : G => adjointDifferenceRange (E := E) g) g ⟨x, rfl⟩
    exact sub_eq_zero.mp (by simpa only [map_sub, LinearMap.sub_apply] using hv _ hx)
  have hfixed (g : G) : adjointLinear (E := E) g v = v := by
    let A := adjoint (E := E) (G := G)
    have hcancel (x : E) : adjointLinear (E := E) g (adjointLinear (E := E) g⁻¹ x) = x := by
      have h := congrArg (fun u : (E →L[ℝ] E)ˣ => (u.val : E →L[ℝ] E) x)
        ((A.map_mul g g⁻¹).symm.trans (by rw [mul_inv_cancel, map_one]))
      exact h
    have hpair (x : E) : B x (adjointLinear (E := E) g v) = B x v := by
      have h := hinv g (adjointLinear (E := E) g⁻¹ x) v
      change B (adjointLinear (E := E) g (adjointLinear (E := E) g⁻¹ x))
        (adjointLinear (E := E) g v) = B (adjointLinear (E := E) g⁻¹ x) v at h
      rw [hcancel] at h
      exact h.trans ((horth g _).trans (congrArg (fun y => B y v) (hcancel x)))
    apply sub_eq_zero.mp
    by_contra hn
    exact (hpos _ hn).ne' (by rw [map_sub, hpair, sub_self])
  have hmem := mem_center_of_adjoint_fixed (G := G) (E := E) v hfixed
  rw [hcenter] at hmem
  simpa only [LieSubmodule.mem_bot, Submodule.mem_bot] using hmem

/-- A compact connected Lie group with centerless Lie algebra is perfect. -/
theorem commutator_eq_top_of_centerless : commutator_eq_top_of_centerlessType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ hcenter
  let R : G → Submodule ℝ E := adjointDifferenceRange (E := E)
  have hspan : (⨆ g, R g) = ⊤ := adjointDifferenceRange_iSup_eq_top (E := E) (G := G) hcenter
  have hcompact : IsCompactElement (⊤ : Submodule ℝ E) :=
    IsCompactElement.of_wellFoundedGT ⊤
  obtain ⟨s, hs⟩ := hcompact.exists_finset_of_le_iSup R (by rw [hspan])
  let e : Fin s.card ≃ s := s.equivFin.symm
  let k : Fin s.card → G := fun i => (e i).val
  have hk : (⨆ i, R (k i)) = ⊤ := by
    apply top_le_iff.mp
    calc
      ⊤ ≤ ⨆ g ∈ s, R g := hs
      _ = ⨆ g : s, R g := (iSup_subtype'' (↑s : Set G) R).symm
      _ = ⨆ i, R (k i) := (e.iSup_comp (g := fun g : s => R g)).symm
  have hnhds := (GeoEleven.commutatorNeighborhood (E := E) k hk).2
  have hgen := GeoEleven.closure_eq_top_of_connectedLieGroup (E := E) (G := G) hnhds
  simpa only [Subgroup.closure_eq] using hgen

end GeoEleven.CompactPerfect
