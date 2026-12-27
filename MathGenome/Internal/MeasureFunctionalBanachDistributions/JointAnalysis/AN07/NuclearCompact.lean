import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearMap
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearCompact
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.RCLike.Lemmas

namespace JointAnalysis.AN07

universe u v w
variable {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {T : X →L[𝕜] Y}

theorem nuclearSeries {φ : ℕ → X →L[𝕜] 𝕜} {y : ℕ → Y}
    (h : IsNuclearRepresentation T φ y) :
    HasSum (fun j => (φ j).smulRight (y j)) T ∧
    ∀ s : Finset ℕ, FiniteDimensional 𝕜
      (LinearMap.range (∑ j ∈ s, (φ j).smulRight (y j)).toLinearMap) := by
  constructor
  · have hs : Summable (fun j => (φ j).smulRight (y j)) := by
      apply Summable.of_norm
      simp only [ContinuousLinearMap.norm_smulRight_apply]
      exact h.1
    obtain ⟨S, hS⟩ := hs
    have e : S = T := by
      ext x
      let ev := ContinuousLinearMap.apply 𝕜 Y x
      exact (hS.map ev ev.continuous).unique (h.2 x)
    exact e ▸ hS
  · intro s
    let V := Submodule.span 𝕜 (y '' (s : Set ℕ))
    have : FiniteDimensional 𝕜 V :=
      FiniteDimensional.span_of_finite 𝕜 (s.finite_toSet.image y)
    apply Submodule.finiteDimensional_of_le (S₂ := V)
    rintro _ ⟨x, rfl⟩
    change (∑ j ∈ s, (φ j).smulRight (y j)) x ∈ V
    rw [sum_apply]
    exact V.sum_mem fun j hj => V.smul_mem (φ j x) (Submodule.subset_span ⟨j, hj, rfl⟩)

theorem nuclearCompact (h : IsNuclearMap T) (s : Set X) (hs : Bornology.IsBounded s) :
    IsCompact (closure (T '' s)) := by
  obtain ⟨φ, y, hr⟩ := h
  obtain ⟨ht, hfin⟩ := nuclearSeries hr
  have hc : IsCompactOperator T := by
    apply isCompactOperator_of_tendsto ht
    refine Filter.Eventually.of_forall fun t => ?_
    let S := ∑ j ∈ t, (φ j).smulRight (y j)
    let V := LinearMap.range S.toLinearMap
    have : FiniteDimensional 𝕜 V := hfin t
    exact (isCompactOperator_of_locallyCompactSpace_dom S.rangeRestrict).clm_comp V.subtypeL
  exact IsCompactOperator.isCompact_closure_image_of_bounded (f := T.toLinearMap) hc hs

theorem finiteRankNuclear (h : FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)) :
    IsNuclearMap T := by
  let V := LinearMap.range T.toLinearMap
  let n := Module.finrank 𝕜 V
  let b := Module.finBasis 𝕜 V
  let φ : ℕ → X →L[𝕜] 𝕜 := fun j => if hj : j < n then
    (LinearMap.toContinuousLinearMap (b.coord ⟨j, hj⟩)).comp T.rangeRestrict else 0
  let y : ℕ → Y := fun j => if hj : j < n then (b ⟨j, hj⟩ : Y) else 0
  refine ⟨φ, y, ?_, ?_⟩
  · apply summable_of_ne_finset_zero (s := Finset.range n)
    intro j hj
    simp [y, mt Finset.mem_range.mpr hj]
  · intro x
    have e : ∑ j ∈ Finset.range n, φ j x • y j = T x := by
      rw [← Fin.sum_univ_eq_sum_range]
      have he := congrArg V.subtype (b.sum_repr (T.rangeRestrict x))
      rw [map_sum] at he
      exact Eq.trans (Finset.sum_congr rfl fun i _ => by
        simp only [φ, y, dite_eq_left i.isLt]
        rfl) he
    exact e ▸ (show HasSum (fun j => φ j x • y j) (∑ j ∈ Finset.range n, φ j x • y j) from
      hasSum_sum_of_ne_finset_zero fun j hj => by simp [y, mt Finset.mem_range.mpr hj])

end JointAnalysis.AN07
