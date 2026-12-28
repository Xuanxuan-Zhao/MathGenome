import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MaximumExpansion
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.TangentCurve
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

open Filter Topology Asymptotics
open scoped RealInnerProductSpace
namespace FourVolumeAnalysis.AN17

private theorem weights_of_hull {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype J] (v : J → E) (h : 0 ∈ convexHull ℝ (Set.range v)) :
    ∃ w : J → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • v i) = 0 := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s, a, ha, hs, he⟩ := h
  have hw : ∑ i, (s : Set J).indicator a i = 1 := by
    simpa [Finset.sum_indicator_subset _ s.subset_univ] using hs
  refine ⟨(s : Set J).indicator a, fun i => ?_, hw, ?_⟩
  · exact Set.indicator_nonneg (fun j hj => ha j hj) i
  · rw [← Finset.affineCombination_eq_linear_combination _ v _ hw,
        ← Finset.affineCombination_indicator_subset _ _ s.subset_univ]
    exact he

private theorem stationarity_of_slopes {E Y J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [Fintype J] [Nonempty J] (g : J → E) (A : E →L[ℝ] Y) (R : Y →L[ℝ] E)
    (hR : A.comp R = ContinuousLinearMap.id ℝ Y)
    (hs : ∀ h : A.ker, 0 ≤ ⨆ i, ⟪g i, (h : E)⟫) :
    ∃ (l : Y) (w : J → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i • g i) = A.adjoint l := by
  let P := ContinuousLinearMap.id ℝ E - R.comp A
  let v := fun i => P.adjoint (g i)
  have hull : 0 ∈ convexHull ℝ (Set.range v) := by
    by_contra hn
    obtain ⟨L, b, hb, hb0⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).isClosed hn
    rw [map_zero] at hb0
    let z := (InnerProductSpace.toDual ℝ E).symm L
    have hz : P z ∈ A.ker := by
      have e : A (R (A z)) = A z := DFunLike.congr_fun hR (A z)
      change A (z - R (A z)) = 0
      rw [map_sub, e, sub_self]
    apply (not_le.mpr hb0)
    refine (hs ⟨P z, hz⟩).trans (ciSup_le fun i => ?_)
    change ⟪g i, P z⟫ ≤ b
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    unfold z
    rw [InnerProductSpace.toDual_symm_apply]
    exact (hb (v i) (subset_convexHull ℝ _ (Set.mem_range_self i))).le
  obtain ⟨w, hw, hw1, he⟩ := weights_of_hull v hull
  let q := ∑ i, w i • g i
  have hq : P.adjoint q = 0 := by
    simpa only [q, map_sum, map_smul, v] using he
  refine ⟨R.adjoint q, w, hw, hw1, ?_⟩
  change q = A.adjoint (R.adjoint q)
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  have eq := P.adjoint_inner_left y q
  rw [hq, inner_zero_left] at eq
  change 0 = ⟪q, y - R (A y)⟫ at eq
  rw [inner_sub_right] at eq
  exact sub_eq_zero.mp eq.symm

theorem maxStationarity {n k : ℕ} {ι : Type*} [Finite ι] [Nonempty ι]
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ i, ContDiffOn ℝ 1 (f i) U)
    (hG : ContDiffOn ℝ 1 G U) (hz : G x = 0)
    (hm : IsLocalMinOn (familyMax f) {y | y ∈ U ∧ G y = 0} x)
    (hs : Function.Surjective (fderiv ℝ G x)) :
    letI := Fintype.ofFinite {i // f i x = familyMax f x}
    ∃ (l : EuclideanSpace ℝ (Fin k)) (w : {i // f i x = familyMax f x} → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i • gradient (f i.val) x) = (fderiv ℝ G x).adjoint l := by
  let := Fintype.ofFinite {i // f i x = familyMax f x}
  obtain ⟨i, hi⟩ := exists_active f x
  let : Nonempty {i // f i x = familyMax f x} := ⟨⟨i, hi⟩⟩
  obtain ⟨R, hR, curves⟩ := tangentCurve hU hx hG hz hs
  refine stationarity_of_slopes (fun j : {i // f i x = familyMax f x} =>
    gradient (f j.val) x) _ R hR ?_
  intro d
  obtain ⟨ε, c, hε, hc, _, hd, hfeas⟩ := curves d
  have he : (fun t => c t - (x + t • d.val)) =o[𝓝[>] (0 : ℝ)] (fun t => t) := by
    simpa only [hc, sub_zero, sub_add_eq_sub_sub] using
      hd.isLittleO.mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have ht : Tendsto c (𝓝 (0 : ℝ)) (𝓝[{y | y ∈ U ∧ G y = 0}] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [hc] using hd.continuousAt.tendsto
    · exact Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) (fun t ht => hfeas t ht)
  have hmin : ∀ᶠ t in 𝓝 (0 : ℝ), familyMax f x ≤ familyMax f (c t) :=
    ht.eventually hm
  apply ge_of_tendsto (maxCurveLimit hU hf hx d.val c he)
  filter_upwards [hmin.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht' ht0
  exact div_nonneg (sub_nonneg.mpr ht') (le_of_lt ht0)

end FourVolumeAnalysis.AN17
