import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInitialTrunc
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncDrive
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDirectional
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncatedBall

noncomputable section

open Set MeasureTheory
open Classical
open scoped BigOperators ENNReal

namespace YeChenExp

open Specs.YeChenExp.CTruncation
open private pair_symm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private chain_pair disk_open from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz
open private disk_distance_lt_real_iff from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private biholomorphicPair_image from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncCompare

private theorem truncated_ball_open_subset {V : Set ℂ} (hV : IsChainDomain V)
    {x : ℂ} (hx : x ∈ V) (ρ : ℝ) :
    IsOpen (hyperbolicBall V x (ENNReal.ofReal ρ)) ∧
      hyperbolicBall V x (ENNReal.ofReal ρ) ⊆ V := by
  have hR := isRiemannComponent_of_domain hV.1 hV.2.1 hV.2.2.1 hx
  obtain ⟨_, hp, hzero, _⟩ := normalized_riemann_pair hR
  let ψ := (normalizedRiemannPair V x).1
  have hcc : connectedComponentIn V x = V :=
    hV.2.1.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx
  have hcover : PointedDiskCover planeCharts (connectedComponentIn V x) x ψ :=
    ⟨plane_cover_of_pair hp, hzero⟩
  rw [hcc] at hp
  have hball : hyperbolicBall unitDisk 0 (ENNReal.ofReal ρ) =
      Metric.ball (0 : ℂ) (Real.tanh (ρ / 2)) := by
    ext z
    exact disk_distance_lt_real_iff.trans mem_ball_zero_iff.symm
  have hsub : Metric.ball (0 : ℂ) (Real.tanh (ρ / 2)) ⊆ unitDisk :=
    Metric.ball_subset_ball (Real.tanh_lt_one _).le
  have himage : hyperbolicBall V x (ENNReal.ofReal ρ) =
      ψ '' hyperbolicBall unitDisk 0 (ENNReal.ofReal ρ) :=
    hyperbolicBall_image hV.1 hcover (ENNReal.ofReal ρ)
  rw [himage, hball]
  exact ⟨(biholomorphicPair_image hp Metric.isOpen_ball hsub).2.1.1, image_subset_iff.mpr
    (hp.2.2.1.mono_left hsub)⟩

private theorem sum_integral_le_of_multiplicity {m : ℕ} {B : Fin m → Set ℂ}
    {D : Set ℂ} {f : ℂ → ℝ} {N : ℝ}
    (hBm : ∀ i, MeasurableSet (B i)) (hDm : MeasurableSet D)
    (hBD : ∀ i, B i ⊆ D) (hfi : IntegrableOn f D planeArea) (hf : ∀ y, 0 ≤ f y)
    (hN : ∀ y : ℂ, ((Finset.univ.filter fun i => y ∈ B i).card : ℝ) ≤ N) :
    ∑ i, ∫ y in B i, f y ∂planeArea ≤ N * ∫ y in D, f y ∂planeArea := by
  classical
  have hBi (i : Fin m) : Integrable ((B i).indicator f) planeArea :=
    (integrable_indicator_iff (hBm i)).mpr (hfi.mono_set (hBD i))
  have hDi : Integrable (D.indicator f) planeArea :=
    (integrable_indicator_iff hDm).mpr hfi
  have hsum : (∑ i, ∫ y in B i, f y ∂planeArea) =
      ∑ i, ∫ y, (B i).indicator f y ∂planeArea :=
    Finset.sum_congr rfl fun i _ => (integral_indicator (hBm i)).symm
  rw [hsum, ← integral_finsetSum _ (fun i _ => hBi i), ← integral_indicator hDm,
    ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ fun i _ => hBi i) (hDi.const_mul N)
  intro y
  by_cases hy : y ∈ D
  · simp only [indicator, ite_eq_left hy, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hN y) (hf y)
  · have hz (i : Fin m) : y ∉ B i := fun hi => hy (hBD i hi)
    simp [indicator_of_notMem hy, fun i => indicator_of_notMem (hz i) f]

theorem chainTruncation_marked_bound : chainTruncation_marked_bound_type := by
  classical
  intro M hM
  obtain ⟨ρ₀, c, hρ₀, hc, hball⟩ := chainTruncatedBall M hM
  let Q := 2 * Real.pi * Real.log 2
  have hQ : 0 < Q := by
    dsimp [Q]
    positivity
  refine ⟨ρ₀, c, Q / c, hρ₀, hc, div_pos hQ hc, ?_⟩
  intro n Ω U hΩ hU r hr K hK ξ hξ m x hx ρ hρ hρmax N H B gP hN
  let D := unitDisk \ chainTruncatedDisk U r K
  let f : ℂ → ℝ := fun y => (‖y - ξ.val‖ ^ 2)⁻¹
  let α := chainDirectionalLoss U r K ξ
  have hf (y : ℂ) : 0 ≤ f y := by dsimp [f]; positivity
  have hUK := (hU.2.1 K hK).1
  have hpair := chain_pair hUK
  have hH (i : Fin m) : IsOpen (H i) ∧ H i ⊆ U K :=
    truncated_ball_open_subset hUK (hx i).1 ρ
  have hBm (i : Fin m) : MeasurableSet (B i) :=
    (biholomorphicPair_image (pair_symm hpair) (hH i).1 (hH i).2).2.1.1.measurableSet
  have hlocal (i : Fin m) : B i ⊆ D ∧
      ENNReal.ofReal (c * ρ ^ 2 * gP i) ≤ ∫⁻ y in B i, ENNReal.ofReal (f y) ∂planeArea := by
    obtain ⟨hsub, hi⟩ := hball U K r hUK hr (x i) (hx i).1 (hx i).2.1 (hx i).2.2 ρ hρ hρmax
    exact ⟨hsub, by simpa only [gP, mul_assoc] using hi ξ⟩
  refine ⟨fun i => ⟨?_, (hlocal i).1, (hlocal i).2⟩, ?_⟩
  · refine Set.disjoint_left.mpr fun y hy hyC => ?_
    exact ((hlocal i).1 ⟨y, hy, rfl⟩).2 ⟨y, hyC, rfl⟩
  have hNB (z : ℂ) : ((Finset.univ.filter fun i => z ∈ B i).card : ℝ) ≤ N := by
    apply le_trans _ (hN (chainInverseChart U K z))
    exact_mod_cast Finset.card_le_card (fun i hi => by
      obtain ⟨y, hy, he⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← he, hpair.2.2.2.2.2 ((hH i).2 hy)]
        exact hy⟩)
  obtain ⟨_, hDdomain, _⟩ := chainTruncation_domains hΩ hU r hr K hK
  have hDm : MeasurableSet D := disk_open.measurableSet.diff hDdomain.1.measurableSet
  obtain ⟨hfi, ha, hb⟩ := chainDirectionalArea_bound hΩ hU r hr K hK ξ hξ
  have hi (i : Fin m) : c * ρ ^ 2 * gP i ≤ ∫ y in B i, f y ∂planeArea := by
    have hn : 0 ≤ᵐ[planeArea.restrict (B i)] f := Filter.Eventually.of_forall hf
    have h := (hlocal i).2
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi.mono_set (hlocal i).1) hn] at h
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hf)).mp h
  have hN₀ : 0 ≤ N := le_trans (Nat.cast_nonneg _) (hN 0)
  have hsum : c * ρ ^ 2 * ∑ i, gP i ≤ N * (Q * α) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i, ∫ y in B i, f y ∂planeArea := Finset.sum_le_sum fun i _ => hi i
      _ ≤ N * ∫ y in D, f y ∂planeArea :=
        sum_integral_le_of_multiplicity hBm hDm (fun i => (hlocal i).1) hfi hf hNB
      _ ≤ _ := mul_le_mul_of_nonneg_left (ha.trans hb) hN₀
  have hpos : 0 < c * ρ ^ 2 := by positivity
  calc
    ∑ i, gP i ≤ N * (Q * α) / (c * ρ ^ 2) := (le_div_iff₀ hpos).mpr (by
      rw [mul_comm]
      exact hsum)
    _ = _ := by ring

theorem chainDirectionalTruncation : chainDirectionalTruncation_type := by
  obtain ⟨C, hC, hinitial⟩ := chainInitialTruncation
  refine ⟨chainTruncation_marked_bound, C, hC, ?_⟩
  intro n Ω U ν hΩ hU hν r hr
  obtain ⟨hanti, hlip⟩ := chainTruncationLoss_antitone_lipschitz hΩ hU hr
  obtain ⟨_, _, _, _, hL₀, _⟩ := hinitial hΩ hU r hr
  refine ⟨?_, hanti, hlip, hL₀, chainDirectionalLoss_measurable hΩ hU r hr,
    chainDirectionalLoss_deriv_bound hΩ hU hν r hr,
    chainDirectionalArea_bound hΩ hU r hr,
    chainDirectionalLoss_driving_bounds hΩ hU hν r hr⟩
  intro K hK
  exact ⟨(chainTruncation_domains hΩ hU r hr K hK).1,
    chainTruncationLoss_nonneg hU hr hK,
    (chainDirectionalLoss_lowerSemicontinuous hΩ hU r hr K hK).1⟩

end YeChenExp
