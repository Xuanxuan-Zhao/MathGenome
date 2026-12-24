import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSmallDerivative
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MPreGerm
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadiusCompare
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M152
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MFixedCount
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MVanishingData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MPreGerm
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadiusCompare
open Filter Function Set D12Complex
open scoped Topology ENNReal

namespace YeChenExp

open private rescaled_entire from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M152
open private lagComponent terminal_chart relative_ratio_bounds relativeWidth_nonneg
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
open private zero_mem_unitDisk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem frontier_component_subset_singularSet (c : ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (n : ℕ → ℕ) :
    frontier (singularComplementComponent c U r n) ⊆ singularSet c U r n := by
  let S := singularSet c U r n
  let Ω := singularComplementComponent c U r n
  have hopen : IsOpen Sᶜ := (isClosed_singularSet c U r n).isOpen_compl
  intro z hz
  by_contra hnot
  have hzS : z ∈ Sᶜ := hnot
  obtain ⟨w, hw, hwcomp⟩ := mem_closure_iff.mp (frontier_subset_closure hz)
    (connectedComponentIn Sᶜ z) (hopen.connectedComponentIn) (mem_connectedComponentIn hzS)
  have hw' : Ω = connectedComponentIn Sᶜ w := connectedComponentIn_eq hwcomp
  have hw'' : connectedComponentIn Sᶜ z = connectedComponentIn Sᶜ w := connectedComponentIn_eq hw
  have hzΩ : z ∈ Ω := (hw''.trans hw'.symm) ▸ mem_connectedComponentIn hzS
  exact hz.2 (hopen.connectedComponentIn.interior_eq.symm ▸ hzΩ)

/-- The width estimate only needs the radius bound along the chosen representative. -/
private theorem source_width_tendsto_zero
    (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (j : ℕ → ℕ) (ζ : ℂ)
    (h : RelativeOrbitHistory c μ Γ U r (fun _ => 0) j ζ)
    {C : ℝ}
    (hR : ∀ᶠ k in freeFilter U, centralRadius c Γ (j k) ≤ C * ‖a c (j k)‖)
    (hder : Tendsto (fun k => ‖D c (j k)‖) (freeFilter U) (𝓝 0)) :
    Tendsto (fun k => relativeWidth c Γ 0 (j k) 0 (j k)) (freeFilter U) (𝓝 0) := by
  obtain ⟨A, B, E, hA, _, _, hratio⟩ := relative_ratio_bounds
  have hadm := eventually_central_admissible c μ Γ U r 0 (fun _ => 0) j ζ h
  let : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨k₀, hk₀⟩ := hadm.exists
  have hcenter (k : ℕ)
      (hk : lagPoint c 0 (j k) 0 ∈ centralPiece c Γ 0) :
      lagPiece c Γ 0 (j k) 0 0 = centralPiece c Γ 0 :=
    (connectedComponentIn_eq hk).symm
  obtain ⟨φ, ψ, hφ, hφ0⟩ := terminal_chart h.2.1 hk₀.2 (hcenter k₀ hk₀.1)
  have h0mem : (0 : ℂ) ∈ centralPiece c Γ 0 :=
    hφ0 ▸ hφ.2.2.1 (show (0 : ℂ) ∈ unitDisk from zero_mem_unitDisk)
  have hψ0 : ψ 0 = 0 :=
    (congrArg ψ hφ0.symm).trans (hφ.2.2.2.2.1 zero_mem_unitDisk)
  have hraw : Tendsto (fun k => lagPoint c 0 (j k) 0) (freeFilter U) (𝓝 0) := by
    have hscale : Tendsto (fun k => (r k : ℂ)) (freeFilter U) (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp h.2.2.1.2
    have hprod := h.2.2.2.2.2.1.mul hscale
    rw [mul_zero] at hprod
    exact hprod.congr fun k => div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (h.2.2.1.1 k).ne')
  have hψlim : Tendsto (fun k => ψ (lagPoint c 0 (j k) 0)) (freeFilter U) (𝓝 0) := by
    have hcomp : Tendsto (fun k => ψ (lagPoint c 0 (j k) 0)) (freeFilter U) (𝓝 (ψ 0)) :=
      (hφ.2.1.2 0 h0mem).continuousAt.tendsto.comp hraw
    rwa [hψ0] at hcomp
  have hhalf : ∀ᶠ k in freeFilter U, ‖ψ (lagPoint c 0 (j k) 0)‖ ≤ 1 / 2 :=
    (hψlim.eventually_mem (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ hk => by
        rw [Metric.mem_ball, dist_zero_right] at hk
        exact hk.le
  let W := fun k => relativeWidth c Γ 0 (j k) 0 (j k)
  change Tendsto W (freeFilter U) (𝓝 0)
  refine squeeze_zero' (g := fun k => C * ‖D c (j k)‖ / (2 * A))
    (Eventually.of_forall fun k => relativeWidth_nonneg c Γ 0 (j k) 0 (j k)) ?_ ?_
  · filter_upwards [hadm, h.2.2.2.2.1, hhalf, hR] with k hk hjk hpk hRk
    let q := j k
    have hq : lagPoint c 0 q q = 0 := by
      change (f c)^[q - q] 0 = 0
      simp
    have hm : lagPoint c 0 q q ∈ lagPiece c Γ 0 q 0 q :=
      mem_connectedComponentIn (hk.2 q le_rfl)
    have hmark : (0 : ℂ) ∈ lagPiece c Γ 0 q 0 q :=
      (congrArg (fun z => z ∈ lagPiece c Γ 0 q 0 q) hq).mp hm
    obtain ⟨hsource, heq⟩ := lagComponent h.2.1 hk.2 le_rfl hmark
    let χ := (normalizedRiemannPair (lagPiece c Γ 0 q 0 q) 0).1
    let ψq := (normalizedRiemannPair (lagPiece c Γ 0 q 0 q) 0).2
    obtain ⟨_, hχ, hχ0, _⟩ := normalized_riemann_pair hsource
    have hpair : IsLagRiemannPair c Γ 0 q 0 q χ ψq :=
      ⟨heq ▸ hχ, hχ0.trans hq.symm⟩
    have hrad := conformalRadius_eq_norm_deriv hsource hχ hχ0
    change χ 0 = 0 at hχ0
    change conformalRadius (lagPiece c Γ 0 q 0 q) 0 = ‖deriv χ 0‖ at hrad
    have hcPiece : lagPiece c Γ 0 q 0 q = centralPiece c Γ q := by
      change puzzlePiece c Γ (0 + q) (lagPoint c 0 q q) = centralPiece c Γ q
      rw [hq, zero_add]
      rfl
    rw [hcPiece] at hrad
    change centralRadius c Γ q = _ at hrad
    let y := lagPoint c 0 q 0
    let p := ψ y
    have hynz : y ≠ 0 := by
      change (f c)^[q - 0] 0 ≠ 0
      rw [Nat.sub_zero]
      change (f c)^[j k] 0 ≠ 0
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjk)
      rw [hd, Function.iterate_succ_apply']
      exact mul_ne_zero h.2.1.1 (Complex.exp_ne_zero _)
    have hp : 0 < ‖p‖ := norm_pos_iff.mpr fun hp => hynz <| calc
      y = φ p := (hφ.2.2.2.2.2 hk.1).symm
      _ = 0 := hp ▸ hφ0
    have hφu : UnivalentOn unitDisk φ := ⟨hφ.1, hφ.2.2.2.2.1.injOn⟩
    have hlow := (hratio φ hφu hφ0 p hp hpk).1
    obtain ⟨_, hlog⟩ := relativeLagMap_deriv_zero h.2.1 hk.2 hjk le_rfl hpair
      (hcenter k hk.1) hφ hφ0
    let F := (f c)^[q]
    let logMap := relativeLagMap c 0 q q χ
    change ‖deriv logMap 0‖ = 2 * ‖p * deriv φ p / φ p‖ * W k at hlog
    have hcom : F ∘ χ = fun z => y * Complex.exp (logMap z) :=
      funext (relativeLagMap_exp hjk le_rfl hpair)
    have hf : Differentiable ℂ (f c) := fun z => (hasDerivAt_f c z).differentiableAt
    have hF : Differentiable ℂ F := hf.iterate q
    have hl0 : logMap 0 = 0 := by
      change (f c)^[q - 1] (χ 0) - (f c)^[q - 1] 0 = 0
      rw [hχ0, sub_self]
    have hlogDiff : DifferentiableAt ℂ logMap 0 :=
      ((hf.iterate (q - 1) (χ 0)).comp 0 (hχ.1.2 0 zero_mem_unitDisk)).sub_const _
    have he := (((Complex.hasDerivAt_exp (logMap 0)).comp 0 hlogDiff.hasDerivAt).const_mul y).deriv
    rw [hl0, Complex.exp_zero, one_mul] at he
    change deriv (fun z => y * Complex.exp (logMap z)) 0 = y * deriv logMap 0 at he
    have he' := ((hF (χ 0)).hasDerivAt.comp 0 (hχ.1.2 0 zero_mem_unitDisk).hasDerivAt).deriv
    change deriv (F ∘ χ) 0 = deriv F (χ 0) * deriv χ 0 at he'
    rw [hχ0, hcom, he] at he'
    have hproduct := congrArg norm he'
    change ‖y * deriv logMap 0‖ = ‖deriv F 0 * deriv χ 0‖ at hproduct
    rw [norm_mul, norm_mul, ← hrad, hlog] at hproduct
    change ‖y‖ * (2 * ‖p * deriv φ p / φ p‖ * W k) =
      ‖D c q‖ * centralRadius c Γ q at hproduct
    have hy : y = a c q := by
      change (f c)^[q - 0] 0 = (f c)^[q] 0
      rw [Nat.sub_zero]
    have hRc : centralRadius c Γ q ≤ C * ‖y‖ := by
      rw [hy]
      exact hRk
    have hW : 0 ≤ W k := relativeWidth_nonneg ..
    have hprod : ‖y‖ * (2 * A * W k) ≤ ‖y‖ * (C * ‖D c q‖) := calc
      _ ≤ ‖y‖ * (2 * ‖p * deriv φ p / φ p‖ * W k) := by gcongr
      _ = ‖D c q‖ * centralRadius c Γ q := hproduct
      _ ≤ ‖D c q‖ * (C * ‖y‖) := by gcongr
      _ = _ := by ring
    have hW' := le_of_mul_le_mul_left hprod (norm_pos_iff.mpr hynz)
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * A)).mpr (by
      simpa only [mul_comm (W k)] using hW')
  · simpa only [mul_zero, zero_div] using (hder.const_mul C).div_const (2 * A)

private theorem count_small_derivative_of_width
    (preliminary : Specs.YeChenExp.MPreGerm.vanishing_width_preliminary_germ_type)
    (width : ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
      (r : ℕ → ℝ) (j : ℕ → ℕ) (ζ : ℂ),
      RelativeOrbitHistory c μ Γ U r (fun _ => 0) j ζ →
      Tendsto (fun k => ‖D c (j k)‖) (freeFilter U) (𝓝 0) →
      Tendsto (fun k => relativeWidth c Γ 0 (j k) 0 (j k)) (freeFilter U) (𝓝 0)) :
    Specs.YeChenExp.MSmallDerivative.small_derivative_boundary_countable_type := by
  intro c μ Γ U r δ n hreg hΓ hr hδ hcut
  refine (limitFixedPoints_countable c U r hr).mono ?_
  intro ζ hζ
  obtain ⟨hfront, hsmall⟩ := hζ
  have hS := frontier_component_subset_singularSet c U r n hfront
  have hζne : ζ ≠ 0 := by
    rintro rfl
    exact Set.disjoint_left.mp (singularSet_disjoint_ball c U r n δ hreg.2 hr hδ hcut)
      hS (Metric.mem_ball_self hδ)
  obtain ⟨j, hj, hjlim⟩ := (mem_singularSet_iff_exists_orbit_tendsto c U r n ζ).mp hS
  have hjcut : ∀ᶠ k in freeFilter U, j k ≤ cutoffTime c r δ k :=
    (hj.and hcut).mono fun _ hk => hk.1.2.trans hk.2
  have hjeff : j ∈ effectiveTimes c U r :=
    (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r j hreg.2 hr).mpr ⟨δ, hδ, hjcut⟩
  have hintermediate : ∀ᶠ k in freeFilter U,
      ∀ i : ℕ, 1 ≤ i → i < j k → δ * r k ≤ ‖lagPoint c 0 (j k) i‖ := by
    filter_upwards [hjcut] with k hk i _ hi
    have hb := (le_cutoffTime_iff c r δ k (j k) hreg.2 (hr.1 k) hδ).mp hk
    have hmin : b c (j k) ≤ ENNReal.ofReal ‖a c (j k - i)‖ :=
      Finset.inf_le (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (hb.trans hmin)
  have hjterminal : Tendsto (fun k => (f c)^[j k] 0 / (r k : ℂ)) (freeFilter U) (𝓝 ζ) := hjlim
  have hhistory : RelativeOrbitHistory c μ Γ U r (fun _ => 0) j ζ :=
    ⟨hreg, hΓ, hr, hζne, hj.mono fun _ hk => hk.1,
      by
        change Tendsto (fun k => (f c)^[j k - 0] 0 / (r k : ℂ)) (freeFilter U) (𝓝 ζ)
        exact hjterminal.congr fun k => by rw [Nat.sub_zero], ⟨δ, hδ, hintermediate⟩, hjeff⟩
  obtain ⟨T, w, η, G, hw, hη, hT, _, _, hconv, _, hfix, _⟩ :=
    preliminary c μ Γ U r 0 (fun _ => 0) j ζ
      ⟨hhistory, width c μ Γ U r j ζ hhistory (hsmall j hj hjlim)⟩
  have hTn : ∀ᶠ k in freeFilter U, 1 ≤ T k ∧ T k ≤ n k :=
    (hT.and hj).mono fun _ hk => ⟨hk.1.1, hk.1.2.1.le.trans hk.2.2⟩
  obtain ⟨z, hzΩ, hz⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hfront) η hη
  have hmeet : (Metric.ball ζ η ∩ singularComplementComponent c U r n).Nonempty :=
    ⟨z, Metric.mem_ball.mpr (by rwa [dist_comm]), hzΩ⟩
  have hne : ¬ EqOn G id (disk ζ η) := by
    intro hid
    apply no_identity_limit_on_singular_complement c U r δ n T ζ η
      hreg.1.1 hreg.2 hr hδ hη hcut hTn hmeet
    refine ⟨⟨Metric.isOpen_ball, fun _ _ => differentiableAt_id⟩, hconv.2.1, ?_⟩
    intro K hK hsub
    obtain ⟨hdom, hunif⟩ := hconv.2.2 (K := K) hK hsub
    exact ⟨hdom, hunif.congr_right (hid.mono hsub)⟩
  refine ⟨ζ, η, T, G, Metric.mem_ball_self hη, ?_, hfix, hne⟩
  refine ⟨hconv.1, Eventually.of_forall fun k =>
    ⟨isOpen_univ, fun z _ => rescaled_entire c r T k z⟩, ?_⟩
  intro K hK hsub
  exact ⟨Eventually.of_forall fun _ => subset_univ _, (hconv.2.2 (K := K) hK hsub).2⟩

/-- Count the boundary points with vanishing representative derivatives,
given the preliminary germ construction and the central radius comparison. -/
theorem small_derivative_boundary_countable_conditional
    (preliminary : Specs.YeChenExp.MPreGerm.vanishing_width_preliminary_germ_type)
    (compareRadius : Specs.YeChenExp.MRadiusCompare.radius_compare_type) :
    Specs.YeChenExp.MSmallDerivative.small_derivative_boundary_countable_type := by
  apply count_small_derivative_of_width preliminary
  intro c μ Γ U r j ζ h hder
  obtain ⟨_, C, _, hC, hR⟩ := compareRadius c μ Γ h.1 h.2.1
  refine source_width_tendsto_zero c μ Γ U r j ζ h (C := C) ?_ hder
  filter_upwards [h.2.2.2.2.1] with k hj
  have hmin : b c (j k) ≤ ENNReal.ofReal ‖a c (j k)‖ :=
    Finset.inf_le (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩)
  have hminReal : (b c (j k)).toReal ≤ ‖a c (j k)‖ := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hmin
  exact (hR (j k) hj).2.trans (mul_le_mul_of_nonneg_left hminReal hC.le)

end YeChenExp

theorem _root_.«YeChenExp».«small_derivative_boundary_countable» : _root_.«Specs».«YeChenExp».«MSmallDerivative».«small_derivative_boundary_countable_type» :=
  @_root_.«YeChenExp».«small_derivative_boundary_countable_conditional» (@_root_.«YeChenExp».«vanishing_width_preliminary_germ») (@_root_.«YeChenExp».«radius_compare»)
