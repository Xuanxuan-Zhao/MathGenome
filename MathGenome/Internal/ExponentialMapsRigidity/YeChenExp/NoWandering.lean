import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NoWandering
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WanderingData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.VectorVanish
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakLevel
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.Base (planeArea)
open Specs.YeChenExp.VectorRightInverse

open private integrable_test continuous_column compact_column from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyWeak
open private fderiv_apply_zero_off weak_dbar_congr from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates
open private weak_dbar_ae_rhs from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.VectorRightInverse

private theorem gradient_dbar {V dx dy : ℂ → ℂ} (h : HasWeakGradientOn univ V dx dy) :
    HasWeakDbarOn univ V (fun z => wirtingerBar (dx z) (dy z)) := by
  have hx := locallyIntegrableOn_univ.mp h.2.2.2.1.2.2.1
  have hy := locallyIntegrableOn_univ.mp h.2.2.2.2.2.2.1
  have hv := locallyIntegrableOn_univ.mp h.2.2.2.1.2.1
  refine ⟨isOpen_univ, h.2.2.2.1.2.1, locallyIntegrableOn_univ.mpr ?_, ?_⟩
  · simpa only [wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar, div_eq_mul_inv, Pi.add_apply] using
      (hx.add (hy.continuous_mul continuous_const)).mul_continuous
        (continuous_const (y := (2 : ℂ)⁻¹))
  · intro φ hφ
    have h₁ := h.2.2.2.1.2.2.2 φ hφ
    have h₂ := h.2.2.2.2.2.2.2 φ hφ
    simp only [Measure.restrict_univ] at h₁ h₂ ⊢
    have hxφ := integrable_test hx hφ.1.continuous hφ.2.1
    have hyφ := integrable_test hy hφ.1.continuous hφ.2.1
    have hvφ (e : ℂ) : Integrable (fun z => V z * fderiv ℝ φ z e) planeArea :=
      integrable_test hv (continuous_column e hφ.1) (compact_column e hφ.2.1)
    simp only [wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar]
    conv_lhs =>
      arg 2
      ext z
      rw [show (dx z + Complex.I * dy z) / 2 * φ z =
        (dx z * φ z + Complex.I * (dy z * φ z)) / 2 by ring]
    conv_rhs =>
      arg 1
      arg 2
      ext z
      rw [show V z * ((fderiv ℝ φ z 1 + Complex.I * fderiv ℝ φ z Complex.I) / 2) =
        (V z * fderiv ℝ φ z 1 + Complex.I * (V z * fderiv ℝ φ z Complex.I)) / 2 by ring]
    rw [integral_div, integral_div, integral_add hxφ (hyφ.const_mul _),
      integral_add (hvφ 1) ((hvφ Complex.I).const_mul _), integral_const_mul,
      integral_const_mul, h₁, h₂]
    ring

private theorem weak_dbar_restrict {V g : ℂ → ℂ} {U : Set ℂ}
    (h : HasWeakDbarOn univ V g) (hU : IsOpen U) :
    HasWeakDbarOn U V g := by
  refine ⟨hU, h.2.1.mono_set (subset_univ _), h.2.2.1.mono_set (subset_univ _), ?_⟩
  intro φ hφ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa using h.2.2.2 φ ⟨hφ.1, hφ.2.1, subset_univ _⟩
  · intro z hz
    have hzs : z ∉ tsupport φ := fun h => hz (hφ.2.2 h)
    simp [Specs.YeChenExp.WeakData.wirtingerBar, fderiv_apply_zero_off hzs]
  · intro z hz
    rw [notMem_support.mp (fun h => hz (hφ.2.2 (subset_tsupport _ h))), mul_zero]

private theorem restrict_field {U : Set ℂ} {V μ seed : ℂ → ℂ}
    (hU : IsOpen U) (hV : Continuous V) (hfront : EqOn V 0 (frontier U))
    (hsob : SobolevOn univ V) (hbar : HasWeakDbarOn univ V μ)
    (hseed : U.indicator μ =ᵐ[planeArea] seed) :
    Continuous (U.indicator V) ∧ HasWeakDbarOn univ (U.indicator V) seed := by
  obtain ⟨dx, dy, hg⟩ := hsob
  have hgradbar := gradient_dbar hg
  have hae := Mollify.ae_eq_of_tests isOpen_univ hgradbar.2.2.1 hbar.2.2.1
    (fun φ hs hc ht => (hgradbar.2.2.2 φ ⟨hs, hc, ht⟩).trans
      (hbar.2.2.2 φ ⟨hs, hc, ht⟩).symm)
  obtain ⟨hw, hwg⟩ := WeakLevel.weak_gradient_indicator hU hV hfront hg
  refine ⟨hw, weak_dbar_ae_rhs (gradient_dbar hwg) ?_⟩
  have hae' : (fun z => wirtingerBar (dx z) (dy z)) =ᵐ[planeArea] μ := by simpa using hae
  refine EventuallyEq.trans ?_ hseed
  filter_upwards [hae'] with z hz
  by_cases hzU : z ∈ U
  · simpa only [indicator_of_mem hzU] using hz
  · simp [indicator_of_notMem hzU, wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar]

/-- Push the punctured disk radially to its boundary, fixing its exterior. -/
private def pushOut (x : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  max 1 (r / ‖z - x‖) • (z - x) + x

private theorem pushOut_continuousOn (x : ℂ) (r : ℝ) :
    ContinuousOn (pushOut x r) ({x}ᶜ : Set ℂ) := by
  have hn : Continuous (fun z : ℂ => ‖z - x‖) := (continuous_id.sub continuous_const).norm
  have hdiv : ContinuousOn (fun z : ℂ => r / ‖z - x‖) ({x}ᶜ : Set ℂ) :=
    continuousOn_const.div hn.continuousOn
      (fun z hz => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by simpa using hz)))
  have hmax : ContinuousOn (fun z : ℂ => max 1 (r / ‖z - x‖)) ({x}ᶜ : Set ℂ) :=
    continuous_max.comp_continuousOn (continuousOn_const.prodMk hdiv)
  exact (hmax.smul (continuous_id.sub continuous_const).continuousOn).add continuousOn_const

private theorem pushOut_fixed {x z : ℂ} {r : ℝ} (hz : z ∉ ball x r) :
    pushOut x r z = z := by
  by_cases he : z = x
  · simp [pushOut, he]
  have hp : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have h : r ≤ ‖z - x‖ := by simpa [mem_ball, dist_eq_norm] using hz
  have hd : r / ‖z - x‖ ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using h)
  simp [pushOut, max_eq_left hd]

private theorem pushOut_dist {x z : ℂ} {r : ℝ} (hz : z ≠ x) :
    dist (pushOut x r z) x = max ‖z - x‖ r := by
  have hp : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  rw [dist_eq_norm, pushOut, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans (le_max_left _ _)), max_mul_of_nonneg _ _ hp.le,
    one_mul, div_mul_cancel₀ _ hp.ne']

private theorem disk_complement_preconnected {x y : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hsep : r + s < dist x y) :
    IsPreconnected (closedBall x r ∪ closedBall y s)ᶜ := by
  let U := (closedBall x r ∪ closedBall y s)ᶜ
  by_cases hn : U.Nonempty
  · suffices IsPathConnected U from this.isConnected.isPreconnected
    refine isPathConnected_iff.mpr ⟨hn, ?_⟩
    intro p hp q hq
    have outside (z : ℂ) (hz : z ∈ U) :
        r < dist z x ∧ s < dist z y := by
      simpa [U, mem_closedBall] using hz
    obtain ⟨hpx, hpy⟩ := outside p hp
    obtain ⟨hqx, hqy⟩ := outside q hq
    let ε := min ((dist x y - (r + s)) / 3)
      (min (min (dist p x - r) (dist q x - r)) (min (dist p y - s) (dist q y - s)))
    have he : 0 < ε := lt_min (by linarith)
      (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
    have hε := min_le_left ((dist x y - (r + s)) / 3)
      (min (min (dist p x - r) (dist q x - r)) (min (dist p y - s) (dist q y - s)))
    let R := r + ε
    let S := s + ε
    have hRS : R + S < dist x y := by dsimp [R, S]; linarith
    have hR : 0 < R := by dsimp [R]; linarith
    have hS : 0 < S := by dsimp [S]; linarith
    have hpx' : R ≤ dist p x :=
      le_sub_iff_add_le'.mp (le_trans (min_le_right _ _) ((min_le_left _ _).trans (min_le_left _ _)))
    have hqx' : R ≤ dist q x :=
      le_sub_iff_add_le'.mp (le_trans (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _)))
    have hpy' : S ≤ dist p y :=
      le_sub_iff_add_le'.mp (le_trans (min_le_right _ _) ((min_le_right _ _).trans (min_le_left _ _)))
    have hqy' : S ≤ dist q y :=
      le_sub_iff_add_le'.mp (le_trans (min_le_right _ _) ((min_le_right _ _).trans (min_le_right _ _)))
    let T : Set ℂ := ({x, y} : Set ℂ)ᶜ
    have hpT : p ∈ T := by
      have hx : p ≠ x := fun e => by simp [e, hr.not_gt] at hpx
      have hy : p ≠ y := fun e => by simp [e, hs.not_gt] at hpy
      simp [T, hx, hy]
    have hqT : q ∈ T := by
      have hx : q ≠ x := fun e => by simp [e, hr.not_gt] at hqx
      have hy : q ≠ y := fun e => by simp [e, hs.not_gt] at hqy
      simp [T, hx, hy]
    let P := pushOut x R
    let Q := pushOut y S
    have hsep' := ball_disjoint_closedBall hRS.le
    have hPx (z : ℂ) (hz : z ∈ T) : R ≤ dist (P z) x := by
      rw [show dist (P z) x = max ‖z - x‖ R from pushOut_dist (by
        exact (show z ≠ x ∧ z ≠ y by simpa [T] using hz).1)]
      exact le_max_right _ _
    have hPy (z : ℂ) (hz : z ∈ T) : P z ≠ y := by
      by_cases hzR : z ∈ ball x R
      · have hdist : dist (P z) x = R := by
          apply (pushOut_dist (show z ≠ x ∧ z ≠ y by simpa [T] using hz).1).trans
          exact max_eq_right (by simpa [dist_eq_norm] using (mem_ball.mp hzR).le)
        intro heq
        rw [heq, dist_comm] at hdist
        linarith
      · change pushOut x R z ≠ y
        rw [pushOut_fixed hzR]
        exact (show z ≠ x ∧ z ≠ y by simpa [T] using hz).2
    have hQ (z : ℂ) (hz : z ∈ T) : Q (P z) ∈ U := by
      have hy' : S ≤ dist (Q (P z)) y := by
        exact (le_max_right _ _).trans_eq (pushOut_dist (hPy z hz)).symm
      have hx' : R ≤ dist (Q (P z)) x := by
        by_cases hzS : P z ∈ ball y S
        · have hdist : dist (Q (P z)) y = S :=
            (pushOut_dist (hPy z hz)).trans
              (max_eq_right (by simpa [dist_eq_norm] using (mem_ball.mp hzS).le))
          exact le_of_not_gt fun h => Set.disjoint_left.mp hsep' h hdist.le
        · change R ≤ dist (pushOut y S (P z)) x
          rw [pushOut_fixed hzS]
          exact hPx z hz
      simp only [U, mem_compl_iff, mem_union, mem_closedBall, not_or, not_le]
      exact ⟨by dsimp [R] at hx'; linarith, by dsimp [S] at hy'; linarith⟩
    have hcont : ContinuousOn (Q ∘ P) T :=
      (pushOut_continuousOn y S).comp ((pushOut_continuousOn x R).mono (by simp [T]))
        (fun z hz => by simpa using hPy z hz)
    have hT : IsPathConnected T :=
      ((Set.finite_singleton y).insert x).countable.isPathConnected_compl_of_one_lt_rank
        (by simp [Complex.rank_real_complex])
    have hpath := ((hT.joinedIn p hpT q hqT).map hcont).mono
      (show (Q ∘ P) '' T ⊆ U from image_subset_iff.mpr hQ)
    simpa only [comp_apply, P, Q, pushOut_fixed (not_lt.mpr hpx' : p ∉ ball x R),
      pushOut_fixed (not_lt.mpr hqx' : q ∉ ball x R),
      pushOut_fixed (not_lt.mpr hpy' : p ∉ ball y S),
      pushOut_fixed (not_lt.mpr hqy' : q ∉ ball y S)] using hpath
  · rw [not_nonempty_iff_eq_empty] at hn
    rw [show (closedBall x r ∪ closedBall y s)ᶜ = U from rfl, hn]
    exact isPreconnected_empty

private theorem frontier_component_subset_compl {F : Set ℂ} (hF : IsOpen F) {z : ℂ}
    (hz : z ∈ F) : frontier (connectedComponentIn F z) ⊆ Fᶜ := by
  let C := connectedComponent (⟨z, hz⟩ : F)
  have hC : IsClosed C := isClosed_connectedComponent
  have hEq := connectedComponentIn_eq_image hz
  intro w hw hwF
  have hwcl : w ∈ closure ((Subtype.val : F → ℂ) '' C) := by
    change w ∈ closure (Subtype.val '' connectedComponent (⟨z, hz⟩ : F))
    rw [← hEq]
    exact frontier_subset_closure hw
  have hwC : (⟨w, hwF⟩ : F) ∈ C := by
    rw [← hC.closure_eq, Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    exact hwcl
  apply hw.2
  rw [(hF.connectedComponentIn : IsOpen (connectedComponentIn F z)).interior_eq, hEq]
  exact mem_image_of_mem (Subtype.val : F → ℂ) hwC

private theorem cutoff_coefficient_zero {V : ℂ → ℂ} {x y a b : ℂ} {r s : ℝ}
    (hr : 0 < r) (hsep : r + s < dist x y)
    (hw : HasWeakDbarOn univ V
      (fun z => (closedBall x r).indicator (fun _ => a) z +
        (closedBall y s).indicator (fun _ => b) z))
    (hzero : EqOn V 0 (closedBall x r ∪ closedBall y s)ᶜ) : a = 0 := by
  let ε := (dist x y - (r + s)) / 3
  have he : 0 < ε := by dsimp [ε]; linarith
  let η : ContDiffBump x :=
    ⟨r + ε, r + 2 * ε, by linarith, by linarith⟩
  let φ : ℂ → ℂ := fun z => (η z : ℂ)
  have hφs : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp η.contDiff
  have hφsupp : tsupport φ ⊆ closedBall x (r + 2 * ε) := by
    rw [← η.tsupport_eq]
    exact closure_mono (fun z hz hη => hz (by simp [φ, hη]))
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall x _).of_isClosed_subset (isClosed_tsupport _) hφsupp
  have hdisj : Disjoint (closedBall x (r + 2 * ε)) (closedBall y s) :=
    closedBall_disjoint_closedBall (by dsimp [ε]; linarith)
  have hone : EqOn φ (fun _ => 1) (ball x (r + ε)) := by
    intro z hz
    simp [φ, η.one_of_mem_closedBall (ball_subset_closedBall hz)]
  have hder (z : ℂ) (hz : z ∈ closedBall x r ∪ closedBall y s) (e : ℂ) :
      fderiv ℝ φ z e = 0 := by
    rcases hz with hz | hz
    · have hnear : φ =ᶠ[𝓝 z] (fun _ => 1) :=
        Filter.mem_of_superset
          (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith : r < r + ε) hz)) hone
      rw [hnear.fderiv_eq, fderiv_const_apply, zero_apply]
    · exact fderiv_apply_zero_off (fun hz' => Set.disjoint_left.mp hdisj (hφsupp hz') hz) e
  have hright : (fun z => V z * wirtingerBar (fderiv ℝ φ z 1)
      (fderiv ℝ φ z Complex.I)) = 0 := by
    funext z
    by_cases hz : z ∈ closedBall x r ∪ closedBall y s
    · simp [wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar, hder z hz]
    · have hv : V z = 0 := hzero hz
      simp [hv]
  have hleft : (fun z => ((closedBall x r).indicator (fun _ => a) z +
      (closedBall y s).indicator (fun _ => b) z) * φ z) =
      (closedBall x r).indicator (fun _ => a) := by
    funext z
    by_cases hx : z ∈ closedBall x r
    · have hy : z ∉ closedBall y s :=
        fun hy => Set.disjoint_left.mp hdisj
          (closedBall_subset_closedBall (by linarith : r ≤ r + 2 * ε) hx) hy
      have hval : φ z = 1 := hone (closedBall_subset_ball (by linarith : r < r + ε) hx)
      simp [hx, hy, hval]
    · by_cases hy : z ∈ closedBall y s
      · have hval : φ z = 0 := notMem_support.mp
          (fun hv => Set.disjoint_left.mp hdisj (hφsupp (subset_tsupport _ hv)) hy)
        simp [hx, hval]
      · simp [hx, hy]
  have hi := hw.2.2.2 φ ⟨hφs, hφc, subset_univ _⟩
  simp only [Measure.restrict_univ, hleft, hright] at hi
  have hzint : integral planeArea (0 : ℂ → ℂ) = 0 := by simp
  rw [integral_indicator isClosed_closedBall.measurableSet, integral_const,
    measureReal_restrict_apply_univ, Complex.real_smul, hzint, neg_zero] at hi
  have harea : 0 < planeArea.real (closedBall x r) :=
    ENNReal.toReal_pos (measure_closedBall_pos planeArea x hr).ne'
      ((isCompact_closedBall x r).measure_lt_top (μ := planeArea)).ne
  exact (mul_eq_zero.mp hi).resolve_left (Complex.ofReal_ne_zero.mpr harea.ne')

private theorem no_disk_sources {U : Set ℂ} {V : ℂ → ℂ} {x y a b : ℂ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hAB : Disjoint (closedBall x r) (closedBall y s))
    (hU : IsOpen U) (hne : U.Nonempty) (hout : U ⊆ (closedBall x r ∪ closedBall y s)ᶜ)
    (hV : Continuous V) (hvan : EqOn V 0 U)
    (hw : HasWeakDbarOn univ V
      (fun z => (closedBall x r).indicator (fun _ => a) z +
        (closedBall y s).indicator (fun _ => b) z)) : a = 0 ∧ b = 0 := by
  let Ω := (closedBall x r ∪ closedBall y s)ᶜ
  have hΩ : IsOpen Ω := (isClosed_closedBall.union isClosed_closedBall).isOpen_compl
  have hsep := (disjoint_closedBall_closedBall_iff hr.le hs.le).mp hAB
  have hweak : HasWeakDbarOn Ω V 0 := by
    apply weak_dbar_congr (weak_dbar_restrict hw hΩ) (fun _ _ => rfl)
    intro z hz
    have hz' : z ∉ closedBall x r ∧ z ∉ closedBall y s := by simpa [Ω] using hz
    simp [hz'.1, hz'.2]
  have hhol := Weyl.holomorphic_of_continuous hV.continuousOn hweak
  have hdiff : DifferentiableOn ℂ V Ω := fun z hz => (hhol.2 z hz).differentiableWithinAt
  have hana := hdiff.analyticOnNhd hΩ
  obtain ⟨p, hp⟩ := hne
  have hzero := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (disk_complement_preconnected hr hs hsep) (hout hp) (Filter.mem_of_superset (hU.mem_nhds hp) hvan)
  exact ⟨cutoff_coefficient_zero hr hsep hw hzero,
    cutoff_coefficient_zero (a := b) (b := a) (V := V) hs (by rwa [add_comm, dist_comm])
      (by simpa only [add_comm] using hw) (by simpa only [union_comm] using hzero)⟩

theorem no_wandering : Specs.YeChenExp.NoWandering.no_wandering_type := by
  intro c z hc hz hinj
  obtain ⟨N, _, hd, _, hiso⟩ := wandering_tail c z hc hz hinj
  let w := fun j : ℕ => (f c)^[j + N] z
  let U := fun j : ℕ => fatouComponent c (w j)
  have hfat (n : ℕ) : (f c)^[n] z ∈ Fatou c := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (Set.ext_iff.mp (preimage_fatou c hc) _).mpr ih
  have hU (j : ℕ) : IsOpen (U j) := (fatou_isOpen c).connectedComponentIn
  have hne (j : ℕ) : (U j).Nonempty := ⟨w j, mem_connectedComponentIn (hfat (j + N))⟩
  obtain ⟨x, y, r, s, hr, hs, hA, hB, hAB⟩ := wandering_disks (U 0) (hU 0) (hne 0)
  obtain ⟨μ₁, μ₂, hμ, _⟩ := wandering_coefficients c U hc hd hiso x y r s hr hs hA hB hAB
  have hm₁ : MemLp μ₁ ∞ planeArea := by
    obtain ⟨hm, hb, _⟩ := hμ 1 0
    exact memLp_top_of_bound (by simpa using hm.aestronglyMeasurable) 1
      (.of_forall (by simpa using hb))
  have hm₂ : MemLp μ₂ ∞ planeArea := by
    obtain ⟨hm, hb, _⟩ := hμ 0 1
    exact memLp_top_of_bound (by simpa using hm.aestronglyMeasurable) 1
      (.of_forall (by simpa using hb))
  let ν₁ : BoundedCoefficient := hm₁.toLp μ₁
  let ν₂ : BoundedCoefficient := hm₂.toLp μ₂
  obtain ⟨R, hR, hnorm⟩ := normalized_vector_right_inverse
  let param : Specs.YeChenExp.Exp.Parameter := ⟨c, hc⟩
  obtain ⟨C, _, hC⟩ := normalized_vector_vanish param R hR hnorm
  obtain ⟨a, b, hab, hk⟩ : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ C (a • ν₁ + b • ν₂) = 0 := by
    by_cases h : C ν₁ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
    · refine ⟨C ν₂, -C ν₁, Or.inr (neg_ne_zero.mpr h), ?_⟩
      simp only [map_add, map_smul, smul_eq_mul]
      ring
  let ν : BoundedCoefficient := a • ν₁ + b • ν₂
  let μ := fun z => a * μ₁ z + b * μ₂ z
  have hrep : (ν : ℂ → ℂ) =ᵐ[planeArea] μ := by
    filter_upwards [Lp.coeFn_add (a • ν₁) (b • ν₂), Lp.coeFn_smul a ν₁, Lp.coeFn_smul b ν₂,
      hm₁.coeFn_toLp, hm₂.coeFn_toLp] with q hsum hsm₁ hsm₂ hq₁ hq₂
    change (↑(a • ν₁ + b • ν₂) : ℂ → ℂ) q = a * μ₁ q + b * μ₂ q
    rw [hsum, Pi.add_apply, hsm₁, hsm₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, hq₁, hq₂]
  obtain ⟨_, _, hinv, hμseed, _⟩ := hμ a b
  have hνinv : InvariantCoefficient (f c) (ν : ℂ → ℂ) := by
    have hconf : D12Complex.ConformalOn univ (f c) := by
      simpa only [iterate_one] using iterate_conformal hc 1
    have hnc (q : ℂ) (_ : q ∈ (univ : Set ℂ)) :
        ∃ t ∈ connectedComponentIn univ q, f c t ≠ f c q := by
      rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      by_contra! h
      have heq : f c = fun _ => f c q := funext fun t => h t (mem_univ _)
      have hder := hconf.2 q (mem_univ _)
      rw [heq, deriv_const] at hder
      exact hder rfl
    have ha := pullback_congr_ae univ univ (f c) (ν : ℂ → ℂ) μ hconf.1 hnc
      MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _) (by simpa using hrep)
    have hb : pullback (f c) (ν : ℂ → ℂ) =ᵐ[planeArea] pullback (f c) μ := by simpa using ha
    exact hb.trans (hinv.trans hrep.symm)
  let V : ℂ → ℂ := (R ν).1
  have hvJ : EqOn V 0 (J c) := (hC ν hνinv).2.2 hk
  let seed := fun q => (closedBall x r).indicator (fun _ => a) q +
    (closedBall y s).indicator (fun _ => b) q
  have hseed : (U 0).indicator (ν : ℂ → ℂ) =ᵐ[planeArea] seed := by
    filter_upwards [hrep] with q hq
    by_cases hqU : q ∈ U 0
    · rw [indicator_of_mem hqU, hq]
      exact hμseed hqU
    · have hx : q ∉ closedBall x r := fun h => hqU (hA h)
      have hy : q ∉ closedBall y s := fun h => hqU (hB h)
      simp [seed, hqU, hx, hy]
  obtain ⟨hcont, hsob, hweak⟩ := hR.1 ν
  have hfront : frontier (U 0) ⊆ J c :=
    frontier_component_subset_compl (fatou_isOpen c) (hfat (0 + N))
  obtain ⟨hW, hWbar⟩ := restrict_field (hU 0) (hcont .finite) (hvJ.mono hfront)
    (hsob .finite) (hweak .finite) hseed
  have hdis : Disjoint (U 0) (U 1) := hd zero_ne_one
  have hout : U 1 ⊆ (closedBall x r ∪ closedBall y s)ᶜ :=
    fun _ hq hq' => Set.disjoint_left.mp hdis (union_subset hA hB hq') hq
  have hvan : EqOn ((U 0).indicator V) 0 (U 1) :=
    fun _ hq => indicator_of_notMem (fun h => Set.disjoint_left.mp hdis h hq) _
  obtain ⟨ha, hb⟩ := no_disk_sources hr hs hAB (hU 1) (hne 1) hout hW hvan hWbar
  exact hab.elim (fun h => h ha) (fun h => h hb)

end YeChenExp
