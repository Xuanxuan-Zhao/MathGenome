import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LWidthReturn
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M172
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitial
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M161
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MWidthTail
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M144
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M172
noncomputable section

open Filter Function Set Metric D12Complex MeasureTheory
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.LWidthReturn
open Specs.YeChenExp.MRegime (MRegime)
open Specs.YeChenExp.MMatchData (UniformUnitLebesgueSource)
open Specs.YeChenExp.CHeightDef (IsLagRiemannPair)
open private rescaled_entire from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitial
open private iterate_lagPoint from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
open private real_deriv_log_norm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe

private theorem widthReturn_uniform_error {c μ x} (hreg : MRegime c μ)
    (hx : UniformUnitLebesgueSource μ x) : Specs.YeChenExp.M131.UniformDiskError μ x := by
  obtain ⟨hmeas, E, _, _, _, hE⟩ := hreg.1.2.2.2.1
  have hbound : ∀ᵐ z ∂planeArea, ‖μ z‖ ≤ 1 := hE.mono fun z hz => by
    change ‖μ z‖ = E.indicator (fun _ => (1 : ℝ)) z at hz
    rw [hz]
    by_cases hzE : z ∈ E <;> simp [hzE]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hx.2.2 ε hε
  refine ⟨δ, hδ, fun n t ht htd => ?_⟩
  have hi : IntegrableOn (fun z => μ z - μ (x n)) (disk (x n) t) planeArea :=
    ((integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono'
      (hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (ae_mono Measure.restrict_le_self hbound)).sub
      (integrableOn_const measure_ball_lt_top.ne)
  have hmean := h t ht htd n
  change (∫ z in disk (x n) t, ‖μ z - μ (x n)‖ ∂planeArea) / (Real.pi * t ^ 2) < ε at hmean
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
  exact (div_lt_iff₀ (by positivity)).mp hmean |>.trans_le (by rw [mul_comm])

private theorem widthReturn_terminal_data {c μ Γ U} {x : ℕ → ℂ} {q : ℕ → ℕ} {m : ℕ}
    (hreg : MRegime c μ) (hΓ : PuzzleBoundary c Γ)
    (hy : Tendsto (fun n => lagPoint c (x n) (q n) 0) (freeFilter U) (𝓝 0))
    (hq : ∀ᶠ n in freeFilter U, 1 ≤ q n) :
    (∀ᶠ n in freeFilter U, lagPoint c (x n) (q n) 0 ∈ centralPiece c Γ m) ∧
    (∀ᶠ n in freeFilter U, PuzzleAdmissible c Γ (x n) (q n) m) ∧
    Tendsto (fun n => (Specs.YeChenExp.CHeightDef.lagHeight c Γ (x n) (q n) m 0).toReal) (freeFilter U) atTop := by
  have hdef : PuzzlePieceDefined c Γ m 0 := recurs_centralOrbitAvoids hΓ hreg.2 m
  obtain ⟨hdom, hsc, hproper⟩ := puzzlePiece_domain hΓ hdef
  have hmem : (0 : ℂ) ∈ centralPiece c Γ m := mem_connectedComponentIn hdef
  have hcent := hy.eventually (hdom.2.1.mem_nhds hmem)
  refine ⟨hcent, hcent.mono (fun n hn i hi => ?_), ?_⟩
  · have hm := connectedComponentIn_subset _ _ hn
    change (f c)^[m] (lagPoint c (x n) (q n) 0) ∉ Γ at hm
    change (f c)^[m + i] (lagPoint c (x n) (q n) i) ∉ Γ
    have hmark := iterate_lagPoint c (x n) (Nat.zero_le i) hi
    rw [Nat.sub_zero] at hmark
    rwa [iterate_add_apply, hmark]
  · let V := centralPiece c Γ m
    have hV := isRiemannComponent_of_domain hdom.2.1 hsc hproper hmem
    have hVC : connectedComponentIn V 0 = V :=
      hsc.isPathConnected.isConnected.isPreconnected.connectedComponentIn hmem
    let φ := (normalizedRiemannPair V 0).1
    let ψ := (normalizedRiemannPair V 0).2
    have hp : IsNormalizedRiemannPair V 0 φ ψ := normalized_riemann_pair hV
    have h0 : (0 : ℂ) ∈ connectedComponentIn V 0 := hVC.symm ▸ hmem
    have hψ0 : ψ 0 = 0 := by
      simpa only [hp.2.2.1] using hp.2.1.2.2.2.2.1 (mem_ball_self zero_lt_one)
    have hψ : Tendsto (fun n => ‖ψ (lagPoint c (x n) (q n) 0)‖) (freeFilter U) (𝓝 0) := by
      simpa only [Function.comp_def, hψ0, norm_zero] using
        (((hp.2.1.2.1.2 0 h0).continuousAt.tendsto).comp hy).norm
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [hcent, hq, hψ.eventually_lt_const (Real.exp_pos (-A))] with n hn hqn hh
    let z := lagPoint c (x n) (q n) 0
    have hz : z ≠ 0 := by
      change (f c)^[q n - 0] (x n) ≠ 0
      simpa only [Nat.sub_zero] using iterate_ne_zero hΓ.1 (Nat.succ_le_iff.mp hqn) (x n)
    have hVz : z ∈ connectedComponentIn V 0 := hVC.symm ▸ hn
    have hlog := planeGreen_eq_riemann hV hp.2.1 hp.2.2.1 hVz hz
    have hpos : 0 < ‖ψ z‖ := norm_pos_iff.mpr fun he => hz (by
      simpa only [he, hp.2.2.1] using (hp.2.1.2.2.2.2.2 hVz).symm)
    have heq : lagPiece c Γ (x n) (q n) m 0 = V := (connectedComponentIn_eq hn).symm
    change A ≤ (green (lagPiece c Γ (x n) (q n) m 0) 0 z).toReal
    rw [heq]
    change A ≤ Specs.YeChenExp.Green.planeGreen V 0 z
    change Specs.YeChenExp.Green.planeGreen V 0 z = -Real.log ‖ψ z‖ at hlog
    rw [hlog]
    linarith [(Real.log_le_iff_le_exp hpos).2 hh.le]

private theorem widthReturn_width_bound
    (width : Specs.YeChenExp.M144.width_at_source_type)
    {c μ Γ U} {x : ℕ → ℂ} {q : ℕ → ℕ} {m : ℕ} {K : ℝ}
    (hreg : MRegime c μ) (hΓ : PuzzleBoundary c Γ) (hK : 1 ≤ K)
    (hx : UniformUnitLebesgueSource μ x)
    (hg : ∀ᶠ n in freeFilter U, (1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) m) ∧
      lagPoint c (x n) (q n) 0 ∈ centralPiece c Γ m ∧
      ∀ i, 1 ≤ i → i ≤ q n →
        ‖lagPoint c (x n) (q n) 0‖ ≤ K * ‖lagPoint c (x n) (q n) i‖)
    (hy : Tendsto (fun n => ‖lagPoint c (x n) (q n) 0‖) (freeFilter U) (𝓝 0))
    (hu : Tendsto (fun n => (Specs.YeChenExp.CHeightDef.lagHeight c Γ (x n) (q n) m 0).toReal) (freeFilter U) atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in freeFilter U, Specs.YeChenExp.CWidthDef.relativeWidth c Γ (x n) (q n) m (q n) ≤ C := by
  classical
  let l := freeFilter U
  let : NeBot l := inferInstanceAs (NeBot (U.1 : Filter ℕ))
  let P : ℕ → Prop := fun n => (1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) m) ∧
      lagPoint c (x n) (q n) 0 ∈ centralPiece c Γ m ∧
      ∀ i, 1 ≤ i → i ≤ q n →
        ‖lagPoint c (x n) (q n) 0‖ ≤ K * ‖lagPoint c (x n) (q n) i‖
  -- The source-width bound requires admissibility at every index. Replace the
  -- exceptional indices by one admissible history and transfer the limits back.
  obtain ⟨k, hk⟩ := hg.exists
  let σ n := if P n then n else k
  have hσ (n : ℕ) : P (σ n) := by
    by_cases h : P n <;> simp [σ, h, show P k from hk]
  have hσev : ∀ᶠ n in l, σ n = n := hg.mono fun n hn => ite_eq_left (show P n from hn)
  obtain ⟨δ, _, hwidth⟩ := width c μ Γ K hreg hΓ hK
  obtain ⟨A, hA, hA0, hxA⟩ := hx.1
  have herr := widthReturn_uniform_error hreg hx
  have hB := hwidth l U.2 (x ∘ σ) (q ∘ σ) (fun _ => m)
    ⟨A, hA, hA0, fun n => hxA (σ n)⟩ (fun n => (hx.2.1 (σ n)).2)
    (fun ε hε => by
       obtain ⟨d, hd, hh⟩ := herr ε hε
       exact ⟨d, hd, fun n => hh (σ n)⟩)
    (fun n => (hσ n).1) (fun n => (hσ n).2.1) (fun n => (hσ n).2.2)
    (hy.congr' (hσev.mono fun n hn => by simp [hn]))
    (hu.congr' (hσev.mono fun n hn => by simp [hn]))
  obtain ⟨C, hC, hW⟩ := hB.1
  exact ⟨C, hC, (hW.and hσev).mono fun n ⟨hw, hn⟩ => by simpa [Function.comp_def, hn] using hw⟩

private theorem log_norm_variation {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {w v : ℂ} {s C : ℝ} (hw : w ∈ closedBall w s) (hv : v ∈ closedBall w s)
    (hne : ∀ z ∈ closedBall w s, g z ≠ 0)
    (hb : ∀ z ∈ closedBall w s, ‖deriv g z / g z‖ ≤ C) :
    |Real.log (‖g w‖ / ‖g v‖)| ≤ C * ‖v - w‖ := by
  let z (t : ℝ) := w + (t : ℂ) * (v - w)
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ closedBall w s := by
    rw [mem_closedBall, dist_eq_norm]
    have h : z t - w = (t : ℂ) * (v - w) := by dsimp [z]; ring
    rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    simpa only [one_mul] using
      mul_le_mul ht.2 (mem_closedBall.mp hv |> (dist_eq_norm v w ▸ ·)) (norm_nonneg _) zero_le_one
  let L (t : ℝ) := Real.log ‖g (z t)‖
  let B (t : ℝ) := (deriv g (z t) * (v - w) / g (z t)).re
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt L (B t) t := by
    have hlin : HasDerivAt (fun a : ℂ => w + a * (v - w)) (v - w) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (v - w)).const_add w
    exact real_deriv_log_norm ((((hg (z t)).hasDerivAt.comp (t : ℂ) hlin).comp_ofReal))
      (hne _ (hz t ht))
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hd t ht).hasDerivWithinAt) (C := C * ‖v - w‖) (by
      intro t ht
      change |(deriv g (z t) * (v - w) / g (z t)).re| ≤ _
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [mul_div_right_comm, norm_mul]
      exact mul_le_mul_of_nonneg_right (hb _ (hz t (Ico_subset_Icc_self ht))) (norm_nonneg _))
  have h1 : z 1 = v := by simp [z]
  have h0 : z 0 = w := by simp [z]
  rw [Real.log_div (norm_ne_zero_iff.mpr (hne _ hw)) (norm_ne_zero_iff.mpr (hne _ hv)), abs_sub_comm]
  simpa only [L, h0, h1, Real.norm_eq_abs] using he

private theorem widthReturn_modulus {c Γ U r} {x : ℕ → ℂ} {q D : ℕ → ℕ} {w : ℂ} {s : ℝ}
    (hΓ : PuzzleBoundary c Γ) (hr : IsScale U r) (hs : 0 < s)
    (hD : ∀ᶠ n in freeFilter U, 1 ≤ D n ∧ D n ≤ q n)
    (hv : Tendsto (fun n => lagPoint c (x n) (q n) (D n) / (r n : ℂ)) (freeFilter U) (𝓝 w))
    (hF : TendstoLocallyUniformlyOn (rescaledIterate c r D) id (freeFilter U) (ball w s)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in freeFilter U, ∀ j ≤ D n,
      |‖rescaledIterate c r (fun _ => j) n w‖ /
        (‖lagPoint c (x n) (q n) (D n - j)‖ / r n) - 1| < ε := by
  let l := freeFilter U
  let v n := lagPoint c (x n) (q n) (D n) / (r n : ℂ)
  have hw : w ∈ identityConvergenceSet c U r D :=
    mem_sUnion_of_mem (mem_ball_self hs) ⟨w, s, hs, rfl, hF⟩
  have hpos : ∀ᶠ n in l, 0 < D n := hD.mono fun _ hn => hn.1
  have hcomponent : ball w s ⊆ returnComponent c U r D w :=
    (convex_ball w s).isPreconnected.subset_connectedComponentIn (mem_ball_self hs)
      (subset_sUnion_of_mem ⟨w, s, hs, rfl, hF⟩)
  have hK := (closedBall_subset_ball (half_lt_self hs)).trans hcomponent
  have hzero := returnComponent_omits_zero hΓ.1 hr hpos hw
  obtain ⟨C, hC, hbound⟩ := initialIterates_compact_bounds hΓ.1 hr hpos hw
    (isCompact_closedBall w (s / 2)) hK
  intro ε hε
  have hnh : {t : ℝ | |Real.exp t - 1| < ε} ∈ 𝓝 0 := by
    have hh : Continuous (fun t : ℝ => |Real.exp t - 1|) :=
      (Real.continuous_exp.sub continuous_const).abs
    exact hh.continuousAt (gt_mem_nhds (show |Real.exp 0 - 1| < ε by simpa using hε))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnh
  have hh : Tendsto (fun n => C * ‖v n - w‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using (hv.sub_const w).norm.const_mul C
  filter_upwards [hD, hbound, hv.eventually (closedBall_mem_nhds w (half_pos hs)),
    hh.eventually_lt_const hδ] with n hn hb hvn hsmall j hj
  let g := rescaledIterate c r (fun _ => j) n
  have hne (z : ℂ) (hz : z ∈ closedBall w (s / 2)) : g z ≠ 0 := by
    by_cases hj0 : j = 0
    · subst j
      intro hz0
      have hg0 : g z = z := congrFun (rescaledIterate_zero_time c r n (hr.1 n).ne') z
      have hz' : z = 0 := hg0.symm.trans hz0
      exact hzero (hz' ▸ hK hz)
    · exact div_ne_zero (iterate_ne_zero hΓ.1 (Nat.pos_of_ne_zero hj0) _)
        (by exact_mod_cast (hr.1 n).ne')
  have hwK : w ∈ closedBall w (s / 2) := mem_closedBall_self (half_pos hs).le
  have hm : ‖g (v n)‖ = ‖lagPoint c (x n) (q n) (D n - j)‖ / r n := by
    have hrn : (r n : ℂ) ≠ 0 := by exact_mod_cast (hr.1 n).ne'
    change ‖(f c)^[j] ((r n : ℂ) * (lagPoint c (x n) (q n) (D n) / (r n : ℂ))) /
      (r n : ℂ)‖ = _
    rw [mul_div_cancel₀ _ hrn, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.1 n)]
    simpa only [Nat.sub_sub_self hj] using congrArg (fun z : ℂ => ‖z‖ / r n)
      (iterate_lagPoint c (x n) (Nat.sub_le (D n) j) hn.2)
  -- The single logarithmic derivative bound applies to every initial time.
  have he := log_norm_variation (rescaled_entire c r (fun _ => j) n)
    hwK hvn hne (hb j hj).2
  have hlog := hδsub (show Real.log (‖g w‖ / ‖g (v n)‖) ∈ ball 0 δ by
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact he.trans_lt hsmall)
  change |Real.exp (Real.log (‖g w‖ / ‖g (v n)‖)) - 1| < ε at hlog
  rw [Real.exp_log (div_pos (norm_pos_iff.mpr (hne w hwK))
     (norm_pos_iff.mpr (hne (v n) hvn))), hm] at hlog
  exact hlog

private theorem widthReturn_singular_minimum
    (exclusion : Specs.YeChenExp.M153.countability_and_exclusion_of_identity_limits_type)
    {c μ U r D w s} (hreg : MRegime c μ) (hr : IsScale U r) (hs : 0 < s)
    (hD : ∀ᶠ n in freeFilter U, 1 ≤ D n)
    (hF : TendstoLocallyUniformlyOn (rescaledIterate c r D) id (freeFilter U) (ball w s)) :
    Tendsto (fun n => b c (D n) / ENNReal.ofReal (r n)) (freeFilter U) (𝓝 0) := by
  have hne : D ∉ effectiveTimes c U r := by
    intro heff
    refine (exclusion c μ U r hreg hr).2.2 D w s heff hD hs ?_
    exact ⟨⟨isOpen_ball, fun _ _ => differentiableAt_id⟩,
      Eventually.of_forall (fun n => ⟨isOpen_ball, fun z _ => rescaled_entire c r D n z⟩),
      fun K hK hsub => ⟨Eventually.of_forall (fun _ => hsub),
        (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hF K hsub hK⟩⟩
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    by_cases h : ε = ⊤
    · exact ⟨1, zero_lt_one, h ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, (ENNReal.ofReal_toReal h).le⟩
  have hfail : ¬ ∀ᶠ n in freeFilter U, ENNReal.ofReal (δ * r n) ≤ b c (D n) :=
    fun hh => hne ⟨δ, hδ, hh⟩
  filter_upwards [U.1.eventually_not.mpr hfail] with n hn
  apply le_trans _ hδε
  have hrn : ENNReal.ofReal (r n) ≠ 0 := (ENNReal.ofReal_pos.mpr (hr.1 n)).ne'
  apply (ENNReal.div_le_iff hrn ENNReal.ofReal_ne_top).2
  rw [← ENNReal.ofReal_mul hδ.le]
  exact le_of_lt (lt_of_not_ge hn)

/-- The width criterion yields a marked return along the given histories. -/
theorem width_return_conditional
    (width : Specs.YeChenExp.M144.width_at_source_type)
    (exclusion : Specs.YeChenExp.M153.countability_and_exclusion_of_identity_limits_type)
    (matching : Specs.YeChenExp.M172.matching_at_prescribed_endpoint_type) :
    width_return_type := by
  classical
  intro c μ Γ U r x q m w hreg hΓ hr hx
  dsimp only
  intro hq hw hy hlow heff
  let l := freeFilter U
  let : NeBot l := inferInstanceAs (NeBot (U.1 : Filter ℕ))
  let y n i := lagPoint c (x n) (q n) i
  let W n i := Specs.YeChenExp.CWidthDef.relativeWidth c Γ (x n) (q n) m i
  let v n := y n 0 / (r n : ℂ)
  change Tendsto v l (𝓝 w) at hy
  have hvnorm := hy.norm
  have hnorm (n : ℕ) : ‖v n‖ = ‖y n 0‖ / r n := by
    simp [v, abs_of_pos (hr.1 n)]
  have hmul (n : ℕ) : ‖y n 0‖ = ‖v n‖ * r n := by
    rw [hnorm, div_mul_cancel₀ _ (hr.1 n).ne']
  have hyt : Tendsto (fun n => y n 0) l (𝓝 0) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr.2).mul hy
    apply (show Tendsto (fun n => (r n : ℂ) * v n) l (𝓝 0) by simpa using h).congr
    intro n
    exact mul_div_cancel₀ _ (by exact_mod_cast (hr.1 n).ne')
  obtain ⟨hcent, hadm, hu⟩ := widthReturn_terminal_data hreg hΓ hyt hq
  obtain ⟨κ, hκ, hκev⟩ := hlow
  let L := ‖w‖ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hLv : ∀ᶠ n in l, ‖v n‖ ≤ L :=
    (hvnorm.eventually_lt_const (by dsimp [L]; linarith : ‖w‖ < L)).mono fun _ hn => hn.le
  let K := max 1 (L / κ)
  have hK : 1 ≤ K := le_max_left _ _
  have hKκ : L ≤ K * κ := (div_le_iff₀ hκ).mp (le_max_right _ _)
  have hcomp : ∀ᶠ n in l, ∀ i, 1 ≤ i → i ≤ q n → ‖y n 0‖ ≤ K * ‖y n i‖ := by
    filter_upwards [hLv, hκev] with n hn hi i hi₁ hiq
    calc
      ‖y n 0‖ = ‖v n‖ * r n := hmul n
      _ ≤ L * r n := mul_le_mul_of_nonneg_right hn (hr.1 n).le
      _ ≤ K * κ * r n := mul_le_mul_of_nonneg_right hKκ (hr.1 n).le
      _ ≤ K * ‖y n i‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hi i hi₁ hiq) (zero_le_one.trans hK)
  obtain ⟨C, hC, hCev⟩ := widthReturn_width_bound width hreg hΓ hK hx
    ((hq.and (hadm.and (hcent.and hcomp))).mono fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    (by simpa using hyt.norm) hu
  obtain ⟨_, _, _, _, _, _, _, heights⟩ := singular_orbit_scale c μ Γ hreg hΓ
  obtain ⟨M, hM, hheight⟩ := heights K hK
  have hheights : ∀ᶠ n in l, ∀ i, 1 ≤ i → i ≤ q n →
      Specs.YeChenExp.CHeightDef.lagHeight c Γ (x n) (q n) m i ≤ ENNReal.ofReal M := by
    filter_upwards [hadm, hcomp] with n hn hc i hi hiq
    have hxn : x n ≠ 0 := by
      obtain ⟨A, _, hA, hxA⟩ := hx.1
      exact fun h => hA (h ▸ hxA n)
    exact (hheight (x n) (q n) m i hn hi hiq (.inl hxn) (hc i hi hiq)).2
  have hWnonneg (n : ℕ) : 0 ≤ W n (q n) := by
    change 0 ≤ Specs.YeChenExp.CWidthDef.relativeWidth c Γ (x n) (q n) m (q n)
    unfold Specs.YeChenExp.CWidthDef.relativeWidth
    apply mul_nonneg ENNReal.toReal_nonneg
    apply Finset.prod_nonneg
    intro i _
    unfold Specs.YeChenExp.CLossDef.B
    split_ifs with h
    · exact zero_le_one
    · exact div_nonneg ENNReal.toReal_nonneg (Real.sinh_nonneg_iff.mpr ENNReal.toReal_nonneg)
  have hreturn : ∃ (D : ℕ → ℕ) (s : ℝ), 0 < s ∧
      (∀ᶠ n in l, 1 ≤ D n ∧ D n ≤ q n) ∧
      Tendsto (fun n => y n (D n) / (r n : ℂ)) l (𝓝 w) ∧
      TendstoLocallyUniformlyOn (rescaledIterate c r D) id l (ball w s) := by
    by_cases hcase : (∃ a : ℝ, 0 < a ∧ ∀ᶠ n in l, a ≤ W n (q n)) ∧
        WidthTailStable U c Γ true x q (fun _ => m) r
    · obtain ⟨⟨a, ha, haev⟩, htail⟩ := hcase
      have exists_marked_chart (n i : ℕ)
          (hd : PuzzleAdmissible c Γ (x n) (q n) m) (hi : i ≤ q n) :
          ∃ χ ψ, IsLagRiemannPair c Γ (x n) (q n) m i χ ψ := by
        let z := lagPoint c (x n) (q n) i
        let V := lagPiece c Γ (x n) (q n) m i
        have hz : z ∈ V := mem_connectedComponentIn (hd i hi)
        obtain ⟨hdom, hsc, hproper⟩ := puzzlePiece_domain hΓ (hd i hi)
        have hp := normalized_riemann_pair (isRiemannComponent_of_domain hdom.2.1 hsc hproper hz)
        have hV : connectedComponentIn V z = V :=
          hsc.isPathConnected.isConnected.isPreconnected.connectedComponentIn hz
        exact ⟨_, _, hV ▸ hp.2.1, hp.2.2.1⟩
      let charts (n i : ℕ) : (ℂ → ℂ) × (ℂ → ℂ) :=
        if h : PuzzleAdmissible c Γ (x n) (q n) m ∧ i ≤ q n then
          let H := exists_marked_chart n i h.1 h.2
          (H.choose, H.choose_spec.choose)
        else (id, id)
      have hcharts : ∀ᶠ n in l, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) m ∧
          ∀ i ≤ q n, IsLagRiemannPair c Γ (x n) (q n) m i (charts n i).1 (charts n i).2 := by
        filter_upwards [hq, hadm] with n hn hd
        refine ⟨hn, hd, fun i hi => ?_⟩
        simpa only [charts, dite_eq_left (show PuzzleAdmissible c Γ (x n) (q n) m ∧ i ≤ q n from ⟨hd, hi⟩)]
          using (exists_marked_chart n i hd hi).choose_spec.choose_spec
      let H : Specs.YeChenExp.MImages.SourceDiskData :=
        ⟨x, q, fun n i => (charts n i).1, fun n i => (charts n i).2⟩
      have hyscale : Asymp l (fun n => ‖y n 0‖) r := by
        have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        refine ⟨⟨L, hL, hLv.mono fun n hn => ?_⟩, 2 / ‖w‖, by positivity, ?_⟩
        · change ‖y n 0‖ ≤ L * r n
          rw [hmul]
          exact mul_le_mul_of_nonneg_right hn (hr.1 n).le
        · filter_upwards [hvnorm.eventually_const_lt (half_lt_self hwpos)] with n hn
          rw [hmul, ← mul_assoc]
          apply le_mul_of_one_le_left (hr.1 n).le
          rw [div_mul_eq_mul_div, le_div_iff₀ hwpos, one_mul]
          linarith
      have hWa : Asymp l (fun n => W n (q n)) (fun _ => 1) := by
        refine ⟨⟨C, hC, hCev.mono fun n hn => by simpa using hn⟩, 1 / a,
          one_div_pos.mpr ha, haev.mono fun n hn => ?_⟩
        rw [one_div_mul_eq_div, le_div_iff₀ ha, one_mul]
        exact hn
      exact matching c μ Γ U r m H w
        ⟨⟨hreg, hΓ, hr, hcharts, hyscale, ⟨κ, hκ, hκev⟩, hWa⟩, htail, hw, hy, hx⟩
    · -- If the tail is stable, failure of an eventual positive lower bound
      -- forces the nonnegative widths to converge to zero along the ultrafilter.
      have hdrop : Tendsto (fun n => W n (q n)) l (𝓝 0) ∨
          ¬ WidthTailStable U c Γ true x q (fun _ => m) r := by
        by_cases ht : WidthTailStable U c Γ true x q (fun _ => m) r
        · left
          apply Metric.tendsto_nhds.mpr
          intro ε hε
          have hnot : ¬ ∀ᶠ n in l, ε ≤ W n (q n) := fun hn => hcase ⟨⟨ε, hε, hn⟩, ht⟩
          exact (U.1.eventually_not.mpr hnot).mono fun n hn => by
            simpa [Real.dist_eq, abs_of_nonneg (hWnonneg n)] using lt_of_not_ge hn
        · exact Or.inr ht
      have hbig : Asymptotics.IsBigO l (fun n => W n (q n)) (fun _ => (1 : ℝ)) :=
        Asymptotics.IsBigO.of_bound C (hCev.mono fun n hn => by
          simpa [Real.norm_eq_abs, abs_of_nonneg (hWnonneg n)] using hn)
      obtain ⟨D, hD, hret⟩ := width_drop_return c μ Γ U r (fun _ => 1) x q (fun _ => m) true
        hreg hΓ hr (hq.and hadm) M κ 1 hM.le hκ zero_lt_one
        ((hheights.and hκev).mono fun n ⟨hM, hK⟩ =>
          ⟨fun i hi => hM i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2.le,
           fun i hi => hK i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2.le, zero_lt_one, le_rfl⟩)
        hu hbig (by simpa only [div_one, Specs.YeChenExp.MWidthTail.terminalWidth] using heff)
        (by simpa only [div_one, Specs.YeChenExp.MWidthTail.terminalWidth] using hdrop)
      obtain ⟨hyD, s, hs, hF⟩ := hret rfl (Eventually.of_forall fun _ => rfl) w hw hy
      exact ⟨D, s, hs, hD.2.1.mono (fun _ hn => ⟨hn.1, hn.2.le⟩), hyD,
        (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
          (fun K hsub hK => (hF hK hsub).2)⟩
  obtain ⟨D, s, hs, hD, hyD, hF⟩ := hreturn
  have hratio := widthReturn_modulus hΓ hr hs hD hyD hF
  refine ⟨D, s, hs, hD, hyD, hF, hratio, ?_,
    widthReturn_singular_minimum exclusion hreg hr hs (hD.mono fun _ hn => hn.1) hF⟩
  have hterm : ∀ᶠ n in l, ‖w‖ / 2 ≤ ‖y n 0‖ / r n :=
    (hvnorm.eventually_const_lt (half_lt_self (norm_pos_iff.mpr hw))).mono fun n hn =>
      (hnorm n) ▸ hn.le
  let B := min κ (‖w‖ / 2)
  have hB : 0 < B := lt_min hκ (half_pos (norm_pos_iff.mpr hw))
  refine ⟨B / 2, half_pos hB, ?_⟩
  filter_upwards [hD, hterm, hκev, hratio (1 / 2) (by norm_num)] with n hd ht hk hh j hj
  have hden : B ≤ ‖y n (D n - j)‖ / r n := by
    by_cases hz : D n - j = 0
    · rw [hz]
      exact (min_le_right _ _).trans ht
    · exact (min_le_left _ _).trans ((le_div_iff₀ (hr.1 n)).mpr
        (hk (D n - j) (Nat.pos_of_ne_zero hz) ((Nat.sub_le _ _).trans hd.2)))
  have hp := hB.trans_le hden
  have hhalf : 1 / 2 ≤ ‖rescaledIterate c r (fun _ => j) n w‖ / (‖y n (D n - j)‖ / r n) := by
    linarith [(abs_lt.mp (hh j hj)).1]
  have hv := (le_div_iff₀ hp).mp hhalf
  change B / 2 ≤ ‖rescaledIterate c r (fun _ => j) n w‖
  calc
    B / 2 ≤ (‖y n (D n - j)‖ / r n) / 2 :=
      div_le_div_of_nonneg_right hden (by norm_num)
    _ ≤ _ := by linarith only [hv]

end YeChenExp

theorem _root_.«YeChenExp».«width_return» : _root_.«Specs».«YeChenExp».«LWidthReturn».«width_return_type» :=
  @_root_.«YeChenExp».«width_return_conditional» (@_root_.«YeChenExp».«width_at_source») (@_root_.«YeChenExp».«countability_and_exclusion_of_identity_limits») (@_root_.«YeChenExp».«matching_at_prescribed_endpoint»)
