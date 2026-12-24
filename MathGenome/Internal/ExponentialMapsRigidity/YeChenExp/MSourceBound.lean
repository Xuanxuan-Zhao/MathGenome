import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSourceBound
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M143
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M143
noncomputable section

open Filter Function Set Metric MeasureTheory D12Complex
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.CPuzzleDef Specs.YeChenExp.CHeightDef Specs.YeChenExp.CWidthDef
open Specs.YeChenExp.CInverse Specs.YeChenExp.M131 Specs.YeChenExp.M143
open Specs.YeChenExp.Field (LocallyL1ConvergesOn InvariantCoefficient)
open private component_nonconstant ae_precomp pullback_eqOn_of_eqOn from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
open private chart_deriv_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131


private theorem logarithmic_pullback_ae {c : ℂ} {μ : ℂ → ℂ} (hc : c ≠ 0)
    (hμ : InvariantCoefficient (f c) μ) {q : ℕ} {O : Set ℂ} {I : ℂ → ℂ} {y : ℂ}
    (hI : UnivalentOn O I) (he : EqOn ((f c)^[q] ∘ I) (logarithmicTerminal y) O) :
    pullback (logarithmicTerminal y) μ =ᵐ[planeArea.restrict O] pullback I μ := by
  have hF : ConformalOn univ (f c) := by simpa using iterate_conformal hc 1
  have hiter := invariant_pullback_iterate univ (f c) μ hF.1
    (component_nonconstant hF.1.1 hF.2) (mapsTo_univ _ _)
    (by rw [Measure.restrict_univ]; exact hμ) q
  have hcomp := pullback_comp O univ I ((f c)^[q]) μ hI.1
    (iterate_conformal hc q).1 (mapsTo_univ _ _)
  have hcongr := pullback_congr_ae O univ I _ _ hI.1
    (component_nonconstant hI.1.1 (fun _ hz => chart_deriv_ne_zero hI hz))
    MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _) hiter
  apply EventuallyEq.trans _ hcongr
  filter_upwards [ae_restrict_mem hI.1.1.measurableSet] with z hz
  exact ((pullback_eqOn_of_eqOn hI.1.1 he) hz).symm.trans (hcomp hz)

private theorem grows_of_failure {W : ℕ → ℝ}
    (h : ¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, W n ≤ C) {u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧
      (∀ n, 1 ≤ u (a n)) ∧ Tendsto (W ∘ a) atTop atTop := by
  have hchoose (n : ℕ) : ∃ j ≥ n, 1 ≤ u j ∧ (n : ℝ) < W j := by
    by_contra! hcontra
    have he : ∀ᶠ j in atTop, 1 ≤ u j := (Filter.tendsto_atTop.1 hu) 1
    apply h
    refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop n, he] with j hj huj
    linarith [hcontra j hj huj]
  choose a han hau haW using hchoose
  refine ⟨a, Filter.tendsto_atTop.2 (fun n => (eventually_ge_atTop n).mono
    (fun j hj => hj.trans (han j))), hau, ?_⟩
  exact tendsto_atTop_mono (fun n => (haW n).le) tendsto_natCast_atTop_atTop

private theorem logarithmic_limit_of_unbounded_width
    (hscale : Specs.YeChenExp.M141.singular_orbit_scale_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {K : ℝ} {x : ℕ → ℂ} {q m : ℕ → ℕ}
    (hrg : Specs.YeChenExp.MRegime.MRegime c μ)
    (hΓ : PuzzleBoundary c Γ) (hK : 1 ≤ K)
    (hx : ∃ A : Set ℂ, IsCompact A ∧ (0 : ℂ) ∉ A ∧ ∀ n, x n ∈ A)
    (hunit : ∀ n, ‖μ (x n)‖ = 1) (hmean : UniformDiskError μ x)
    (hadm : ∀ n, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n))
    (hcenter : ∀ n, lagPoint c (x n) (q n) 0 ∈ centralPiece c Γ (m n))
    (hsep : ∀ n i, 1 ≤ i → i ≤ q n →
      ‖lagPoint c (x n) (q n) 0‖ ≤ K * ‖lagPoint c (x n) (q n) i‖)
    (hr : Tendsto (fun n => ‖lagPoint c (x n) (q n) 0‖) atTop (𝓝 0))
    (hu : Tendsto (fun n => (lagHeight c Γ (x n) (q n) (m n) 0).toReal) atTop atTop)
    (hW : ¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      Specs.YeChenExp.CWidthDef.relativeWidth c Γ (x n) (q n) (m n) (q n) ≤ C) :
    ∃ (s : ℕ → ℂ) (ω : ℂ), (∀ n, s n ≠ 0) ∧ Tendsto s atTop (𝓝 0) ∧ ‖ω‖ = 1 ∧
      LocallyL1ConvergesOn atTop (fun _ => univ) univ
        (fun n => pullback (logarithmicTerminal (s n)) μ) (fun _ => ω) := by
  obtain ⟨A, hA, hA0, hxA⟩ := hx
  have hx0 n : x n ≠ 0 := fun h => hA0 (h ▸ hxA n)
  let y (n : ℕ) := lagPoint c (x n) (q n) 0
  have hy n : y n ≠ 0 := by
    exact iterate_ne_zero hΓ.1 (hadm n).1 (x n)
  have hy0 : Tendsto y atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hr
  let W n := Specs.YeChenExp.CWidthDef.relativeWidth c Γ (x n) (q n) (m n) (q n)
  obtain ⟨a, ha, hau, haW⟩ := grows_of_failure (W := W) hW hu
  obtain ⟨_, _, _, _, _, _, _, hheight⟩ := hscale c μ Γ hrg hΓ
  obtain ⟨H, hH, hheight⟩ := hheight K hK
  obtain ⟨δ, _, _, hδ, _, _, hinv⟩ := relativeInverseDisks H hH.le
  let R n := δ * W (a n)
  have hbranches (n : ℕ) : ∃ g : ℂ → ℂ,
      IsLagInverse c (lagPiece c Γ (x (a n)) (q (a n)) (m (a n)) (q (a n)))
        (q (a n)) (x (a n)) (logarithmicTerminal (y (a n))) (R n) g := by
    let j := a n
    have hcenter' : lagPiece c Γ (x j) (q j) (m j) 0 = centralPiece c Γ (m j) := by
      simpa only [Specs.YeChenExp.CPuzzleDef.lagPiece, Specs.YeChenExp.CPuzzleDef.centralPiece,
        Specs.YeChenExp.CPuzzleDef.puzzlePiece, Nat.add_zero] using
        (connectedComponentIn_eq (hcenter j)).symm
    obtain ⟨_, g, _, _, _, hg⟩ := hinv hΓ (hadm j).2 (q j) le_rfl
      (hadm j).1 hcenter' (hau n) (fun i hi =>
        (hheight (x j) (q j) (m j) i (hadm j).2 (Finset.mem_Ico.mp hi).1
          (Finset.mem_Ico.mp hi).2.le (Or.inl (hx0 j)) (hsep j i
            (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2.le)).2)
    have hmark : lagPoint c (x j) (q j) (q j) = x j := by simp [Specs.YeChenExp.CPuzzleDef.lagPoint]
    refine ⟨g (q j), ?_⟩
    simpa only [hmark] using (hg (q j) (hadm j).1 le_rfl).2.1
  choose I hI using hbranches
  let O (n : ℕ) := disk 0 (R n)
  have hR : Tendsto R atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Filter.tendsto_atTop.1 haW (b / δ)] with n hn
    exact (div_le_iff₀ hδ).mp hn |>.trans_eq (mul_comm _ _)
  have hO : ∀ B : Set ℂ, IsCompact B → B ⊆ univ → ∀ᶠ n in atTop, B ⊆ O n := by
    intro B hB _
    obtain ⟨b, hb⟩ := hB.isBounded.subset_ball (0 : ℂ)
    exact (Filter.tendsto_atTop.1 hR b).mono fun n hn => hb.trans (ball_subset_ball hn)
  have hdata : ChartPullbackData atTop c O univ I (fun _ => 0) 0 (q ∘ a) μ := by
    refine ⟨hΓ.1, ⟨univ_nonempty, isOpen_univ, isPreconnected_univ⟩, mem_univ _,
      hO, Eventually.of_forall (fun n => (hI n).2.2.1), tendsto_const_nhds, ?_, ?_, ?_,
      hrg.1.2.2.2.1.1, ?_, ?_⟩
    · exact Eventually.of_forall fun n => by rw [hrg.1.2.1]; exact mem_univ _
    · obtain ⟨b, hb⟩ := hA.isBounded.subset_ball (0 : ℂ)
      refine ⟨b, Eventually.of_forall fun n => ?_⟩
      rw [(hI n).2.1]
      exact (mem_ball_zero_iff.mp (hb (hxA (a n)))).le
    · refine ⟨ball 0 1, isOpen_ball, mem_ball_self zero_lt_one, Or.inl ?_⟩
      apply Metric.tendstoLocallyUniformlyOn_iff.2
      intro ε hε z hz
      refine ⟨ball 0 1, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz), ?_⟩
      have he := (Metric.tendsto_nhds.1 (hy0.comp ha)) (ε / Real.exp 1) (by positivity)
      filter_upwards [Filter.tendsto_atTop.1 hR 1, he] with n hn hsmall w hw
      have hw' : w ∈ O n := ball_subset_ball hn hw
      rw [dist_comm]
      change dist ((f c)^[q (a n)] (I n w)) 0 < ε
      have heq : (f c)^[q (a n)] (I n w) = y (a n) * Complex.exp w :=
        (hI n).2.2.2.2 hw'
      rw [heq, dist_zero_right, norm_mul, Complex.norm_exp]
      have hwre : w.re ≤ 1 := (Complex.re_le_norm w).trans (mem_ball_zero_iff.mp hw).le
      have hs : ‖y (a n)‖ < ε / Real.exp 1 := by simpa only [dist_zero_right, comp_apply] using hsmall
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hwre) (norm_nonneg _)).trans_lt
        ((lt_div_iff₀ (Real.exp_pos _)).mp hs)
    · intro n
      rw [(hI n).2.1]
      exact hunit _
    · intro ε hε
      obtain ⟨b, hb, he⟩ := hmean ε hε
      exact ⟨b, hb, fun n t ht htb => by
        dsimp only
        rw [(hI n).2.1]
        exact he (a n) t ht htb⟩
  obtain ⟨φ, Q, ω, hφ, _, _, hQ, hQ0, hQ1, hω, hlim⟩ :=
    lebesgue_chart_pullback_subsequence c O univ I (fun _ => 0) 0 (q ∘ a) μ hdata
  obtain ⟨b, d, _, hd⟩ := entire_univalent_affine Q hQ
  have hQid : Q = id := by
    have hb : b = 0 := by simpa [hQ0] using (hd 0).symm
    have hd' : d = 1 := by
      have h := (hasDerivAt_id (0 : ℂ)).const_mul d
      have heq : Q = fun z => d * z := by funext z; simpa [hb] using hd z
      rw [heq] at hQ1
      simpa only [mul_one] using h.deriv.symm.trans hQ1
    funext z
    simp [hd z, hb, hd']
  rw [hQid] at hlim
  refine ⟨y ∘ a ∘ φ, ω, fun n => hy (a (φ n)), (hy0.comp ha).comp hφ.tendsto_atTop, hω, ?_⟩
  intro B hB hBu
  obtain ⟨hlimInt, hInt, hconv⟩ := hlim hB hBu
  have hcoeff : limitCoefficient id ω = fun _ => ω := by
    funext z
    simp only [limitCoefficient, deriv_id, map_one, div_one, mul_one]
  rw [hcoeff] at hlimInt hconv
  have heq n : B ⊆ O (φ n) →
      pullback (logarithmicTerminal (y (a (φ n)))) μ =ᵐ[planeArea.restrict B]
        pullback (I (φ n)) μ := fun hn =>
    ae_restrict_of_ae_restrict_of_subset hn (logarithmic_pullback_ae hΓ.1 hrg.1.2.2.2.2
      (hI (φ n)).2.2.1 (hI (φ n)).2.2.2.2)
  refine ⟨hlimInt, hInt.mono (fun n hn => ⟨subset_univ _, hn.2.congr (heq n hn.1).symm⟩), ?_⟩
  apply hconv.congr'
  filter_upwards [hInt] with n hn
  exact integral_congr_ae ((heq n hn.1).symm.mono fun z hz => by
    change ‖pullback (I (φ n)) μ z - ω‖ = _
    rw [hz]
    rfl)


private theorem scaledField_integrable {μ : ℂ → ℂ} {s : ℂ} (hs : s ≠ 0)
    (hμ : AEMeasurable μ planeArea) (hb : ∀ᵐ z ∂planeArea, ‖μ z‖ ≤ 1)
    {B : Set ℂ} (hB : IsCompact B) :
    IntegrableOn (scaledField μ s) B planeArea := by
  let g : ℂ → ℂ := fun z => s * z
  have hd (z : ℂ) : HasDerivAt g s z := by
    simpa only [g, id_eq, mul_one] using (hasDerivAt_id z).const_mul s
  have hg : HolomorphicOn univ g := ⟨isOpen_univ, fun z _ => (hd z).differentiableAt⟩
  have hnc := component_nonconstant hg.1 (fun z _ => (hd z).deriv.trans_ne hs)
  have hm : AEMeasurable (pullback g μ) planeArea := by
    simpa only [Measure.restrict_univ] using
      aemeasurable_pullback univ univ g μ hg hnc MeasurableSet.univ.nullMeasurableSet
        (mapsTo_univ _ _) (by simpa only [Measure.restrict_univ] using hμ)
  have hn : ∀ᵐ z ∂planeArea, ‖μ (g z)‖ ≤ 1 := by
    simpa only [Measure.restrict_univ] using
      ae_precomp hg hnc MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _)
        (p := fun z => ‖μ z‖ ≤ 1) (by simpa only [Measure.restrict_univ] using hb)
  have he : scaledField μ s = pullback g μ := by
    funext z
    simp only [scaledField, Specs.YeChenExp.Field.pullback, (hd z).deriv]
    rfl
  rw [he]
  let : IsFiniteMeasure (planeArea.restrict B) := ⟨by simpa using hB.measure_lt_top (μ := planeArea)⟩
  apply (integrable_const (1 : ℝ)).mono' hm.restrict.aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae hn] with z hz
  rwa [norm_pullback g μ z ((hd z).deriv.trans_ne hs)]

private theorem logarithmic_error_eq {μ : ℂ → ℂ} {s v ω : ℂ} :
    ‖scaledField μ s (Complex.exp v) - ω * (Complex.exp v / starRingEnd ℂ (Complex.exp v))‖ =
      ‖pullback (logarithmicTerminal s) μ v - ω‖ := by
  let z := Complex.exp v
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hstar : starRingEnd ℂ z ≠ 0 := star_ne_zero.mpr hz
  have hd : deriv (logarithmicTerminal s) v = s * z :=
    ((Complex.hasDerivAt_exp v).const_mul s).deriv
  have he : ω * (z / starRingEnd ℂ z) * (starRingEnd ℂ z / z) = ω := by
    field_simp
  calc
    _ = ‖(scaledField μ s z - ω * (z / starRingEnd ℂ z)) * (starRingEnd ℂ z / z)‖ := by
      rw [norm_mul, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hz), mul_one]
    _ = _ := by
      rw [sub_mul, he]
      simp only [scaledField, Specs.YeChenExp.Field.pullback, hd, map_mul, mul_div_mul_comm]
      rw [mul_assoc]
      rfl

/-- The exponential sends a measurable part of a bounded fundamental strip
bijectively onto each compact test set in the punctured plane. -/
private theorem radial_limit_of_logarithmic_limit {μ : ℂ → ℂ} {s : ℕ → ℂ} {ω : ℂ}
    (hs : ∀ n, s n ≠ 0) (hμ : AEMeasurable μ planeArea)
    (hb : ∀ᵐ z ∂planeArea, ‖μ z‖ ≤ 1)
    (hlim : LocallyL1ConvergesOn atTop (fun _ => univ) univ
      (fun n => pullback (logarithmicTerminal (s n)) μ) (fun _ => ω)) :
    LocallyL1ConvergesOn atTop (fun _ => ({0} : Set ℂ)ᶜ) ({0} : Set ℂ)ᶜ
      (fun n => scaledField μ (s n)) (fun z => ω * (z / starRingEnd ℂ z)) := by
  intro B hB hB0
  have hz0 {z : ℂ} (hz : z ∈ B) : z ≠ 0 := by simpa using hB0 hz
  let ν (z : ℂ) := ω * (z / starRingEnd ℂ z)
  have hν : IntegrableOn ν B planeArea := by
    apply ContinuousOn.integrableOn_compact hB
    intro z hz
    exact (continuousAt_const.mul (continuousAt_id.div (Complex.continuous_conj.continuousAt)
      (star_ne_zero.mpr (hz0 hz)))).continuousWithinAt
  have hsf n := scaledField_integrable (hs n) hμ hb hB
  refine ⟨hν, Eventually.of_forall fun n => ⟨hB0, hsf n⟩, ?_⟩
  let S : Set ℂ := {v | -Real.pi < v.im ∧ v.im ≤ Real.pi} ∩ Complex.exp ⁻¹' B
  have hSm : MeasurableSet S :=
    ((measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
      (measurableSet_le Complex.continuous_im.measurable measurable_const)).inter
      (Complex.continuous_exp.measurable hB.measurableSet)
  have hSi : InjOn Complex.exp S := fun _ hv _ hw he =>
    Complex.exp_inj_of_neg_pi_lt_of_le_pi hv.1.1 hv.1.2 hw.1.1 hw.1.2 he
  have hSB : Complex.exp '' S = B := by
    apply subset_antisymm
    · exact image_subset_iff.mpr fun _ hv => hv.2
    · intro z hz
      refine ⟨Complex.log z, ⟨⟨?_, ?_⟩, ?_⟩, Complex.exp_log (hz0 hz)⟩
      · simpa only [Complex.log_im] using Complex.neg_pi_lt_arg z
      · simpa only [Complex.log_im] using Complex.arg_le_pi z
      · show Complex.exp (Complex.log z) ∈ B
        rwa [Complex.exp_log (hz0 hz)]
  obtain ⟨b, hlog⟩ := hB.exists_bound_of_continuousOn (f := fun z => Real.log ‖z‖)
    (fun z hz => ((Real.continuousAt_log (norm_ne_zero_iff.mpr (hz0 hz))).comp
      continuous_norm.continuousAt).continuousWithinAt)
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn (f := id) continuousOn_id
  let L := closedBall (0 : ℂ) (b + Real.pi)
  have hSL : S ⊆ L := by
    intro v hv
    have hre : |v.re| ≤ b := by
      simpa only [Real.norm_eq_abs, Complex.norm_exp, Real.log_exp] using
        hlog (Complex.exp v) hv.2
    have him : |v.im| ≤ Real.pi := abs_le.mpr ⟨hv.1.1.le, hv.1.2⟩
    exact mem_closedBall_zero_iff.mpr ((Complex.norm_le_abs_re_add_abs_im v).trans
      (add_le_add hre him))
  obtain ⟨hωint, hLint, hconv⟩ := hlim (isCompact_closedBall _ _) (subset_univ L)
  let e (n : ℕ) (z : ℂ) := ‖scaledField μ (s n) z - ν z‖
  let E (n : ℕ) (v : ℂ) := ‖pullback (logarithmicTerminal (s n)) μ v - ω‖
  let M : ℝ := (|C| + 1) ^ 2
  have hbnd : ∀ᶠ n in atTop, (∫ z in B, e n z ∂planeArea) ≤ M * ∫ v in L, E n v ∂planeArea := by
    filter_upwards [hLint] with n hn
    have hEi : IntegrableOn (E n) L planeArea := (hn.2.sub hωint).norm
    have hei : IntegrableOn (e n) B planeArea := ((hsf n).sub hν).norm
    have heq := conformal_change univ S Complex.exp
      ⟨isOpen_univ, fun z _ => (Complex.hasDerivAt_exp z).differentiableAt⟩
      (subset_univ _) hSm.nullMeasurableSet hSi (fun z => ENNReal.ofReal (e n z))
    rw [hSB, ← ofReal_integral_eq_lintegral_ofReal hei (Eventually.of_forall fun _ =>
      norm_nonneg _)] at heq
    have hle : ENNReal.ofReal (∫ z in B, e n z ∂planeArea) ≤
        ENNReal.ofReal (M * ∫ v in L, E n v ∂planeArea) := by
      rw [heq, ENNReal.ofReal_mul (by dsimp [M]; positivity),
        ofReal_integral_eq_lintegral_ofReal hEi (Eventually.of_forall fun _ => norm_nonneg _),
        ← lintegral_const_mul'' _ hEi.aemeasurable.ennreal_ofReal]
      apply le_trans (lintegral_mono_ae ?_) (lintegral_mono_set hSL)
      filter_upwards [ae_restrict_mem hSm] with v hv
      rw [(Complex.hasDerivAt_exp v).deriv, show e n (Complex.exp v) = E n v from
        logarithmic_error_eq]
      have hvb : ‖Complex.exp v‖ ≤ |C| + 1 := by
        have := hC (Complex.exp v) hv.2
        dsimp only [id] at this
        linarith [le_abs_self C]
      dsimp [M]
      gcongr
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by dsimp [M]; positivity) (integral_nonneg (fun _ => norm_nonneg _)))).mp hle
  have hupper : Tendsto (fun n => M * ∫ v in L, E n v ∂planeArea) atTop (𝓝 0) := by
    simpa only [mul_zero] using hconv.const_mul M
  exact squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
    hbnd hupper

theorem source_width_bounded_conditional
    (hscale : Specs.YeChenExp.M141.singular_orbit_scale_type)
    (hradial : no_scaled_radial_limit_type) :
    Specs.YeChenExp.MSourceBound.source_width_bounded_type := by
  intro c μ Γ K x q m hrg hΓ hK hx hunit hmean hadm hcenter hsep hr hu
  by_contra hW
  obtain ⟨s, ω, hs, hs0, hω, hlog⟩ := logarithmic_limit_of_unbounded_width hscale
    hrg hΓ hK hx hunit hmean hadm hcenter hsep hr hu hW
  obtain ⟨hmeas, E, _, _, _, hE⟩ := hrg.1.2.2.2.1
  have hbound : ∀ᵐ z ∂planeArea, ‖μ z‖ ≤ 1 := by
    filter_upwards [hE] with z hz
    rw [hz]
    by_cases hzE : z ∈ E <;> simp [hzE]
  exact hradial c μ Γ hrg hΓ atTop le_rfl s hs hs0 ω
    (mem_sphere_zero_iff_norm.mpr hω) (radial_limit_of_logarithmic_limit hs hmeas hbound hlog)

end YeChenExp

theorem _root_.«YeChenExp».«source_width_bounded» : _root_.«Specs».«YeChenExp».«MSourceBound».«source_width_bounded_type» :=
  @_root_.«YeChenExp».«source_width_bounded_conditional» (@_root_.«YeChenExp».«singular_orbit_scale») (@_root_.«YeChenExp».«no_scaled_radial_limit»)
