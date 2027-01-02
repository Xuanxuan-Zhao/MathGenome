import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.DiskDirichlet
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DiskMinimization

noncomputable section
open Filter MeasureTheory InnerProductSpace Topology
open scoped ENNReal ContDiff Real
namespace IndexGeometry.GEO12.DiskMinimization
open Plateau

/-! ### Degree-one lifts and uniform approximation -/
private lemma displacement (θ : ℝ → ℝ) (hc : Continuous θ)
    (hp : ∀ t, θ (t + 2 * π) = θ t + 2 * π) :
    ∃ d : Circle → ℝ, Continuous d ∧ ∀ t, d (Circle.exp t) = θ t - t := by
  let d := fun x : Circle => θ (Complex.arg x) - Complex.arg x
  have per : Function.Periodic (fun t => θ t - t) (2 * π) := by
    intro t
    simp [hp]
  have hd (t : ℝ) : d (Circle.exp t) = θ t - t := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp t))
    unfold d
    rw [hk, ← zsmul_eq_mul]
    exact per.zsmul k t
  refine ⟨d, ?_, hd⟩
  apply (Circle.isCoveringMap_exp.isOpenMap.isQuotientMap
    Circle.exp.continuous Circle.exp_surjective).continuous_iff.mpr
  rw [show d ∘ Circle.exp = fun t => θ t - t from funext hd]
  exact hc.sub continuous_id

private lemma homeo (θ : ℝ → ℝ) (hc : Continuous θ) (hm : StrictMono θ)
    (hp : ∀ t, θ (t + 2 * π) = θ t + 2 * π) :
    ∃ h : Circle ≃ₜ Circle, ∀ t, h (Circle.exp t) = Circle.exp (θ t) := by
  obtain ⟨d, cd, hd⟩ := displacement θ hc hp
  let h := fun x : Circle => x * Circle.exp (d x)
  have hh (t : ℝ) : h (Circle.exp t) = Circle.exp (θ t) := by
    simp only [h, hd, ← Circle.exp_add, add_sub_cancel]
  have hi : Function.Injective h := by
    intro x y e
    obtain ⟨a, rfl⟩ := Circle.exp_surjective x
    obtain ⟨b, rfl⟩ := Circle.exp_surjective y
    rw [hh, hh] at e
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp e
    apply Circle.exp_eq_exp.mpr
    refine ⟨k, hm.injective ?_⟩
    have aux := hd (b + k * (2 * π))
    rw [← show Circle.exp b = Circle.exp (b + k * (2 * π)) from
      (Circle.exp_eq_exp.mpr ⟨k, rfl⟩).symm, hd] at aux
    linarith
  have hs : Function.Surjective h := by
    intro x
    obtain ⟨b, rfl⟩ := Circle.exp_surjective x
    have pos : 0 < 2 * π := by positivity
    obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico pos b (θ 0)
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 0 + 2 * π by positivity)
      hc.continuousOn (show b - k • (2 * π) ∈ Set.Icc (θ 0) (θ (0 + 2 * π)) by
        rw [hp]; exact ⟨hk.1, hk.2.le⟩)
    refine ⟨Circle.exp t, ?_⟩
    rw [hh, ht, sub_eq_add_neg, ← neg_smul]
    exact Circle.periodic_exp.zsmul (-k) b
  let e := Equiv.ofBijective h ⟨hi, hs⟩
  have ce : Continuous e := continuous_id.mul (Circle.exp.continuous.comp cd)
  exact ⟨ce.homeoOfEquivCompactToT2, hh⟩

private lemma forward {m} (Γ : JordanCurve m) (f : Circle → Target m)
    (hf : admissibleTrace Γ f) :
    ∃ h : ℕ → Circle ≃ₜ Circle, (∀ n, oriented (h n)) ∧
      TendstoUniformly (fun n x => Γ.γ (h n x)) f atTop := by
  obtain ⟨θ, hc, hm, hp, ht⟩ := hf
  obtain ⟨d, cd, hd⟩ := displacement θ hc hp
  let r := fun n : ℕ => (1 : ℝ) / (n + 1)
  let ψ := fun (n : ℕ) (t : ℝ) => (1 - r n) * θ t + r n * t
  have cp (n) : Continuous (ψ n) := by unfold ψ; fun_prop
  have mp (n) : StrictMono (ψ n) := by
    have hr : 0 < r n := by unfold r; positivity
    have hl : 0 ≤ 1 - r n := sub_nonneg.mpr (by
      unfold r; rw [div_le_iff₀ (by positivity)]; simp)
    exact fun _ _ h => add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (hm h.le) hl) (mul_lt_mul_of_pos_left h hr)
  have pp (n t) : ψ n (t + 2 * π) = ψ n t + 2 * π := by unfold ψ; rw [hp]; ring
  choose h hh using fun n => homeo (ψ n) (cp n) (mp n) (pp n)
  refine ⟨h, fun n => ⟨ψ n, cp n, mp n, pp n, hh n⟩, ?_⟩
  let F := fun (s : ℝ) (x : Circle) => Γ.γ (x * Circle.exp ((1 - s) * d x))
  have cF : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    apply Γ.embedding.continuous.comp
    exact continuous_snd.mul (Circle.exp.continuous.comp
      ((continuous_const.sub continuous_fst).mul (cd.comp continuous_snd)))
  have e : F 0 = f := by
    ext1 x
    obtain ⟨t, rfl⟩ := Circle.exp_surjective x
    simp [F, ht, hd]
  have en (n x) : Γ.γ (h n x) = F (r n) x := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective x
    simp only [F, hh, hd, ← Circle.exp_add, ψ]
    congr 2
    ring
  simp_rw [en]
  rw [← e]
  have lim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact fun s hs => lim.eventually (Continuous.tendstoUniformly F cF 0 s hs)

private lemma ratio_close {m} (Γ : JordanCurve m) (g : Circle → Circle)
    (h : ℕ → Circle ≃ₜ Circle)
    (hu : TendstoUniformly (fun n x => Γ.γ (h n x)) (Γ.γ ∘ g) atTop)
    (S : Set ℂ) (hs : IsOpen S) (ho : 1 ∈ S) :
    ∀ᶠ n in atTop, ∀ x, ((g x / h n x : Circle) : ℂ) ∈ S := by
  let A := {p : Circle × Circle | ((p.1 / p.2 : Circle) : ℂ) ∉ S}
  have ca : IsCompact A := (hs.isClosed_compl.preimage
    (show Continuous (fun p : Circle × Circle => ((p.1 / p.2 : Circle) : ℂ)) by
      exact continuous_subtype_val.comp ( (continuous_fst (X := Circle) (Y := Circle)).div' continuous_snd))).isCompact
  let D := fun p : Circle × Circle => dist (Γ.γ p.1) (Γ.γ p.2)
  have cl := (ca.image (show Continuous D from
    (Γ.embedding.continuous.comp continuous_fst).dist
      (Γ.embedding.continuous.comp continuous_snd))).isClosed
  have hn : 0 ∈ (D '' A)ᶜ := by
    rintro ⟨⟨x,y⟩, hxy, he⟩
    have e : x = y := Γ.embedding.injective (dist_eq_zero.mp he)
    subst y
    apply hxy
    simpa using ho
  obtain ⟨ε, he, hε⟩ := Metric.isOpen_iff.mp cl.isOpen_compl 0 hn
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε he] with n hn x
  by_contra hx
  have hb : D (g x, h n x) ∈ Metric.ball (0 : ℝ) ε := by
    simpa [Metric.mem_ball, D, Real.dist_eq, abs_of_nonneg dist_nonneg] using hn x
  exact hε hb ⟨_, hx, rfl⟩

private lemma backward {m} (Γ : JordanCurve m) (f : Circle → Target m)
    (h : ℕ → Circle ≃ₜ Circle) (hh : ∀ n, oriented (h n))
    (hu : TendstoUniformly (fun n x => Γ.γ (h n x)) f atTop) :
    admissibleTrace Γ f := by
  have hf : Continuous f := hu.continuous (Eventually.frequently
    (Eventually.of_forall fun n => Γ.embedding.continuous.comp (h n).continuous))
  have hr (x) : ∃ y, Γ.γ y = f x :=
    (isCompact_range Γ.embedding.continuous).isClosed.mem_of_tendsto
      (hu.tendsto_at x) (Eventually.of_forall fun n => ⟨h n x, rfl⟩)
  choose g hg using hr
  have eg : Γ.γ ∘ g = f := funext hg
  have cg : Continuous g := Γ.embedding.continuous_iff.mpr (eg.symm ▸ hf)
  rw [← eg] at hu
  choose θ cθ mθ pθ eθ using hh
  let R := fun (n : ℕ) (x : Circle) => ((g x / h n x : Circle) : ℂ)
  let E := fun (n : ℕ) (t : ℝ) => Complex.arg (R n (Circle.exp t))
  let ψ := fun n t => θ n t + E n t
  have ep (n t) : Circle.exp (ψ n t) = g (Circle.exp t) := by
    unfold ψ E R
    rw [Circle.exp_add, Circle.exp_arg, ← eθ, mul_div_cancel]
  have per (n t) : ψ n (t + 2 * π) = ψ n t + 2 * π := by
    unfold ψ E
    rw [pθ, Circle.periodic_exp t]
    ring
  have cp : ∀ᶠ n in atTop, Continuous (ψ n) := by
    filter_upwards [ratio_close Γ g h hu _ Complex.isOpen_slitPlane Complex.one_mem_slitPlane]
      with n hn
    have cr : Continuous (R n) := continuous_subtype_val.comp (cg.div' (h n).continuous)
    apply (cθ n).add
    exact continuous_iff_continuousAt.mpr fun t =>
      (Complex.continuousAt_arg (hn (Circle.exp t))).comp (f := R n ∘ Circle.exp)
        (cr.comp Circle.exp.continuous).continuousAt
  have lim (t) : Tendsto (fun n => E n t) atTop (𝓝 0) := by
    have l : Tendsto (fun n => R n (Circle.exp t)) atTop (𝓝 1) := by
      apply tendsto_nhds.mpr
      intro S hs ho
      exact (ratio_close Γ g h hu S hs ho).mono fun _ hn => hn _
    simpa only [Complex.arg_one, Function.comp_def, E] using
      (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp l
  obtain ⟨k, ck⟩ := cp.exists
  refine ⟨ψ k, ck, ?_, per k, fun t => by rw [ep, hg]⟩
  intro x y hxy
  have lx := (tendsto_const_nhds (x := ψ k x)).sub (lim x)
  have ly := (tendsto_const_nhds (x := ψ k y)).sub (lim y)
  simp only [sub_zero] at lx ly
  apply le_of_tendsto_of_tendsto lx ly
  filter_upwards [cp] with n cn
  have eq : (fun t => ψ k t - ψ n t) = fun _ => ψ k x - ψ n x := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (ck.sub cn) continuous_const _ x rfl
    ext1 t
    simp only [Function.comp_apply, Pi.sub_apply, Circle.exp_sub, ep, div_self']
  have aux := congrFun eq y
  change ψ k y - (θ n y + E n y) = ψ k x - (θ n x + E n x) at aux
  change ψ k x - E n x ≤ ψ k y - E n y
  linarith [(mθ n).monotone hxy]

theorem traceApproximation : Specs.IndexGeometry.GEO12.DiskMinimization.traceApproximation := by
  intro m Γ f
  exact ⟨forward Γ f, fun ⟨h, hh, hu⟩ => backward Γ f h hh hu⟩

/-! ### Energy bounds and selection of a minimizing sequence -/
theorem energy_finite {m} (U : Disk m) : energy U ≠ ⊤ := by
  have ix : Integrable (fun z => ‖U.dx z‖ ^ 2) (volume.restrict interiorDisk) :=
    MemLp.integrable_norm_pow (by simpa using U.partialX.1) (by decide)
  have iy : Integrable (fun z => ‖U.dy z‖ ^ 2) (volume.restrict interiorDisk) :=
    MemLp.integrable_norm_pow (by simpa using U.partialY.1) (by decide)
  unfold energy
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun z => (‖U.dx z‖ ^ 2 + ‖U.dy z‖ ^ 2) / 2) ((ix.add iy).div_const 2)
    (Eventually.of_forall fun z => by simp only [Pi.zero_apply]; positivity)]
  exact ENNReal.ofReal_ne_top

theorem poisson_bound {m} {f : Circle → Target m} {C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ C) {z : ℂ} (hz : z ∈ interiorDisk) :
    ‖poisson f z‖ ≤ C := by
  have hz' : ‖z‖ < 1 := by simpa [interiorDisk, Metric.mem_ball] using hz
  let K := fun t : ℝ => poissonKernel 0 z (Circle.exp t)
  have eq (t) : K t = (1 - ‖z‖ ^ 2) / ‖(Circle.exp t : ℂ) - z‖ ^ 2 := by
    simp [K, poissonKernel]
  have ck : Continuous K := by
    rw [funext eq]
    refine continuous_const.div (Continuous.pow
      (((continuous_subtype_val.comp Circle.exp.continuous).sub continuous_const).norm) 2) ?_
    intro t
    apply pow_ne_zero
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    intro he
    rw [← he, Circle.norm_coe] at hz'
    exact lt_irrefl _ hz'
  have pos (t) : 0 ≤ K t := by
    rw [eq]
    exact div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)
  have av : (2 * π)⁻¹ * (∫ t in (0 : ℝ)..2 * π, K t * C) = C := by
    have h := (harmonicOnNhd_const C).circleAverage_poissonKernel_smul hz
    simpa only [Real.circleAverage_def, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, circleMap,
      Complex.ofReal_one, one_mul, zero_add, K, Circle.coe_exp] using h
  unfold poisson
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine le_trans ?_ av.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le _
    ((show Continuous (fun t => K t * C) from ck.mul continuous_const).intervalIntegrable _ _)
  exact Eventually.of_forall fun t _ => by
    change ‖K t • f (Circle.exp t)‖ ≤ K t * C
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pos t)]
    exact mul_le_mul_of_nonneg_left (hf _) (pos t)

theorem extension_bound {m} {f : Circle → Target m} {u : ℂ → Target m} {C : ℝ}
    (hu : extensionOf f u) (hf : ∀ x, ‖f x‖ ≤ C) :
    ∀ z ∈ closedDisk, ‖u z‖ ≤ C := by
  intro z hz
  rcases (Metric.mem_closedBall.mp hz).lt_or_eq with h | h
  · rw [hu.2.2.2 (Metric.mem_ball.mpr h)]
    exact poisson_bound hf (Metric.mem_ball.mpr h)
  · let x : Circle := ⟨z, h⟩
    change ‖u (x : ℂ)‖ ≤ C
    rw [hu.2.2.1]
    exact hf x

theorem admissible_bound {m} (Γ : JordanCurve m) :
    ∃ C : ℝ, ∀ U : Disk m, admissible Γ U → ∀ x, ‖boundary U x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn Γ.embedding.continuous.continuousOn
  refine ⟨C, fun U hU x => ?_⟩
  obtain ⟨θ, _, _, _, e⟩ := hU
  obtain ⟨t, rfl⟩ := Circle.exp_surjective x
  exact (congrArg norm (e t)).le.trans (hC _ (Set.mem_univ _))

theorem sequence_of_replacement
    (hr : Specs.IndexGeometry.GEO12.DiskMinimization.replacement)
    (hn : Specs.IndexGeometry.GEO12.DiskMinimization.normalization)
    (hi : ∀ {m} (Γ : JordanCurve m), ∃ U : Disk m, admissible Γ U) :
    Specs.IndexGeometry.GEO12.DiskMinimization.minimizingSequence := by
  intro m Γ a b ha hb
  obtain ⟨C, hC⟩ := admissible_bound Γ
  have step (U : Disk m) (hU : admissible Γ U) :
      ∃ W : Disk m, marked Γ a b W ∧ harmonicInterior W.u ∧ energy W ≤ energy U ∧
        ∀ z ∈ closedDisk, ‖W.u z‖ ≤ C := by
    obtain ⟨V, hv, he⟩ := hr U
    have av : admissible Γ V := by
      change admissibleTrace Γ (boundary V)
      rw [show boundary V = boundary U from funext hv.2.2.1]
      exact hU
    obtain ⟨φ, g, W, eg, _, _, ew, mw, hw, e⟩ := hn Γ a b ha hb V av hv.2.1
    refine ⟨W, mw, hw, e.le.trans (he U rfl), fun z hz => ?_⟩
    rw [ew hz]
    exact extension_bound hv (hC U hU) (g z) (by
      rw [show g z = φ ⟨z, hz⟩ from eg ⟨z, hz⟩]
      exact (φ ⟨z, hz⟩).property)
  let A := {U : Disk m | admissible Γ U}
  have hA : A.Nonempty := hi Γ
  obtain ⟨r, ar, lr, er⟩ := exists_seq_tendsto_sInf (hA.image energy) (OrderBot.bddBelow _)
  choose U au eu using er
  choose W mw hw lew bw using fun n => step (U n) (au n)
  have ne : r 0 ≠ ⊤ := (eu 0) ▸ energy_finite (U 0)
  refine ⟨W, max 1 (max C (r 0).toReal), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun n => ⟨mw n, hw n, ?_, fun z hz => (bw n z hz).trans
      ((le_max_left _ _).trans (le_max_right _ _))⟩, ?_⟩
  · refine (lew n).trans ((eu n).le.trans ((ar (Nat.zero_le n)).trans ?_))
    exact (ENNReal.ofReal_toReal ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))
  · change Tendsto _ _ (𝓝 (⨅ V ∈ A, energy V))
    rw [← sInf_image]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lr
      (fun n => sInf_le ⟨W n, (mw n).1, rfl⟩)
      (fun n => (lew n).trans (eu n).le)

/-! ### Smooth extension of a Jordan parametrization -/
private lemma angular_smooth {m} (Γ : JordanCurve m) (z : ℂ) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ => Γ.γ (Circle.exp w.arg)) z := by
  have ld : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.log (w / z)) z := by
    have hs : z / z ∈ Complex.slitPlane := by rw [div_self hz]; exact Complex.one_mem_slitPlane
    exact ((Complex.contDiffAt_log hs).restrict_scalars ℝ).comp (f := fun w => w / z) z
      (contDiffAt_id.div_const z)
  have ad : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.log (w / z)).im + z.arg) z :=
    (Complex.imCLM.contDiff.contDiffAt.comp z ld).add contDiffAt_const
  apply (Γ.smooth.contDiffAt.comp z ad).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with w hw
  have he := Complex.arg_mul_coe_angle (div_ne_zero hw hz) hz
  rw [div_mul_cancel₀ _ hz, ← Real.Angle.coe_add] at he
  simp only [Function.comp_apply, Complex.log_im]
  exact congrArg Γ.γ (congrArg Real.Angle.toCircle he)

theorem smooth_extension {m} (Γ : JordanCurve m) :
    ∃ u : ℂ → Target m, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      ∀ x : Circle, u x = Γ.γ x := by
  let a : ContDiffBump (0 : ℂ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  let v := fun w : ℂ => (1 - a w) • Γ.γ (Circle.exp w.arg)
  have cv : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst z
      apply (contDiffAt_const (c := (0 : Target m))).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) a.rIn_pos] with w hw
      simp [v, a.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)]
    exact (contDiffAt_const.sub a.contDiff.contDiffAt).smul (angular_smooth Γ z hz)
  refine ⟨fun w => b w • v w, b.contDiff.smul cv, b.hasCompactSupport.smul_right, ?_⟩
  intro x
  have hx : dist (x : ℂ) 0 = 1 := x.property
  have ea := a.zero_of_le_dist (x := (x : ℂ)) (by rw [hx]; change (1 : ℝ)/2 ≤ 1; norm_num)
  have eb := b.one_of_mem_closedBall (x := (x : ℂ)) (Metric.mem_closedBall.mpr hx.le)
  simp [v, ea, eb, Circle.exp_arg]

private lemma test_integrable {m} {u : ℂ → Target m} {φ : ℂ → ℝ}
    (cu : ContinuousOn u interiorDisk) (cp : Continuous φ)
    (sp : HasCompactSupport φ) (hs : tsupport φ ⊆ interiorDisk) :
    Integrable (fun z => φ z • u z) volume := by
  have h : Continuous (φ • u) := continuous_of_tsupport fun z hz =>
    cp.continuousAt.smul (cu.continuousAt (Metric.isOpen_ball.mem_nhds
      (hs (tsupport_smul_subset_left _ _ hz))))
  exact h.integrable_of_hasCompactSupport sp.smul_right

private lemma classical_test {m} {u : ℂ → Target m}
    (hu : ContDiffOn ℝ ∞ u interiorDisk) (e : ℂ)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (sφ : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ interiorDisk) :
    (∫ z in interiorDisk, φ z • fderiv ℝ u z e) =
      -(∫ z in interiorDisk, (fderiv ℝ φ z e) • u z) := by
  have du : ContinuousOn (fun z => fderiv ℝ u z e) interiorDisk :=
    (hu.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply continuousOn_const
  have dφ : Continuous (fun z => fderiv ℝ φ z e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from
          fun h => hx (hsub h)), zero_smul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (by
        intro x hx
        have h : x ∉ tsupport (fun z => fderiv ℝ φ z e) :=
          fun h => hx (hsub (tsupport_fderiv_apply_subset ℝ e h))
        exact (congrArg (fun a : ℝ => a • u x) (image_eq_zero_of_notMem_tsupport h)).trans
          (zero_smul _ _))]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (test_integrable hu.continuousOn dφ (sφ.fderiv_apply ℝ e)
      ((tsupport_fderiv_apply_subset ℝ e).trans hsub))
    (test_integrable du hφ.continuous sφ hsub)
    (test_integrable hu.continuousOn hφ.continuous sφ hsub)
    (fun x _ => hφ.differentiable (by simp) x)
    (fun x hx => (hu.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub hx))).differentiableAt (by simp))

private lemma classical_partial {m} {u : ℂ → Target m}
    (hu : ContDiffOn ℝ ∞ u interiorDisk) (e : ℂ)
    (he : MemLp (fun z => fderiv ℝ u z e) 2 (volume.restrict interiorDisk)) :
    weakPartial e u (fun z => fderiv ℝ u z e) := by
  exact ⟨he, classical_test hu e⟩

private lemma smooth_partial {m} (u : ℂ → Target m) (hu : ContDiff ℝ ∞ u)
    (su : HasCompactSupport u) (e : ℂ) :
    weakPartial e u (fun z => fderiv ℝ u z e) := by
  have du : Continuous (fun z => fderiv ℝ u z e) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  exact classical_partial hu.contDiffOn e
    ((du.memLp_of_hasCompactSupport (μ := volume) (su.fderiv_apply ℝ e)).restrict _)

theorem initial_disk {m} (Γ : JordanCurve m) : ∃ U : Disk m, admissible Γ U := by
  obtain ⟨u, hu, su, e⟩ := smooth_extension Γ
  let U : Disk m := ⟨u, _, _, hu.continuous.continuousOn,
    (hu.continuous.memLp_of_hasCompactSupport (μ := volume) su).restrict _,
    smooth_partial u hu su 1, smooth_partial u hu su Complex.I⟩
  exact ⟨U, id, continuous_id, monotone_id, fun _ => rfl, fun t => e (Circle.exp t)⟩

theorem cyclic_preimages {m} {Γ : JordanCurve m} {U : Disk m} (hU : admissible Γ U)
    {b : Fin 3 → Circle} (hb : cyclic b) :
    ∃ a : Fin 3 → Circle, cyclic a ∧ marked Γ a b U := by
  obtain ⟨t, mt, lt, et⟩ := hb
  obtain ⟨θ, hc, hm, hp, ht⟩ := hU
  have per : Function.Periodic (fun x => θ x - x) (2 * π) := by
    intro x
    simp [hp]
  have onto : Function.Surjective θ := by
    intro y
    obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos y (θ 0)
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 0 + 2 * π by positivity)
      hc.continuousOn (show y - k • (2 * π) ∈ Set.Icc (θ 0) (θ (0 + 2 * π)) by
        rw [hp]; exact ⟨hk.1, hk.2.le⟩)
    refine ⟨x + k • (2 * π), ?_⟩
    have he : θ (x + k • (2 * π)) - (x + k • (2 * π)) = θ x - x := per.zsmul k x
    linarith
  choose s es using fun i => onto (t i)
  have ms : StrictMono s := by
    intro i j h
    apply lt_of_not_ge
    intro h'
    exact (mt h).not_ge (by simpa only [es] using hm h')
  have ls : s 2 < s 0 + 2 * π := by
    by_contra! h
    exact lt.not_ge (by simpa only [hp, es] using hm h)
  refine ⟨fun i => Circle.exp (s i), ⟨s, ms, ls, fun _ => rfl⟩, ⟨θ,hc,hm,hp,ht⟩, fun i => ?_⟩
  simpa only [es, et, boundary] using ht (s i)

theorem sequence_of_replacement_and_normalization
    (hr : Specs.IndexGeometry.GEO12.DiskMinimization.replacement)
    (hn : Specs.IndexGeometry.GEO12.DiskMinimization.normalization) :
    Specs.IndexGeometry.GEO12.DiskMinimization.minimizingSequence :=
  sequence_of_replacement hr hn initial_disk

/-! ### Coordinatewise Poisson solution and smooth approximation by dilations -/
open D12Complex
private lemma vector_harmonic {m} (u : ℂ → Target m)
    (h : ∀ i, HarmonicOnNhd (fun z => u z i) interiorDisk) : harmonicInterior u := by
  refine ⟨contDiffOn_euclidean.mpr (fun i z hz =>
    (HarmonicAt.analyticAt (h i z hz)).contDiffAt.contDiffWithinAt), ?_⟩
  let L := fun i : Fin m => (ContinuousLinearMap.id ℝ ℝ).smulRight
    (PiLp.single 2 i (1 : ℝ) : Target m)
  let v := fun i : Fin m => (L i) ∘ (fun z => u z i)
  have hv (s : Finset (Fin m)) : HarmonicOnNhd (∑ i ∈ s, v i) interiorDisk := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact harmonicOnNhd_const 0
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((h a).comp_CLM (L a)).add ih
  have e : ∑ i, v i = u := by
    funext z
    ext i
    change (EuclideanSpace.proj i) ((∑ j, v j) z) = u z i
    rw [Finset.sum_apply, map_sum]
    simp [v, L, EuclideanSpace.proj, PiLp.single_apply, mul_ite]
  exact e ▸ hv Finset.univ

private lemma dirichlet {m} (f : Circle → Target m) (hf : Continuous f) :
    ∃ u : ℂ → Target m, ContinuousOn u closedDisk ∧ harmonicInterior u ∧
      ∀ x : Circle, u x = f x := by
  let F : ℂ → Target m := Function.extend (fun x : Circle => (x : ℂ)) f 0
  have e (x : Circle) : F x = f x :=
    Function.Injective.extend_apply (fun _ _ => Subtype.ext) _ _ _
  have cf : ContinuousOn F (Metric.sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.congr (fun x => (e x).symm)
  let φ := fun i : Fin m => fun z => F z i
  let v := fun i => DiskDirichlet.closedPoissonIntegral 1 (φ i)
  have sol (i) : ContinuousOn (v i) closedDisk ∧ HarmonicOnNhd (v i) interiorDisk ∧
      Set.EqOn (v i) (φ i) (Metric.sphere 0 1) := by
    have a := DiskDirichlet.closedPoissonIntegral_solution 1 (φ i) zero_lt_one
      ((EuclideanSpace.proj i).continuous.comp_continuousOn cf)
    exact ⟨a.1, (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ Metric.isOpen_ball).mp
      a.2.1, a.2.2.1⟩
  let u := fun z => (WithLp.toLp 2 fun i => v i z : Target m)
  refine ⟨u, ?_, vector_harmonic u (fun i => (sol i).2.1), ?_⟩
  · exact (PiLp.continuous_toLp 2 _).comp_continuousOn
      (continuousOn_pi.mpr fun i => (sol i).1)
  · intro x
    ext i
    exact ((sol i).2.2 x.property).trans (congrArg (fun y : Target m => y i) (e x))

private lemma representation {m} {u : ℂ → Target m} (cu : ContinuousOn u closedDisk)
    (hu : harmonicInterior u) : extensionOf (fun x : Circle => u x) u := by
  refine ⟨cu, hu, fun _ => rfl, ?_⟩
  intro z hz
  have cs : ContinuousOn u (Metric.sphere 0 1) := cu.mono Metric.sphere_subset_closedBall
  have c : Continuous (fun t => u (Circle.exp t)) :=
    cs.comp_continuous (continuous_subtype_val.comp Circle.exp.continuous)
      (fun t => (Circle.exp t).property)
  have ck : Continuous (fun t => poissonKernel 0 z (Circle.exp t)) := by
    simp only [poissonKernel, sub_zero, Circle.norm_coe]
    apply Continuous.div continuous_const
    · exact ((continuous_subtype_val.comp Circle.exp.continuous).sub continuous_const).norm.pow 2
    · intro t
      apply pow_ne_zero
      apply norm_ne_zero_iff.mpr
      apply sub_ne_zero.mpr
      intro e
      have h : ‖z‖ < 1 := by simpa [interiorDisk, Metric.mem_ball] using hz
      rw [← e, Circle.norm_coe] at h
      exact lt_irrefl _ h
  ext i
  let P : Target m →L[ℝ] ℝ := EuclideanSpace.proj i
  let φ := P ∘ u
  have cp : ContinuousOn φ (Metric.sphere 0 1) := P.continuous.comp_continuousOn cs
  have hp := (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ Metric.isOpen_ball).mpr
    (hu.2.comp_CLM P)
  have e := (DiskDirichlet.disk_dirichlet_unique 1 φ φ zero_lt_one cp
    (P.continuous.comp_continuousOn cu) hp (Set.eqOn_refl _ _) (Metric.ball_subset_closedBall hz)).trans
    ((DiskDirichlet.closedPoissonIntegral_solution 1 φ zero_lt_one cp).2.2.2 hz)
  change φ z = P ((2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π,
    poissonKernel 0 z (Circle.exp t) • u (Circle.exp t))
  rw [map_smul, ← P.intervalIntegral_comp_comm (f := fun t => poissonKernel 0 z (Circle.exp t) • u (Circle.exp t)) ((ck.smul c).intervalIntegrable _ _)]
  change φ z = PoissonHarmonic.poissonIntegral 1 φ z at e
  rw [e]
  simp only [PoissonHarmonic.poissonIntegral, PoissonHarmonic.kernel,
    map_smul, smul_eq_mul, poissonKernel, sub_zero, Circle.norm_coe, φ, Function.comp_apply]
  simp [circleMap, Circle.coe_exp]

private lemma dilation {m} {u : ℂ → Target m} (hu : harmonicInterior u)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    let v := fun z : ℂ => u (r * z)
    ContDiffOn ℝ ∞ v closedDisk ∧ extensionOf (fun x : Circle => v x) v := by
  let F := fun z : ℂ => (r : ℂ) * z
  have maps : Set.MapsTo F closedDisk interiorDisk := by
    intro z hz
    have h : ‖z‖ ≤ 1 := by simpa [closedDisk, Metric.mem_closedBall] using hz
    simp only [interiorDisk, Metric.mem_ball, dist_zero_right, F, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr h) hr'
  have cv : ContDiffOn ℝ ∞ (u ∘ F) closedDisk :=
    hu.1.comp (by unfold F; fun_prop) maps
  refine ⟨cv, representation cv.continuousOn (vector_harmonic _ ?_)⟩
  intro i
  have h := hu.2.comp_CLM (EuclideanSpace.proj i)
  have eq := HarmonicFoundation.harmonicOn_iff_harmonicOnNhd interiorDisk
  apply (eq _ Metric.isOpen_ball).mp
  exact HarmonicFoundation.harmonicOn_comp_holomorphic interiorDisk interiorDisk
    ((EuclideanSpace.proj i) ∘ u) F ((eq _ Metric.isOpen_ball).mpr h)
    ⟨Metric.isOpen_ball, fun z _ => by unfold F; fun_prop⟩
    (fun _ hz => maps (Metric.ball_subset_closedBall hz))

set_option maxHeartbeats 500000 in
theorem poissonExtension : Specs.IndexGeometry.GEO12.DiskMinimization.poissonExtension := by
  intro m f hf
  obtain ⟨u, cu, hu, e⟩ := dirichlet f hf
  let r := fun n : ℕ => (1 : ℝ) - 1 / (n + 1)
  have hr (n) : 0 ≤ r n := sub_nonneg.mpr (by
    rw [div_le_iff₀ (by positivity)]; simp)
  have hr' (n) : r n < 1 := sub_lt_self _ (by positivity)
  refine ⟨u, ?_, fun n z => u (r n * z), fun n => dilation hu (hr n) (hr' n), ?_⟩
  · have h := representation cu hu
    rw [show (fun x : Circle => u x) = f from funext e] at h
    exact h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous cu) ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hd)] with n hn z hz
  have h : ‖z‖ ≤ 1 := by simpa [closedDisk, Metric.mem_closedBall] using hz
  refine hδ z hz ((r n : ℂ) * z) ?_ ?_
  · simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hr n)]
    exact (mul_le_of_le_one_right (hr n) h).trans (hr' n).le
  · rw [dist_eq_norm, ← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hr' n).le)]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (sub_nonneg.mpr (hr' n).le) h) ?_
    simpa only [r, sub_sub_cancel] using hn

def classicalEnergy {m} (u : ℂ → Target m) :=
  ∫⁻ z in interiorDisk, ENNReal.ofReal
    ((‖fderiv ℝ u z 1‖ ^ 2 + ‖fderiv ℝ u z Complex.I‖ ^ 2) / 2)

theorem disk_of_finite_energy {m} {u : ℂ → Target m} (cu : ContinuousOn u closedDisk)
    (hu : ContDiffOn ℝ ∞ u interiorDisk) (he : classicalEnergy u < ⊤) :
    ∃ V : Disk m, V.u = u ∧ energy V = classicalEnergy u := by
  have hL : MemLp u 2 (volume.restrict interiorDisk) := by
    apply (memLp_two_iff_integrable_sq_norm
      ((cu.mono Metric.ball_subset_closedBall).aestronglyMeasurable
        Metric.isOpen_ball.measurableSet)).mpr
    exact ((cu.norm.pow 2).integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set Metric.ball_subset_closedBall
  have h (e : ℂ) (he' : e = 1 ∨ e = Complex.I) :
      weakPartial e u (fun z => fderiv ℝ u z e) := by
    have ce : ContinuousOn (fun z => fderiv ℝ u z e) interiorDisk :=
      (hu.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply continuousOn_const
    apply classical_partial hu
    apply (memLp_two_iff_integrable_sq_norm
      (ce.aestronglyMeasurable Metric.isOpen_ball.measurableSet)).mpr
    refine ⟨(ce.norm.pow 2).aestronglyMeasurable Metric.isOpen_ball.measurableSet, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)).mpr
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top he (a := ENNReal.ofReal 2))
    unfold classicalEnergy
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    dsimp only
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    rcases he' with rfl | rfl
    · linarith [sq_nonneg ‖fderiv ℝ u z Complex.I‖]
    · linarith [sq_nonneg ‖fderiv ℝ u z 1‖]
  exact ⟨⟨u, _, _, cu, hL, h 1 (.inl rfl), h Complex.I (.inr rfl)⟩, rfl, rfl⟩

theorem replacement_of_comparison
    (compare : ∀ {m} (W : Disk m) (u : ℂ → Target m),
      extensionOf (boundary W) u → classicalEnergy u ≤ energy W) :
    Specs.IndexGeometry.GEO12.DiskMinimization.replacement := by
  intro m U
  have cb : Continuous (boundary U) :=
    U.continuous.comp_continuous continuous_subtype_val
      (fun x => Metric.sphere_subset_closedBall x.property)
  obtain ⟨u, hu, _⟩ := poissonExtension (boundary U) cb
  obtain ⟨V, ev, ee⟩ := disk_of_finite_energy hu.1 hu.2.1.1
    ((compare U u hu).trans_lt (lt_top_iff_ne_top.mpr (energy_finite U)))
  refine ⟨V, ev.symm ▸ hu, fun W hw => ?_⟩
  rw [ee]
  apply compare
  rw [hw]
  exact hu

/-! ### Selection of a short arc in a logarithmic annulus -/
private lemma radial_mass {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) :
    (∫⁻ r in Set.Ioo δ (Real.sqrt δ), ENNReal.ofReal r⁻¹) =
      ENNReal.ofReal (|Real.log δ| / 2) := by
  have hs := Real.sqrt_pos.mpr hd
  have he : δ ≤ Real.sqrt δ := by
    apply (Real.le_sqrt hd.le hd.le).mpr
    nlinarith
  have ci : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Icc δ (Real.sqrt δ)) :=
    continuousOn_id.inv₀ (fun _ hr => (hd.trans_le hr.1).ne')
  have hi : IntegrableOn (fun r : ℝ => r⁻¹) (Set.Ioo δ (Real.sqrt δ)) volume :=
    (ci.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (inv_pos.mpr (hd.trans hr.1)).le)]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le he,
    integral_inv_of_pos hd hs, Real.log_div hs.ne' hd.ne', Real.log_sqrt hd.le,
    abs_of_neg (Real.log_neg hd h1)]
  ring_nf

theorem arc_of_integral (bound : ∀ {m} (U : Disk m) (ζ : Circle) (δ : ℝ),
    0 < δ → δ < 1 →
      (∫⁻ r in Set.Ioo δ (Real.sqrt δ), arcLength U ζ r ^ 2 * ENNReal.ofReal r⁻¹)
        ≤ ENNReal.ofReal (4 * π) * energy U) :
    Specs.IndexGeometry.GEO12.DiskMinimization.arcEstimate := by
  intro B hB
  refine ⟨Real.sqrt (8 * π * B + 2), by positivity, ?_⟩
  intro m U hu ζ δ hd h1
  let A := Real.sqrt (8 * π * B + 2) / Real.sqrt |Real.log δ|
  have hl : 0 < |Real.log δ| := abs_pos.mpr (Real.log_neg hd h1).ne
  have hA : 0 ≤ A := by unfold A; positivity
  by_contra! hn
  have h : (ENNReal.ofReal A)^2 * ENNReal.ofReal (|Real.log δ| / 2) ≤
      ENNReal.ofReal (4 * π) * ENNReal.ofReal B := by
    rw [← radial_mass hd h1, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine le_trans ?_ ((bound U ζ δ hd h1).trans (mul_le_mul_right hu _))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_le_mul_left (pow_le_pow_left₀ (by positivity : 0 ≤ ENNReal.ofReal A)
      (hn r hr).le 2) _
  rw [← ENNReal.ofReal_pow hA, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * π)] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4 * π * B)).mp h
  have e : A ^ 2 * (|Real.log δ| / 2) = 4 * π * B + 1 := by
    unfold A
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hl.le]
    field_simp
    ring
  linarith

/-! ### Variation estimates and polar integration -/
private lemma variation_bound {m} (f : ℝ → Target m) (g : ℝ → ℝ)
    (hg : Continuous g) (hpos : ∀ t, 0 ≤ g t) {a b : ℝ} (_hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, ∃ v, HasDerivAt f v t ∧ ‖v‖ ≤ g t)
    (cd : ContDiff ℝ 1 f) :
    eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, g t) := by
  apply iSup_le
  rintro ⟨n, u, hu, hs⟩
  have hi (x y : ℝ) : IntervalIntegrable g volume x y := hg.intervalIntegrable _ _
  have hstep (i : ℕ) : edist (f (u (i+1))) (f (u i)) ≤
      ENNReal.ofReal (∫ t in u i..u (i+1), g t) := by
    rw [edist_dist, dist_eq_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := deriv f) (fun t _ => (cd.differentiable (by simp) t).hasDerivAt)
      ((cd.continuous_deriv le_rfl).intervalIntegrable _ _)]
    apply intervalIntegral.norm_integral_le_of_norm_le (hu (Nat.le_succ i)) _ (hi _ _)
    refine Eventually.of_forall fun t ht => ?_
    obtain ⟨v,hv,hle⟩ := hf t ⟨(hs i).1.trans ht.1.le, ht.2.trans (hs (i+1)).2⟩
    rwa [hv.deriv]
  refine (Finset.sum_le_sum (fun i _ => hstep i)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => intervalIntegral.integral_nonneg
    (hu (Nat.le_succ i)) (fun x _ => hpos x))]
  apply ENNReal.ofReal_le_ofReal
  have tel (k : ℕ) : (∑ i ∈ Finset.range k, ∫ t in u i..u (i+1), g t) =
      ∫ t in u 0..u k, g t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  rw [tel]
  exact intervalIntegral.integral_mono_interval (hs 0).1 (hu (Nat.zero_le n))
    (hs n).2 (Eventually.of_forall hpos) (hi _ _)

private lemma interval_square (g : ℝ → ℝ) (cg : Continuous g) {a b : ℝ} (hab : a < b) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, (g t)^2 := by
  let c := (∫ t in a..b, g t) / (b - a)
  have he : c * (b - a) = ∫ t in a..b, g t := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  have h := intervalIntegral.integral_mono_on hab.le
    (show IntervalIntegrable (fun t => 2*c*g t) volume a b from
      (continuous_const.mul cg).intervalIntegrable _ _)
    (show IntervalIntegrable (fun t => g t ^ 2 + c ^ 2) volume a b from
      ((cg.pow 2).add continuous_const).intervalIntegrable _ _)
    (fun t _ => by nlinarith [sq_nonneg (g t - c)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (f := fun t => g t ^ 2) (g := fun _ => c ^ 2)
    ((cg.pow 2).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (sub_pos.mpr hab).le
  rw [← he] at h' ⊢
  linarith

private lemma deriv_size {m} (D : ℂ →L[ℝ] Target m) (w : ℂ) :
    ‖D w‖ ^ 2 ≤ ‖w‖ ^ 2 * (‖D 1‖ ^ 2 + ‖D Complex.I‖ ^ 2) := by
  have e : w.re • (1 : ℂ) + w.im • Complex.I = w := by
    simpa only [Complex.real_smul, mul_one] using w.re_add_im
  have e' : D w = w.re • D 1 + w.im • D Complex.I := by rw [← map_smul, ← map_smul, ← map_add, e]
  rw [e', Complex.sq_norm, Complex.normSq_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith only [sq_nonneg (|w.re| * ‖D Complex.I‖ - |w.im| * ‖D 1‖),
    congrArg (fun x => x * (‖D 1‖ ^ 2 + ‖D Complex.I‖ ^ 2)) (sq_abs w.re),
    congrArg (fun x => x * (‖D 1‖ ^ 2 + ‖D Complex.I‖ ^ 2)) (sq_abs w.im)]

private def arcPoint (ζ : Circle) (r t : ℝ) := (ζ : ℂ) * (1 - circleMap 0 r t)

private lemma arc_mem (ζ : Circle) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (-Real.arccos (r / 2)) (Real.arccos (r / 2))) :
    arcPoint ζ r t ∈ closedDisk := by
  have h1 : |t| ≤ Real.arccos (r/2) := abs_le.mpr ht
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (Real.arccos_le_pi _) h1
  rw [Real.cos_arccos (by linarith) (by linarith), Real.cos_abs] at hc
  simp only [closedDisk, Metric.mem_closedBall, dist_zero_right, arcPoint, norm_mul,
    Circle.norm_coe, one_mul]
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 1)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  nlinarith [congrArg (fun x => r^2*x) (Real.sin_sq_add_cos_sq t)]

private def variation {m} (v : ℂ → Target m) (ζ : Circle) (r : ℝ) :=
  eVariationOn (v ∘ arcPoint ζ r) (Set.Icc (-Real.arccos (r / 2)) (Real.arccos (r / 2)))

private def radial (H : ℂ → ℝ) (ζ : Circle) (r : ℝ) :=
  ∫⁻ t in Set.Ioo (-π) π, ENNReal.ofReal r * ENNReal.ofReal (H (arcPoint ζ r t))

private def density {m} (v : ℂ → Target m) (z : ℂ) :=
  ‖fderiv ℝ v z 1‖^2 + ‖fderiv ℝ v z Complex.I‖^2

set_option maxHeartbeats 500000 in
private lemma smooth_arc {m} (v : ℂ → Target m) (cv : ContDiff ℝ 1 v)
    (H : ℂ → ℝ) (cH : Continuous H) (hH : ∀ z, 0 ≤ H z)
    (bound : ∀ z ∈ closedDisk, density v z ≤ H z)
    (ζ : Circle) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    variation v ζ r ^ 2 * ENNReal.ofReal r⁻¹ ≤ ENNReal.ofReal (2 * π) * radial H ζ r := by
  let a := Real.arccos (r / 2)
  have ha : 0 < a := Real.arccos_pos.mpr (by linarith)
  have hap : a ≤ π := Real.arccos_le_pi _
  let f := v ∘ arcPoint ζ r
  have ca : ContDiff ℝ 1 (arcPoint ζ r) :=
    contDiff_const.mul (contDiff_const.sub (contDiff_circleMap _ _))
  have cf : ContDiff ℝ 1 f := cv.comp ca
  let g := fun t => ‖deriv f t‖
  have cg : Continuous g := (cf.continuous_deriv le_rfl).norm
  let k := H ∘ arcPoint ζ r
  have ck : Continuous k := cH.comp ca.continuous
  have hp (t) : 0 ≤ k t := hH _
  have est (t) (ht : t ∈ Set.Icc (-a) a) : g t ^ 2 ≤ r ^ 2 * k t := by
    let w := (ζ : ℂ) * -(circleMap 0 r t * Complex.I)
    have hd : HasDerivAt (arcPoint ζ r) w t :=
      ((hasDerivAt_circleMap 0 r t).const_sub 1).const_mul _
    have hdf : HasDerivAt f (fderiv ℝ v (arcPoint ζ r t) w) t :=
      (cv.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hd
    have hw : ‖w‖ = r := by simp [w, norm_circleMap_zero, abs_of_pos hr]
    unfold g
    rw [hdf.deriv]
    refine (deriv_size _ _).trans ?_
    rw [hw]
    exact mul_le_mul_of_nonneg_left (bound _ (arc_mem ζ hr hr' ht)) (sq_nonneg _)
  have hab : -a < a := by linarith
  have hv : variation v ζ r ≤ ENNReal.ofReal (∫ t in -a..a, g t) :=
    variation_bound f g cg (fun _ => norm_nonneg _) hab.le
      (fun t _ => ⟨_, (cf.differentiable one_ne_zero t).hasDerivAt, le_rfl⟩) cf
  have hsq : (∫ t in -a..a, g t)^2 ≤ (2*π) * (r^2 * (∫ t in -π..π, k t)) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hab.le
      (f := fun t => g t ^ 2) (g := fun t => r^2 * k t)
      ((cg.pow 2).intervalIntegrable _ _) ((continuous_const.mul ck).intervalIntegrable _ _) est
    rw [intervalIntegral.integral_const_mul] at hmono
    refine (interval_square g cg hab).trans (mul_le_mul (by linarith) ?_ ?_ Real.two_pi_pos.le)
    · exact hmono.trans (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval (neg_le_neg hap) hab.le hap
          (Eventually.of_forall hp) (ck.intervalIntegrable _ _)) (sq_nonneg _))
    · exact intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have hk : radial H ζ r = ENNReal.ofReal r * ENNReal.ofReal (∫ t in -π..π, k t) := by
    unfold radial
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal
        (((ck.continuousOn (s := Set.Icc (-π) π)).integrableOn_compact isCompact_Icc).mono_set
          Set.Ioo_subset_Icc_self) (Eventually.of_forall hp)]
    rfl
  have hn : 0 ≤ ∫ t in -a..a, g t :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => norm_nonneg _)
  refine (mul_le_mul_left (pow_le_pow_left₀ zero_le hv 2) _).trans ?_
  rw [← ENNReal.ofReal_pow hn]
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hsq) _).trans ?_
  rw [hk, ENNReal.ofReal_mul Real.two_pi_pos.le, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow hr.le, ENNReal.ofReal_inv_of_pos hr, sq]
  have hrr := ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  simp only [mul_assoc]
  rw [mul_comm (ENNReal.ofReal (∫ t in -π..π, k t)) ((ENNReal.ofReal r)⁻¹), ← mul_assoc (ENNReal.ofReal r) ((ENNReal.ofReal r)⁻¹), hrr, one_mul]

private lemma radial_meas {H : ℂ → ℝ} (cH : Continuous H) (ζ : Circle) :
    Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
      ENNReal.ofReal (H (arcPoint ζ p.1 p.2))) := by
  unfold arcPoint circleMap
  fun_prop

private lemma radial_total {H : ℂ → ℝ} (cH : Continuous H) (ζ : Circle) :
    (∫⁻ r in Set.Ioi 0, radial H ζ r) = ∫⁻ z, ENNReal.ofReal (H z) := by
  let P := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * ENNReal.ofReal (H (arcPoint ζ p.1 p.2))
  have e : (∫⁻ r in Set.Ioi 0, radial H ζ r) =
      ∫⁻ p in polarCoord.target, P p := by
    rw [show polarCoord.target = Set.Ioi (0:ℝ) ×ˢ Set.Ioo (-π) π from rfl,
        Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod P (radial_meas cH ζ).aemeasurable]
    rfl
  rw [e]
  let T := fun w : ℂ => (ζ : ℂ) * (1 - w)
  have mp : MeasurePreserving T volume volume :=
    (rotation ζ).measurePreserving.comp
      ((measurePreserving_add_left volume (1 : ℂ)).comp (Measure.measurePreserving_neg volume))
  refine Eq.trans ?_ ((Complex.lintegral_comp_polarCoord_symm
    (fun w => ENNReal.ofReal (H (T w)))).trans
      (mp.lintegral_comp cH.measurable.ennreal_ofReal))
  apply lintegral_congr
  intro p
  simp [P, T, arcPoint, circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    smul_eq_mul]

/-- Pass the arc estimate to pointwise limits on the closed disk. The smooth
majorants are integrated over full circles, so Fatou's lemma applies to their
measurable radial integrals without a measurability assumption on arc length. -/
private lemma radial_limit {m} (U : Disk m)
    (v : ℕ → ℂ → Target m) (cv : ∀ n, ContDiff ℝ 1 (v n))
    (hv : ∀ z ∈ closedDisk, Tendsto (fun n => v n z) atTop (𝓝 (U.u z)))
    (H : ℕ → ℂ → ℝ) (cH : ∀ n, Continuous (H n)) (hH : ∀ n z, 0 ≤ H n z)
    (bound : ∀ n z, z ∈ closedDisk → density (v n) z ≤ H n z)
    (total : ∀ n, (∫⁻ z, ENNReal.ofReal (H n z)) ≤ 2 * energy U)
    (ζ : Circle) (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1) :
    (∫⁻ r in Set.Ioo δ (Real.sqrt δ), arcLength U ζ r ^ 2 * ENNReal.ofReal r⁻¹)
        ≤ ENNReal.ofReal (4 * π) * energy U := by
  let F := fun n r => ENNReal.ofReal (2*π) * radial (H n) ζ r
  have mf (n) : Measurable (F n) :=
    measurable_const.mul ((radial_meas (cH n) ζ).lintegral_prod_right'
      (ν := volume.restrict (Set.Ioo (-π) π)))
  refine le_trans ?_ ((lintegral_liminf_le (μ := volume.restrict (Set.Ioo δ (Real.sqrt δ)))
    (u := atTop) mf).trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h0 := hd.trans hr.1
    have h1 : r < 1 := hr.2.trans (by nlinarith [Real.sq_sqrt hd.le])
    let a := fun n => variation (v n) ζ r
    have ha : arcLength U ζ r ≤ liminf a atTop := by
      have eq : arcLength U ζ r = variation U.u ζ r := by
        simp [arcLength, variation, Function.comp_def, arcPoint, circleMap, Circle.coe_exp]
      rw [eq]
      apply le_of_forall_lt_imp_le_of_dense
      intro w hw
      refine le_liminf_of_le (h := ?_)
      exact (eVariationOn.lowerSemicontinuous_aux
        (F := fun n => v n ∘ arcPoint ζ r) (p := atTop)
        (fun t ht => hv _ (arc_mem ζ h0 h1 ht)) hw).mono (fun _ h => h.le)
    let b := fun _ : ℕ => ENNReal.ofReal r⁻¹
    have hb : ENNReal.ofReal r⁻¹ ≤ liminf b atTop := (liminf_const _).symm.le
    rw [sq]
    refine (mul_le_mul ((mul_le_mul ha ha zero_le zero_le).trans ENNReal.le_liminf_mul)
      hb zero_le zero_le).trans (ENNReal.le_liminf_mul.trans ?_)
    refine liminf_le_liminf ?_
    exact Eventually.of_forall fun n => by
      simpa only [Pi.mul_apply, a, b, F, sq] using
        smooth_arc (v n) (cv n) (H n) (cH n) (hH n) (bound n) ζ h0 h1
  · apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    refine Eventually.of_forall fun n => ?_
    unfold F
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsub : Set.Ioo δ (Real.sqrt δ) ⊆ Set.Ioi (0 : ℝ) := fun _ hr => hd.trans hr.1
    refine (mul_le_mul_right ((lintegral_mono_set hsub).trans
      ((radial_total (cH n) ζ).le.trans (total n))) _).trans ?_
    rw [← mul_assoc, show 4 * π = 2 * π * 2 by ring, ENNReal.ofReal_mul Real.two_pi_pos.le]
    simp

/-! ### Approximation of continuous Sobolev disks -/
open scoped Convolution
open ContinuousLinearMap
private abbrev Kernel := ContDiffBump (0 : ℂ)

private def smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Kernel) (u : ℂ → E) : ℂ → E :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] u

private lemma smooth_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Kernel) (u : ℂ → E) (x : ℂ) :
    smooth φ u x = ∫ y, φ.normed volume (x-y) • u y := by
  unfold smooth
  rw [← convolution_flip]
  rfl

private lemma smooth_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Kernel) {u : ℂ → E} (hu : Integrable u) (x : ℂ) :
    Integrable (fun y => φ.normed volume (x-y) • u y) := by
  exact φ.hasCompactSupport_normed.convolutionExists_right
    (lsmul ℝ ℝ (E := E)).flip hu.locallyIntegrable φ.continuous_normed x

private lemma smooth_sq {m} (φ : Kernel) (u : ℂ → Target m) (hu : Integrable u)
    (hu2 : Integrable (fun y => ‖u y‖^2)) (x : ℂ) :
    ‖smooth φ u x‖ ^ 2 ≤ smooth φ (fun y => ‖u y‖^2) x := by
  let a := ‖smooth φ u x‖
  have ha : 0 ≤ a := norm_nonneg _
  let K := fun y => φ.normed volume (x-y)
  have hk : Integrable K := φ.integrable_normed.comp_sub_left x
  have ik : ∫ y, K y = 1 := (integral_sub_left_eq_self _ volume x).trans φ.integral_normed
  have hi := smooth_int φ hu x
  have hi2 := smooth_int φ hu2 x
  have hle : a ≤ ∫ y, ‖K y • u y‖ := by
    unfold a
    rw [smooth_eval]
    exact norm_integral_le_integral_norm _
  have h := integral_mono ((hi.norm).const_mul (2*a)) (hi2.add (hk.mul_const (a^2)))
    (by
      intro y
      change 2*a*‖K y • u y‖ ≤ K y • ‖u y‖^2 + K y*a^2
      have hn : 0 ≤ K y := φ.nonneg_normed _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn, smul_eq_mul]
      nlinarith only [mul_nonneg hn (sq_nonneg (‖u y‖ - a))])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hi2 (hk.mul_const (a^2)), integral_mul_const, ik] at h
  change a ^ 2 ≤ smooth φ _ x
  rw [smooth_eval]
  change 2*a*(∫ y, ‖K y • u y‖) ≤ (∫ y, K y • ‖u y‖^2) + 1*a^2 at h
  change a^2 ≤ ∫ y, K y • ‖u y‖^2
  nlinarith [mul_le_mul_of_nonneg_left hle ha]

private abbrev extend {E : Type} [Zero E] (v : ℂ → E) := interiorDisk.indicator v

private lemma smooth_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Kernel) (u : ℂ → E) (x : ℂ) :
    smooth φ (extend u) x = ∫ y in interiorDisk, φ.normed volume (x-y) • u y := by
  rw [smooth_eval, ← integral_indicator Metric.isOpen_ball.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : y ∈ interiorDisk <;> simp [extend, hy]

private lemma mem_support_kernel (φ : Kernel) (x : ℂ) :
    tsupport (fun y => φ.normed volume (x-y)) ⊆ Metric.closedBall x φ.rOut := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have h : x-y ∈ Function.support (φ.normed (volume : Measure ℂ)) := hy
  rw [φ.support_normed_eq] at h
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  simpa [Metric.mem_ball] using (Metric.mem_ball.mp h).le

/-- An inward shift of the evaluation point keeps the translated kernel
compactly supported in the disk. Its derivative can therefore be transferred
to the weak derivative of the competitor. -/
private lemma smooth_partial_eq {m} {e : ℂ} {u v : ℂ → Target m}
    (hu : Integrable (extend u)) (hv : weakPartial e u v)
    (φ : Kernel) (x : ℂ) (hx : ‖x‖ + φ.rOut < 1) :
    fderiv ℝ (smooth φ (extend u)) x e = smooth φ (extend v) x := by
  let K := φ.normed (volume : Measure ℂ)
  let L := lsmul ℝ ℝ (E := Target m)
  have cK : ContDiff ℝ ∞ K := φ.contDiff_normed
  have c1 : ContDiff ℝ 1 K := cK.of_le (by simp)
  have sd : HasCompactSupport (fderiv ℝ K) := (φ.hasCompactSupport_normed).fderiv ℝ
  have hf := φ.hasCompactSupport_normed.hasFDerivAt_convolution_left L c1 hu.locallyIntegrable x
  have hd := sd.convolutionExists_right (L.precompL ℂ).flip hu.locallyIntegrable
    (cK.continuous_fderiv (by simp)) x
  have eq : fderiv ℝ (smooth φ (extend u)) x e =
      ∫ y in interiorDisk, fderiv ℝ K (x-y) e • u y := by
    unfold smooth
    rw [hf.fderiv, ← convolution_flip, convolution_def,
      ContinuousLinearMap.integral_apply hd, ← integral_indicator Metric.isOpen_ball.measurableSet]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change fderiv ℝ K (x-y) e • extend u y = _
    by_cases hy : y ∈ interiorDisk <;> simp [extend, hy]
  let ψ := fun y => K (x-y)
  have cψ : ContDiff ℝ ∞ ψ := cK.comp (contDiff_const.sub contDiff_id)
  have sψ : HasCompactSupport ψ :=
    (isCompact_closedBall x φ.rOut).of_isClosed_subset (isClosed_tsupport _) (mem_support_kernel φ x)
  have sub : tsupport ψ ⊆ interiorDisk := by
    intro y hy
    have h := Metric.mem_closedBall.mp (mem_support_kernel φ x hy)
    rw [interiorDisk, Metric.mem_ball]
    exact (dist_triangle y x 0).trans_lt (by rw [dist_zero_right]; linarith)
  have dp (y : ℂ) : fderiv ℝ ψ y e = -fderiv ℝ K (x-y) e := by
    have p := ((cK.differentiable (by simp)) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y))
    unfold ψ
    change fderiv ℝ (K ∘ (HSub.hSub x)) y e = _
    rw [p.fderiv]
    simp
  rw [eq, smooth_restrict, hv.2 ψ cψ sψ sub]
  simp_rw [dp, neg_smul, integral_neg, neg_neg]

private lemma extend_int {m} {u : ℂ → Target m}
    (hu : MemLp u 2 (volume.restrict interiorDisk)) : Integrable (extend u) := by
  have : IsFiniteMeasure (volume.restrict interiorDisk) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
    (hu.integrable (by norm_num))

private lemma extend_sq {m} {u : ℂ → Target m}
    (hu : MemLp u 2 (volume.restrict interiorDisk)) :
    Integrable (fun y => ‖extend u y‖ ^ 2) := by
  have eq : (fun y => ‖extend u y‖ ^ 2) = extend (fun y => ‖u y‖ ^ 2) := by
    ext y
    by_cases hy : y ∈ interiorDisk <;> simp [extend, hy]
  rw [eq]
  exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
    (MemLp.integrable_norm_pow (by simpa using hu) (by decide))

private def majorant {m} (U : Disk m) (φ : Kernel) (x : ℂ) :=
  smooth φ (fun y => ‖extend U.dx y‖ ^ 2) x + smooth φ (fun y => ‖extend U.dy y‖ ^ 2) x

private lemma smooth_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Kernel) {u : ℂ → E} (hu : Integrable u) : ContDiff ℝ ∞ (smooth φ u) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    φ.contDiff_normed hu.locallyIntegrable

private lemma smooth_mass (φ : Kernel) {u : ℂ → ℝ} (hu : Integrable u) :
    (∫ x, smooth φ u x) = ∫ x, u x := by
  unfold smooth
  rw [integral_convolution _ φ.integrable_normed hu, φ.integral_normed, lsmul_apply, one_smul]

private lemma majorant_pos {m} (U : Disk m) (φ : Kernel) (x : ℂ) :
    0 ≤ majorant U φ x := by
  unfold majorant
  rw [smooth_eval, smooth_eval]
  exact add_nonneg (integral_nonneg fun y => smul_nonneg (φ.nonneg_normed _) (sq_nonneg _))
    (integral_nonneg fun y => smul_nonneg (φ.nonneg_normed _) (sq_nonneg _))

private lemma majorant_cts {m} (U : Disk m) (φ : Kernel) : Continuous (majorant U φ) :=
  (smooth_regular φ (extend_sq U.partialX.1)).continuous.add
    (smooth_regular φ (extend_sq U.partialY.1)).continuous

private lemma majorant_int {m} (U : Disk m) (φ : Kernel) : Integrable (majorant U φ) :=
  (φ.integrable_normed.integrable_convolution (lsmul ℝ ℝ) (extend_sq U.partialX.1)).add
    (φ.integrable_normed.integrable_convolution (lsmul ℝ ℝ) (extend_sq U.partialY.1))

private lemma majorant_mass {m} (U : Disk m) (φ : Kernel) :
    ENNReal.ofReal (∫ x, majorant U φ x) = 2 * energy U := by
  have ix := extend_sq U.partialX.1
  have iy := extend_sq U.partialY.1
  have ex := φ.integrable_normed.integrable_convolution (lsmul ℝ ℝ) ix
  have ey := φ.integrable_normed.integrable_convolution (lsmul ℝ ℝ) iy
  change Integrable (smooth φ (fun y => ‖extend U.dx y‖ ^ 2)) at ex
  change Integrable (smooth φ (fun y => ‖extend U.dy y‖ ^ 2)) at ey
  unfold majorant
  rw [integral_add ex ey, smooth_mass φ ix, smooth_mass φ iy, ← integral_add ix iy]
  have eq : (fun x => ‖extend U.dx x‖ ^ 2 + ‖extend U.dy x‖ ^ 2) =
      extend (fun x => ‖U.dx x‖ ^ 2 + ‖U.dy x‖ ^ 2) := by
    ext x
    by_cases hx : x ∈ interiorDisk <;> simp [extend, hx]
  rw [eq, integral_indicator Metric.isOpen_ball.measurableSet]
  have hx : Integrable (fun z => ‖U.dx z‖ ^ 2) (volume.restrict interiorDisk) :=
    MemLp.integrable_norm_pow (by simpa using U.partialX.1) (by decide)
  have hy : Integrable (fun z => ‖U.dy z‖ ^ 2) (volume.restrict interiorDisk) :=
    MemLp.integrable_norm_pow (by simpa using U.partialY.1) (by decide)
  unfold energy
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun z => (‖U.dx z‖^2 + ‖U.dy z‖^2)/2)
    ((hx.add hy).div_const _) (Eventually.of_forall fun z => by simp only [Pi.zero_apply]; positivity),
    integral_div, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat,
    ENNReal.mul_div_cancel (by norm_num) (by simp)]

private def approx {m} (U : Disk m) (φ : Kernel) (s : ℝ) (z : ℂ) :=
  smooth φ (extend U.u) (s • z)

private lemma approx_regular {m} (U : Disk m) (φ : Kernel) (s : ℝ) :
    ContDiff ℝ ∞ (approx U φ s) :=
  (smooth_regular φ (extend_int U.squareIntegrable)).comp (show ContDiff ℝ ∞ (fun z : ℂ => s • z) by fun_prop)

private lemma approx_bound {m} (U : Disk m) (φ : Kernel) (s : ℝ) (hs : 0 < s)
    (hr : s + φ.rOut < 1) (z : ℂ) (hz : z ∈ closedDisk) :
    density (approx U φ s) z ≤ s^2 * majorant U φ (s • z) := by
  have hz' : ‖z‖ ≤ 1 := by simpa [closedDisk, Metric.mem_closedBall] using hz
  have hb : ‖s • z‖ + φ.rOut < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact lt_of_le_of_lt (add_le_add_left (mul_le_of_le_one_right hs.le hz') _) hr
  have hu := extend_int U.squareIntegrable
  have he (e : ℂ) : fderiv ℝ (approx U φ s) z e =
      s • fderiv ℝ (smooth φ (extend U.u)) (s • z) e := by
    have hd := ((smooth_regular φ hu).differentiable (by simp) (s • z)).hasFDerivAt.comp
      (f := fun z => s • z) z ((hasFDerivAt_id z).const_smul s)
    change fderiv ℝ (smooth φ (extend U.u) ∘ fun z => s • z) z e = _
    rw [hd.fderiv]
    simp
  unfold density majorant
  rw [he, he, smooth_partial_eq hu U.partialX φ _ hb, smooth_partial_eq hu U.partialY φ _ hb,
    norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, mul_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (smooth_sq φ _ (extend_int U.partialX.1) (extend_sq U.partialX.1) _)
    (smooth_sq φ _ (extend_int U.partialY.1) (extend_sq U.partialY.1) _)) (sq_nonneg _)

/-- The two powers of the dilation in the squared gradient cancel the
two-dimensional change of area. -/
private lemma scaled_mass {m} (U : Disk m) (φ : Kernel) (s : ℝ) (hs : 0 < s) :
    (∫⁻ z : ℂ, ENNReal.ofReal (s^2 * majorant U φ (s • z))) = 2 * energy U := by
  have hi := ((majorant_int U φ).comp_smul hs.ne').const_mul (s^2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (majorant_pos U φ _)),
    integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le),
    Complex.finrank_real_complex, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'),
    one_mul, majorant_mass]

private def width (n : ℕ) : ℝ := 1 / (n + 1)
private lemma width_pos (n) : 0 < width n := by unfold width; positivity
private lemma width_le (n) : width n ≤ 1 := by
  unfold width
  rw [div_le_iff₀ (by positivity)]
  simp

private def mollifier (n : ℕ) : Kernel :=
  ⟨width n / 8, width n / 4, by linarith [width_pos n], by linarith [width_pos n]⟩
private def scale (n : ℕ) : ℝ := 1 - width n / 2

private lemma scale_pos (n) : 0 < scale n := by unfold scale; linarith [width_le n]

private lemma scale_room (n) : scale n + (mollifier n).rOut < 1 := by
  change 1 - width n / 2 + width n / 4 < 1
  linarith [width_pos n]

private lemma approx_limit {m} (U : Disk m) :
    TendstoUniformlyOn (fun n => approx U (mollifier n) (scale n)) U.u atTop closedDisk := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous U.continuous)
      (ε / 3) (by positivity)
  have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hw.eventually (gt_mem_nhds hd)] with n hn z hz
  let x := scale n • z
  have hz' : ‖z‖ ≤ 1 := by simpa [closedDisk, Metric.mem_closedBall] using hz
  have hx : ‖x‖ ≤ scale n := by
    unfold x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos n)]
    exact mul_le_of_le_one_right (scale_pos n).le hz'
  have hx' : x ∈ interiorDisk := by
    rw [interiorDisk, Metric.mem_ball, dist_zero_right]
    linarith [scale_room n, (mollifier n).rOut_pos]
  have hzx : dist z x < δ := by
    rw [dist_eq_norm, show z - x = (width n / 2) • z by
      unfold x scale; rw [sub_smul, one_smul, sub_sub_cancel],
      norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos (width_pos n))]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (half_pos (width_pos n)).le hz') (by linarith)
  have hconv : dist (approx U (mollifier n) (scale n) z) (extend U.u x) ≤ ε/3 := by
    apply ContDiffBump.dist_normed_convolution_le
      (φ := mollifier n) (extend_int U.squareIntegrable).aestronglyMeasurable
    intro y hy
    have hxy := Metric.mem_ball.mp hy
    have hy' : y ∈ interiorDisk := by
      rw [interiorDisk, Metric.mem_ball]
      refine (dist_triangle y x 0).trans_lt ?_
      rw [dist_zero_right]
      linarith [scale_room n]
    change dist (extend U.u y) (extend U.u x) ≤ ε / 3
    unfold extend
    rw [Set.indicator_of_mem hx', Set.indicator_of_mem hy']
    exact (hu y (Metric.ball_subset_closedBall hy') x (Metric.ball_subset_closedBall hx')
      (hxy.trans (show width n / 4 < δ by linarith))).le
  unfold extend at hconv
  rw [Set.indicator_of_mem hx', dist_comm] at hconv
  exact (dist_triangle _ (U.u x) _).trans_lt (by
    linarith [hu z hz x (Metric.ball_subset_closedBall hx') hzx])

theorem radial_integral {m} (U : Disk m) (ζ : Circle) (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1) :
    (∫⁻ r in Set.Ioo δ (Real.sqrt δ), arcLength U ζ r ^ 2 * ENNReal.ofReal r⁻¹)
        ≤ ENNReal.ofReal (4 * π) * energy U := by
  refine radial_limit U (fun n => approx U (mollifier n) (scale n))
    (fun n => (approx_regular _ _ _).of_le (by simp))
    (fun z hz => (approx_limit U).tendsto_at hz)
    (fun n z => scale n ^ 2 * majorant U (mollifier n) (scale n • z))
    (fun n => continuous_const.mul ((majorant_cts U _).comp (by fun_prop)))
    (fun n z => mul_nonneg (sq_nonneg _) (majorant_pos _ _ _))
    (fun n => approx_bound U _ _ (scale_pos n) (scale_room n))
    (fun n => (scaled_mass U _ _ (scale_pos n)).le) ζ δ hd hd'

/-! ### Oscillation on boundary intervals and the three marked points -/
private lemma chord (t s : ℝ) :
    dist (Circle.exp (t+s)) (Circle.exp t) ^ 2 = 2 - 2 * Real.cos s := by
  rw [Circle.exp_add]
  change dist ((Circle.exp t : ℂ) * Circle.exp s) (Circle.exp t : ℂ) ^ 2 = _
  rw [dist_eq_norm, ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul,
    Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  simp [Circle.coe_exp]
  ring

private lemma arc_end (ζ : Circle) (r a : ℝ) (ha : Real.cos a = r/2) :
    arcPoint ζ r a = (ζ : ℂ) * (Circle.exp (a + a - π) : ℂ) := by
  have he : (r : ℂ) = (Circle.exp a : ℂ) + (Circle.exp (-a) : ℂ) := by
    apply Complex.ext <;> simp only [Circle.coe_exp, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg] <;> linarith
  have ep : (Circle.exp (-π) : ℂ) = -1 := by
    simp [Circle.coe_exp]
  have hi : (Circle.exp (-a) : ℂ) * (Circle.exp a : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, Circle.coe_one]
  have ec : circleMap 0 r a = (r:ℂ) * (Circle.exp a : ℂ) := by simp [circleMap, Circle.coe_exp]
  unfold arcPoint
  rw [ec, he, sub_eq_add_neg (a+a), Circle.exp_add, Circle.exp_add, Circle.coe_mul,
    Circle.coe_mul, ep, add_mul, hi]
  ring

private lemma endpoints {m} (U : Disk m) (t r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ d : ℝ, 0 < d ∧ d < π ∧
      dist (Circle.exp (t+d)) (Circle.exp t) = r ∧
      edist (boundary U (Circle.exp (t-d))) (boundary U (Circle.exp (t+d))) ≤
        arcLength U (Circle.exp t) r := by
  let a := Real.arccos (r/2)
  have ha : 0 < a := Real.arccos_pos.mpr (by linarith)
  have hp : a < π/2 := Real.arccos_lt_pi_div_two.mpr (by positivity)
  have hc : Real.cos a = r/2 := Real.cos_arccos (by linarith) (by linarith)
  let d := π - (a+a)
  have em : (Circle.exp (t-d) : ℂ) = arcPoint (Circle.exp t) r a := by
    rw [arc_end _ _ _ hc, show t - d = t + (a+a-π) by unfold d; ring,
      Circle.exp_add, Circle.coe_mul]
  have ep : (Circle.exp (t+d) : ℂ) = arcPoint (Circle.exp t) r (-a) := by
    rw [arc_end _ _ _ (by rw [Real.cos_neg, hc]), Circle.exp_add t d, Circle.coe_mul,
      show -a + -a - π = d - 2*π by unfold d; ring, Circle.exp_sub d (2*π), Circle.exp_two_pi, div_one]
  refine ⟨d, by unfold d; linarith, by unfold d; linarith, ?_, ?_⟩
  · change dist (Circle.exp (t+d) : ℂ) (Circle.exp t : ℂ) = _
    rw [ep, dist_eq_norm, arcPoint, ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul,
      sub_right_comm, sub_self, zero_sub, norm_neg, norm_circleMap_zero, abs_of_pos hr]
  · unfold boundary
    rw [em, ep]
    have eq : arcLength U (Circle.exp t) r = variation U.u (Circle.exp t) r := by
      simp [arcLength, variation, Function.comp_def, arcPoint, circleMap, Circle.coe_exp]
    rw [eq]
    exact eVariationOn.edist_le (U.u ∘ arcPoint (Circle.exp t) r)
      (show a ∈ Set.Icc (-a) a from ⟨by linarith, le_rfl⟩) ⟨le_rfl, by linarith⟩

private lemma cyclic_inj {a : Fin 3 → Circle} (ha : cyclic a) : Function.Injective a := by
  obtain ⟨t, mt, lt, e⟩ := ha
  intro i j h
  rw [e,e] at h
  have mem (k) : t k ∈ Set.Icc (t 0) (t 2) :=
    ⟨mt.monotone (Fin.zero_le _), mt.monotone (by omega)⟩
  exact mt.injective (Circle.exp_injOn_Icc (by linarith : t 2 - t 0 < 2 * π) (mem i) (mem j) h)

private lemma separation {E : Type} [MetricSpace E] {a : Fin 3 → E} (ha : Function.Injective a) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j, i ≠ j → η ≤ dist (a i) (a j) := by
  let A := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}
  let D := fun p : A => dist (a p.val.1) (a p.val.2)
  have h : 0 ∈ (Set.range D)ᶜ := by
    rintro ⟨p, hp⟩
    exact p.property (ha (dist_eq_zero.mp hp))
  obtain ⟨η, hp, he⟩ := Metric.isOpen_iff.mp
    (Set.finite_range D).isClosed.isOpen_compl 0 h
  refine ⟨η, hp, fun i j hne => le_of_not_gt fun hlt => ?_⟩
  have hb : dist (a i) (a j) ∈ Metric.ball (0:ℝ) η := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg dist_nonneg] using hlt
  exact he hb ⟨⟨(i,j),hne⟩,rfl⟩

private lemma two_outside {a : Fin 3 → Circle} (ha : cyclic a) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Circle, ∃ i j, i ≠ j ∧ R ≤ dist (a i) x ∧ R ≤ dist (a j) x := by
  obtain ⟨η, hp, he⟩ := separation (cyclic_inj ha)
  refine ⟨η/2, by positivity, fun x => ?_⟩
  have aux (i j) (hij : i ≠ j) (hi : ¬ η/2 ≤ dist (a i) x) : η/2 ≤ dist (a j) x := by
    have h := dist_triangle (a i) x (a j)
    rw [dist_comm x] at h
    linarith [he i j hij]
  by_cases h0 : η/2 ≤ dist (a 0) x
  · by_cases h1 : η/2 ≤ dist (a 1) x
    · exact ⟨0,1,by decide,h0,h1⟩
    exact ⟨0,2,by decide,h0,aux 1 2 (by decide) h1⟩
  exact ⟨1,2,by decide,aux 0 1 (by decide) h0,aux 0 2 (by decide) h0⟩

private lemma angle_near (t : ℝ) {d : ℝ} (hd : 0 < d) (_hp : d < π)
    (y : Circle) (hy : dist y (Circle.exp t) < dist (Circle.exp (t+d)) (Circle.exp t)) :
    ∃ s ∈ Set.Icc (t-d) (t+d), Circle.exp s = y := by
  let u := Complex.arg (y / Circle.exp t : Circle)
  have eu : Circle.exp (t+u) = y := by
    unfold u
    rw [Circle.exp_add, Circle.exp_arg, mul_div_cancel]
  have hu : |u| ≤ d := by
    by_contra! h
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hd.le (Complex.abs_arg_le_pi _) h.le
    rw [Real.cos_abs] at h1
    rw [← eu] at hy
    nlinarith [chord t u, chord t d, dist_nonneg (x := Circle.exp (t+u)) (y := Circle.exp t)]
  exact ⟨t+u, ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩, eu⟩

private lemma angle_far (t : ℝ) {d : ℝ} (_hd : 0 < d) (hp : d < π)
    (y : Circle) (hy : dist (Circle.exp (t+d)) (Circle.exp t) < dist y (Circle.exp t)) :
    ∃ s ∈ Set.Icc (t+d) (t-d+2*π), Circle.exp s = y := by
  let u := Complex.arg (y / Circle.exp t : Circle)
  have eu : Circle.exp (t+u) = y := by
    unfold u
    rw [Circle.exp_add, Circle.exp_arg, mul_div_cancel]
  have hu : d ≤ |u| := by
    by_contra! h
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u) hp.le h.le
    rw [Real.cos_abs] at h1
    rw [← eu] at hy
    nlinarith [chord t u, chord t d, dist_nonneg (x := Circle.exp (t+d)) (y := Circle.exp t)]
  have hup : |u| ≤ π := Complex.abs_arg_le_pi _
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h] at hu hup
    exact ⟨t+u, ⟨by linarith, by linarith⟩, eu⟩
  rw [abs_of_nonpos h] at hu hup
  exact ⟨t+u+2*π, ⟨by linarith, by linarith⟩, (Circle.periodic_exp _).trans eu⟩

private lemma angle_modulus {m} (Γ : JordanCurve m) (ε : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y : ℝ, |x-y| < η →
        dist (Γ.γ (Circle.exp x)) (Γ.γ (Circle.exp y)) < ε := by
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous Γ.embedding.continuous) ε he
  obtain ⟨η, hp, hη⟩ := Metric.continuousAt_iff.mp (Circle.exp.continuous.continuousAt
    (x := 0)) δ hd
  refine ⟨η, hp, fun x y h => hδ ?_⟩
  have h' := hη (x := x-y) (by simpa [Real.dist_eq] using h)
  rw [Circle.exp_zero, Circle.exp_sub] at h'
  change dist (Circle.exp x : ℂ) (Circle.exp y : ℂ) < δ
  change dist ((Circle.exp x / Circle.exp y : Circle) : ℂ) (↑(1 : Circle) : ℂ) < δ at h'
  rw [Circle.coe_div, Circle.coe_one, dist_eq_norm, div_sub_one (Circle.coe_ne_zero _),
    norm_div, Circle.norm_coe, div_one] at h'
  rwa [dist_eq_norm]

private lemma short_or_long {m} (Γ : JordanCurve m) {η : ℝ} (he : 0 < η) :
    ∃ β : ℝ, 0 < β ∧ ∀ x y : ℝ,
      dist (Γ.γ (Circle.exp x)) (Γ.γ (Circle.exp y)) < β →
      y - x < η ∨ 2 * π - (y - x) < η := by
  let K := (Set.univ : Set Circle) ×ˢ Set.Icc η (2*π - η)
  let D := fun p : Circle × ℝ => dist (Γ.γ p.1) (Γ.γ (p.1 * Circle.exp p.2))
  have cd : Continuous D := (Γ.embedding.continuous.comp continuous_fst).dist
    (Γ.embedding.continuous.comp (continuous_fst.mul (Circle.exp.continuous.comp continuous_snd)))
  have cl : IsClosed (D '' K) :=
    ((isCompact_univ.prod isCompact_Icc).image cd).isClosed
  have hn : 0 ∈ (D '' K)ᶜ := by
    rintro ⟨⟨x,t⟩, ⟨_,ht⟩, eq⟩
    change t ∈ Set.Icc η (2*π-η) at ht
    have hx : x = x * Circle.exp t := Γ.embedding.injective (dist_eq_zero.mp eq)
    have et : Circle.exp 0 = Circle.exp t := by
      apply mul_left_cancel (a := x)
      rwa [Circle.exp_zero, mul_one]
    have e := Circle.exp_injOn_Ico (a := 0) (b := 2*π) (by linarith)
      ⟨le_rfl, Real.two_pi_pos⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ et
    linarith [ht.1]
  obtain ⟨β,hb,hβ⟩ := Metric.isOpen_iff.mp cl.isOpen_compl 0 hn
  refine ⟨β,hb,fun x y h => ?_⟩
  by_contra! bad
  have hm : (Circle.exp x, y-x) ∈ K := ⟨Set.mem_univ _,bad.1,by linarith [bad.2]⟩
  have hD : D (Circle.exp x,y-x) ∈ Metric.ball (0:ℝ) β := by
    simpa [D, Metric.mem_ball, Real.dist_eq, abs_of_nonneg dist_nonneg, ← Circle.exp_add]
      using h
  exact hβ hD ⟨_,hm,rfl⟩

/-- Close images of the two endpoints leave two possibilities for the lift
increment. The complementary interval contains two separated marked images,
which excludes an increment near a full turn. -/
private lemma squeeze_marks {m} (Γ : JordanCurve m) {a b : Fin 3 → Circle}
    (ha : cyclic a) (hb : cyclic b) {ε : ℝ} (he : 0 < ε) :
    ∃ R β : ℝ, 0 < R ∧ 0 < β ∧ ∀ (U : Disk m), marked Γ a b U →
      ∀ (t r : ℝ), 0 < r → r < 1 → r < R →
        arcLength U (Circle.exp t) r < ENNReal.ofReal β →
        ∀ y : Circle, dist (Circle.exp t) y < r →
          dist (boundary U (Circle.exp t)) (boundary U y) < ε := by
  obtain ⟨R,hR,out⟩ := two_outside ha
  obtain ⟨τ,hτ,sep⟩ := separation (Γ.embedding.injective.comp (cyclic_inj hb))
  obtain ⟨η,hη,modulus⟩ := angle_modulus Γ (min ε τ) (lt_min he hτ)
  obtain ⟨β,hβ,alt⟩ := short_or_long Γ hη
  refine ⟨R,β,hR,hβ,?_⟩
  rintro U ⟨⟨θ,_,mono,per,e⟩,marks⟩ t r hr h1 hrR hl y hy
  change ∀ s, boundary U (Circle.exp s) = Γ.γ (Circle.exp (θ s)) at e
  obtain ⟨d,hd,hp,dist_eq,hed⟩ := endpoints U t r hr h1
  rw [e,e,edist_dist] at hed
  have hc := (ENNReal.ofReal_lt_ofReal_iff hβ).mp (hed.trans_lt hl)
  obtain ⟨i,j,hij,hi,hj⟩ := out (Circle.exp t)
  have small : θ (t+d) - θ (t-d) < η := by
    rcases alt _ _ hc with h|h
    · exact h
    obtain ⟨s,hs,es⟩ := angle_far t hd hp (a i) (by rw [dist_eq]; exact hrR.trans_le hi)
    obtain ⟨q,hq,eq⟩ := angle_far t hd hp (a j) (by rw [dist_eq]; exact hrR.trans_le hj)
    have near : |θ s - θ q| < η := by
      rw [abs_lt]
      constructor <;> linarith [mono hs.1, mono hs.2, mono hq.1, mono hq.2, per (t-d)]
    have hclose := (modulus _ _ near).trans_le (min_le_right _ _)
    rw [← e, ← e, es, eq, marks, marks] at hclose
    exact False.elim ((sep i j hij).not_gt hclose)
  obtain ⟨s,hs,es⟩ := angle_near t hd hp y (by rwa [dist_comm,dist_eq])
  rw [← es,e,e]
  refine (modulus _ _ ?_).trans_le (min_le_left _ _)
  rw [abs_lt]
  constructor <;> linarith [mono hs.1, mono hs.2, mono (show t-d ≤ t by linarith),
    mono (show t ≤ t+d by linarith)]

theorem traceEquicontinuity_of_arc (arc : Specs.IndexGeometry.GEO12.DiskMinimization.arcEstimate) :
    Specs.IndexGeometry.GEO12.DiskMinimization.traceEquicontinuity := by
  intro m Γ a b ha hb B ε he
  obtain ⟨R,β,hR,hβ,osc⟩ := squeeze_marks Γ ha hb he
  obtain ⟨C,hC,est⟩ := arc (max B 0) (le_max_right _ _)
  have lt : Tendsto (fun δ : ℝ => C / Real.sqrt |Real.log δ|) (𝓝[>] 0) (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_abs_atBot_atTop.comp
      Real.tendsto_log_nhdsGT_zero)).const_div_atTop C
  have ls : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Set.Ioi 0)
      |>.tendsto
  obtain ⟨δ,hδ,h1,h2,h3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Real.sqrt δ < min R 1 ∧
      C / Real.sqrt |Real.log δ| < β := by
    apply Eventually.exists (f := 𝓝[>] (0:ℝ))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
      ls.eventually (gt_mem_nhds (lt_min hR zero_lt_one)), lt.eventually (gt_mem_nhds hβ)]
      with δ hd h1 h2 h3 using ⟨hd,h1,h2,h3⟩
  refine ⟨δ,hδ,?_⟩
  intro U hU hu x y hxy
  obtain ⟨t,rfl⟩ := Circle.exp_surjective x
  obtain ⟨r,hr,hl⟩ := est U (hu.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    (Circle.exp t) δ hδ h1
  exact osc U hU t r (hδ.trans hr.1) (hr.2.trans (lt_min_iff.mp h2).2)
    (hr.2.trans (lt_min_iff.mp h2).1) (hl.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hβ).mpr h3))
    y (hxy.trans hr.1)
theorem arcEstimate : Specs.IndexGeometry.GEO12.DiskMinimization.arcEstimate :=
  arc_of_integral radial_integral

theorem traceEquicontinuity : Specs.IndexGeometry.GEO12.DiskMinimization.traceEquicontinuity :=
  traceEquicontinuity_of_arc arcEstimate

/-! ### Harmonic replacement without an a priori energy bound -/
private def primitive (b : ContDiffBump (0:ℝ)) (x : ℝ) := ∫ t in (0:ℝ)..x, b t

private lemma primitive_deriv (b : ContDiffBump (0:ℝ)) (x : ℝ) :
    HasDerivAt (primitive b) (b x) x :=
  intervalIntegral.integral_hasDerivAt_right (b.continuous.intervalIntegrable _ _)
    b.continuous.stronglyMeasurable.stronglyMeasurableAtFilter b.continuous.continuousAt

private lemma primitive_id (b : ContDiffBump (0:ℝ)) {x : ℝ} (hx : |x| ≤ b.rIn) :
    primitive b x = x := by
  have e : Set.EqOn (⇑b) (fun _ => (1:ℝ)) (Set.uIcc 0 x) := by
    intro t ht
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    rcases Set.mem_uIcc.mp ht with h|h <;>
      constructor <;> linarith [h.1,h.2,(abs_le.mp hx).1,(abs_le.mp hx).2]
  simp [primitive,intervalIntegral.integral_congr e]

private lemma primitive_bound (b : ContDiffBump (0:ℝ)) (x : ℝ) :
    |primitive b x| ≤ 2*b.rOut := by
  have hi : Integrable (⇑b) volume := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hn : 0 ≤ᵐ[volume] (⇑b) := Eventually.of_forall fun _ => b.nonneg
  have h : (∫ t, b t) ≤ 2*b.rOut := by
    have hs : Function.support (⇑b) ⊆ Set.Ioc (-b.rOut) b.rOut := by
      rw [b.support_eq]
      intro y hy
      rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt] at hy
      exact ⟨hy.1,hy.2.le⟩
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hs]
    refine (intervalIntegral.integral_mono_on (by linarith [b.rOut_pos])
      (b.continuous.intervalIntegrable _ _) (intervalIntegrable_const (c := (1:ℝ)))
      (fun _ _ => b.le_one)).trans ?_
    simp [intervalIntegral.integral_const]
    linarith
  unfold primitive
  rcases le_total 0 x with hx|hx
  · rw [intervalIntegral.integral_of_le hx,abs_of_nonneg (integral_nonneg (fun _ => b.nonneg))]
    exact (setIntegral_le_integral hi hn).trans h
  rw [intervalIntegral.integral_of_ge hx,abs_neg,abs_of_nonneg (integral_nonneg (fun _ => b.nonneg))]
  exact (setIntegral_le_integral hi hn).trans h

private lemma primitive_c1 (b : ContDiffBump (0:ℝ)) : ContDiff ℝ 1 (primitive b) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (primitive_deriv b x).differentiableAt, ?_⟩
  rw [show deriv (primitive b) = ⇑b from funext fun x => (primitive_deriv b x).deriv]
  exact b.continuous

private lemma local_product {f g : ℂ → ℝ} (cf : Continuous f) (sf : HasCompactSupport f)
    (sub : tsupport f ⊆ interiorDisk) (cg : ContinuousOn g interiorDisk) :
    Integrable (fun z => f z * g z) := by
  have h : Continuous (f * g) := continuous_of_tsupport fun z hz =>
    cf.continuousAt.mul (cg.continuousAt (Metric.isOpen_ball.mem_nhds
      (sub (tsupport_mul_subset_left hz))))
  exact h.integrable_of_hasCompactSupport sf.mul_right

private def dot (u v : ℂ → ℝ) (z : ℂ) :=
  fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z Complex.I * fderiv ℝ v z Complex.I

private lemma green {u ψ : ℂ → ℝ} (du : ContDiffOn ℝ 2 u interiorDisk)
    (hu : HarmonicOnNhd u interiorDisk) (cp : ContDiff ℝ 1 ψ)
    (sub : tsupport ψ ⊆ interiorDisk) :
    Integrable (dot ψ u) ∧ (∫ z in interiorDisk, dot ψ u z) = 0 := by
  have sp : HasCompactSupport ψ :=
    (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
      (sub.trans Metric.ball_subset_closedBall)
  let g := fun (e z : ℂ) => fderiv ℝ u z e
  let h := fun (e z : ℂ) => fderiv ℝ (fderiv ℝ u) z e e
  have cg (e) : ContDiffOn ℝ 1 (g e) interiorDisk :=
    (du.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).clm_apply contDiffOn_const
  have eq (e z) (hz : z ∈ interiorDisk) : fderiv ℝ (g e) z e = h e z := by
    have h2 : ContDiffOn ℝ 1 (fderiv ℝ u) interiorDisk :=
      du.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
    have p := ((h2.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt
      one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const e z)
    unfold g h
    rw [p.fderiv]
    simp
  let A := fun (e z : ℂ) => fderiv ℝ ψ z e * g e z
  let B := fun (e z : ℂ) => ψ z * fderiv ℝ (g e) z e
  have ia (e) : Integrable (A e) :=
    local_product ((cp.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (sp.fderiv_apply ℝ e) ((tsupport_fderiv_apply_subset ℝ e).trans sub) (cg e).continuousOn
  have ib (e) : Integrable (B e) := local_product cp.continuous sp sub
    (((cg e).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply continuousOn_const)
  have parts (e) : (∫ z, B e z) = -∫ z, A e z :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (ia e) (ib e)
      (local_product cp.continuous sp sub (cg e).continuousOn)
      (fun z _ => cp.differentiable one_ne_zero z)
      (fun z hz => ((cg e).contDiffAt
        (Metric.isOpen_ball.mem_nhds (sub hz))).differentiableAt one_ne_zero)
  have zero : (∫ z, B 1 z) + (∫ z, B Complex.I z) = 0 := by
    rw [← integral_add (ib _) (ib _)]
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ interiorDisk
    · have lap := (hu z hz).2.self_of_nhds
      rw [D12Complex.HarmonicFoundation.laplacian_eq_hessian_trace] at lap
      change h 1 z + h Complex.I z = 0 at lap
      unfold B
      dsimp only [Pi.zero_apply]
      rw [eq _ _ hz, eq _ _ hz, ← mul_add, lap, mul_zero]
    · simp [B, image_eq_zero_of_notMem_tsupport (show z ∉ tsupport ψ from fun h => hz (sub h))]
  refine ⟨(ia 1).add (ia Complex.I), ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro z hz
    have e (w : ℂ) : fderiv ℝ ψ z w = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ ψ x w) (show z ∉ tsupport (fun x => fderiv ℝ ψ x w)
        from fun h => hz (sub (tsupport_fderiv_apply_subset ℝ w h)))
    simp [dot, e])]
  change (∫ z, A 1 z + A Complex.I z) = 0
  rw [integral_add (ia _) (ia _)]
  rw [parts, parts] at zero
  linarith

/-- Write w for the difference between the harmonic extension and a smooth
competitor. The primitive agrees with the identity near zero and stays uniformly
small. Thus this test vanishes near the boundary when the traces are close.
Its derivative in w lies between the spatial cutoff χ and one. -/
private def truncTest (χ : ContDiffBump (0 : ℂ)) (b : ContDiffBump (0:ℝ)) (w : ℂ → ℝ) :=
  interiorDisk.indicator (fun z => w z - (1 - χ z) * primitive b (w z))

private lemma trunc_support {χ : ContDiffBump (0 : ℂ)} (hχ : χ.rOut < 1)
    (b : ContDiffBump (0:ℝ)) {w : ℂ → ℝ} (cw : ContinuousOn w closedDisk)
    (hw : ∀ z : Circle, |w z| < b.rIn) :
    tsupport (truncTest χ b w) ⊆ interiorDisk := by
  let K := {z | z ∈ closedDisk ∧ b.rIn ≤ |w z|}
  have cl : IsClosed K := Metric.isClosed_closedBall.isClosed_le continuousOn_const cw.abs
  have sub : K ⊆ interiorDisk := by
    rintro z ⟨hz,hle⟩
    rcases (Metric.mem_closedBall.mp hz).lt_or_eq with h|h
    · exact Metric.mem_ball.mpr h
    exact False.elim ((hw ⟨z,h⟩).not_ge hle)
  refine Set.Subset.trans (b := K ∪ Metric.closedBall 0 χ.rOut)
    (closure_minimal ?_ (cl.union Metric.isClosed_closedBall))
    (Set.union_subset sub (Metric.closedBall_subset_ball hχ))
  intro z hz
  by_contra hn
  have he : truncTest χ b w z = 0 := by
    unfold truncTest
    by_cases h : z ∈ interiorDisk
    · have hl : |w z| < b.rIn := lt_of_not_ge fun hg =>
        hn (.inl ⟨Metric.ball_subset_closedBall h,hg⟩)
      have hr : χ.rOut ≤ dist z 0 := le_of_not_ge fun hg =>
        hn (.inr (Metric.mem_closedBall.mpr hg))
      rw [Set.indicator_of_mem h, χ.zero_of_le_dist hr, primitive_id b hl.le]
      ring
    rw [Set.indicator_of_notMem h]
  exact hz he

private lemma trunc_regular {χ : ContDiffBump (0 : ℂ)} (hχ : χ.rOut < 1)
    (b : ContDiffBump (0:ℝ)) {w : ℂ → ℝ} (cw : ContinuousOn w closedDisk)
    (dw : ContDiffOn ℝ 1 w interiorDisk)
    (hw : ∀ z : Circle, |w z| < b.rIn) :
    ContDiff ℝ 1 (truncTest χ b w) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ interiorDisk
  · have d := dw.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have dc : ContDiff ℝ 1 (⇑χ) := χ.contDiff
    apply (d.sub ((contDiffAt_const (c := (1:ℝ)) |>.sub dc.contDiffAt).mul
      ((primitive_c1 b).contDiffAt.comp z d))).congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact Set.indicator_of_mem hy _
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp fun h => hz (trunc_support hχ b cw hw h))

private lemma trunc_diff (χ : ContDiffBump (0 : ℂ)) (b : ContDiffBump (0:ℝ))
    {u v : ℂ → ℝ} {z : ℂ} (hz : z ∈ interiorDisk)
    (du : DifferentiableAt ℝ u z) (dv : DifferentiableAt ℝ v z) (e : ℂ) :
    fderiv ℝ (truncTest χ b (u-v)) z e =
      (1 - (1 - χ z) * b ((u-v) z)) * (fderiv ℝ u z e - fderiv ℝ v z e) +
      primitive b ((u-v) z) * fderiv ℝ (⇑χ) z e := by
  have hw := du.hasFDerivAt.sub dv.hasFDerivAt
  have hp := (primitive_deriv b ((u-v) z)).comp_hasFDerivAt z hw
  have dc : ContDiff ℝ 1 (⇑χ) := χ.contDiff
  have h := hw.sub (((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) z).sub
    (dc.differentiable one_ne_zero z).hasFDerivAt).mul hp)
  have eq : truncTest χ b (u-v) =ᶠ[𝓝 z] (u-v) - ((fun _ => (1:ℝ)) - ⇑χ) * (primitive b ∘ (u-v)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact Set.indicator_of_mem hy _
  rw [eq.fderiv_eq, h.fderiv]
  simp
  ring

private lemma quad (a p x y : ℝ) (hap : a ≤ p) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    a*(x*x) ≤ y*y + 2*(p*(x-y)*x) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hap) (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg y), mul_nonneg hp (sq_nonneg (x-y))]

private lemma trunc_inequality (χ : ContDiffBump (0 : ℂ)) (b : ContDiffBump (0:ℝ))
    {u v : ℂ → ℝ} {z : ℂ} (hz : z ∈ interiorDisk)
    (du : DifferentiableAt ℝ u z) (dv : DifferentiableAt ℝ v z) :
    χ z * dot u u z ≤ dot v v z + 2 * dot (truncTest χ b (u-v)) u z +
      (4*b.rOut) * |dot (⇑χ) u z| := by
  let p := 1 - (1 - χ z) * b ((u-v) z)
  have hl : χ z ≤ p := by
    unfold p
    linarith [mul_nonneg (sub_nonneg.mpr (χ.le_one (x := z)))
      (sub_nonneg.mpr (b.le_one (x := (u-v) z)))]
  have hp : p ≤ 1 := sub_le_self _ (mul_nonneg (sub_nonneg.mpr χ.le_one) b.nonneg)
  have aux (e) := quad _ p (fderiv ℝ u z e) (fderiv ℝ v z e) hl (χ.nonneg.trans hl) hp
  have he : -(primitive b ((u-v) z) * dot (⇑χ) u z) ≤ 2*b.rOut * |dot (⇑χ) u z| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (primitive_bound b _) (abs_nonneg _)
  unfold dot at he ⊢
  rw [trunc_diff χ b hz du dv, trunc_diff χ b hz du dv]
  have h1 := aux 1
  have h2 := aux Complex.I
  unfold p at h1 h2
  linarith only [h1,h2,he]

private lemma dot_cts {u : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (du : ContDiffOn ℝ 1 u s) :
    ContinuousOn (dot u u) s := by
  have h (e : ℂ) : ContinuousOn (fun z => fderiv ℝ u z e) s :=
    (du.continuousOn_fderiv_of_isOpen hs le_rfl).clm_apply continuousOn_const
  exact ((h 1).mul (h 1)).add ((h Complex.I).mul (h Complex.I))

private lemma dot_int {v : ℂ → ℝ} (dv : ContDiff ℝ 1 v) :
    IntegrableOn (dot v v) interiorDisk := by
  have c := continuousOn_univ.mp (dot_cts isOpen_univ dv.contDiffOn)
  exact ((c.continuousOn (s := closedDisk)).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall

private lemma cutoff_int {χ : ContDiffBump (0 : ℂ)} (hχ : χ.rOut < 1)
    {u : ℂ → ℝ} (du : ContDiffOn ℝ 2 u interiorDisk) :
    Integrable (fun z => χ z * dot u u z) :=
  local_product χ.continuous χ.hasCompactSupport (by rw [χ.tsupport_eq]
                                                     exact Metric.closedBall_subset_ball hχ)
    (dot_cts Metric.isOpen_ball (du.of_le (by norm_num)))

/-- Test harmonicity against the truncated difference. The error contains
only the gradient of the fixed spatial cutoff and tends to zero with the
width of the scalar truncation. -/
private lemma scalar_comparison {χ : ContDiffBump (0 : ℂ)} (hχ : χ.rOut < 1)
    (b : ContDiffBump (0:ℝ)) {u v : ℂ → ℝ}
    (cu : ContinuousOn u closedDisk) (du : ContDiffOn ℝ 2 u interiorDisk)
    (hu : HarmonicOnNhd u interiorDisk) (dv : ContDiff ℝ 1 v)
    (hw : ∀ z : Circle, |u z - v z| < b.rIn) :
    (∫ z in interiorDisk, χ z * dot u u z) ≤ (∫ z in interiorDisk, dot v v z) +
      4*b.rOut * ∫ z in interiorDisk, |dot (⇑χ) u z| := by
  have cw := cu.sub dv.continuous.continuousOn
  have dw : ContDiffOn ℝ 1 (u-v) interiorDisk :=
    (du.of_le (by norm_num)).sub dv.contDiffOn
  have cp := trunc_regular hχ b cw dw hw
  obtain ⟨ip, zp⟩ := green du hu cp (trunc_support hχ b cw hw)
  have iχ := (green du hu (ψ := ⇑χ) χ.contDiff
    (by rw [χ.tsupport_eq]; exact Metric.closedBall_subset_ball hχ)).1.abs
  have H := integral_mono_ae (μ := volume.restrict interiorDisk)
    (cutoff_int hχ du).integrableOn
    (((dot_int dv).add (ip.integrableOn.const_mul 2)).add
      (iχ.integrableOn.const_mul (4*b.rOut))) (by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
        exact trunc_inequality χ b hz ((du.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt
          (by norm_num)) (dv.differentiable one_ne_zero z))
  simp only [Pi.add_apply] at H
  rw [integral_add (f := fun z => dot v v z + 2 * dot (truncTest χ b (u-v)) u z) ((dot_int dv).add (ip.integrableOn.const_mul 2))
        (iχ.integrableOn.const_mul (4*b.rOut)),
      integral_add (dot_int dv) (ip.integrableOn.const_mul 2), integral_const_mul, zp, mul_zero,
      add_zero, integral_const_mul] at H
  exact H
private def coord {m} (u : ℂ → Target m) (i : Fin m) := EuclideanSpace.proj i ∘ u

private lemma density_sum {m} {u : ℂ → Target m} {z : ℂ} (du : DifferentiableAt ℝ u z) :
    density u z = ∑ i, dot (coord u i) (coord u i) z := by
  have e (i : Fin m) (x : ℂ) : fderiv ℝ (coord u i) z x = fderiv ℝ u z x i := by
    unfold coord
    rw [((EuclideanSpace.proj i).hasFDerivAt.comp z du.hasFDerivAt).fderiv]
    rfl
  unfold density
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [dot, e, Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib]
  simp only [sq]

private lemma coord_smooth {m} {v : ℂ → Target m} (dv : ContDiff ℝ 1 v) (i : Fin m) :
    ContDiff ℝ 1 (coord v i) := by
  unfold coord
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp dv

private lemma vector_int {m} {v : ℂ → Target m} (dv : ContDiff ℝ 1 v) :
    IntegrableOn (density v) interiorDisk ∧ (∫ z in interiorDisk, density v z) =
      ∑ i, ∫ z in interiorDisk, dot (coord v i) (coord v i) z := by
  have e : density v = fun z => ∑ i, dot (coord v i) (coord v i) z :=
    funext fun z => density_sum (dv.differentiable one_ne_zero z)
  rw [e]
  exact ⟨integrable_finsetSum _ (fun i _ => dot_int (coord_smooth dv i)),
    integral_finsetSum _ (fun i _ => dot_int (coord_smooth dv i))⟩

private lemma coord_cutoff {m} {u : ℂ → Target m} (du : harmonicInterior u)
    {χ : ContDiffBump (0 : ℂ)} (hχ : χ.rOut < 1) :
    IntegrableOn (fun z => χ z * density u z) interiorDisk ∧
      (∫ z in interiorDisk, χ z * density u z) =
        ∑ i, ∫ z in interiorDisk, χ z * dot (coord u i) (coord u i) z := by
  let f := fun i z => χ z * dot (coord u i) (coord u i) z
  have hf (i) : IntegrableOn (f i) interiorDisk :=
    (cutoff_int hχ (du.2.comp_CLM (EuclideanSpace.proj i)).contDiffOn).integrableOn
  have e : (fun z => χ z * density u z) =ᵐ[volume.restrict interiorDisk]
      (fun z => ∑ i, f i z) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    dsimp only [f]
    rw [density_sum ((du.1.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)),
      Finset.mul_sum]
  exact ⟨(integrable_finsetSum _ (fun i _ => hf i)).congr e.symm,
    (integral_congr_ae e).trans (integral_finsetSum _ (fun i _ => hf i))⟩

private lemma vector_comparison {m} {χ : ContDiffBump (0 : ℂ)} (hχ : χ.rOut < 1)
    {u : ℂ → Target m} (cu : ContinuousOn u closedDisk) (du : harmonicInterior u) :
    ∃ C : ℝ, ∀ (b : ContDiffBump (0:ℝ)) (v : ℂ → Target m), ContDiff ℝ 1 v →
      (∀ z : Circle, dist (u z) (v z) < b.rIn) →
      (∫ z in interiorDisk, χ z * density u z) ≤
        (∫ z in interiorDisk, density v z) + 4*b.rOut * C := by
  refine ⟨∑ i, ∫ z in interiorDisk, |dot (⇑χ) (coord u i) z|, fun b v dv hw => ?_⟩
  rw [(coord_cutoff du hχ).2,(vector_int dv).2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => scalar_comparison hχ b
    ((EuclideanSpace.proj i).continuous.comp_continuousOn cu)
    (du.2.comp_CLM (EuclideanSpace.proj i)).contDiffOn
    (du.2.comp_CLM (EuclideanSpace.proj i)) (coord_smooth dv i) ?_
  intro z
  have h := hw z
  rw [dist_eq_norm] at h
  rw [← Real.norm_eq_abs]
  exact ((u z - v z).norm_apply_le i).trans_lt h

private lemma approx_integral {m} (U : Disk m) (n : ℕ) :
    (∫ z in interiorDisk, density (approx U (mollifier n) (scale n)) z) ≤ (2 * energy U).toReal := by
  let H := fun z : ℂ => scale n ^ 2 * majorant U (mollifier n) (scale n • z)
  have hi : Integrable H :=
    ((majorant_int U _).comp_smul (scale_pos n).ne').const_mul _
  have hpos : 0 ≤ᵐ[volume] H :=
    Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (majorant_pos U _ _)
  have hne : 2 * energy U ≠ ⊤ := ENNReal.mul_ne_top (by simp) (energy_finite U)
  have h : (∫ z, H z) ≤ (2 * energy U).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hne,
      ofReal_integral_eq_lintegral_ofReal hi hpos]
    exact (scaled_mass U _ _ (scale_pos n)).le
  refine le_trans ?_ ((setIntegral_le_integral (s := interiorDisk) hi hpos).trans h)
  refine integral_mono_ae (vector_int ((approx_regular U _ _).of_le (by simp))).1
    hi.integrableOn ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
  exact approx_bound U _ _ (scale_pos n) (scale_room n) _ (Metric.ball_subset_closedBall hz)

private lemma cutoff_comparison {m} (U : Disk m) {u : ℂ → Target m}
    (hu : extensionOf (boundary U) u) (χ : Kernel) (hχ : χ.rOut < 1) :
    (∫ z in interiorDisk, χ z * density u z) ≤ (2 * energy U).toReal := by
  obtain ⟨C, hc⟩ := vector_comparison hχ hu.1 hu.2.1
  have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n => (2 * energy U).toReal + 4 * width n * C) atTop
      (𝓝 (2 * energy U).toReal) := by
    simpa using (tendsto_const_nhds (x := (2 * energy U).toReal)).add
      ((hw.const_mul 4).mul_const C)
  apply ge_of_tendsto hl
  refine Eventually.of_forall fun n => ?_
  let b : ContDiffBump (0:ℝ) := ⟨width n/2, width n, half_pos (width_pos n),
    half_lt_self (width_pos n)⟩
  obtain ⟨k,hk⟩ := (Metric.tendstoUniformlyOn_iff.mp (approx_limit U) _ b.rIn_pos).exists
  refine (hc b (approx U (mollifier k) (scale k)) ((approx_regular U _ _).of_le (by simp))
    ?_).trans (add_le_add_left (approx_integral U k) _)
  intro x
  rw [hu.2.2.1]
  exact hk x (Metric.sphere_subset_closedBall x.property)

private def exhaust (n : ℕ) : Kernel :=
  ⟨scale n, 1 - width n / 4, scale_pos n, by unfold scale; linarith [width_pos n]⟩

private lemma exhaust_lt (n) : (exhaust n).rOut < 1 :=
  sub_lt_self _ (div_pos (width_pos n) (by norm_num))

/-- First compare on compact subsets, then exhaust the disk by cutoffs.
Fatou's lemma gives the global comparison even before the harmonic extension
has been identified with a Sobolev disk. -/
theorem harmonic_comparison {m} (U : Disk m) (u : ℂ → Target m)
    (hu : extensionOf (boundary U) u) : classicalEnergy u ≤ energy U := by
  let F := fun (n : ℕ) z => ENNReal.ofReal (exhaust n z * density u z)
  have hi (n) := (coord_cutoff hu.2.1 (exhaust_lt n)).1
  have hm (n) : AEMeasurable (F n) (volume.restrict interiorDisk) :=
    (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hb (n) : (∫⁻ z in interiorDisk, F n z) ≤ 2 * energy U := by
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun z =>
      mul_nonneg (exhaust n).nonneg (by unfold density; positivity)),
      ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (by simp) (energy_finite U))]
    exact cutoff_comparison U hu _ (exhaust_lt n)
  have h : (∫⁻ z in interiorDisk, ENNReal.ofReal (density u z)) ≤ 2 * energy U := by
    refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) hm).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hs : Tendsto scale atTop (𝓝 1) := by
      unfold scale; simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hw.div_const 2)
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hs.eventually (lt_mem_nhds (Metric.mem_ball.mp hz))] with n hn
    simp only [F, (exhaust n).one_of_mem_closedBall (x := z) (Metric.mem_closedBall.mpr hn.le),
      one_mul, le_refl]
  change (∫⁻ z in interiorDisk, ENNReal.ofReal (density u z / 2)) ≤ energy U
  have e (z : ℂ) : ENNReal.ofReal (density u z / 2) = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (density u z) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ (by simp), mul_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff' (by simp) (by simp)]
  exact h

theorem replacement : Specs.IndexGeometry.GEO12.DiskMinimization.replacement :=
  replacement_of_comparison harmonic_comparison

/-! ### Conformal invariance of energy -/
private lemma partial_ae {m} {u v : ℂ → Target m} (hu : ContDiffOn ℝ ∞ u interiorDisk)
    {e : ℂ} (hv : weakPartial e u v) :
    ∀ᵐ z ∂volume.restrict interiorDisk, v z = fderiv ℝ u z e := by
  have : IsFiniteMeasure (volume.restrict interiorDisk) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have iv : IntegrableOn v interiorDisk := hv.1.integrable (by norm_num)
  let d := fun z => fderiv ℝ u z e
  have cd : ContinuousOn d interiorDisk :=
    (hu.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply continuousOn_const
  have h := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (iv.locallyIntegrableOn.sub (cd.locallyIntegrableOn Metric.isOpen_ball.measurableSet))
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  suffices ∀ᵐ z, z ∈ interiorDisk → (v - d) z = 0 from
    this.mono fun _ he hz => sub_eq_zero.mp (he hz)
  apply h
  intro φ hφ sφ hs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := interiorDisk) (by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport φ from fun h => hz (hs h)), zero_smul])]
  simp only [Pi.sub_apply, smul_sub]
  have hv' : Integrable (fun z => φ z • v z) (volume.restrict interiorDisk) :=
    (show Integrable v (volume.restrict interiorDisk) from iv).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      hφ.continuous sφ
  rw [integral_sub hv' (test_integrable cd hφ.continuous sφ hs).integrableOn,
    hv.2 φ hφ sφ hs, ← classical_test hu e φ hφ sφ hs]
  exact sub_self _

theorem classical_energy_eq {m} (U : Disk m) (hu : harmonicInterior U.u) :
    classicalEnergy U.u = energy U := by
  apply lintegral_congr_ae
  filter_upwards [partial_ae hu.1 U.partialX, partial_ae hu.1 U.partialY] with z hx hy
  rw [hx,hy]

private def complexMul (a : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ

private lemma complex_det (a : ℂ) : (complexMul a).det = ‖a‖^2 := by
  simp [complexMul, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

private lemma rotate_density {m} (D : ℂ →L[ℝ] Target m) (a : ℂ) :
    ‖D a‖^2 + ‖D (Complex.I*a)‖^2 =
      ‖a‖^2 * (‖D 1‖^2 + ‖D Complex.I‖^2) := by
  have e (w : ℂ) : D w = w.re • D 1 + w.im • D Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add, Complex.real_smul, Complex.real_smul, mul_one,
      Complex.re_add_im]
  rw [e a, e (Complex.I*a), Complex.I_mul_re, Complex.I_mul_im, norm_add_sq_real, norm_add_sq_real,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private lemma change_energy {m} {u : ℂ → Target m} (hu : harmonicInterior u)
    {g : ℂ → ℂ} (dg : DifferentiableOn ℂ g interiorDisk)
    (hg : Set.BijOn g interiorDisk interiorDisk) :
    classicalEnergy (u ∘ g) = classicalEnergy u := by
  have d (z) (hz : z ∈ interiorDisk) : HasFDerivAt g (complexMul (deriv g z)) z :=
    (dg.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  let F := fun z => ENNReal.ofReal ((‖fderiv ℝ u z 1‖^2 + ‖fderiv ℝ u z Complex.I‖^2) / 2)
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume Metric.isOpen_ball.measurableSet
    (f' := fun z => complexMul (deriv g z)) (fun z hz => (d z hz).hasFDerivWithinAt) hg.injOn F
  rw [hg.image_eq] at h
  refine Eq.trans ?_ h.symm
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
  have p := ((hu.1.contDiffAt (Metric.isOpen_ball.mem_nhds (hg.mapsTo hz))).differentiableAt
    (by simp)).hasFDerivAt.comp z (d z hz)
  dsimp only [F]
  rw [p.fderiv,complex_det, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [ContinuousLinearMap.comp_apply, complexMul, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
  rw [rotate_density, mul_div_assoc]

/-! ### Disk automorphisms and their boundary lifts -/
open scoped ComplexConjugate

private def numerator (a b z : ℂ) := a*z + b
private def denominator (a b z : ℂ) := conj b*z + conj a
private def mob (a b z : ℂ) := numerator a b z / denominator a b z

private lemma denom_ne {a b : ℂ} (hab : ‖b‖ < ‖a‖) {z : ℂ} (hz : z ∈ closedDisk) :
    denominator a b z ≠ 0 := by
  have hz' : ‖z‖ ≤ 1 := by simpa [closedDisk, Metric.mem_closedBall] using hz
  intro he
  have e : conj b * z = -conj a := eq_neg_of_add_eq_zero_left he
  have ee := congrArg norm e
  rw [norm_mul, Complex.norm_conj, norm_neg, Complex.norm_conj] at ee
  exact hab.not_ge (ee ▸ mul_le_of_le_one_right (norm_nonneg b) hz')

private lemma norm_diff (a b z : ℂ) :
    ‖denominator a b z‖^2 - ‖numerator a b z‖^2 =
    (‖a‖^2 - ‖b‖^2) * (1 - ‖z‖^2) := by
  simp only [denominator, numerator, Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul,
    Complex.normSq_conj, starRingEnd_self_apply]
  rw [show conj b * z * a = a*z*conj b by ring]
  ring

private lemma mob_closed {a b : ℂ} (hab : ‖b‖ < ‖a‖) :
    Set.MapsTo (mob a b) closedDisk closedDisk := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 := by simpa [closedDisk, Metric.mem_closedBall] using hz
  have he := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hab.le 2))
    (show 0 ≤ 1 - ‖z‖^2 by nlinarith [norm_nonneg z])
  rw [← norm_diff] at he
  rw [closedDisk, Metric.mem_closedBall, dist_zero_right, mob, norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (denom_ne hab hz)), one_mul]
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

private lemma mob_open {a b : ℂ} (hab : ‖b‖ < ‖a‖) :
    Set.MapsTo (mob a b) interiorDisk interiorDisk := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa [interiorDisk, Metric.mem_ball] using hz
  have he := mul_pos (show 0 < ‖a‖^2 - ‖b‖^2 by nlinarith [norm_nonneg b])
    (show 0 < 1 - ‖z‖^2 by nlinarith [norm_nonneg z])
  rw [← norm_diff] at he
  rw [interiorDisk, Metric.mem_ball, dist_zero_right, mob, norm_div,
    div_lt_iff₀ (norm_pos_iff.mpr (denom_ne hab (Metric.ball_subset_closedBall hz))), one_mul]
  nlinarith [norm_nonneg (denominator a b z)]

private lemma mob_left {a b : ℂ} (hab : ‖b‖ < ‖a‖) {z : ℂ} (hz : z ∈ closedDisk) :
    mob (conj a) (-b) (mob a b z) = z := by
  have h' : ‖-b‖ < ‖conj a‖ := by simpa
  apply (div_eq_iff (denom_ne h' (mob_closed hab hz))).mpr
  unfold mob
  have h := denom_ne hab hz
  unfold numerator denominator at *
  simp only [map_neg, starRingEnd_self_apply]
  linear_combination div_mul_cancel₀ (a*z+b) h

private lemma mob_bij {a b : ℂ} (hab : ‖b‖ < ‖a‖) :
    Set.BijOn (mob a b) closedDisk closedDisk ∧
    Set.BijOn (mob a b) interiorDisk interiorDisk := by
  have h' : ‖-b‖ < ‖conj a‖ := by simpa
  have hl : Set.LeftInvOn (mob (conj a) (-b)) (mob a b) closedDisk := fun _ hz => mob_left hab hz
  have hr : Set.RightInvOn (mob (conj a) (-b)) (mob a b) closedDisk := by
    intro z hz
    simpa using mob_left h' hz
  exact ⟨⟨mob_closed hab,hl.injOn,hr.surjOn (mob_closed h')⟩,
    ⟨mob_open hab,hl.injOn.mono Metric.ball_subset_closedBall,
      fun y hy => ⟨_,mob_open h' hy,hr (Metric.ball_subset_closedBall hy)⟩⟩⟩

private lemma denom_slit {a b : ℂ} (hab : ‖b‖ < ‖a‖) (ha : 0 < a.re) (z : Circle) :
    denominator a b z ∈ Complex.slitPlane := by
  let w := denominator a b z
  have h : ‖w - conj a‖ < ‖a‖ := by
    simp [w,denominator,hab]
  have h2 := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im] at h2
  change w ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  by_contra! bad
  rw [bad.2] at h2
  nlinarith [bad.1]

private lemma mob_boundary {a b : ℂ} (hab : ‖b‖ < ‖a‖) (t : ℝ) :
    mob a b (Circle.exp t) =
      (Circle.exp (t - ((denominator a b (Circle.exp t)).arg +
        (denominator a b (Circle.exp t)).arg)) : ℂ) := by
  let z := Circle.exp t
  let D := denominator a b z
  have hd : D ≠ 0 := denom_ne hab (Metric.sphere_subset_closedBall z.property)
  have e : numerator a b z = (z:ℂ)*conj D := by
    unfold D numerator denominator
    rw [map_add, map_mul, starRingEnd_self_apply, starRingEnd_self_apply, ← Circle.coe_inv_eq_conj,
      mul_add, mul_left_comm, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    ring
  let x := Circle.exp D.arg
  have ex : (‖D‖ : ℂ)*(x:ℂ) = D := Complex.norm_mul_exp_arg_mul_I _
  have ec : (‖D‖ : ℂ)*(x:ℂ)⁻¹ = conj D := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
    simpa only [map_mul,Complex.conj_ofReal] using congrArg (starRingEnd ℂ) ex
  change numerator a b z / D = (Circle.exp (t - (D.arg + D.arg)) : ℂ)
  rw [e, Circle.exp_sub, Circle.exp_add, Circle.coe_div, Circle.coe_mul, ← ec]
  change (z:ℂ) * ((‖D‖ : ℂ) * (x : ℂ)⁻¹) / D = (z:ℂ) / ((x:ℂ)*x)
  rw [div_eq_div_iff hd (mul_ne_zero x.coe_ne_zero x.coe_ne_zero)]
  calc
    _ = (z:ℂ) * ((‖D‖ : ℂ)*x) := by field_simp [x.coe_ne_zero]
    _ = _ := by rw [ex]

private lemma lift_mono {g : ℂ → ℂ} (hg : Set.InjOn g closedDisk)
    {θ : ℝ → ℝ} (hc : Continuous θ) (hp : ∀ t, θ (t+2*π) = θ t + 2*π)
    (he : ∀ t, g (Circle.exp t) = (Circle.exp (θ t) : ℂ)) : Monotone θ := by
  have per : Function.Periodic (fun x => θ x - x) (2 * π) := by intro x; simp [hp]
  have hi : Function.Injective θ := by
    intro x y h
    have hxy : Circle.exp x = Circle.exp y := by
      apply Subtype.ext
      apply hg (Metric.sphere_subset_closedBall (Circle.exp x).property)
        (Metric.sphere_subset_closedBall (Circle.exp y).property)
      rw [he, he, h]
    obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp hxy
    have aux := per.zsmul k y
    rw [zsmul_eq_mul,← hk] at aux
    linarith
  intro x y hxy
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt ((θ x - θ y)/(2*π))
  rw [div_lt_iff₀ Real.two_pi_pos] at hn
  have aux := per.nsmul n y
  rw [nsmul_eq_mul] at aux
  obtain ⟨s,hs,es⟩ := intermediate_value_Icc (show y ≤ y+n*(2*π) by
    exact le_add_of_nonneg_right (by positivity)) hc.continuousOn
    (show θ x ∈ Set.Icc (θ y) (θ (y+n*(2*π))) from ⟨h.le, by linarith⟩)
  have hxs := hi es
  exact h.ne (congrArg θ (by linarith [hs.1] : y = x))

private structure DiskChange (g : ℂ → ℂ) : Prop where
  c : ContinuousOn g closedDisk
  closed : Set.BijOn g closedDisk closedDisk
  interior : Set.BijOn g interiorDisk interiorDisk
  hol : DifferentiableOn ℂ g interiorDisk
  lift : ∃ θ : ℝ → ℝ, Continuous θ ∧ Monotone θ ∧ (∀ t, θ (t+2*π) = θ t + 2*π) ∧
    ∀ t, g (Circle.exp t) = (Circle.exp (θ t) : ℂ)

private lemma mob_change {a b : ℂ} (hab : ‖b‖ < ‖a‖) (ha : 0 < a.re) :
    DiskChange (mob a b) := by
  have h : DifferentiableOn ℂ (mob a b) closedDisk :=
    DifferentiableOn.div (by unfold numerator; fun_prop) (by unfold denominator; fun_prop)
      (fun _ hz => denom_ne hab hz)
  refine ⟨h.continuousOn,(mob_bij hab).1,(mob_bij hab).2,h.mono Metric.ball_subset_closedBall,?_⟩
  let p := fun t => (denominator a b (Circle.exp t)).arg
  let θ := fun t => t - (p t + p t)
  have cp : Continuous p := by
    have cd : Continuous (fun t => denominator a b (Circle.exp t)) := by
      unfold denominator; fun_prop
    exact continuous_iff_continuousAt.mpr fun t =>
      (Complex.continuousAt_arg (denom_slit hab ha (Circle.exp t))).comp
        (f := fun t => denominator a b (Circle.exp t)) cd.continuousAt
  have hc : Continuous θ := continuous_id.sub (cp.add cp)
  have hp (t) : θ (t+2*π) = θ t + 2*π := by
    unfold θ p
    rw [Circle.periodic_exp t]
    ring
  exact ⟨θ,hc,lift_mono (mob_bij hab).1.injOn hc hp (mob_boundary hab), hp, mob_boundary hab⟩

private lemma DiskChange.comp {g f : ℂ → ℂ} (hg : DiskChange g) (hf : DiskChange f) :
    DiskChange (g ∘ f) := by
  refine ⟨hg.c.comp hf.c hf.closed.mapsTo,hg.closed.comp hf.closed,
    hg.interior.comp hf.interior,hg.hol.comp hf.hol hf.interior.mapsTo,?_⟩
  obtain ⟨u,cu,mu,pu,eu⟩ := hg.lift
  obtain ⟨v,cv,mv,pv,ev⟩ := hf.lift
  refine ⟨u ∘ v,cu.comp cv,mu.comp mv,fun t => ?_,fun t => ?_⟩
  · simp only [Function.comp_apply,pv,pu]
  simp only [Function.comp_apply,ev,eu]

private def rot (t : ℝ) (z : ℂ) := (Circle.exp t : ℂ) * z

private lemma rot_exp (t s : ℝ) : rot t (Circle.exp s) = (Circle.exp (t+s) : ℂ) := by
  rw [Circle.exp_add, Circle.coe_mul]; rfl

private lemma rotation_change (t : ℝ) : DiskChange (rot t) := by
  have n (z) : ‖rot t z‖ = ‖z‖ := by simp [rot]
  have n' (z) : ‖rot (-t) z‖ = ‖z‖ := by unfold rot; rw [norm_mul,Circle.norm_coe,one_mul]
  have inj : Function.Injective (rot t) := fun _ _ h =>
    mul_left_cancel₀ (Circle.coe_ne_zero _) h
  have inv (z) : rot t (rot (-t) z) = z := by
    unfold rot
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
      Circle.coe_one, one_mul]
  have d : Differentiable ℂ (rot t) := by unfold rot; fun_prop
  refine ⟨d.continuous.continuousOn,⟨?_,inj.injOn,?_⟩,⟨?_,inj.injOn,?_⟩,d.differentiableOn,
    fun s => t+s, continuous_const.add continuous_id, fun x y h => by dsimp; linarith,
    fun s => by ring, rot_exp t⟩
  · intro z hz
    simpa only [closedDisk,Metric.mem_closedBall,dist_zero_right,n] using hz
  · intro z hz
    exact ⟨rot (-t) z,by simpa only [closedDisk,Metric.mem_closedBall,dist_zero_right,n'] using hz,
      inv z⟩
  · intro z hz
    simpa only [interiorDisk,Metric.mem_ball,dist_zero_right,n] using hz
  · intro z hz
    exact ⟨rot (-t) z,by simpa only [interiorDisk,Metric.mem_ball,dist_zero_right,n'] using hz,
      inv z⟩

/-- Imaginary coordinate under the Cayley transform (1+z)/(1-z).
After rotation the first marked point is 1, and the two other points
have strictly decreasing finite coordinates. -/
private def height (t : ℝ) := Real.cos (t/2) / Real.sin (t/2)

private lemma height_anti {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 2*π) :
    height y < height x := by
  unfold height
  rw [div_lt_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))]
  have h := Real.sin_pos_of_pos_of_lt_pi (x := y/2 - x/2) (by linarith) (by linarith)
  rw [Real.sin_sub] at h
  linarith

private lemma cayley {t : ℝ} (ht : 0 < t) (ht' : t < 2*π) :
    1 + (Circle.exp t : ℂ) = Complex.I * height t * (1 - (Circle.exp t : ℂ)) := by
  let z := (Circle.exp (t/2) : ℂ)
  let w := (Circle.exp (-(t/2)) : ℂ)
  have e : (Circle.exp t : ℂ) = z*z := by
    unfold z
    rw [← Circle.coe_mul, ← Circle.exp_add, add_halves]
  have ew : z*w = 1 := by
    unfold z w
    rw [← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
  have hsum : w + z = 2 * (Real.cos (t/2) : ℂ) := by
    unfold w z
    apply Complex.ext <;> simp only [Circle.coe_exp,Complex.add_re, Complex.add_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] <;> simp ; ring
  have hdiff : w - z = -2 * (Real.sin (t/2) : ℂ) * Complex.I := by
    unfold w z
    apply Complex.ext <;> simp only [Circle.coe_exp,Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] <;> simp ; ring
  have hsin : (Real.sin (t/2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi (x := t/2) (by linarith) (by linarith)).ne'
  rw [e, ← ew, ← mul_add, ← mul_sub, hsum, hdiff, height, Complex.ofReal_div]
  field_simp
  linear_combination z*(Real.cos (t/2) : ℂ)*Complex.I_sq

private def ca (A B : ℝ) : ℂ := A + 1 - Complex.I * B
private def cb (A B : ℝ) : ℂ := A - 1 + Complex.I * B

private lemma ca_large {A : ℝ} (hA : 0 < A) (B : ℝ) : ‖cb A B‖ < ‖ca A B‖ := by
  have h : ‖cb A B‖ ^ 2 < ‖ca A B‖ ^ 2 := by
    simp [ca,cb,Complex.sq_norm,Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg (ca A B)]

private lemma mob_match {A : ℝ} (hA : 0 < A) (B : ℝ)
    {x y : ℝ} (hx : 0 < x) (hx' : x < 2*π) (hy : 0 < y) (hy' : y < 2*π)
    (he : A*height x + B = height y) :
    mob (ca A B) (cb A B) (Circle.exp x) = (Circle.exp y : ℂ) := by
  apply (div_eq_iff (denom_ne (ca_large hA B)
    (Metric.sphere_subset_closedBall (Circle.exp x).property))).mpr
  have e : ((A:ℂ) * (1 + (Circle.exp x : ℂ)) + Complex.I * B * (1 - (Circle.exp x : ℂ))) *
      (1 - (Circle.exp y : ℂ)) = (1 - (Circle.exp x : ℂ)) * (1 + (Circle.exp y : ℂ)) := by
    rw [cayley hx hx', cayley hy hy', ← he, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  simp only [numerator, denominator, ca,cb,map_add,map_sub,map_mul,map_one,Complex.conj_ofReal,
    Complex.conj_I]
  linear_combination e

private lemma mob_one {A : ℝ} (hA : 0 < A) (B : ℝ) :
    mob (ca A B) (cb A B) 1 = 1 := by
  have h : (1 : ℂ) ∈ closedDisk := by simp [closedDisk,Metric.mem_closedBall]
  apply (div_eq_iff (denom_ne (ca_large hA B) h)).mpr
  simp only [numerator, denominator, ca,cb,map_add,map_sub,map_mul,map_one,Complex.conj_ofReal,
    Complex.conj_I]
  ring

private lemma triples {a b : Fin 3 → Circle} (ha : cyclic a) (hb : cyclic b) :
    ∃ g : ℂ → ℂ, DiskChange g ∧ ∀ i, g (a i) = (b i : ℂ) := by
  obtain ⟨t,mt,ht,et⟩ := ha
  obtain ⟨s,ms,hs,es⟩ := hb
  let x := fun i => t i - t 0
  let y := fun i => s i - s 0
  have x1 : 0 < x 1 := sub_pos.mpr (mt (by decide))
  have x12 : x 1 < x 2 := by unfold x; linarith [mt (by decide : (1:Fin 3) < 2)]
  have x2 : x 2 < 2*π := by unfold x; linarith
  have y1 : 0 < y 1 := sub_pos.mpr (ms (by decide))
  have y12 : y 1 < y 2 := by unfold y; linarith [ms (by decide : (1:Fin 3) < 2)]
  have y2 : y 2 < 2*π := by unfold y; linarith
  let A := (height (y 1) - height (y 2)) / (height (x 1) - height (x 2))
  let B := height (y 1) - A*height (x 1)
  have dx := sub_pos.mpr (height_anti x1 x12 x2)
  have hA : 0 < A := div_pos (sub_pos.mpr (height_anti y1 y12 y2)) dx
  have hB : A * height (x 2) + B = height (y 2) := by
    have e : A * (height (x 1) - height (x 2)) = height (y 1) - height (y 2) :=
      div_mul_cancel₀ _ dx.ne'
    unfold B
    linarith
  let M := mob (ca A B) (cb A B)
  have hm : DiskChange M := mob_change (ca_large hA B) (by simp [ca]; linarith)
  have e (i) : M (Circle.exp (x i)) = (Circle.exp (y i) : ℂ) := by
    fin_cases i
    · simpa [x,y,M] using mob_one hA B
    · exact mob_match hA B x1 (x12.trans x2) y1 (y12.trans y2) (by change A*height (x 1) + B = height (y 1); unfold B; ring)
    · exact mob_match hA B (x1.trans x12) x2 (y1.trans y12) y2 hB
  refine ⟨_, (rotation_change (s 0)).comp (hm.comp (rotation_change (-(t 0)))), fun i => ?_⟩
  simp only [Function.comp_apply,et,es,rot_exp, show -t 0 + t i = x i by unfold x; ring,
    e, show s 0 + y i = s i by unfold y; ring]

private lemma change_homeo {g : ℂ → ℂ} (hg : DiskChange g) :
    ∃ φ : closedDisk ≃ₜ closedDisk, ∀ z : closedDisk, g z = φ z := by
  let f := fun z : closedDisk => (⟨g z, hg.closed.mapsTo z.property⟩ : closedDisk)
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      exact Subtype.ext (hg.closed.injOn x.property y.property (congrArg Subtype.val he))
    intro y
    obtain ⟨x,hx,ex⟩ := hg.closed.surjOn y.property
    exact ⟨⟨x,hx⟩,Subtype.ext ex⟩
  have cf : Continuous (Equiv.ofBijective f hf) :=
    (continuousOn_iff_continuous_domRestrict.mp hg.c).subtype_mk _
  have : CompactSpace closedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact ⟨cf.homeoOfEquivCompactToT2, fun _ => rfl⟩

private lemma change_harmonic {g : ℂ → ℂ} (hg : DiskChange g) {m} {u : ℂ → Target m}
    (hu : harmonicInterior u) : harmonicInterior (u ∘ g) := by
  apply vector_harmonic
  intro i
  have h := hu.2.comp_CLM (EuclideanSpace.proj i)
  have eq := HarmonicFoundation.harmonicOn_iff_harmonicOnNhd interiorDisk
  apply (eq _ Metric.isOpen_ball).mp
  exact HarmonicFoundation.harmonicOn_comp_holomorphic interiorDisk interiorDisk
    ((EuclideanSpace.proj i) ∘ u) g ((eq _ Metric.isOpen_ball).mpr h)
    ⟨Metric.isOpen_ball, fun z hz => hg.hol.differentiableAt (Metric.isOpen_ball.mem_nhds hz)⟩
    hg.interior.mapsTo

theorem normalization : Specs.IndexGeometry.GEO12.DiskMinimization.normalization := by
  intro m Γ a b ha hb U hU hu
  obtain ⟨c,hc,_,hm⟩ := cyclic_preimages hU hb
  obtain ⟨g,hg,eg⟩ := triples ha hc
  obtain ⟨φ,hφ⟩ := change_homeo hg
  have hv := change_harmonic hg hu
  have he := (change_energy hu hg.hol hg.interior).trans (classical_energy_eq U hu)
  obtain ⟨V,ev,ee⟩ := disk_of_finite_energy (U.continuous.comp hg.c hg.closed.mapsTo)
    hv.1 (he.trans_lt (lt_top_iff_ne_top.mpr (energy_finite U)))
  refine ⟨φ,g,V,hφ,hg.interior,hg.hol,fun z _ => congrFun ev z,⟨?_,?_⟩,
    by rw [ev]; exact hv,ee.trans he⟩
  · obtain ⟨θ,ct,mt,pt,et⟩ := hg.lift
    obtain ⟨ψ,cp,mp,pp,ep⟩ := hU
    refine ⟨ψ ∘ θ,cp.comp ct,mp.comp mt,fun t => ?_,fun t => ?_⟩
    · simp only [Function.comp_apply,pt,pp]
    change V.u (Circle.exp t) = _
    rw [ev, Function.comp_apply,et]
    exact ep (θ t)
  intro i
  unfold boundary
  rw [ev,Function.comp_apply,eg]
  exact hm i

theorem minimizingSequence : Specs.IndexGeometry.GEO12.DiskMinimization.minimizingSequence :=
  sequence_of_replacement_and_normalization replacement normalization

end IndexGeometry.GEO12.DiskMinimization
