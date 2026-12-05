import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.DyadicPieces
import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Definitions
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.SmoothPieces
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Smooth realizations and kernels of the inhomogeneous dyadic pieces -/

open MeasureTheory
open scoped ENNReal NNReal

namespace AN06.FunctionSpaces

open AN06.Fourier

noncomputable section

variable {d : ℕ}

abbrev dyadicKernel := @Specs.AN06.FunctionSpaces.dyadicKernel
abbrev baseDyadicKernel := @Specs.AN06.FunctionSpaces.baseDyadicKernel

theorem dyadicSymbol_support_succ (χ : DyadicCutoff d) (k : ℕ) :
    tsupport (dyadicSymbol χ (k + 1)) ⊆
      {ξ | (2 : ℝ) ^ k ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 2)} := by
  refine closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro ξ hξ
  have hpos (n : ℕ) : 0 < (2 : ℝ) ^ n := by positivity
  have hnorm (n : ℕ) : ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ = ‖ξ‖ / (2 : ℝ) ^ n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos n)), div_eq_inv_mul]
  have hsmall (n : ℕ) (h : ‖ξ‖ ≤ (2 : ℝ) ^ n) : χ (((2 : ℝ) ^ n)⁻¹ • ξ) = 1 :=
    χ.eq_one _ (by rw [hnorm]; exact (div_le_one (hpos n)).2 h)
  have hlarge (n : ℕ) (h : (2 : ℝ) ^ n * 2 ≤ ‖ξ‖) : χ (((2 : ℝ) ^ n)⁻¹ • ξ) = 0 :=
    χ.eq_zero _ (by rw [hnorm]; exact (le_div_iff₀ (hpos n)).2 (by simpa [mul_comm] using h))
  change (2 : ℝ) ^ k ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 2)
  constructor
  · by_contra! h
    have h' : ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]
      nlinarith [hpos k]
    exact hξ (by rw [dyadicSymbol_succ, hsmall _ h', hsmall _ h.le, sub_self])
  · by_contra! h
    have h' : (2 : ℝ) ^ (k + 1) * 2 ≤ ‖ξ‖ := by simpa [← pow_succ] using h.le
    have h'' : (2 : ℝ) ^ k * 2 ≤ ‖ξ‖ := by
      rw [pow_succ] at h'
      nlinarith [hpos k]
    exact hξ (by rw [dyadicSymbol_succ, hlarge _ h', hlarge _ h'', sub_self])

theorem baseDyadicKernel_fourier (χ : DyadicCutoff d) (ξ : Euclidean d) :
    schwartzFourier d (baseDyadicKernel χ) ξ = Complex.ofReal (χ ξ - χ ((2 : ℝ) • ξ)) := by
  change schwartzFourier d ((schwartzFourier d).symm _) ξ = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, dyadicSymbol_succ, smul_smul]

private theorem dyadicKernel_fourier (χ : DyadicCutoff d) (j : ℕ) :
    schwartzFourier d (dyadicKernel χ j) = dyadicSymbolSchwartz χ j :=
  (schwartzFourier d).apply_symm_apply _

theorem integral_dyadicKernel_succ (χ : DyadicCutoff d) (k : ℕ) :
    (∫ x, dyadicKernel χ (k + 1) x ∂volume) = 0 := by
  have h := congrArg (fun g : Schwartz d => g 0) (dyadicKernel_fourier χ (k + 1))
  simpa only [schwartzFourier_apply, integralFourier_apply, dot, Specs.AN06.Fourier.dot, inner_zero_right,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, dyadicSymbolSchwartz_apply,
    dyadicSymbol_succ, smul_zero, sub_self] using h

theorem dyadicKernel_succ (χ : DyadicCutoff d) (k : ℕ) (x : Euclidean d) :
    dyadicKernel χ (k + 1) x =
      (2 : ℂ) ^ ((k + 1) * d) * baseDyadicKernel χ ((2 : ℝ) ^ (k + 1) • x) := by
  let a : ℝ := (2 : ℝ) ^ (k + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  let g := schwartzFourier d (baseDyadicKernel χ)
  have hb : (schwartzFourier d).symm g = baseDyadicKernel χ :=
    (schwartzFourier d).symm_apply_apply _
  have hsym (ξ : Euclidean d) : (dyadicSymbol χ (k + 1) (a • ξ) : ℂ) = g ξ := by
    dsimp only [g]
    rw [baseDyadicKernel_fourier, dyadicSymbol_succ, smul_smul, smul_smul]
    have h₁ : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
    have h₂ : ((2 : ℝ) ^ k)⁻¹ * a = 2 := by
      dsimp [a]
      rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [h₁, h₂, one_smul]
  change (schwartzFourier d).symm (dyadicSymbolSchwartz χ (k + 1)) x =
    _ * baseDyadicKernel χ (a • x)
  rw [← hb, schwartzFourierInv_apply, schwartzFourierInv_apply, integralFourierInv_apply,
    integralFourierInv_apply]
  simp only [dyadicSymbolSchwartz_apply]
  have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure (Euclidean d))
    (fun ξ => dyadicSymbolSchwartz χ (k + 1) ξ *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ))) a (hR := ha.le)
  simp only [dyadicSymbolSchwartz_apply, Euclidean, finrank_euclideanSpace, Fintype.card_fin] at hscale
  have hphase (ξ : Euclidean d) : dot x (a • ξ) = dot (a • x) ξ := by
    simp [dot, Specs.AN06.Fourier.dot, inner_smul_left, inner_smul_right]
  simp only [hsym, hphase] at hscale
  rw [hscale, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  have hn : (a : ℂ) ^ d = (2 : ℂ) ^ ((k + 1) * d) := by simp [a, pow_mul]
  rw [← hn, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')),
    one_mul]

private theorem schwartzFourier_dyadicTest_apply (χ : DyadicCutoff d) (j : ℕ)
    (x y : Euclidean d) :
    schwartzFourier d (dyadicTest χ j x) y = dyadicKernel χ j (x - y) := by
  change _ = (schwartzFourier d).symm (dyadicSymbolSchwartz χ j) (x - y)
  rw [schwartzFourier_apply, schwartzFourierInv_apply, integralFourier_apply, integralFourierInv_apply]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [dyadicTest_apply, dyadicSymbolSchwartz_apply, mul_comm _ (dyadicSymbol χ j ξ : ℂ),
    mul_assoc, ← Complex.exp_add]
  congr 2
  rw [show dot ξ y = dot y ξ from real_inner_comm _ _]
  simp only [dot, Specs.AN06.Fourier.dot, inner_sub_left, Complex.ofReal_sub]
  ring

theorem dyadicPieceFun_regularLp_convolution (χ : DyadicCutoff d) (j : ℕ) {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] (f : Lp ℂ p (volume : Measure (Euclidean d))) (x : Euclidean d) :
    AN06.Convolution.convolutionExistsAt (dyadicKernel χ j : Euclidean d → ℂ)
        (f : Euclidean d → ℂ) x ∧
      dyadicPieceFun χ j (Tempered.regularLp f) x =
        AN06.Convolution.convolution (dyadicKernel χ j : Euclidean d → ℂ)
          (f : Euclidean d → ℂ) x := by
  let q := (1 - p⁻¹)⁻¹
  let : ENNReal.HolderConjugate p q := ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
  have hg := (schwartzFourier d (dyadicTest χ j x)).memLp (μ := volume) q
  have hprod : Integrable (fun y => dyadicKernel χ j (x - y) * f y) volume := by
    convert hg.integrable_mul (Lp.memLp f) using 2 with y
    exact (congrArg (· * f y) (schwartzFourier_dyadicTest_apply χ j x y)).symm
  have hpres := (volume : Measure (Euclidean d)).measurePreserving_sub_left x
  have hd (y : Euclidean d) : x - (x - y) = y := by abel
  constructor
  · change Integrable (fun y => dyadicKernel χ j y * f (x - y)) volume
    have heq : (fun y => dyadicKernel χ j (x - y) * f y) ∘ (fun y => x - y) =
        (fun y => dyadicKernel χ j y * f (x - y)) := by
      funext y
      simp only [Function.comp_apply, hd]
    rw [← heq]
    exact (hpres.integrable_comp hprod.aestronglyMeasurable).2 hprod
  · change Tempered.fourier d (Tempered.regularLp f) (dyadicTest χ j x) =
      ∫ y, dyadicKernel χ j y * f (x - y) ∂volume
    rw [Tempered.fourier_apply, Tempered.regularLp_apply]
    simp_rw [schwartzFourier_dyadicTest_apply]
    simpa only [Function.comp_apply, hd] using
      (integral_sub_left_eq_self (fun y => dyadicKernel χ j (x - y) * f y) volume x).symm

section CompactParameters

set_option backward.isDefEq.respectTransparency false

open scoped Topology ContDiff

variable {E X F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set X} [CompactSpace K]

private def compactFamily (g : E × X → F) (hg : Continuous g) (x : E) : C(K, F) :=
  ⟨fun y => g (x, y), hg.comp (continuous_const.prodMk continuous_subtype_val)⟩

private def transposeContinuousMap :
    C(K, E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K, F) := by
  let A (g : C(K, E →L[ℝ] F)) : E →L[ℝ] C(K, F) :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨fun y => g y x, g.continuous.clm_apply continuous_const⟩
        map_add' := fun x z => by ext y; exact map_add (g y) x z
        map_smul' := fun r x => by ext y; exact map_smul (g y) r x }
      ‖g‖ (fun x => (ContinuousMap.norm_le _ (by positivity)).2 fun y =>
        (g y).le_of_opNorm_le (ContinuousMap.norm_coe_le_norm g y) x)
  exact LinearMap.mkContinuous
    { toFun := A
      map_add' := fun g h => by ext x y; rfl
      map_smul' := fun r g => by ext x y; rfl }
    1 (fun g => by simpa using LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _)

omit [NormedSpace ℝ X] in
private theorem transposeContinuousMap_apply
    (g : C(K, E →L[ℝ] F)) (x : E) (y : K) :
    transposeContinuousMap g x y = g y x := rfl

omit [NormedSpace ℝ X] in
private theorem compactFamily_hasFDerivAt
    {g : E × X → F} (hg : Continuous g) {D : E × X → E →L[ℝ] F} (hD : Continuous D)
    (hd : ∀ x y, HasFDerivAt (fun t => g (t, y)) (D (x, y)) x) (x : E) :
    HasFDerivAt (compactFamily (K := K) g hg)
      (transposeContinuousMap (compactFamily D hD x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)
  have hev : ∀ᶠ t in 𝓝 x, ∀ y ∈ K, ‖D (t, y) - D (x, y)‖ < ε :=
    hc.eventually_forall_of_forall_eventually fun y _ =>
      ((hD.sub (hD.comp (continuous_const.prodMk continuous_snd))).norm.continuousAt
        (x := (x, y))).eventually_lt continuousAt_const (by simpa using hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  filter_upwards [Metric.ball_mem_nhds x hr] with t ht
  change ‖compactFamily g hg t - compactFamily g hg x -
    transposeContinuousMap (compactFamily D hD x) (t - x)‖ ≤ ε * ‖t - x‖
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro y
  let a (z : E) := g (z, (y : X)) - D (x, y) z
  have ha (z : E) : HasFDerivAt a (D (z, y) - D (x, y)) z :=
    (hd z y).sub (D (x, y)).hasFDerivAt
  have hp := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (ha z).hasFDerivWithinAt)
    (fun z hz => (hball hz y y.property).le) (Metric.mem_ball_self hr) ht
  simp only [ContinuousMap.sub_apply, compactFamily, ContinuousMap.coe_mk,
    transposeContinuousMap_apply]
  convert hp using 2
  simp only [a, map_sub]
  abel

private def partialFDeriv (g : E × X → F) (z : E × X) : E →L[ℝ] F :=
  (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ E X)

private theorem partialFDeriv_hasFDerivAt {g : E × X → F}
    (hg : Differentiable ℝ g) (x : E) (y : X) :
    HasFDerivAt (fun t => g (t, y)) (partialFDeriv g (x, y)) x :=
  (hg (x, y)).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))

private theorem compactFamily_deriv_data (n : ℕ) {g : E × X → F}
    (hg : ContDiff ℝ (n + 1 : ℕ) g) :
    ∃ hd : ContDiff ℝ n (partialFDeriv g),
      ∀ x, HasFDerivAt (compactFamily (K := K) g hg.continuous)
        (transposeContinuousMap (compactFamily (partialFDeriv g) hd.continuous x)) x := by
  have hd : ContDiff ℝ n (partialFDeriv g) :=
    ((ContinuousLinearMap.compL ℝ E (E × X) F).flip
      (ContinuousLinearMap.inl ℝ E X)).contDiff.comp (hg.fderiv_right (by norm_cast))
  exact ⟨hd, compactFamily_hasFDerivAt (K := K) hg.continuous hd.continuous
    (partialFDeriv_hasFDerivAt (hg.differentiable (by simp)))⟩

private theorem contDiff_compactFamily_nat (n : ℕ) {g : E × X → F}
    (hg : ContDiff ℝ (n + 1 : ℕ) g) :
    ContDiff ℝ n (compactFamily (K := K) g hg.continuous) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨_, hfd⟩ := compactFamily_deriv_data (K := K) 0 hg
    change ContDiff ℝ 0 _
    rw [contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (hfd x).continuousAt
  | succ n ih =>
    obtain ⟨hd, hfd⟩ := compactFamily_deriv_data (K := K) (n + 1) hg
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hfd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (compactFamily (K := K) g hg.continuous) =
        fun x => transposeContinuousMap (compactFamily (partialFDeriv g) hd.continuous x)
      from funext fun x => (hfd x).fderiv]
    exact transposeContinuousMap.contDiff.comp (ih hd)

private theorem compactFamily_temperate {g : E × X → F} (hg : g.HasTemperateGrowth)
    {R : ℝ} (hR : 0 ≤ R) (hK : ∀ y ∈ K, ‖y‖ ≤ R) :
    (compactFamily (K := K) g hg.1.continuous).HasTemperateGrowth := by
  have hs : ContDiff ℝ ∞ (compactFamily (K := K) g hg.1.continuous) := by
    rw [contDiff_infty]
    intro n
    exact contDiff_compactFamily_nat n (hg.1.of_le (by exact_mod_cast le_top))
  refine ⟨hs, fun n => ?_⟩
  obtain ⟨k, C, hC, hbound⟩ := hg.norm_iteratedFDeriv_le_uniform n
  refine ⟨k, C * (1 + R) ^ k, fun x => ?_⟩
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro y
  let A : E →L[ℝ] E × X := ContinuousLinearMap.inl ℝ E X
  let ev : C(K, F) →L[ℝ] F := ContinuousMap.evalCLM ℝ y
  have hev := ev.iteratedFDeriv_comp_left (x := x) hs.contDiffAt
    (show (n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by exact_mod_cast le_top)
  have heq : ev ∘ compactFamily (K := K) g hg.1.continuous =
      (fun w : E × X => g ((0, (y : X)) + w)) ∘ A := by
    funext t
    simp [ev, compactFamily, A]
  have hshift : ContDiff ℝ ∞ (fun w : E × X => g ((0, (y : X)) + w)) :=
    hg.1.comp (contDiff_const.add contDiff_id)
  have hrest := A.iteratedFDeriv_comp_right hshift x
    (show (n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by exact_mod_cast le_top)
  rw [heq, hrest, iteratedFDeriv_comp_add_left] at hev
  have hval := congrArg (fun m : E [×n]→L[ℝ] F => m v) hev
  change ‖iteratedFDeriv ℝ n (compactFamily g hg.1.continuous) x v y‖ ≤ _
  change iteratedFDeriv ℝ n g ((0, (y : X)) + A x) (fun i => A (v i)) =
    iteratedFDeriv ℝ n (compactFamily g hg.1.continuous) x v y at hval
  simp only [A, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] at hval
  rw [← hval]
  have hnorm : 1 + ‖(x, (y : X))‖ ≤ (1 + R) * (1 + ‖x‖) := by
    rw [Prod.norm_def]
    have hy := hK y y.property
    have hx := norm_nonneg x
    have hh : max ‖x‖ ‖(y : X)‖ ≤ ‖x‖ + R := max_le (by linarith) (by linarith)
    nlinarith
  calc
    _ ≤ ‖iteratedFDeriv ℝ n g (x, (y : X))‖ * ∏ i, ‖A (v i)‖ :=
      (iteratedFDeriv ℝ n g (x, (y : X))).le_opNorm _
    _ ≤ (C * (1 + ‖(x, (y : X))‖) ^ k) * ∏ i, ‖v i‖ := by
      simpa [A, Prod.norm_def] using mul_le_mul_of_nonneg_right
        (hbound n le_rfl (x, (y : X))) (Finset.prod_nonneg fun i _ => norm_nonneg (v i))
    _ ≤ (C * ((1 + R) * (1 + ‖x‖)) ^ k) * ∏ i, ‖v i‖ := by gcongr
    _ = _ := by rw [mul_pow, ← mul_assoc C]

end CompactParameters

section FiniteJets

set_option backward.isDefEq.respectTransparency false

open scoped Topology ContDiff

private def supportedSchwartz (K : Set (Euclidean d)) : Submodule ℂ (Schwartz d) where
  carrier := {f | ∀ y ∉ K, f y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg y hy
    simp [hf y hy, hg y hy]
  smul_mem' := by
    intro c f hf y hy
    simp [hf y hy]

private abbrev JetComponent (d n : ℕ) := Euclidean d [×n]→L[ℝ] ℂ

private abbrev CompactJet {d : ℕ} (K : Set (Euclidean d)) (N : ℕ) :=
  (i : Fin (N + 1)) → C(K, JetComponent d i.val)

private def compactJetMap (K : Set (Euclidean d)) (N : ℕ) :
    Schwartz d →ₗ[ℂ] CompactJet K N where
  toFun f i := ⟨fun y => iteratedFDeriv ℝ i.val f y,
    (f.smooth ⊤ |>.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp continuous_subtype_val⟩
  map_add' f g := by
    ext i y : 2
    exact iteratedFDeriv_add_apply (f.smooth _).contDiffAt (g.smooth _).contDiffAt
  map_smul' c f := by
    ext i y : 2
    exact iteratedFDeriv_const_smul_apply (a := c) (f.smooth _).contDiffAt

private theorem compactJetMap_apply (K : Set (Euclidean d)) (N : ℕ)
    (f : Schwartz d) (i : Fin (N + 1)) (y : K) :
    compactJetMap K N f i y = iteratedFDeriv ℝ i.val f y := rfl

private theorem compactJetMap_injOn (K : Set (Euclidean d)) (N : ℕ) :
    Set.InjOn (compactJetMap K N) (supportedSchwartz K) := by
  intro f hf g hg hfg
  ext y
  by_cases hy : y ∈ K
  · have h := congrArg (fun z : CompactJet K N => z 0 ⟨y, hy⟩ (fun _ => 0)) hfg
    change (iteratedFDeriv ℝ 0 (f : Euclidean d → ℂ) y) (fun _ => 0) =
      (iteratedFDeriv ℝ 0 (g : Euclidean d → ℂ) y) (fun _ => 0) at h
    simpa only [iteratedFDeriv_zero_apply] using h
  · exact (hf y hy).trans (hg y hy).symm

private theorem norm_seminorm_le_jet {K : Set (Euclidean d)} [CompactSpace K]
    (hclosed : IsClosed K) {R : ℝ} (hR : 0 ≤ R) (hK : ∀ y ∈ K, ‖y‖ ≤ R)
    {N : ℕ} (k : ℕ) (i : Fin (N + 1))
    (f : supportedSchwartz K) :
    SchwartzMap.seminorm ℂ k i.val f.val ≤ R ^ k * ‖compactJetMap K N f.val‖ := by
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro y
  by_cases hy : y ∈ K
  · have h := (ContinuousMap.norm_coe_le_norm (compactJetMap K N f.val i) ⟨y, hy⟩).trans
        (norm_le_pi_norm (compactJetMap K N f.val) i)
    rw [compactJetMap_apply] at h
    gcongr
    exact hK y hy
  · have hsup : tsupport (f.val : Euclidean d → ℂ) ⊆ K :=
      closure_minimal (fun {z} hz => by
        by_contra hn
        exact hz (f.property z hn)) hclosed
    have hz : iteratedFDeriv ℝ i.val f.val y = 0 :=
      Function.notMem_support.mp (fun h => hy (hsup (support_iteratedFDeriv_subset i.val h)))
    simp only [hz, norm_zero, mul_zero]
    positivity

private theorem factor_through_compactJet {K : Set (Euclidean d)} [CompactSpace K]
    (hclosed : IsClosed K) {R : ℝ} (hR : 0 ≤ R) (hK : ∀ y ∈ K, ‖y‖ ≤ R)
    (T : Tempered.Distribution d) :
    ∃ (N : ℕ) (L : CompactJet K N →L[ℂ] ℂ),
      ∀ f : supportedSchwartz K, L (compactJetMap K N f.val) = T f.val := by
  classical
  let p := schwartzSeminormFamily ℂ (Euclidean d) ℂ
  let q := (normSeminorm ℂ ℂ).comp T.toLinearMap
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (Euclidean d) ℂ) q (continuous_norm.comp T.continuous)
  let N := s.sup Prod.snd
  let J := (compactJetMap K N).comp (supportedSchwartz K).subtype
  have hJ : Function.Injective J := by
    intro f g h
    exact Subtype.ext (compactJetMap_injOn K N f.property g.property h)
  let e := LinearEquiv.ofInjective J hJ
  let A : ℝ≥0 := s.sup fun i => NNReal.mk (R ^ i.1) (pow_nonneg hR _)
  have hA : (0 : ℝ) ≤ A := A.property
  have hbound (f : supportedSchwartz K) : ‖T f.val‖ ≤ ((C : ℝ) * (A : ℝ)) * ‖J f‖ := by
    have hle : s.sup p f.val ≤ (A : ℝ) * ‖J f‖ := by
      apply Seminorm.finset_sup_apply_le (mul_nonneg hA (norm_nonneg _))
      rintro ⟨k, n⟩ hi
      let i : Fin (N + 1) := ⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hi)⟩
      change SchwartzMap.seminorm ℂ k n f.val ≤ _
      refine (norm_seminorm_le_jet hclosed hR hK k i f).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact_mod_cast (Finset.le_sup (f := fun j : ℕ × ℕ =>
        (⟨R ^ j.1, pow_nonneg hR _⟩ : ℝ≥0)) hi)
    calc
      _ ≤ C * s.sup p f.val := hC f.val
      _ ≤ ((C : ℝ) * (A : ℝ)) * ‖J f‖ := by rw [mul_assoc]; gcongr
  let v : J.range →ₗ[ℂ] ℂ := T.toLinearMap.comp ((supportedSchwartz K).subtype.comp e.symm.toLinearMap)
  have hv (z : J.range) : ‖v z‖ ≤ ((C : ℝ) * (A : ℝ)) * ‖z‖ := by
    have hz := congrArg Subtype.val (e.apply_symm_apply z)
    change J (e.symm z) = z.val at hz
    change ‖T (e.symm z).val‖ ≤ ((C : ℝ) * (A : ℝ)) * ‖z.val‖
    rw [← hz]
    exact hbound (e.symm z)
  let vCLM : J.range →L[ℂ] ℂ :=
    { toLinearMap := v
      cont := AddMonoidHomClass.continuous_of_bound v ((C : ℝ) * (A : ℝ)) hv }
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq (𝕜 := ℂ) (E := CompactJet K N) J.range vCLM
  refine ⟨N, L, fun f => ?_⟩
  have he := hL (e f)
  change L (compactJetMap K N f.val) = T (e.symm (e f)).val at he
  simpa only [LinearEquiv.symm_apply_apply] using he

end FiniteJets

section DyadicTestGrowth

set_option backward.isDefEq.respectTransparency false

open scoped Topology ContDiff

private theorem temperate_fderiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : g.HasTemperateGrowth) :
    (fderiv ℝ g).HasTemperateGrowth := by
  refine ⟨hg.1.fderiv_right (by simp), fun n => ?_⟩
  obtain ⟨k, C, hC⟩ := hg.2 (n + 1)
  exact ⟨k, C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hC x⟩

private theorem temperate_iteratedFDeriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : g.HasTemperateGrowth) (n : ℕ) :
    (iteratedFDeriv ℝ n g).HasTemperateGrowth := by
  induction n with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.hasTemperateGrowth.comp hg
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap.hasTemperateGrowth.comp (temperate_fderiv ih)

private def frequencyJet (g : Euclidean d × Euclidean d → ℂ) (n : ℕ)
    (z : Euclidean d × Euclidean d) : JetComponent d n :=
  iteratedFDeriv ℝ n (fun y => g (z.1, y)) z.2

private theorem frequencyJet_temperate {g : Euclidean d × Euclidean d → ℂ}
    (hg : g.HasTemperateGrowth) (n : ℕ) : (frequencyJet g n).HasTemperateGrowth := by
  let A := ContinuousLinearMap.inr ℝ (Euclidean d) (Euclidean d)
  let B := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin n => A)
  have heq : frequencyJet g n = B ∘ iteratedFDeriv ℝ n g := by
    funext z
    unfold frequencyJet
    have hslice : (fun y => g (z.1, y)) = (fun u => g ((z.1, 0) + u)) ∘ A := by
      funext y
      simp [A]
    have hshift : ContDiff ℝ ∞ (fun u : Euclidean d × Euclidean d => g ((z.1, 0) + u)) :=
      hg.1.comp (contDiff_const.add contDiff_id)
    have hrest := A.iteratedFDeriv_comp_right hshift z.2
      (show (n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by exact_mod_cast le_top)
    rw [hslice, hrest, iteratedFDeriv_comp_add_left]
    simp [A, B]
  rw [heq]
  exact B.hasTemperateGrowth.comp (temperate_iteratedFDeriv hg n)

private def dyadicFamily (χ : DyadicCutoff d) (j : ℕ) (z : Euclidean d × Euclidean d) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot z.1 z.2 : ℝ)) *
    (dyadicSymbol χ j z.2 : ℂ)

private theorem dyadicFamily_temperate (χ : DyadicCutoff d) (j : ℕ) :
    (dyadicFamily χ j).HasTemperateGrowth := by
  let E := Euclidean d
  have hdot : (fun z : E × E => dot z.1 z.2).HasTemperateGrowth :=
    (innerSL ℝ).bilinear_hasTemperateGrowth
      (ContinuousLinearMap.fst ℝ E E).hasTemperateGrowth
      (ContinuousLinearMap.snd ℝ E E).hasTemperateGrowth
  have hangle := (Function.HasTemperateGrowth.const (E := E × E) (2 * Real.pi)).mul hdot
  have hphase := Complex.hasTemperateGrowth_exp_mul_I.comp hangle
  have hsym := (dyadicSymbol_temperate χ j).comp (ContinuousLinearMap.snd ℝ E E).hasTemperateGrowth
  convert hphase.mul hsym using 1
  funext z
  simp only [dyadicFamily, Function.comp_apply, Pi.mul_apply, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_assoc]
  rw [show (ContinuousLinearMap.snd ℝ E E) z = z.2 from rfl]
  ring_nf

private theorem compactJet_dyadicTest {K : Set (Euclidean d)} (N : ℕ) [CompactSpace K]
    (χ : DyadicCutoff d) (j : ℕ) :
    (fun x => compactJetMap K N (dyadicTest χ j x)).HasTemperateGrowth := by
  classical
  have hK := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Euclidean d)
  have hnorm (y : Euclidean d) (hy : y ∈ K) : ‖y‖ ≤ R := by
    simpa using hKR hy
  let A (i : Fin (N + 1)) := frequencyJet (dyadicFamily χ j) i.val
  have hs (i : Fin (N + 1)) := frequencyJet_temperate (dyadicFamily_temperate χ j) i.val
  have hcomp (i : Fin (N + 1)) :
      (fun x => compactJetMap K N (dyadicTest χ j x) i) = compactFamily (K := K) (A i) (hs i).1.continuous := by
    funext x
    ext y : 1
    change iteratedFDeriv ℝ i.val (dyadicTest χ j x) y =
      iteratedFDeriv ℝ i.val (fun z => dyadicFamily χ j (x, z)) y
    exact congrArg (fun g : Euclidean d → ℂ => iteratedFDeriv ℝ i.val g y)
      (funext (dyadicTest_apply χ j x))
  let S (i : Fin (N + 1)) : C(K, JetComponent d i.val) →L[ℝ] CompactJet K N :=
    ContinuousLinearMap.single ℝ (fun i : Fin (N + 1) => C(K, JetComponent d i.val)) i
  have hall (i : Fin (N + 1)) :
      (fun x => S i (compactJetMap K N (dyadicTest χ j x) i)).HasTemperateGrowth := by
    exact (ContinuousLinearMap.hasTemperateGrowth (F := CompactJet K N) (S i)).comp
      (show (fun x => compactJetMap K N (dyadicTest χ j x) i).HasTemperateGrowth by
        rw [hcomp i]
        exact compactFamily_temperate (hs i) hR.le hnorm)
  convert Function.HasTemperateGrowth.sum (s := Finset.univ) (fun i _ => hall i) using 1
  funext x
  exact (ContinuousLinearMap.sum_comp_single ℝ _ (ContinuousLinearMap.id ℝ (CompactJet K N))
    (compactJetMap K N (dyadicTest χ j x))).symm

private theorem dyadicTest_mem_supportedSchwartz {K : Set (Euclidean d)}
    (χ : DyadicCutoff d) (j : ℕ) (hK : tsupport (dyadicSymbol χ j) ⊆ K) (x : Euclidean d) :
    dyadicTest χ j x ∈ supportedSchwartz K := by
  intro y hy
  have hz : dyadicSymbol χ j y = 0 :=
    Function.notMem_support.mp (fun h => hy (hK (subset_closure h)))
  rw [dyadicTest_apply, hz, Complex.ofReal_zero, mul_zero]

private theorem dyadicSymbol_has_bounded_support (χ : DyadicCutoff d) (j : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ tsupport (dyadicSymbol χ j) ⊆ Metric.closedBall (0 : Euclidean d) R := by
  obtain ⟨R, hR, hs⟩ := (dyadicSymbol_compactSupport χ j).isBounded.subset_closedBall_lt
    (0 : ℝ) (0 : Euclidean d)
  exact ⟨R, hR.le, hs⟩

theorem dyadicPieceFun_temperate (χ : DyadicCutoff d) (j : ℕ) (f : Tempered.Distribution d) :
    (dyadicPieceFun χ j f).HasTemperateGrowth := by
  obtain ⟨R, hR, hK⟩ := dyadicSymbol_has_bounded_support χ j
  let K := Metric.closedBall (0 : Euclidean d) R
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hnorm (y : Euclidean d) (hy : y ∈ K) : ‖y‖ ≤ R := by
    simpa [K] using hy
  obtain ⟨N, L, hL⟩ := factor_through_compactJet Metric.isClosed_closedBall hR hnorm
    (Tempered.fourier d f)
  have heq : dyadicPieceFun χ j f = L ∘ (fun x => compactJetMap K N (dyadicTest χ j x)) :=
    funext fun x => (hL ⟨dyadicTest χ j x, dyadicTest_mem_supportedSchwartz χ j hK x⟩).symm
  rw [heq]
  exact (L.restrictScalars ℝ).hasTemperateGrowth.comp (compactJet_dyadicTest N χ j)

end DyadicTestGrowth

section IntegratingFrequencyJets

set_option backward.isDefEq.respectTransparency false

open scoped Topology ContDiff

private theorem integrable_schwartz_polynomial (φ : Schwartz d) (k : ℕ) :
    Integrable (fun x => ‖φ x‖ * (1 + ‖x‖) ^ k) volume := by
  have hi : Integrable (fun x => 2 ^ (k - 1) * (‖φ x‖ + ‖x‖ ^ k * ‖φ x‖)) volume :=
    (φ.integrable.norm.add (φ.integrable_pow_mul volume k)).const_mul _
  apply hi.mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ‖φ x‖ * (2 ^ (k - 1) * (1 + ‖x‖ ^ k)) := by
      gcongr
      simpa using add_pow_le zero_le_one (norm_nonneg x) k
    _ = _ := by ring

private theorem integrable_schwartz_smul_temperate {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedSpace ℝ F] {g : Euclidean d → F}
    (φ : Schwartz d) (hg : g.HasTemperateGrowth) :
    Integrable (fun x => φ x • g x) volume := by
  obtain ⟨k, C, hC, hb⟩ := hg.norm_iteratedFDeriv_le_uniform 0
  apply ((integrable_schwartz_polynomial φ k).const_mul C).mono'
    ((φ.continuous.smul hg.1.continuous).aestronglyMeasurable)
  filter_upwards with x
  have hx := hb 0 le_rfl x
  rw [norm_iteratedFDeriv_zero] at hx
  change ‖φ x • g x‖ ≤ _
  rw [norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

private theorem frequencyJet_integral (φ : Schwartz d)
    {g : Euclidean d × Euclidean d → ℂ} (hg : g.HasTemperateGrowth) (n : ℕ)
    (ξ : Euclidean d) :
    iteratedFDeriv ℝ n (fun y => ∫ x, φ x • g (x, y) ∂volume) ξ =
      ∫ x, φ x • frequencyJet g n (x, ξ) ∂volume := by
  let E := Euclidean d
  let G (n : ℕ) (y : E) : JetComponent d n :=
    ∫ x, φ x • frequencyJet g n (x, y) ∂volume
  have hpair (y : E) : (fun x : E => (x, y)).HasTemperateGrowth := by
    have hpair := (ContinuousLinearMap.inl ℝ E E).hasTemperateGrowth.add
      (Function.HasTemperateGrowth.const (0, y))
    convert hpair using 1
    funext x
    simp [Pi.add_apply]
  have hG (n : ℕ) (y : E) :
      Integrable (fun x => φ x • frequencyJet g n (x, y)) volume :=
    integrable_schwartz_smul_temperate φ ((frequencyJet_temperate hg n).comp (hpair y))
  let A (n : ℕ) : JetComponent d (n + 1) ≃ₗᵢ[ℝ] (Euclidean d →L[ℝ] JetComponent d n) :=
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Euclidean d) ℂ
  have hD (n : ℕ) (y : E) :
      HasFDerivAt (G n)
        (∫ x, A n (φ x • frequencyJet g (n + 1) (x, y)) ∂volume) y := by
    have hmeas : AEStronglyMeasurable (fun x => A n (φ x • frequencyJet g (n + 1) (x, y))) volume :=
      (A n).continuous.comp_aestronglyMeasurable (hG (n + 1) y).aestronglyMeasurable
    obtain ⟨k, C, hC, hb⟩ := (frequencyJet_temperate hg (n + 1)).norm_iteratedFDeriv_le_uniform 0
    let c : ℝ := C * (2 + ‖y‖) ^ k
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℝ) (E := JetComponent d n) (H := Euclidean d) (s := Metric.ball y 1)
      (F := fun t x => φ x • frequencyJet g n (x, t))
      (F' := fun t x => A n (φ x • frequencyJet g (n + 1) (x, t)))
      (bound := fun x => c * (‖φ x‖ * (1 + ‖x‖) ^ k))
      (Metric.ball_mem_nhds y zero_lt_one) (Filter.Eventually.of_forall fun t => (hG n t).1)
      (hG n y) hmeas
      ?_ ((integrable_schwartz_polynomial φ k).const_mul c) ?_
    · filter_upwards with x t ht
      have hbt := hb 0 le_rfl (x, t)
      rw [norm_iteratedFDeriv_zero] at hbt
      have hnt : ‖t‖ ≤ ‖y‖ + 1 := by
        have hlt := Metric.mem_ball.mp ht
        rw [dist_eq_norm] at hlt
        have htri : ‖t‖ ≤ ‖t - y‖ + ‖y‖ := by
          simpa only [sub_add_cancel] using norm_add_le (t - y) y
        linarith
      have hp : 1 + ‖(x, t)‖ ≤ (2 + ‖y‖) * (1 + ‖x‖) := by
        change 1 + max ‖x‖ ‖t‖ ≤ _
        have hm : max ‖x‖ ‖t‖ ≤ ‖x‖ + (‖y‖ + 1) :=
          max_le (le_add_of_nonneg_right (by positivity))
            (hnt.trans (le_add_of_nonneg_left (norm_nonneg _)))
        have hmul : ‖x‖ ≤ (2 + ‖y‖) * ‖x‖ :=
          le_mul_of_one_le_left (norm_nonneg x) (by linarith [norm_nonneg y])
        calc
          1 + max ‖x‖ ‖t‖ ≤ (2 + ‖y‖) + ‖x‖ := by linarith
          _ ≤ (2 + ‖y‖) + (2 + ‖y‖) * ‖x‖ := add_le_add_right hmul _
          _ = _ := by ring
      rw [LinearIsometryEquiv.norm_map, norm_smul]
      calc
        _ ≤ ‖φ x‖ * (C * (1 + ‖(x, t)‖) ^ k) :=
          mul_le_mul_of_nonneg_left hbt (norm_nonneg _)
        _ ≤ ‖φ x‖ * (C * ((2 + ‖y‖) * (1 + ‖x‖)) ^ k) := by gcongr
        _ = _ := by rw [mul_pow]; dsimp [c]; ring
    · filter_upwards with x t ht
      have hc : ContDiff ℝ ∞ (fun z => g (x, z)) := hg.1.comp (contDiff_const.prodMk contDiff_id)
      have hd := (hc.differentiable_iteratedFDeriv
        (show (n : WithTop ℕ∞) < ↑(⊤ : ℕ∞) by exact_mod_cast ENat.natCast_lt_top n) t).hasFDerivAt
      rw [fderiv_iteratedFDeriv] at hd
      exact hd.const_smul (φ x)
  have hmain : iteratedFDeriv ℝ n (fun y => ∫ x, φ x • g (x, y) ∂volume) = G n := by
    induction n with
    | zero =>
      funext y
      let B := (continuousMultilinearCurryFin0 ℝ E ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      rw [iteratedFDeriv_zero_eq_comp]
      have hi : Integrable (fun x => φ x • g (x, y)) volume :=
        integrable_schwartz_smul_temperate φ (hg.comp (hpair y))
      exact (B.integral_comp_comm hi).symm
    | succ n ih =>
      funext y
      rw [iteratedFDeriv_succ_eq_comp_left, ih, Function.comp_apply, (hD n y).fderiv]
      let B : JetComponent d (n + 1) →L[ℝ] Euclidean d →L[ℝ] JetComponent d n :=
        (A n).toContinuousLinearEquiv.toContinuousLinearMap
      have he := ContinuousLinearMap.integral_comp_comm
        (𝕜 := ℝ) (Fₗ := Euclidean d →L[ℝ] JetComponent d n) B (hG (n + 1) y)
      change (∫ x, A n (φ x • frequencyJet g (n + 1) (x, y)) ∂volume) = A n (G (n + 1) y) at he
      rw [he]
      exact (A n).symm_apply_apply _
  exact congrFun hmain ξ

end IntegratingFrequencyJets

private theorem dyadic_transpose_test_apply (χ : DyadicCutoff d) (j : ℕ) (φ : Schwartz d)
    (ξ : Euclidean d) :
    SchwartzMap.smulLeftCLM ℂ (fun y => (dyadicSymbol χ j y : ℂ))
      ((schwartzFourier d).symm φ) ξ =
      ∫ x, φ x • dyadicFamily χ j (x, ξ) ∂volume := by
  rw [Tempered.schwartzMultiply_apply (dyadicSymbol_temperate χ j),
    schwartzFourierInv_apply, integralFourierInv_apply, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hcomm : dot ξ x = dot x ξ := real_inner_comm _ _
  rw [hcomm]
  simp only [dyadicFamily, smul_eq_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise representative of a dyadic piece induces the distributional multiplier. -/
theorem regularFunction_dyadicPieceFun (χ : DyadicCutoff d) (j : ℕ)
    (f : Tempered.Distribution d) (h : (dyadicPieceFun χ j f).HasTemperateGrowth) :
    Tempered.regularFunction h = dyadicPiece χ j f := by
  apply (Tempered.regularFunction_eq_iff h _).2
  intro φ
  obtain ⟨R, hR, hK⟩ := dyadicSymbol_has_bounded_support χ j
  let K := Metric.closedBall (0 : Euclidean d) R
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hnorm (y : Euclidean d) (hy : y ∈ K) : ‖y‖ ≤ R := by
    simpa [K] using hy
  let T := Tempered.fourier d f
  obtain ⟨N, L, hL⟩ := factor_through_compactJet Metric.isClosed_closedBall hR hnorm T
  let : ContinuousENorm (CompactJet K N) :=
    { toENorm := ⟨fun z => (‖z‖₊ : ℝ≥0∞)⟩
      continuous_enorm := ENNReal.continuous_coe.comp continuous_nnnorm }
  let J := compactJetMap K N
  let θ := SchwartzMap.smulLeftCLM ℂ (fun y => (dyadicSymbol χ j y : ℂ))
    ((schwartzFourier d).symm φ)
  have hθ (y : Euclidean d) (hy : y ∉ K) : θ y = 0 := by
    have hz : dyadicSymbol χ j y = 0 :=
      Function.notMem_support.mp (fun h => hy (hK (subset_closure h)))
    rw [show θ y = (dyadicSymbol χ j y : ℂ) * (schwartzFourier d).symm φ y from
      Tempered.schwartzMultiply_apply (dyadicSymbol_temperate χ j) _ _, hz, Complex.ofReal_zero, zero_mul]
  have hs (x : Euclidean d) : L (J (dyadicTest χ j x)) = T (dyadicTest χ j x) :=
    hL ⟨dyadicTest χ j x, dyadicTest_mem_supportedSchwartz χ j hK x⟩
  have hi : Integrable (fun x : Euclidean d => φ x • J (dyadicTest χ j x)) volume :=
    integrable_schwartz_smul_temperate (F := CompactJet K N) φ (compactJet_dyadicTest N χ j)
  have hjet : (∫ x, φ x • J (dyadicTest χ j x) ∂volume) = J θ := by
    funext i
    ext y : 1
    let P : CompactJet K N →L[ℂ] JetComponent d i.val := (ContinuousMap.evalCLM ℂ y).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun i : Fin (N + 1) => C(K, JetComponent d i.val)) i)
    change P (∫ x, φ x • J (dyadicTest χ j x) ∂volume) = P (J θ)
    have hinter := ContinuousLinearMap.integral_comp_comm
      (𝕜 := ℂ) (E := CompactJet K N) (Fₗ := JetComponent d i.val) P hi
    rw [← hinter]
    have hP (x : Euclidean d) : P (φ x • J (dyadicTest χ j x)) =
        φ x • frequencyJet (dyadicFamily χ j) i.val (x, y) := by
      rw [map_smul]
      change φ x • iteratedFDeriv ℝ i.val (dyadicTest χ j x) y =
        φ x • iteratedFDeriv ℝ i.val (fun z => dyadicFamily χ j (x, z)) y
      rw [show (dyadicTest χ j x : Euclidean d → ℂ) = (fun z => dyadicFamily χ j (x, z))
        from funext (dyadicTest_apply χ j x)]
    simp_rw [hP]
    rw [← frequencyJet_integral φ (dyadicFamily_temperate χ j) i.val y]
    change _ = iteratedFDeriv ℝ i.val (θ : Euclidean d → ℂ) y
    rw [show (θ : Euclidean d → ℂ) = (fun ξ => ∫ x, φ x • dyadicFamily χ j (x, ξ) ∂volume)
      from funext (dyadic_transpose_test_apply χ j φ)]
  rw [dyadicPiece_apply, Tempered.fourierInv_apply, Tempered.multiply_apply]
  change (∫ x, φ x * T (dyadicTest χ j x) ∂volume) = T θ
  calc
    _ = ∫ x, L (φ x • J (dyadicTest χ j x)) ∂volume := by
      simp only [map_smul, hs, smul_eq_mul]
    _ = L (∫ x, φ x • J (dyadicTest χ j x) ∂volume) :=
      ContinuousLinearMap.integral_comp_comm (𝕜 := ℂ) (E := CompactJet K N) (Fₗ := ℂ) L hi
    _ = T θ := by rw [hjet]; exact hL ⟨θ, hθ⟩

end

end AN06.FunctionSpaces
