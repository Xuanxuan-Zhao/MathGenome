import MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.CurvedPhaseData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.GradientShells
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The gradient-shell and outer-cutoff estimates for AN-06, Lemma 5.4.

The integration by parts is carried out in globally smooth representatives that agree
with the given phase near the compact support. The multiplier field is regularized where
the cutoff amplitude vanishes. Each divergence costs two powers of the reciprocal scale
and preserves the support of the amplitude.
-/

open MeasureTheory Set InnerProductSpace Function
open scoped ContDiff Topology Gradient

namespace AN06.Oscillation

noncomputable section

open AN06.Fourier

variable {d : ℕ}

private theorem extend_smooth_phase {U K : Set (Euclidean d)} {φ : Euclidean d → ℝ}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ ∞ φ U) :
    ∃ Φ : Euclidean d → ℝ, ContDiff ℝ ∞ Φ ∧ ∀ x ∈ K, Φ =ᶠ[𝓝 x] φ := by
  obtain ⟨W, hW, hKW, hWU⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨S, hS, hWS, hSU⟩ := normal_exists_closure_subset isClosed_closure hU hWU
  obtain ⟨χ, hχ, _, hs, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hS isClosed_closure hWS
  refine ⟨fun x => χ x * φ x, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul ((hφ x hx).contDiffAt (hU.mem_nhds hx))
    · have hx' : x ∉ tsupport χ := fun hx' => hx (hSU (by simpa [tsupport, hs] using hx'))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx'] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · intro x hx
    filter_upwards [hW.mem_nhds (hKW hx)] with y hy
    rw [(hχone y).mp (subset_closure hy), one_mul]

private def oscExp (P : Euclidean d → ℝ) (lam : ℝ) (x : Euclidean d) : ℂ :=
  Complex.exp ((lam * P x : ℝ) * Complex.I)

private theorem oscExp_smooth {P : Euclidean d → ℝ} (hP : ContDiff ℝ ∞ P) (lam : ℝ) :
    ContDiff ℝ ∞ (oscExp P lam) := by
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hP)).mul contDiff_const).cexp

private theorem fderiv_oscExp {P : Euclidean d → ℝ} {x : Euclidean d}
    (hP : DifferentiableAt ℝ P x) (lam : ℝ) (w : Euclidean d) :
    fderiv ℝ (oscExp P lam) x w =
      (lam * Complex.I) * oscExp P lam x * (fderiv ℝ P x w : ℂ) := by
  have h₁ := hP.hasFDerivAt.const_mul lam
  have h₂ := (Complex.ofRealCLM.hasFDerivAt (x := lam * P x)).comp x h₁
  have h₃ := (h₂.mul_const Complex.I).cexp
  change (fderiv ℝ (fun y => Complex.exp ((Complex.ofRealCLM ∘ fun z => lam * P z) y * Complex.I)) x) w = _
  rw [h₃.fderiv]
  simp [oscExp]
  ring

private def coordinate (i : Fin d) : Euclidean d →L[ℝ] ℝ :=
  toDual ℝ (Euclidean d) (coordinateBasis d i)

private def divProduct (V : Euclidean d → Euclidean d) (b : Euclidean d → ℂ) :
    Euclidean d → ℂ := fun x =>
  ∑ i : Fin d, fderiv ℝ (fun y => coordinate i (V y) • b y) x (coordinateBasis d i)

private theorem smooth_divProduct {V : Euclidean d → Euclidean d} {b : Euclidean d → ℂ}
    (hV : ContDiff ℝ ∞ V) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (divProduct V b) := by
  unfold divProduct
  apply ContDiff.sum
  intro i hi
  have h : ContDiff ℝ ∞ (fun y => coordinate i (V y) • b y) :=
    ((coordinate i).contDiff.comp hV).smul hb
  exact ((ContinuousLinearMap.apply ℝ ℂ (coordinateBasis d i)).contDiff.comp
    (h.fderiv_right (by simp)))

private theorem tsupport_directional_subset (f : Euclidean d → ℂ) (w : Euclidean d) :
    tsupport (fun x => fderiv ℝ f x w) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hxt
  apply hx
  change fderiv ℝ f x w = 0
  rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ f)
    (fun hy => hxt (tsupport_fderiv_subset ℝ hy))]
  rfl

private theorem tsupport_divProduct_subset (V : Euclidean d → Euclidean d)
    (b : Euclidean d → ℂ) : tsupport (divProduct V b) ⊆ tsupport b := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  contrapose! hx
  rw [notMem_support, divProduct]
  apply Finset.sum_eq_zero
  intro i _
  exact image_eq_zero_of_notMem_tsupport (f := fun y =>
    fderiv ℝ (fun z => coordinate i (V z) • b z) y (coordinateBasis d i))
      (fun hi => hx (tsupport_smul_subset_right _ _
        (tsupport_directional_subset _ _ hi)))

private theorem integral_directional_eq_zero {h : Euclidean d → ℂ}
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (w : Euclidean d) :
    ∫ x, fderiv ℝ h x w ∂volume = 0 := by
  have hd : Continuous (fun x => fderiv ℝ h x w) :=
    (ContinuousLinearMap.apply ℝ ℂ w).continuous.comp (hh.continuous_fderiv (by simp))
  have hdc : HasCompactSupport (fun x => fderiv ℝ h x w) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_directional_subset h w)
  have hzero : ∫ x, (fderiv ℝ (fun _ : Euclidean d => (1 : ℂ)) x w * h x) ∂volume = 0 := by
    simp
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : Euclidean d => (1 : ℂ)) (g := h) (v := w) (μ := volume)
    (by simp) (by simpa only [one_mul] using hd.integrable_of_hasCompactSupport hdc)
    (by simpa only [one_mul] using hh.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hh.differentiable (by simp) x)
  simpa only [one_mul, hzero, neg_zero] using h

private theorem norm_integral_oscExp_divProduct {P : Euclidean d → ℝ}
    {V : Euclidean d → Euclidean d} {b : Euclidean d → ℂ}
    (hP : ContDiff ℝ ∞ P) (hV : ContDiff ℝ ∞ V) (hb : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport b) (hpair : ∀ x ∈ tsupport b, fderiv ℝ P x (V x) = 1)
    {lam : ℝ} (hlam : lam ≠ 0) :
    ‖∫ x, oscExp P lam x * b x ∂volume‖ =
      |lam|⁻¹ * ‖∫ x, oscExp P lam x * divProduct V b x ∂volume‖ := by
  let e := oscExp P lam
  let z : ℂ := (lam : ℂ) * Complex.I
  let g (i : Fin d) (x : Euclidean d) : ℂ := coordinate i (V x) • b x
  have he := oscExp_smooth hP lam
  have hg (i : Fin d) : ContDiff ℝ ∞ (g i) :=
    ((coordinate i).contDiff.comp hV).smul hb
  have hgc (i : Fin d) : HasCompactSupport (g i) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
  have hzero (i : Fin d) : ∫ x, fderiv ℝ (fun y => e y * g i y) x (coordinateBasis d i)
      ∂volume = 0 :=
    integral_directional_eq_zero (he.mul (hg i))
      ((hgc i).of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_right)) _
  have hint (i : Fin d) : Integrable (fun x =>
      fderiv ℝ (fun y => e y * g i y) x (coordinateBasis d i)) volume := by
    have hdiff := he.mul (hg i)
    have hcont := (ContinuousLinearMap.apply ℝ ℂ (coordinateBasis d i)).continuous.comp
      (hdiff.continuous_fderiv (by simp))
    exact hcont.integrable_of_hasCompactSupport
      ((hgc i).of_isClosed_subset (isClosed_tsupport _)
        ((tsupport_directional_subset _ _).trans tsupport_mul_subset_right))
  have hsum : ∫ x, (∑ i : Fin d, fderiv ℝ (fun y => e y * g i y) x
      (coordinateBasis d i)) ∂volume = 0 := by
    rw [integral_finsetSum _ (fun i _ => hint i)]
    simp [hzero]
  have hpoint (x : Euclidean d) :
      (∑ i : Fin d, fderiv ℝ (fun y => e y * g i y) x (coordinateBasis d i)) =
        z * (e x * b x) + e x * divProduct V b x := by
    have hprod (i : Fin d) : fderiv ℝ (fun y => e y * g i y) x (coordinateBasis d i) =
        e x * fderiv ℝ (g i) x (coordinateBasis d i) +
        g i x * fderiv ℝ e x (coordinateBasis d i) := by
      rw [fderiv_fun_mul (he.differentiable (by simp) x) ((hg i).differentiable (by simp) x)]
      rfl
    simp_rw [hprod]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change e x * divProduct V b x + _ = _
    rw [add_comm]
    congr 1
    have hrepr : (∑ i : Fin d, coordinate i (V x) • coordinateBasis d i) = V x := by
      exact (coordinateBasis d).sum_repr' (V x)
    have hlinear : (∑ i : Fin d, coordinate i (V x) * fderiv ℝ P x (coordinateBasis d i)) =
        fderiv ℝ P x (V x) := by
      conv_rhs => rw [← hrepr]
      simp [map_sum, smul_eq_mul]
    have hcalc : (∑ i : Fin d, g i x * fderiv ℝ e x (coordinateBasis d i)) =
        z * (e x * b x) * (fderiv ℝ P x (V x) : ℂ) := by
      rw [← hlinear, Complex.ofReal_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [fderiv_oscExp (hP.differentiable (by simp) x)]
      simp only [g, Complex.real_smul, Complex.ofReal_mul, z, e]
      ring
    rw [hcalc]
    by_cases hx : x ∈ tsupport b
    · simp [hpair x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp_rw [hpoint] at hsum
  have hib : Integrable (fun x => e x * b x) volume :=
    (he.mul hb).continuous.integrable_of_hasCompactSupport
      (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_right))
  have hid : Integrable (fun x => e x * divProduct V b x) volume :=
    (he.mul (smooth_divProduct hV hb)).continuous.integrable_of_hasCompactSupport
      (hc.of_isClosed_subset (isClosed_tsupport _)
        ((tsupport_mul_subset_right).trans (tsupport_divProduct_subset V b)))
  rw [integral_add (hib.const_mul z) hid, integral_const_mul] at hsum
  have hz : z * (∫ x, e x * b x ∂volume) = -(∫ x, e x * divProduct V b x ∂volume) :=
    eq_neg_of_add_eq_zero_left hsum
  have hnorm := congrArg norm hz
  rw [norm_mul, norm_neg, show ‖z‖ = |lam| by simp [z, Real.norm_eq_abs]] at hnorm
  rw [← hnorm, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hlam), one_mul]

section DerivativeBounds

variable {ι F G W : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {K : Set (Euclidean d)} {s : ι → ℝ}

/-- A derivative of order `n` costs `n` powers of the reciprocal scale, in addition
to the powers already required for the undifferentiated function. -/
private def DerivativeBounds (K : Set (Euclidean d)) (s : ι → ℝ)
    (f : ι → Euclidean d → F) (k : ℕ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p x, x ∈ K →
    ‖iteratedFDeriv ℝ n (f p) x‖ ≤ C * s p ^ (n + k)

private theorem compact_derivatives {f : Euclidean d → F} (hf : ContDiff ℝ ∞ f)
    (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  have hh := (hf.continuous_iteratedFDeriv (m := n) (by simp)).norm
  obtain ⟨C, hC⟩ := bddAbove_def.mp (hK.bddAbove_image hh.continuousOn)
  exact ⟨max C 0, le_max_right _ _, fun x hx =>
    (hC _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩

private theorem constant_family_bounds {f : Euclidean d → F} (hf : ContDiff ℝ ∞ f)
    (hK : IsCompact K) (hs : ∀ p, 1 ≤ s p) :
    DerivativeBounds K s (fun _ => f) 0 := by
  intro n
  obtain ⟨C, hC, hb⟩ := compact_derivatives hf hK n
  refine ⟨C, hC, fun p x hx => (hb x hx).trans ?_⟩
  simpa only [Nat.add_zero, mul_one] using
    (mul_le_mul_of_nonneg_left (one_le_pow₀ (hs p) (n := n)) hC)

private theorem linear_bounds {f : ι → Euclidean d → F} {k : ℕ}
    (h : DerivativeBounds K s f k) (hf : ∀ p, ContDiff ℝ ∞ (f p)) (L : F →L[ℝ] G) :
    DerivativeBounds K s (fun p => L ∘ f p) k := by
  intro n
  obtain ⟨C, hC, hb⟩ := h n
  refine ⟨‖L‖ * C, by positivity, fun p x hx => ?_⟩
  apply (L.norm_iteratedFDeriv_comp_left (hf p).contDiffAt (by simp)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb p x hx) (norm_nonneg _)

private theorem bilinear_bounds {f : ι → Euclidean d → F} {g : ι → Euclidean d → G}
    {k l : ℕ} (hs : ∀ p, 1 ≤ s p)
    (hf : ∀ p, ContDiff ℝ ∞ (f p)) (hg : ∀ p, ContDiff ℝ ∞ (g p))
    (h : DerivativeBounds K s f k) (h' : DerivativeBounds K s g l)
    (B : F →L[ℝ] G →L[ℝ] W) :
    DerivativeBounds K s (fun p x => B (f p x) (g p x)) (k + l) := by
  choose C hC using h
  choose D hD using h'
  intro n
  let A (i : ℕ) : ℝ := n.choose i * C i * D (n - i)
  have hA (i : ℕ) : 0 ≤ A i := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i).1) (hD (n - i)).1
  refine ⟨‖B‖ * ∑ i ∈ Finset.range (n + 1), A i,
    mul_nonneg (norm_nonneg B) (Finset.sum_nonneg fun i _ => hA i), fun p x hx => ?_⟩
  apply (B.norm_iteratedFDeriv_le_of_bilinear (hf p) (hg p) x (by simp)).trans
  rw [mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
  apply Finset.sum_le_sum
  intro i hi
  have hexp : i + k + (n - i + l) = n + (k + l) := by
    have hi' := Finset.mem_range.mp hi
    omega
  have hsp : 0 ≤ s p := le_trans zero_le_one (hs p)
  calc
    _ ≤ n.choose i * (C i * s p ^ (i + k)) * (D (n - i) * s p ^ (n - i + l)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left ((hC i).2 p x hx) (Nat.cast_nonneg _))
        ((hD (n - i)).2 p x hx) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC i).1 (pow_nonneg hsp _)))
    _ = A i * s p ^ (n + (k + l)) := by
      rw [← hexp, pow_add]
      unfold A
      ring

private theorem directional_bounds {f : ι → Euclidean d → F} {k : ℕ}
    (hf : ∀ p, ContDiff ℝ ∞ (f p)) (h : DerivativeBounds K s f k) (w : Euclidean d) :
    DerivativeBounds K s (fun p x => fderiv ℝ (f p) x w) (k + 1) := by
  intro n
  obtain ⟨C, hC, hb⟩ := h (n + 1)
  refine ⟨‖w‖ * C, by positivity, fun p x hx => ?_⟩
  have hd : ContDiff ℝ ∞ (fderiv ℝ (f p)) := (hf p).fderiv_right (by simp)
  apply (norm_iteratedFDeriv_clm_apply_const (c := w) hd.contDiffAt (by simp)).trans
  rw [norm_iteratedFDeriv_fderiv, mul_assoc]
  rw [show n + (k + 1) = n + 1 + k by omega]
  exact mul_le_mul_of_nonneg_left (hb p x hx) (norm_nonneg _)

private theorem sum_bounds {J : Type*} [Fintype J] {f : J → ι → Euclidean d → F}
    {k : ℕ} (hf : ∀ i p, ContDiff ℝ ∞ (f i p))
    (hb : ∀ i, DerivativeBounds K s (f i) k) :
    DerivativeBounds K s (fun p x => ∑ i, f i p x) k := by
  intro n
  choose C hC using fun i => hb i n
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => (hC i).1, fun p x hx => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((hf i p).of_le (by simp)).contDiffAt)]
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hC i).2 p x hx)

private theorem divProduct_bounds {V : ι → Euclidean d → Euclidean d}
    {b : ι → Euclidean d → ℂ} {k : ℕ} (hs : ∀ p, 1 ≤ s p)
    (hV : ∀ p, ContDiff ℝ ∞ (V p)) (hb : ∀ p, ContDiff ℝ ∞ (b p))
    (hVb : DerivativeBounds K s V 1) (hbb : DerivativeBounds K s b k) :
    DerivativeBounds K s (fun p => divProduct (V p) (b p)) (k + 2) := by
  have hsm (i : Fin d) (p : ι) :
      ContDiff ℝ ∞ (fun x => coordinate i (V p x) • b p x) :=
    ((coordinate i).contDiff.comp (hV p)).smul (hb p)
  have hfb (i : Fin d) : DerivativeBounds K s
      (fun p x => coordinate i (V p x) • b p x) (1 + k) :=
    bilinear_bounds hs (fun p => (coordinate i).contDiff.comp (hV p)) hb
      (linear_bounds hVb hV (coordinate i)) hbb (ContinuousLinearMap.lsmul ℝ ℝ)
  rw [show k + 2 = 1 + k + 1 by omega]
  apply sum_bounds
  · intro i p
    exact (ContinuousLinearMap.apply ℝ ℂ (coordinateBasis d i)).contDiff.comp
      ((hsm i p).fderiv_right (by simp))
  · exact fun i => directional_bounds (hsm i) (hfb i) (coordinateBasis d i)

end DerivativeBounds

private def inverseGradient (x : Euclidean d) : Euclidean d := (‖x‖ ^ 2)⁻¹ • x

private theorem inverseGradient_scale (x : Euclidean d) (hx : x ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    inverseGradient (c • x) = c⁻¹ • inverseGradient x := by
  unfold inverseGradient
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, smul_smul]
  congr 1
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp

private def regularizedInverse (ψ : Euclidean d → ℝ) (x : Euclidean d) : Euclidean d :=
  (1 - ψ ((2 : ℝ) • x)) • inverseGradient x

private theorem regularizedInverse_eq {ψ : Euclidean d → ℝ}
    (hψ : Specs.AN06.Oscillation.IsGradientCutoff ψ) {x : Euclidean d} (hx : 1 ≤ ‖x‖) :
    regularizedInverse ψ x = inverseGradient x := by
  unfold regularizedInverse
  have hnorm : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by norm_num [norm_smul]
  rw [hψ.2.2 _ (by rw [hnorm]; linarith), sub_zero, one_smul]

private theorem smooth_regularizedInverse {ψ : Euclidean d → ℝ}
    (hψ : Specs.AN06.Oscillation.IsGradientCutoff ψ) :
    ContDiff ℝ ∞ (regularizedInverse ψ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have H : ∀ᶠ y : Euclidean d in 𝓝 (0 : Euclidean d), ‖(2 : ℝ) • y‖ < 1 := by
      apply (isOpen_lt (continuous_norm.comp (continuous_id.const_smul (2 : ℝ)))
        continuous_const).mem_nhds
      simp
    refine (contDiffAt_const (c := (0 : Euclidean d))).congr_of_eventuallyEq ?_
    filter_upwards [H] with y hy
    simp [regularizedInverse, hψ.2.1 _ hy.le]
  · have hcut : ContDiff ℝ ∞ (fun y : Euclidean d => (1 : ℝ) - ψ ((2 : ℝ) • y)) :=
      contDiff_const.sub (hψ.1.comp (contDiff_id.const_smul (2 : ℝ)))
    have hinv : ContDiffAt ℝ ∞ (fun y : Euclidean d => (‖y‖ ^ 2)⁻¹) x :=
      (contDiff_norm_sq ℝ).contDiffAt.inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
    exact hcut.contDiffAt.smul (hinv.smul contDiffAt_id)

private def BoundedDerivatives {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Euclidean d → F) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C

private theorem bounded_regularizedInverse {ψ : Euclidean d → ℝ}
    (hψ : Specs.AN06.Oscillation.IsGradientCutoff ψ) : BoundedDerivatives (regularizedInverse ψ) := by
  let H := regularizedInverse ψ
  have hH : ContDiff ℝ ∞ H := smooth_regularizedInverse hψ
  intro n
  obtain ⟨C, hC, hbound⟩ := compact_derivatives hH (isCompact_closedBall 0 2) n
  refine ⟨C, hC, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 2
  · exact hbound x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
  · have hx' : 2 < ‖x‖ := lt_of_not_ge hx
    let c : ℝ := ‖x‖ / 2
    have hc : 1 ≤ c := by dsimp [c]; linarith
    have hc' : 0 < c := zero_lt_one.trans_le hc
    let y := c⁻¹ • x
    have hcy : c • y = x := by simp [y, smul_smul, hc'.ne']
    have hyn : ‖y‖ = 2 := by
      have hn : ‖x‖ ≠ 0 := by linarith
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc'.le)]
      dsimp [c]
      field_simp
    have hnear₁ : ∀ᶠ w : Euclidean d in 𝓝 y, 1 < ‖w‖ :=
      (isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_norm).mem_nhds
        (show 1 < ‖y‖ by norm_num [hyn])
    have hnear₂ : ∀ᶠ w : Euclidean d in 𝓝 y, 1 < ‖c • w‖ :=
      (isOpen_lt (continuous_const (y := (1 : ℝ)))
        (continuous_norm.comp (continuous_id.const_smul c))).mem_nhds
        (show 1 < ‖c • y‖ by rw [hcy]; linarith)
    have heq : (fun w => H (c • w)) =ᶠ[𝓝 y] fun w => c⁻¹ • H w := by
      filter_upwards [hnear₁, hnear₂] with w hw hw'
      change regularizedInverse ψ (c • w) = c⁻¹ • regularizedInverse ψ w
      rw [regularizedInverse_eq hψ hw'.le, regularizedInverse_eq hψ hw.le,
        inverseGradient_scale w (by intro he; norm_num [he] at hw) hc']
    have hder := (heq.iteratedFDeriv ℝ n).eq_of_nhds
    rw [iteratedFDeriv_comp_const_smul c (hH.of_le (by simp)),
      iteratedFDeriv_const_smul_apply' ((hH.of_le (by simp)).contDiffAt)] at hder
    simp only [hcy] at hder
    have hnorm := congrArg norm hder
    simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg hc'.le n),
      Real.norm_of_nonneg (inv_nonneg.mpr hc'.le)] at hnorm
    calc
      ‖iteratedFDeriv ℝ n H x‖ ≤ c ^ n * ‖iteratedFDeriv ℝ n H x‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hc)
      _ = c⁻¹ * ‖iteratedFDeriv ℝ n H y‖ := hnorm
      _ ≤ ‖iteratedFDeriv ℝ n H y‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hc)
      _ ≤ C := hbound y (by simp [Metric.mem_closedBall, dist_zero_right, hyn])

private theorem bounded_derivatives_of_constant_outside {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Euclidean d → F}
    (hf : ContDiff ℝ ∞ f) (R : ℝ) (b : F) (heq : ∀ x, R < ‖x‖ → f x = b) :
    BoundedDerivatives f := by
  intro n
  obtain ⟨C, hC, hb⟩ := compact_derivatives hf (isCompact_closedBall 0 R) n
  refine ⟨max C ‖b‖, hC.trans (le_max_left _ _), fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · exact (hb x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans
      (le_max_left _ _)
  · have hlocal : f =ᶠ[𝓝 x] fun _ => b := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hx)]
        with y hy
      exact heq y hy
    rw [(hlocal.iteratedFDeriv ℝ n).eq_of_nhds]
    obtain rfl | hn := eq_or_ne n 0
    · simpa only [norm_iteratedFDeriv_zero] using le_max_right C ‖b‖
    · rw [iteratedFDeriv_const_of_ne hn]
      simpa only [Pi.zero_apply, norm_zero] using hC.trans (le_max_left C ‖b‖)

private abbrev ScaleParameter (d : ℕ) := Euclidean d × {s : ℝ // 1 ≤ s}

private def scale (p : ScaleParameter d) : ℝ := p.2

private theorem one_le_scale (p : ScaleParameter d) : 1 ≤ scale p := p.2.2

private theorem scale_pos (p : ScaleParameter d) : 0 < scale p :=
  zero_lt_one.trans_le (one_le_scale p)

private def scaledTranslate (g : Euclidean d → Euclidean d) (p : ScaleParameter d)
    (x : Euclidean d) : Euclidean d :=
  scale p • (g x + p.1)

private theorem smooth_scaledTranslate {g : Euclidean d → Euclidean d}
    (hg : ContDiff ℝ ∞ g) (p : ScaleParameter d) : ContDiff ℝ ∞ (scaledTranslate g p) :=
  (hg.add contDiff_const).const_smul _

private theorem scaled_composition_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (Euclidean d)} {f : Euclidean d → F} {g : Euclidean d → Euclidean d}
    (hK : IsCompact K) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfb : BoundedDerivatives f) :
    DerivativeBounds K scale (fun p => f ∘ scaledTranslate g p) 0 := by
  choose B hB using hfb
  choose A hA using compact_derivatives hg hK
  intro n
  let a : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), A i
  let b : ℝ := ∑ i ∈ Finset.range (n + 1), B i
  have ha : 1 ≤ a := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hA i).1)
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => (hB i).1
  refine ⟨(n.factorial : ℝ) * b * a ^ n, by positivity, fun p x hx => ?_⟩
  have has : 1 ≤ a * scale p := one_le_mul_of_one_le_of_one_le ha (one_le_scale p)
  have hfb' (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i f (scaledTranslate g p x)‖ ≤ b :=
    ((hB i).2 _).trans
      (Finset.single_le_sum (fun j _ => (hB j).1) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hgs (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n) :
      ‖iteratedFDeriv ℝ i (scaledTranslate g p) x‖ ≤ (a * scale p) ^ i := by
    have hgi : ContDiff ℝ i g := hg.of_le (by simp)
    have hgt : ContDiff ℝ i (fun y => g y + p.1) := hgi.add contDiff_const
    have hA' : A i ≤ a := by
      apply (Finset.single_le_sum (fun j _ => (hA j).1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'))).trans
      exact le_add_of_nonneg_left zero_le_one
    have hadd : iteratedFDeriv ℝ i (fun y => g y + p.1) x =
        iteratedFDeriv ℝ i g x + iteratedFDeriv ℝ i (fun _ : Euclidean d => p.1) x :=
      iteratedFDeriv_add_apply (f := g) (g := fun _ => p.1) hgi.contDiffAt contDiffAt_const
    unfold scaledTranslate
    rw [iteratedFDeriv_const_smul_apply' hgt.contDiffAt, hadd,
      iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, add_zero,
      norm_smul, Real.norm_of_nonneg (scale_pos p).le]
    apply le_trans _ (le_self_pow₀ has (by omega))
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (((hA i).2 x hx).trans hA') (scale_pos p).le
  apply (norm_iteratedFDeriv_comp_le hf (smooth_scaledTranslate hg p) (by simp) x
    hfb' hgs).trans
  simp only [mul_pow, Nat.add_zero, mul_assoc, le_refl]

private theorem scale_output_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (Euclidean d)} {f : ScaleParameter d → Euclidean d → F} {k : ℕ}
    (hf : ∀ p, ContDiff ℝ ∞ (f p)) (hb : DerivativeBounds K scale f k) :
    DerivativeBounds K scale (fun p x => scale p • f p x) (k + 1) := by
  intro n
  obtain ⟨C, hC, hb'⟩ := hb n
  refine ⟨C, hC, fun p x hx => ?_⟩
  have hfn : ContDiff ℝ n (f p) := (hf p).of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply' hfn.contDiffAt, norm_smul,
    Real.norm_of_nonneg (scale_pos p).le, ← Nat.add_assoc, pow_succ]
  calc
    _ ≤ scale p * (C * scale p ^ (n + k)) :=
      mul_le_mul_of_nonneg_left (hb' p x hx) (scale_pos p).le
    _ = _ := by ring

private theorem smooth_gradient {Φ : Euclidean d → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (∇ Φ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
  exact (toDual ℝ (Euclidean d)).symm.toContinuousLinearEquiv.contDiff.comp hd

private def nonstationaryField (ψ : Euclidean d → ℝ) (Φ : Euclidean d → ℝ)
    (p : ScaleParameter d) (x : Euclidean d) : Euclidean d :=
  scale p • regularizedInverse ψ (scaledTranslate (∇ Φ) p x)

private theorem fderiv_pair_nonstationaryField {ψ Φ : Euclidean d → ℝ}
    (hψ : Specs.AN06.Oscillation.IsGradientCutoff ψ) (hΦ : ContDiff ℝ ∞ Φ)
    (p : ScaleParameter d) {x : Euclidean d} (hx : 1 ≤ ‖scaledTranslate (∇ Φ) p x‖) :
    fderiv ℝ (translatedPhase Φ p.1) x (nonstationaryField ψ Φ p x) = 1 := by
  let g := ∇ Φ x + p.1
  have hg : g ≠ 0 := by
    intro hg'
    change 1 ≤ ‖scale p • g‖ at hx
    norm_num [hg'] at hx
  have hv : nonstationaryField ψ Φ p x = inverseGradient g := by
    unfold nonstationaryField
    rw [regularizedInverse_eq hψ hx]
    change scale p • inverseGradient (scale p • g) = inverseGradient g
    rw [inverseGradient_scale g hg (scale_pos p), smul_smul,
      mul_inv_cancel₀ (scale_pos p).ne', one_smul]
  have hd := (hΦ.differentiable (by simp) x).hasFDerivAt.add
    ((toDual ℝ (Euclidean d) p.1).hasFDerivAt (x := x))
  change HasFDerivAt (translatedPhase Φ p.1)
    (fderiv ℝ Φ x + toDual ℝ (Euclidean d) p.1) x at hd
  rw [hd.fderiv, hv, ← toDual_gradient, ← map_add]
  change inner ℝ g (inverseGradient g) = 1
  rw [inverseGradient, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hg))]

private def repeatDiv (V : Euclidean d → Euclidean d) (b : Euclidean d → ℂ) :
    ℕ → Euclidean d → ℂ
  | 0 => b
  | n + 1 => divProduct V (repeatDiv V b n)

private theorem smooth_repeatDiv {V : Euclidean d → Euclidean d} {b : Euclidean d → ℂ}
    (hV : ContDiff ℝ ∞ V) (hb : ContDiff ℝ ∞ b) (n : ℕ) :
    ContDiff ℝ ∞ (repeatDiv V b n) := by
  induction n with
  | zero => exact hb
  | succ n ih => exact smooth_divProduct hV ih

private theorem tsupport_repeatDiv_subset (V : Euclidean d → Euclidean d)
    (b : Euclidean d → ℂ) (n : ℕ) : tsupport (repeatDiv V b n) ⊆ tsupport b := by
  induction n with
  | zero => rfl
  | succ n ih => exact (tsupport_divProduct_subset V (repeatDiv V b n)).trans ih

private theorem repeatDiv_bounds {ι : Type*} {K : Set (Euclidean d)} {s : ι → ℝ}
    {V : ι → Euclidean d → Euclidean d} {b : ι → Euclidean d → ℂ}
    (hs : ∀ p, 1 ≤ s p) (hV : ∀ p, ContDiff ℝ ∞ (V p)) (hb : ∀ p, ContDiff ℝ ∞ (b p))
    (hVb : DerivativeBounds K s V 1) (hbb : DerivativeBounds K s b 0) (N : ℕ) :
    DerivativeBounds K s (fun p => repeatDiv (V p) (b p) N) (2 * N) := by
  induction N with
  | zero => exact hbb
  | succ N ih =>
    rw [Nat.mul_succ]
    exact divProduct_bounds hs hV (fun p => smooth_repeatDiv (hV p) (hb p) N) hVb ih

private theorem norm_integral_repeatDiv {P : Euclidean d → ℝ}
    {V : Euclidean d → Euclidean d} {b : Euclidean d → ℂ}
    (hP : ContDiff ℝ ∞ P) (hV : ContDiff ℝ ∞ V) (hb : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport b) (hpair : ∀ x ∈ tsupport b, fderiv ℝ P x (V x) = 1)
    {lam : ℝ} (hlam : lam ≠ 0) (N : ℕ) :
    ‖∫ x, oscExp P lam x * b x ∂volume‖ =
      |lam|⁻¹ ^ N * ‖∫ x, oscExp P lam x * repeatDiv V b N x ∂volume‖ := by
  induction N with
  | zero => simp [repeatDiv]
  | succ N ih =>
    have hsub := tsupport_repeatDiv_subset V b N
    have h := norm_integral_oscExp_divProduct hP hV (smooth_repeatDiv hV hb N)
      (hc.of_isClosed_subset (isClosed_tsupport _) hsub)
      (fun x hx => hpair x (hsub hx)) hlam
    rw [ih, h, pow_succ, mul_assoc]
    rfl

private theorem integral_eq_restrict_of_tsupport_subset {f : Euclidean d → ℂ}
    {S : Set (Euclidean d)} (hS : MeasurableSet S) (hf : tsupport f ⊆ S) :
    (∫ x, f x ∂volume) = ∫ x in S, f x ∂volume := by
  rw [← integral_indicator hS]
  congr 1
  funext x
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx, image_eq_zero_of_notMem_tsupport (fun hy => hx (hf hy))]

private def cutoffAmplitude (g : Euclidean d → Euclidean d) (a : Euclidean d → ℂ)
    (κ : Euclidean d → ℝ) (p : ScaleParameter d) (x : Euclidean d) : ℂ :=
  κ (scaledTranslate g p x) • a x

private theorem tsupport_cutoffAmplitude_subset {g : Euclidean d → Euclidean d}
    {a : Euclidean d → ℂ} {κ : Euclidean d → ℝ} (hg : Continuous g)
    {S : Set (Euclidean d)} (hS : IsClosed S) (hκ : ∀ x ∉ S, κ x = 0)
    (p : ScaleParameter d) :
    tsupport (cutoffAmplitude g a κ p) ⊆ tsupport a ∩ scaledTranslate g p ⁻¹' S := by
  have hcont : Continuous (scaledTranslate g p) :=
    (hg.add (continuous_const (y := p.1))).const_smul (scale p)
  apply closure_minimal _ ((isClosed_tsupport _).inter (hS.preimage hcont))
  intro x hx
  refine ⟨tsupport_smul_subset_right _ _ (subset_tsupport _ hx), ?_⟩
  by_contra h
  exact hx (by unfold cutoffAmplitude; rw [hκ _ h, zero_smul])

private theorem global_cutoff_estimate {Φ ψ κ : Euclidean d → ℝ} {a : Euclidean d → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hψ : Specs.AN06.Oscillation.IsGradientCutoff ψ)
    (hκ : ContDiff ℝ ∞ κ) (hκb : BoundedDerivatives κ)
    (hκzero : ∀ y, ‖y‖ < 1 → κ y = 0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ScaleParameter d) (lam : ℝ), lam ≠ 0 →
      let b := cutoffAmplitude (∇ Φ) a κ p
      ‖∫ x, oscExp (translatedPhase Φ p.1) lam x * b x ∂volume‖ ≤
        C * |lam|⁻¹ ^ N * scale p ^ (2 * N) * (volume : Measure (Euclidean d)).real (tsupport b) := by
  let g := ∇ Φ
  let b := cutoffAmplitude g a κ
  let V := nonstationaryField ψ Φ
  have hg := smooth_gradient hΦ
  have hbc (p : ScaleParameter d) : ContDiff ℝ ∞ (b p) :=
    (hκ.comp (smooth_scaledTranslate hg p)).smul ha
  have hVc (p : ScaleParameter d) : ContDiff ℝ ∞ (V p) :=
    ((smooth_regularizedInverse hψ).comp (smooth_scaledTranslate hg p)).const_smul _
  have hbb : DerivativeBounds (tsupport a) scale b 0 :=
    bilinear_bounds one_le_scale (fun p => hκ.comp (smooth_scaledTranslate hg p)) (fun _ => ha)
      (scaled_composition_bounds hac hκ hg hκb)
      (constant_family_bounds ha hac one_le_scale) (ContinuousLinearMap.lsmul ℝ ℝ)
  let F (p : ScaleParameter d) := regularizedInverse ψ ∘ scaledTranslate g p
  have hFc (p : ScaleParameter d) : ContDiff ℝ ∞ (F p) :=
    (smooth_regularizedInverse hψ).comp (smooth_scaledTranslate hg p)
  have hFb : DerivativeBounds (tsupport a) scale F 0 :=
    scaled_composition_bounds hac (smooth_regularizedInverse hψ) hg (bounded_regularizedInverse hψ)
  have hVb : DerivativeBounds (tsupport a) scale V 1 :=
    scale_output_bounds (k := 0) (f := F) hFc hFb
  obtain ⟨C, hC, hbounds⟩ := repeatDiv_bounds one_le_scale hVc hbc hVb hbb N 0
  refine ⟨C, hC, fun p lam hlam => ?_⟩
  have hS : IsClosed {y : Euclidean d | 1 ≤ ‖y‖} := isClosed_le continuous_const continuous_norm
  have hbsub := tsupport_cutoffAmplitude_subset (a := a) hg.continuous hS
    (fun y hy => hκzero y (lt_of_not_ge hy)) p
  have hbcomp : HasCompactSupport (b p) :=
    hac.of_isClosed_subset (isClosed_tsupport _) (hbsub.trans inter_subset_left)
  have hP : ContDiff ℝ ∞ (translatedPhase Φ p.1) := hΦ.add
    (toDual ℝ (Euclidean d) p.1).contDiff
  have hpair (x : Euclidean d) (hx : x ∈ tsupport (b p)) :
      fderiv ℝ (translatedPhase Φ p.1) x (V p x) = 1 :=
    fderiv_pair_nonstationaryField hψ hΦ p (hbsub hx).2
  let e := oscExp (translatedPhase Φ p.1) lam
  let B := repeatDiv (V p) (b p) N
  change ‖∫ x, e x * b p x ∂volume‖ ≤ _ * (volume : Measure (Euclidean d)).real (tsupport (b p))
  rw [norm_integral_repeatDiv hP (hVc p) (hbc p) hbcomp hpair hlam N]
  have hB : tsupport B ⊆ tsupport (b p) := tsupport_repeatDiv_subset (V p) (b p) N
  rw [integral_eq_restrict_of_tsupport_subset (isClosed_tsupport (b p)).measurableSet
    (tsupport_mul_subset_right.trans hB)]
  have hi : ‖∫ x in tsupport (b p), e x * B x ∂volume‖ ≤
      C * scale p ^ (2 * N) * (volume : Measure (Euclidean d)).real (tsupport (b p)) := by
    apply norm_setIntegral_le_of_norm_le_const hbcomp.measure_lt_top
    intro x hx
    have hnorm : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hnorm, one_mul]
    simpa only [norm_iteratedFDeriv_zero, Nat.zero_add] using hbounds p x (hbsub hx).1
  exact (mul_le_mul_of_nonneg_left hi (pow_nonneg (inv_nonneg.mpr (abs_nonneg _)) _)).trans_eq
    (by ring)

private theorem cutoff_estimate {U : Set (Euclidean d)} {φ ψ κ : Euclidean d → ℝ}
    {a : Euclidean d → ℂ} (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (ha : SmoothCompactAmplitude U a) (hψ : Specs.AN06.Oscillation.IsGradientCutoff ψ)
    (hκ : ContDiff ℝ ∞ κ) (hκb : BoundedDerivatives κ) (hκzero : ∀ y, ‖y‖ < 1 → κ y = 0)
    {S : Set (Euclidean d)} (hS : IsClosed S) (hκS : ∀ y ∉ S, κ y = 0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : Euclidean d) (r lam : ℝ), 0 < r → r ≤ 1 → lam ≠ 0 →
        let ζ := fun x => r⁻¹ • translatedGradient U φ v x
        ‖oscillatoryIntegral U φ (fun x => κ (ζ x) • a x) lam v‖ ≤
          C * |lam|⁻¹ ^ N * r⁻¹ ^ (2 * N) *
            (volume : Measure (Euclidean d)).real (tsupport a ∩ ζ ⁻¹' S) := by
  obtain ⟨Φ, hΦ, hloc⟩ := extend_smooth_phase hU (isClosed_tsupport a) ha.2.2 hφ
  have ha' := smoothCompactAmplitude_contDiff hU ha
  obtain ⟨C, hC, hb⟩ := global_cutoff_estimate hΦ ha' ha.2.1 hψ hκ hκb hκzero N
  refine ⟨C, hC, fun v r lam hr hr' hlam => ?_⟩
  let p : ScaleParameter d := (v, ⟨r⁻¹, (one_le_inv₀ hr).2 hr'⟩)
  let ζ := fun x => r⁻¹ • translatedGradient U φ v x
  let b := cutoffAmplitude (∇ Φ) a κ p
  have hscaled (x : Euclidean d) (hx : x ∈ tsupport a) : scaledTranslate (∇ Φ) p x = ζ x := by
    have hdx : fderiv ℝ Φ x = fderiv ℝ φ x := (hloc x hx).fderiv_eq
    have hwithin := fderivWithin_of_mem_nhds (𝕜 := ℝ) (f := φ)
      (hU.mem_nhds (ha.2.2 hx))
    change r⁻¹ • (∇ Φ x + v) = r⁻¹ • (gradientWithin φ U x + v)
    simp only [gradient, gradientWithin, hdx, hwithin]
  have hsub := tsupport_cutoffAmplitude_subset (a := a)
    (smooth_gradient hΦ).continuous hS hκS p
  have hsub' : tsupport b ⊆ tsupport a ∩ ζ ⁻¹' S := by
    intro x hx
    obtain ⟨hxK, hxS⟩ := hsub hx
    refine ⟨hxK, ?_⟩
    change ζ x ∈ S
    rw [← hscaled x hxK]
    exact hxS
  have hsum : oscillatoryIntegral U φ (fun x => κ (ζ x) • a x) lam v =
      ∫ x, oscExp (translatedPhase Φ p.1) lam x * b x ∂volume := by
    rw [integral_eq_restrict_of_tsupport_subset hU.measurableSet
      (tsupport_mul_subset_right.trans (hsub'.trans (inter_subset_left.trans ha.2.2)))]
    apply integral_congr_ae
    filter_upwards with x
    change oscExp (translatedPhase φ v) lam x * (κ (ζ x) • a x) =
      oscExp (translatedPhase Φ p.1) lam x * b x
    by_cases hx : x ∈ tsupport a
    · have he : translatedPhase Φ p.1 x = translatedPhase φ v x :=
        congrArg (· + dot v x) (hloc x hx).eq_of_nhds
      simp only [cutoffAmplitude, b, hscaled x hx, oscExp, he]
    · simp [b, cutoffAmplitude, image_eq_zero_of_notMem_tsupport hx]
  change ‖oscillatoryIntegral U φ (fun x => κ (ζ x) • a x) lam v‖ ≤
    C * |lam|⁻¹ ^ N * r⁻¹ ^ (2 * N) * (volume : Measure (Euclidean d)).real (tsupport a ∩ ζ ⁻¹' S)
  rw [hsum]
  refine (hb p lam hlam).trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub' ?_) ?_)
  · exact ne_top_of_le_ne_top ha.2.1.measure_lt_top.ne (measure_mono inter_subset_left)
  · change 0 ≤ C * |lam|⁻¹ ^ N * r⁻¹ ^ (2 * N)
    positivity

private theorem norm_scale_inv (r : ℝ) (hr : 0 < r) (x : Euclidean d) :
    ‖r⁻¹ • x‖ = ‖x‖ / r := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), div_eq_inv_mul]

/-- Uniform repeated integration by parts on a difference of gradient cutoffs. -/
theorem gradientShellEstimate : Specs.AN06.Oscillation.gradientShellEstimateType := by
  intro d U φ a ψ hU hφ ha hψ N _
  let S : Set (Euclidean d) := {y | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ 4}
  let κ : Euclidean d → ℝ := fun y => ψ ((1 / 2 : ℝ) • y) - ψ y
  have hS : IsClosed S :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hκ : ContDiff ℝ ∞ κ :=
    (hψ.1.comp (contDiff_id.const_smul (1 / 2 : ℝ))).sub hψ.1
  have hhalf (y : Euclidean d) : ‖(1 / 2 : ℝ) • y‖ = ‖y‖ / 2 := by
    norm_num [norm_smul, div_eq_inv_mul]
  have hsmall (y : Euclidean d) (hy : ‖y‖ < 1) : κ y = 0 := by
    dsimp [κ]
    rw [hψ.2.1 y hy.le, hψ.2.1 ((1 / 2 : ℝ) • y) (by rw [hhalf]; linarith), sub_self]
  have hlarge (y : Euclidean d) (hy : 4 < ‖y‖) : κ y = 0 := by
    dsimp [κ]
    rw [hψ.2.2 y (by linarith), hψ.2.2 ((1 / 2 : ℝ) • y) (by rw [hhalf]; linarith), sub_self]
  have hκS (y : Euclidean d) (hy : y ∉ S) : κ y = 0 := by
    by_cases h : ‖y‖ < 1
    · exact hsmall y h
    · exact hlarge y (lt_of_not_ge fun h' => hy ⟨le_of_not_gt h, h'⟩)
  obtain ⟨C, hC, hb⟩ := cutoff_estimate hU hφ ha hψ hκ
    (bounded_derivatives_of_constant_outside hκ 4 0 hlarge) hsmall hS hκS N
  refine ⟨C, hC, fun v r lam hr hr' hlam => ?_⟩
  let β := translatedGradient U φ v
  have hA : (fun x => κ (r⁻¹ • β x) • a x) =
      fun x => a x * ((ψ ((2 * r)⁻¹ • β x) - ψ (r⁻¹ • β x) : ℝ) : ℂ) := by
    funext x
    simp only [κ, Complex.real_smul, smul_smul, one_div, mul_inv_rev, mul_comm (2 : ℝ)⁻¹]
    exact mul_comm _ _
  have hset : (fun x => r⁻¹ • β x) ⁻¹' S = {x | r ≤ ‖β x‖ ∧ ‖β x‖ ≤ 4 * r} := by
    ext x
    change (1 ≤ ‖r⁻¹ • β x‖ ∧ ‖r⁻¹ • β x‖ ≤ 4) ↔ _
    rw [norm_scale_inv r hr, le_div_iff₀ hr, div_le_iff₀ hr, one_mul]
    rfl
  simpa only [β, hA, hset] using hb v r lam hr hr' hlam

/-- Uniform repeated integration by parts on the final gradient cutoff. -/
theorem gradientOuterEstimate : Specs.AN06.Oscillation.gradientOuterEstimateType := by
  intro d U φ a ψ hU hφ ha hψ N _
  let κ : Euclidean d → ℝ := fun y => 1 - ψ y
  have hκ : ContDiff ℝ ∞ κ := contDiff_const.sub hψ.1
  have hsmall (y : Euclidean d) (hy : ‖y‖ < 1) : κ y = 0 := by
    simp [κ, hψ.2.1 _ hy.le]
  have hlarge (y : Euclidean d) (hy : 2 < ‖y‖) : κ y = 1 := by
    simp [κ, hψ.2.2 _ hy.le]
  obtain ⟨C, hC, hb⟩ := cutoff_estimate hU hφ ha hψ hκ
    (bounded_derivatives_of_constant_outside hκ 2 1 hlarge) hsmall
    (isClosed_univ : IsClosed (univ : Set (Euclidean d))) (by simp) N
  let M := (volume : Measure (Euclidean d)).real (tsupport a)
  have hM : 0 ≤ M := measureReal_nonneg
  refine ⟨C * 2 ^ (2 * N) * M, by positivity, fun v r lam hr hr' hlam => ?_⟩
  have hrpos : 0 < r := by linarith
  have hri : r⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hrpos]
    linarith
  have H := hb v r lam hrpos hr' hlam
  have hA : (fun x => κ (r⁻¹ • translatedGradient U φ v x) • a x) =
      fun x => a x * ((1 - ψ (r⁻¹ • translatedGradient U φ v x) : ℝ) : ℂ) := by
    funext x
    rw [Complex.real_smul, mul_comm]
  simp only [preimage_univ, inter_univ, hA] at H
  apply H.trans
  calc
    _ ≤ C * |lam|⁻¹ ^ N * 2 ^ (2 * N) * M := by
      gcongr
    _ = _ := by ring

end

end AN06.Oscillation
