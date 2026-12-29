import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TemperedTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DistributionData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_01
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Complex LineDeriv P102.Specs.U3.TemperedFourier
open scoped FourierTransform
open private backward dil scaleMem from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
namespace JointExpansions.AN19.TemperedTransform
open FourierScale
variable {n : ℕ}
local notation "aπ" => (2 * Real.pi)
local notation "cπ" => (2 * (Real.pi : ℂ))
private lemma positive : 0 < aπ := by positivity
private lemma nonzero : cπ ≠ 0 := by exact_mod_cast positive.ne'

theorem forward_apply (φ : SchwartzTests n) :
    ⇑(fourierSchwartz n φ) = fourier φ :=
  funext fun x => (FourierScale.scaling φ x).1.symm

theorem inverse_apply (φ : SchwartzTests n) :
    ⇑(inverseFourierSchwartz n φ) = inverseFourier φ := by
  funext x
  change (cπ ^ n)⁻¹ * (𝓕⁻ φ) (aπ⁻¹ • x) = _
  rw [SchwartzMap.fourierInv_coe]
  exact (backward φ x).symm

theorem dual : Expected.dual := by
  intro n
  refine ⟨(ContinuousLinearMap.precomp ℂ (fourierSchwartz n)).continuous,
    (ContinuousLinearMap.precomp ℂ (inverseFourierSchwartz n)).continuous, ?_⟩
  intro u
  constructor
  · ext φ
    change u (fourierSchwartz n (inverseFourierSchwartz n φ)) = u φ
    apply congrArg u
    ext x
    rw [forward_apply, inverse_apply, (FourierScale.schwartz φ).2.2.2.1]
  · ext φ
    change u (inverseFourierSchwartz n (fourierSchwartz n φ)) = u φ
    apply congrArg u
    ext x
    rw [inverse_apply, forward_apply, (FourierScale.schwartz φ).2.2.1]

private lemma reflected (f : E n → ℂ) (x : E n) :
    inverseFourier f (-x) = (cπ ^ n)⁻¹ * fourier f x := by
  rw [backward, smul_neg, (FourierScale.scaling f x).1]
  exact congrArg ((cπ ^ n)⁻¹ * ·) (by
    change 𝓕⁻ f (-(aπ⁻¹ • x)) = 𝓕 f _
    rw [Real.fourierInv_eq_fourier_neg, neg_neg])

theorem scaling : Expected.scaling := by
  intro n u φ ψ h
  have hi : inverseFourierSchwartz n φ = 𝓕⁻ ψ := by
    ext x
    rw [inverse_apply, SchwartzMap.fourierInv_coe, (FourierScale.scaling φ x).2,
      show ⇑ψ = fun x => φ (aπ • x) from funext h]
    rfl
  have hf : fourierSchwartz n φ = cπ ^ n • 𝓕 ψ := by
    ext x
    have hx := congrArg (fun f : SchwartzTests n => f (-x)) hi
    change inverseFourierSchwartz n φ (-x) = (𝓕⁻ ψ) (-x) at hx
    rw [inverse_apply, reflected, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq_fourier_neg, neg_neg] at hx
    rw [forward_apply, smul_apply, smul_eq_mul, SchwartzMap.fourier_coe,
      ← hx, mul_inv_cancel_left₀ (pow_ne_zero _ nonzero)]
  obtain ⟨h₁,h₂⟩ := JointAnalysis.AN11.C03_01.dual.1 n u ψ
  rw [h₁,h₂]
  change u (fourierSchwartz n φ) = _ ∧ u (inverseFourierSchwartz n φ) = _
  rw [hf, hi, map_smul]
  exact ⟨rfl,rfl⟩

private def stretch (φ : SchwartzTests n) : SchwartzTests n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dil aπ positive.ne') φ

private lemma scaled {u v : Tempered n} {f : E n → ℂ} (h : Induces u f)
    (c : ℂ) (hv : ∀ φ, v φ = c * (cπ ^ n * u (stretch φ))) :
    Induces v (fun x => c * f (frequencyScale n x)) := by
  intro φ
  let g := fun x => f x * stretch φ x
  have he : (fun x => c * f (frequencyScale n x) * φ x) =
      fun x => c * g (aπ⁻¹ • x) := by
    funext x
    change c * f (aπ⁻¹ • x) * φ x = c * (f _ * φ (aπ • aπ⁻¹ • x))
    rw [smul_inv_smul₀ positive.ne', mul_assoc]
  rw [he]
  refine ⟨(((h (stretch φ)).1.comp_smul (inv_ne_zero positive.ne')).const_mul c), ?_⟩
  have ht := Measure.integral_comp_smul_of_nonneg volume g aπ⁻¹ (hR := inv_nonneg.mpr positive.le)
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, Complex.real_smul] at ht
  push_cast at ht
  rw [hv, (h (stretch φ)).2, integral_const_mul, ht]

private lemma transfer (u : Tempered n) (f g : E n → ℂ)
    (hf : Induces (fourierStrong_value n u) f)
    (hg : Induces (checkStrong_value n u) g) :
    Induces (fourierDual u) (fun x => f (frequencyScale n x)) ∧
    Induces (inverseFourierDual u) (fun x => (cπ ^ n)⁻¹ * g (frequencyScale n x)) := by
  have hs (φ : SchwartzTests n) := scaling u φ (stretch φ) (fun _ => rfl)
  constructor
  · simpa only [one_mul] using scaled (v := fourierDual u) hf 1 (fun φ => by
      rw [one_mul, (hs φ).1])
  · exact scaled hg _ (fun φ => by rw [(hs φ).2, inv_mul_cancel_left₀ (pow_ne_zero _ nonzero)])

theorem l1 : Expected.l1 := by
  intro n f hf
  obtain ⟨h₁,h₂,_⟩ := JointAnalysis.AN11.C03_01.regular
  obtain ⟨h,k⟩ := h₂ n f hf
  have ht := transfer _ _ _ h k
  have he : fourier f = fun x => 𝓕 f (frequencyScale n x) :=
    funext fun x => (FourierScale.scaling f x).1
  have hi : inverseFourier f = fun x => (cπ ^ n)⁻¹ * 𝓕⁻ f (frequencyScale n x) :=
    funext fun x => backward f x
  rw [he,hi]
  exact ⟨h₁ n f hf, ht⟩

private lemma rep {u : Tempered n} {f : E n → ℂ} (h : Induces u f)
    (hf : MemLp f 2 volume) : u = regularLp_value hf.toLp := by
  ext φ
  rw [(h φ).2, (JointAnalysis.AN11.C03_01.regular.2.2.1 n hf.toLp φ).2]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem l2 : Expected.l2 := by
  intro n f
  obtain ⟨hr,hc⟩ := JointAnalysis.AN11.C03_01.regular.2.2
  obtain ⟨h,k⟩ := hc n f
  have ht := transfer (regularLp_value f) (fun x => (𝓕 f) x) (fun x => (𝓕⁻ f) x)
    (by rw [h]; exact hr n (𝓕 f)) (by rw [k]; exact hr n (𝓕⁻ f))
  have hg := scaleMem (inv_ne_zero positive.ne') (Lp.memLp (𝓕 f))
  have hh := (scaleMem (inv_ne_zero positive.ne') (Lp.memLp (𝓕⁻ f))).const_mul (cπ ^ n)⁻¹
  exact ⟨hr n f, hg.toLp _, hh.toLp _, hg.coeFn_toLp, hh.coeFn_toLp,
    rep ht.1 hg, rep ht.2 hh⟩

open P102.U3 (coordinateMul coordinateVector)

private lemma stretch_mul (j : Fin n) (φ : SchwartzTests n) :
    stretch (coordinateMul j φ) = cπ • coordinateMul j (stretch φ) := by
  ext x
  change coordinateMul j φ (aπ • x) = cπ * coordinateMul j (stretch φ) x
  rw [P102.U3.coordinateMul_apply, P102.U3.coordinateMul_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  rw [mul_assoc]
  rfl

private lemma stretch_deriv (j : Fin n) (φ : SchwartzTests n) :
    -∂_{coordinateVector j} (stretch φ) = cπ • stretch (-∂_{coordinateVector j} φ) := by
  unfold stretch
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
  ext x
  change -(∂_{aπ • coordinateVector j} φ (aπ • x)) =
    cπ * (-(∂_{coordinateVector j} φ (aπ • x)))
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    map_smul, Complex.real_smul]
  push_cast
  ring

private lemma single (j : Fin n) (u : Tempered n) :
    fourierDual (derivative_value j u) = I • multiply_value j (fourierDual u) ∧
    fourierDual (multiply_value j u) = I • derivative_value j (fourierDual u) := by
  obtain ⟨h,k⟩ := JointAnalysis.AN11.C03_01.identities [j] u
  simp only [List.foldr_cons, List.foldr_nil] at h k
  have hs (v : Tempered n) (φ : SchwartzTests n) :=
    (scaling v φ (stretch φ) (fun _ => rfl)).1
  constructor
  · ext φ
    change fourierDual (derivative_value j u) φ = I * fourierDual u (coordinateMul j φ)
    rw [hs, h, hs, stretch_mul, map_smul]
    change cπ ^ n * (cπ * I * fourierStrong_value n u (coordinateMul j (stretch φ))) =
      I * (cπ ^ n * (cπ * fourierStrong_value n u (coordinateMul j (stretch φ))))
    ring
  · ext φ
    change fourierDual (multiply_value j u) φ = I * fourierDual u (-∂_{coordinateVector j} φ)
    rw [hs, k, hs]
    change cπ ^ n * (-(cπ * I)⁻¹ * fourierStrong_value n u (-∂_{coordinateVector j} (stretch φ))) =
      I * (cπ ^ n * fourierStrong_value n u (stretch (-∂_{coordinateVector j} φ)))
    rw [stretch_deriv, map_smul, smul_eq_mul, mul_inv, Complex.inv_I]
    have hn := nonzero
    field_simp

theorem identities : Expected.identities := by
  intro n α u
  induction α with
  | nil => exact ⟨rfl,rfl⟩
  | cons j α ih =>
    simp only [List.foldr_cons]
    constructor
    · rw [(single j _).1, ih.1]
    · rw [(single j _).2, ih.2]

end JointExpansions.AN19.TemperedTransform
