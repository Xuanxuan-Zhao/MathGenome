import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevCore
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TemperedTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevData
import Mathlib.Analysis.Distribution.TemperedDistribution

noncomputable section
open MeasureTheory
namespace JointExpansions.AN19.SobolevCore
variable {n : ℕ}
private def w (s : ℝ) (x : E n) : ℂ := ↑(rho x ^ s : ℝ)

private lemma growth (s : ℝ) : (@w n s).HasTemperateGrowth := by
  have he : @w n s = Complex.ofReal ∘ (fun x : E n => (1 + ‖x‖ ^ 2) ^ ((1 / 2 : ℝ) * s)) := by
    funext x
    simp only [w, rho, Real.sqrt_eq_rpow, Function.comp_apply, Real.rpow_mul (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)]
  rw [he]
  exact Complex.hasTemperateGrowth_ofReal.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (E n) _)

private lemma cancel (s : ℝ) (x : E n) : w (-s) x * w s x = 1 := by
  have h : 0 < rho x := by unfold rho; positivity
  rw [w, w, ← Complex.ofReal_mul, ← Real.rpow_add h, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]

private def W (s : ℝ) : SchwartzTests n →L[ℂ] SchwartzTests n :=
  SchwartzMap.smulLeftCLM ℂ (w s)

private lemma W_apply (s : ℝ) (φ : SchwartzTests n) (x : E n) :
    W s φ x = w s x * φ x :=
  SchwartzMap.smulLeftCLM_apply_apply (growth s) φ x

private abbrev R (n : ℕ) := Lp.toTemperedDistributionCLM ℂ (volume : Measure (E n)) 2

private def synth (s : ℝ) (g : Hilbert n) : Tempered n :=
  inverseFourierDual ((show Tempered n from R n g).comp (W (-s)))

private lemma transform (s : ℝ) (g : Hilbert n) (φ : SchwartzTests n) :
    fourierDual (synth s g) φ = R n g (W (-s) φ) := by
  unfold synth
  rw [((TemperedTransform.dual n).2.2 _).2]
  rfl

private lemma inj (s : ℝ) : Function.Injective (@synth n s) := by
  intro g h he
  have hi : Function.Injective (R n) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  apply hi
  ext φ
  have hw : W (-s) (W s φ) = φ := by
    ext x
    rw [W_apply, W_apply, ← mul_assoc, cancel, one_mul]
  simpa only [transform, hw] using congrArg (fun u => fourierDual u (W s φ)) he

private lemma weight (s : ℝ) (f : E n → ℂ) (x : E n) :
    sobolevWeight s f x = w s x * f x := by
  simp [sobolevWeight, w, Complex.real_smul]

private lemma member (s : ℝ) (g : Hilbert n) : memSobolev s (synth s g) := by
  refine ⟨fun x => w (-s) x * g x, ?_, ?_⟩
  · have he : sobolevWeight s (fun x => w (-s) x * g x) = ⇑g := by
      funext x
      rw [weight, ← mul_assoc, mul_comm (w s x), cancel, one_mul]
    rw [he]
    exact Lp.memLp g
  intro φ
  have eq : (fun x => w (-s) x * g x * φ x) = ⇑(W (-s) φ) * ⇑g := by
    funext x
    rw [Pi.mul_apply, W_apply]
    ring
  constructor
  · rw [eq]
    exact ((W (-s) φ).memLp 2 volume).integrable_mul (Lp.memLp g)
  · rw [transform, R, Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
    unfold testPairing
    rw [eq]
    rfl

private lemma recover {s : ℝ} {u : Tempered n} {f : E n → ℂ}
    (hf : isSobolevRepresentative s u f) :
    synth s (hf.1.toLp _) = u := by
  unfold isSobolevRepresentative euclideanVolume at hf
  apply Function.LeftInverse.injective (f := @fourierDual n) (g := @inverseFourierDual n)
    (fun v => ((TemperedTransform.dual n).2.2 v).1)
  ext φ
  erw [transform, R, Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply, (hf.2 φ).2]
  apply integral_congr_ae
  filter_upwards [hf.1.coeFn_toLp] with x hx
  erw [hx, W_apply, weight, smul_eq_mul, mul_mul_mul_comm, cancel, one_mul, mul_comm]

private lemma pos (n : ℕ) : 0 < factor n := by unfold factor; positivity

private def coord (s : ℝ) : Hilbert n ≃ SobolevSpace n s :=
  Equiv.ofBijective (fun g => (⟨synth s ((factor n)⁻¹ • g), member _ _⟩ : SobolevSpace n s)) (by
    constructor
    · intro g h he
      have hh : (factor n)⁻¹ • g = (factor n)⁻¹ • h := inj s (congrArg Subtype.val he)
      simpa only [smul_inv_smul₀ (pos n).ne'] using congrArg (fun x => factor n • x) hh
    · intro u
      obtain ⟨f,hf⟩ := u.property
      refine ⟨factor n • (hf.1.toLp _ : Hilbert n), Subtype.ext ?_⟩
      change synth s ((factor n)⁻¹ • factor n • (hf.1.toLp _ : Hilbert n)) = _
      rw [inv_smul_smul₀ (pos n).ne']
      exact recover hf)

private lemma coord_eq {s : ℝ} {u : SobolevSpace n s} {f : E n → ℂ}
    (hf : isSobolevRepresentative s u.val f) :
    (coord s).symm u = factor n • (hf.1.toLp _ : Hilbert n) := by
  apply (coord s).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  change u.val = synth s ((factor n)⁻¹ • factor n • (hf.1.toLp _ : Hilbert n))
  rw [inv_smul_smul₀ (pos n).ne']
  exact (recover hf).symm

private lemma formula {s : ℝ} (u : SobolevSpace n s) (f : E n → ℂ)
    (hf : isSobolevRepresentative s u.val f) :
    ⇑((coord s).symm u) =ᵐ[volume] fun x => factor n • sobolevWeight s f x := by
  rw [coord_eq (u := u) hf]
  filter_upwards [Lp.coeFn_smul (factor n) (hf.1.toLp _ : Hilbert n),
    show ⇑(hf.1.toLp _ : Hilbert n) =ᵐ[volume] sobolevWeight s f from hf.1.coeFn_toLp] with x hx hy
  exact hx.trans (congrArg (fun z : ℂ => factor n • z) hy)

private lemma norm_eq {s : ℝ} (u : SobolevSpace n s) :
    sobolevNorm u = ‖(coord s).symm u‖ := by
  have hf : isSobolevRepresentative s u.val (sobolevRepresentative u) := Classical.choose_spec u.property
  have hs (g : Hilbert n) : ‖factor n • g‖ = ‖factor n‖ * ‖g‖ := norm_smul _ _
  erw [coord_eq (u := u) hf, hs, Real.norm_of_nonneg (pos n).le, Lp.norm_def]
  unfold sobolevNorm sobolevFourierNorm lpNorm
  exact congrArg (fun t : ENNReal => factor n * t.toReal) (eLpNorm_congr_ae hf.1.coeFn_toLp.symm)

private lemma pair {s : ℝ} (u : SobolevSpace n s) (v : SobolevSpace n (-s)) :
    inner ℂ ((coord (-s)).symm v) ((coord s).symm u) =
      (factor n * factor n) • l2Pairing (sobolevRepresentative u) (sobolevRepresentative v) := by
  rw [L2.inner_def, l2Pairing, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [formula u (sobolevRepresentative u) (Classical.choose_spec u.property),
    formula v (sobolevRepresentative v) (Classical.choose_spec v.property)] with x hu hv
  rw [hu, hv, weight, weight, hermitian]
  simp only [RCLike.inner_apply, Complex.real_smul, map_mul, w, Complex.conj_ofReal,
    Complex.ofReal_mul]
  have h := cancel s x
  unfold w at h
  linear_combination (↑(factor n) * ↑(factor n) * sobolevRepresentative u x *
    starRingEnd ℂ (sobolevRepresentative v x)) * h

theorem core : Expected.core := by
  intro n
  refine ⟨coord, fun s => ⟨?_, ?_, formula, norm_eq, ?_, ?_⟩⟩
  · intro g h
    change synth s ((factor n)⁻¹ • (g + h)) =
      synth s ((factor n)⁻¹ • g) + synth s ((factor n)⁻¹ • h)
    rw [smul_add]
    unfold synth
    rw [map_add]
    rfl
  · intro a g
    change synth s ((factor n)⁻¹ • a • g) = a • synth s ((factor n)⁻¹ • g)
    rw [smul_comm]
    unfold synth
    rw [map_smul]
    rfl
  · intro u hu
    obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hu
    exact ⟨coord s g, by rw [Equiv.symm_apply_apply]; exact hg⟩
  · refine ⟨(coord (-s)).symm.trans (InnerProductSpace.toDual ℂ (Hilbert n)).toEquiv, ?_, ?_⟩
    · intro v
      rw [norm_eq]
      exact (InnerProductSpace.toDual ℂ (Hilbert n)).norm_map _
    · exact pair
end JointExpansions.AN19.SobolevCore
