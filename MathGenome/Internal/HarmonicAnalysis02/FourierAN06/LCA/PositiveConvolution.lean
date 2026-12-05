import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.GroupAlgebra
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.MeasureTheory.Function.L2Space

/-! The positive form on the group algebra associated with a positive-definite kernel. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace FourierAN06.LCA

open ExpandedFA.BanachAlgebra.GroupAlgebraCharacters (L1)
open scoped BigOperators

universe u

private theorem positiveDefinite_identity {G : Type u} [Group G] {b : G → ℂ}
    (hb : IsPositiveDefinite b) : (b 1).im = 0 ∧ 0 ≤ (b 1).re := by
  simpa [Fin.sum_univ_one] using hb 1 (fun _ => 1) (fun _ => 1)

private theorem positiveDefinite_inv {G : Type u} [Group G] {b : G → ℂ}
    (hb : IsPositiveDefinite b) (x : G) : b x⁻¹ = conj (b x) := by
  have h₀ := (positiveDefinite_identity hb).1
  have h₁ := (hb 2 ![1, x] ![1, 1]).1
  have h₂ := (hb 2 ![1, x] ![1, Complex.I]).1
  simp [Fin.sum_univ_two, Complex.add_im] at h₁
  simp [Fin.sum_univ_two, Complex.add_im, Complex.mul_im] at h₂
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith
  · simp only [Complex.conj_im]
    linarith

private theorem positiveDefinite_finite {G : Type u} [Group G] {b : G → ℂ}
    (hb : IsPositiveDefinite b) {ι : Type*} [Fintype ι] (x : ι → G) (c : ι → ℂ) :
    let q := ∑ i, ∑ j, c i * conj (c j) * b ((x i)⁻¹ * x j)
    q.im = 0 ∧ 0 ≤ q.re := by
  classical
  let e := (Fintype.equivFin ι).symm
  have heq (i : Fin (Fintype.card ι)) :
      (∑ j, c (e i) * conj (c (e j)) * b ((x (e i))⁻¹ * x (e j))) =
        ∑ j, c (e i) * conj (c j) * b ((x (e i))⁻¹ * x j) :=
    e.sum_comp (fun j => c (e i) * conj (c j) * b ((x (e i))⁻¹ * x j))
  have h := hb (Fintype.card ι) (x ∘ e) (c ∘ e)
  dsimp only [Function.comp_apply] at h
  simp_rw [heq] at h
  rwa [e.sum_comp (fun i => ∑ j, c i * conj (c j) * b ((x i)⁻¹ * x j))] at h

/-- The scalar kernel regarded as a matrix of operators on the complex line. -/
private def kernelMatrix {G : Type u} [Group G] (b : G → ℂ) :
    Matrix G G (ℂ →L[ℂ] ℂ) :=
  fun x y => conj (b (x⁻¹ * y)) • ContinuousLinearMap.id ℂ ℂ

private theorem kernelMatrix_inner {G : Type u} [Group G] (b : G → ℂ)
    (x y : G) (a c : ℂ) :
    ⟪kernelMatrix b x y a, c⟫_ℂ = c * conj a * b (x⁻¹ * y) := by
  change ⟪conj (b (x⁻¹ * y)) • a, c⟫_ℂ = _
  rw [inner_smul_left, Complex.conj_conj]
  change b (x⁻¹ * y) * (c * conj a) = _
  ac_rfl

private theorem kernelMatrix_posSemidef {G : Type u} [Group G] {b : G → ℂ}
    (hb : IsPositiveDefinite b) : (kernelMatrix b).PosSemidef := by
  classical
  apply RKHS.posSemidef_iff_re_sum_kernel'.mpr
  constructor
  · apply Matrix.ext
    intro x y
    change star (kernelMatrix b y x) = kernelMatrix b x y
    have h := positiveDefinite_inv hb (x⁻¹ * y)
    rw [mul_inv_rev, inv_inv] at h
    simp [kernelMatrix, star_smul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_id, h]
  · intro c
    have h₀ := (positiveDefinite_finite hb (fun x : c.support => (x : G))
      (fun x => c x)).2
    simp only [Finsupp.sum, kernelMatrix_inner, RCLike.re_to_complex]
    rw [Finset.sum_comm]
    simpa only [← Finset.sum_coe_sort c.support] using h₀

private theorem exists_gram_representation {G : Type u} [Group G] {b : G → ℂ}
    (hb : IsPositiveDefinite b) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (v : G → H),
      (∀ x y, ⟪v y, v x⟫_ℂ = b (x⁻¹ * y)) ∧
      (∀ x, ‖v x‖ ^ 2 = (b 1).re) ∧
      (∀ [TopologicalSpace G] [IsTopologicalGroup G], Continuous b → Continuous v) := by
  let : Fact (kernelMatrix b).PosSemidef := ⟨kernelMatrix_posSemidef hb⟩
  let H := RKHS.OfKernel (kernelMatrix b)
  let v (x : G) := RKHS.kerFun H x 1
  have hv (x y : G) : ⟪v y, v x⟫_ℂ = b (x⁻¹ * y) := by
    dsimp only [v]
    rw [← RKHS.kernel_inner, RKHS.OfKernel.kernel_ofKernel, kernelMatrix_inner]
    simp
  refine ⟨H, inferInstance, inferInstance, inferInstance, v, hv, ?_, ?_⟩
  · intro x
    calc
      ‖v x‖ ^ 2 = (⟪v x, v x⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) (v x)).symm
      _ = (b 1).re := by rw [hv, inv_mul_cancel]
  · intro _ _ hc
    have hK : Continuous (fun p : G × G => RKHS.kernel H p.1 p.2) := by
      simp only [H, RKHS.OfKernel.kernel_ofKernel, kernelMatrix]
      exact (hc.comp (continuous_fst.inv.mul continuous_snd)).star.smul continuous_const
    exact ((RKHS.continuous_kernel_iff_continuous_kerFun H).mp hK).clm_apply continuous_const

/-- A positive-definite function has nonnegative real value at the identity,
respects conjugation under inversion, and is bounded by its value at the identity. -/
theorem positiveDefinite_properties {G : Type u} [Group G] (b : G → ℂ)
    (hb : IsPositiveDefinite b) :
    (b 1).im = 0 ∧ 0 ≤ (b 1).re ∧ (∀ x, b x⁻¹ = conj (b x)) ∧
      (∀ x, ‖b x‖ ≤ (b 1).re) := by
  obtain ⟨him, hre⟩ := positiveDefinite_identity hb
  refine ⟨him, hre, positiveDefinite_inv hb, ?_⟩
  obtain ⟨H, hH, hInner, hComplete, v, hv, hnorm, -⟩ := exists_gram_representation hb
  intro x
  have hx : ⟪v x, v 1⟫_ℂ = b x := by simpa only [inv_one, one_mul] using hv 1 x
  rw [← hx]
  calc
    ‖⟪v x, v 1⟫_ℂ‖ ≤ ‖v x‖ * ‖v 1‖ := norm_inner_le_norm _ _
    _ = (b 1).re := by
      have he : ‖v x‖ = ‖v 1‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hnorm x).trans (hnorm 1).symm)
      rw [he, ← sq, hnorm]

/-- The scalar integral paired with the inverse of the positive-definite kernel. -/
def positiveFunctional {G : Type u} [Inv G] [MeasurableSpace G]
    (μ : Measure G) (b : G → ℂ) (f : L1 μ) : ℂ :=
  ∫ x, f x * b x⁻¹ ∂μ

section Functional

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) {b : G → ℂ}

private theorem positiveFunctional_integrable (hc : Continuous b) (hb : IsPositiveDefinite b)
    (f : L1 μ) : Integrable (fun x => f x * b x⁻¹) μ :=
  (L1.integrable_coeFn f).mul_bdd (hc.comp continuous_inv).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (positiveDefinite_properties b hb).2.2.2 x⁻¹)

private theorem positiveFunctional_norm_le (hc : Continuous b) (hb : IsPositiveDefinite b)
    (f : L1 μ) : ‖positiveFunctional μ b f‖ ≤ (b 1).re * ‖f‖ := by
  have hi := positiveFunctional_integrable μ hc hb f
  calc
    ‖positiveFunctional μ b f‖ ≤ ∫ x, ‖f x * b x⁻¹‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, (b 1).re * ‖f x‖ ∂μ := by
      apply integral_mono hi.norm ((L1.integrable_coeFn f).norm.const_mul _)
      intro x
      change ‖f x * b x⁻¹‖ ≤ (b 1).re * ‖f x‖
      rw [norm_mul, mul_comm (b 1).re]
      exact mul_le_mul_of_nonneg_left ((positiveDefinite_properties b hb).2.2.2 x⁻¹)
        (norm_nonneg _)
    _ = (b 1).re * ‖f‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]

private def positiveFunctionalLinearMap (hc : Continuous b) (hb : IsPositiveDefinite b) :
    L1 μ →ₗ[ℂ] ℂ where
  toFun := positiveFunctional μ b
  map_add' f g := by
    unfold positiveFunctional
    calc
      _ = ∫ x, (f x + g x) * b x⁻¹ ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx]
        rfl
      _ = _ := by
        simp only [add_mul]
        exact integral_add (positiveFunctional_integrable μ hc hb f)
          (positiveFunctional_integrable μ hc hb g)
  map_smul' c f := by
    unfold positiveFunctional
    calc
      _ = ∫ x, c * (f x * b x⁻¹) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
      _ = _ := integral_const_mul _ _

/-- The integral is a continuous complex-linear functional of norm at most `(b 1).re`. -/
theorem positiveFunctional_continuousLinear (b : G → ℂ)
    (hc : Continuous b) (hb : IsPositiveDefinite b) :
    ∃ Λ : L1 μ →L[ℂ] ℂ, (∀ f, Λ f = positiveFunctional μ b f) ∧ ‖Λ‖ ≤ (b 1).re := by
  let L := positiveFunctionalLinearMap μ hc hb
  let Λ := L.mkContinuous (b 1).re (positiveFunctional_norm_le μ hc hb)
  exact ⟨Λ, fun _ => rfl, Λ.opNorm_le_bound (positiveDefinite_identity hb).2
    (positiveFunctional_norm_le μ hc hb)⟩

end Functional

section Convolution

open ExpandedFA.BanachAlgebra.GroupAlgebraCharacters
  (convolution_integrable integrable_smul_continuous_bounded)

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {b : G → ℂ}

private theorem positiveFunctional_translate_involution (g : L1 μ) (y : G) :
    positiveFunctional μ b (translate μ y (involutionL1 μ g)) =
      ∫ z, conj (g z) * b (y⁻¹ * z) ∂μ := by
  unfold positiveFunctional
  calc
    _ = ∫ x, involutionL1 μ g (y⁻¹ * x) * b x⁻¹ ∂μ := by
      apply integral_congr_ae
      filter_upwards [(translation_continuity μ (involutionL1 μ g)).1 y] with x hx
      rw [hx]
    _ = ∫ z, involutionL1 μ g z * b ((y * z)⁻¹) ∂μ := by
      rw [← integral_mul_left_eq_self
        (fun x => involutionL1 μ g (y⁻¹ * x) * b x⁻¹) y]
      simp
    _ = ∫ z, involutionL1 μ g z⁻¹ * b ((y * z⁻¹)⁻¹) ∂μ :=
      (integral_inv_eq_self (fun z => involutionL1 μ g z * b ((y * z)⁻¹)) μ).symm
    _ = _ := by
      apply integral_congr_ae
      have hi := (involutionL1_ae μ g).comp_tendsto
        (Measure.measurePreserving_inv μ).quasiMeasurePreserving.tendsto_ae
      filter_upwards [hi] with z hz
      change involutionL1 μ g z⁻¹ = conj (g (z⁻¹)⁻¹) at hz
      rw [hz, mul_inv_rev, inv_inv, mul_comm z]

/-- Integrating the vectors of a Gram representation realizes the convolution
form as an inner product, using regularity for Bochner integrability. -/
private theorem exists_integrated_gram (hc : Continuous b) (hb : IsPositiveDefinite b) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (T : L1 μ → H),
      ∀ f g, positiveFunctional μ b (convolution μ f (involutionL1 μ g)) = ⟪T g, T f⟫_ℂ := by
  obtain ⟨H, hH, hInner, hComplete, v, hv, hnorm, hcont⟩ := exists_gram_representation hb
  let V (f : L1 μ) (x : G) : H := f x • v x
  have hV (f : L1 μ) : Integrable (V f) μ := by
    apply integrable_smul_continuous_bounded μ (L1.integrable_coeFn f)
      (Lp.stronglyMeasurable f).measurable (hcont hc) (C := ‖v 1‖)
    intro x
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hnorm x).trans (hnorm 1).symm).le
  let T (f : L1 μ) : H := ∫ x, V f x ∂μ
  obtain ⟨Λ, hΛ, -⟩ := positiveFunctional_continuousLinear μ b hc hb
  refine ⟨H, hH, hInner, T, fun f g => ?_⟩
  have hinner (y : G) : ⟪T g, v y⟫_ℂ = ∫ z, conj (g z) * b (y⁻¹ * z) ∂μ := by
    calc
      ⟪T g, v y⟫_ℂ = conj ⟪v y, T g⟫_ℂ := (inner_conj_symm _ _).symm
      _ = ∫ z, conj ⟪v y, V g z⟫_ℂ ∂μ := by
        rw [integral_conj, integral_inner (hV g)]
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          calc
            conj ⟪v y, V g z⟫_ℂ = ⟪V g z, v y⟫_ℂ := inner_conj_symm _ _
            _ = conj (g z) * b (y⁻¹ * z) := by simp only [V, inner_smul_left, hv]
  calc
    _ = Λ (convolution μ f (involutionL1 μ g)) := (hΛ _).symm
    _ = ∫ y, Λ (f y • translate μ y (involutionL1 μ g)) ∂μ :=
      (Λ.integral_comp_comm (convolution_integrable μ f (involutionL1 μ g))).symm
    _ = ∫ y, ⟪T g, V f y⟫_ℂ ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change Λ (f y • translate μ y (involutionL1 μ g)) = ⟪T g, f y • v y⟫_ℂ
        rw [map_smul, hΛ, positiveFunctional_translate_involution, inner_smul_right, hinner]
        rfl
    _ = ⟪T g, T f⟫_ℂ := integral_inner (hV f) _

/-- A convolution square has nonnegative real value under the functional. -/
theorem positiveConvolution_square (b : G → ℂ) (hc : Continuous b) (hb : IsPositiveDefinite b)
    (f : L1 μ) :
    let q := positiveFunctional μ b (convolution μ f (involutionL1 μ f))
    q.im = 0 ∧ 0 ≤ q.re := by
  obtain ⟨H, hH, hInner, T, hT⟩ := exists_integrated_gram μ hc hb
  dsimp only
  rw [hT]
  exact ⟨inner_self_im (𝕜 := ℂ) _, by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
    exact sq_nonneg _⟩

/-- The convolution form is Hermitian. -/
theorem positiveConvolution_hermitian (b : G → ℂ) (hc : Continuous b) (hb : IsPositiveDefinite b)
    (f g : L1 μ) :
    positiveFunctional μ b (convolution μ f (involutionL1 μ g)) =
      conj (positiveFunctional μ b (convolution μ g (involutionL1 μ f))) := by
  obtain ⟨H, hH, hInner, T, hT⟩ := exists_integrated_gram μ hc hb
  rw [hT, hT]
  exact (inner_conj_symm _ _).symm

/-- Cauchy–Schwarz for the convolution form. -/
theorem positiveConvolution_cauchySchwarz (b : G → ℂ) (hc : Continuous b)
    (hb : IsPositiveDefinite b) (f g : L1 μ) :
    ‖positiveFunctional μ b (convolution μ f (involutionL1 μ g))‖ ^ 2 ≤
      (positiveFunctional μ b (convolution μ f (involutionL1 μ f))).re *
      (positiveFunctional μ b (convolution μ g (involutionL1 μ g))).re := by
  obtain ⟨H, hH, hInner, T, hT⟩ := exists_integrated_gram μ hc hb
  simp only [hT, ← RCLike.re_to_complex, inner_self_eq_norm_sq, ← mul_pow]
  rw [mul_comm (‖T f‖)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

end Convolution

/-- The inverse transform of a finite positive measure is positive definite. -/
theorem inversePositive_positiveDefinite {G : Type u} [Group G] [TopologicalSpace G]
    (ν : Measure (PontryaginDual G)) [IsFiniteMeasure ν] :
    IsPositiveDefinite (inversePositive ν) := by
  intro n x c
  let a (χ : PontryaginDual G) (i : Fin n) := c i * conj (characterEval (x i) χ)
  let S (χ : PontryaginDual G) : ℝ := Complex.normSq (∑ i, a χ i)
  let k (i j : Fin n) (χ : PontryaginDual G) :=
    c i * conj (c j) * characterEval ((x i)⁻¹ * x j) χ
  have hk (i j : Fin n) : Integrable (k i j) ν :=
    (integrable_characterEval ν ((x i)⁻¹ * x j)).const_mul _
  have hsum :
      (∑ i, ∑ j, c i * conj (c j) * inversePositive ν ((x i)⁻¹ * x j)) =
        ∫ χ, (S χ : ℂ) ∂ν := by
    calc
      _ = ∑ i, ∑ j, ∫ χ, k i j χ ∂ν := by
        simp only [k, inversePositive, integral_const_mul]
      _ = ∫ χ, ∑ i, ∑ j, k i j χ ∂ν := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hk i j))]
        simp only [integral_finsetSum _ (fun j _ => hk _ j)]
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun χ => by
          change (∑ i, ∑ j, k i j χ) = (S χ : ℂ)
          rw [show (S χ : ℂ) = (∑ i, a χ i) * conj (∑ i, a χ i) from
            (Complex.mul_conj _).symm, map_sum, Finset.sum_mul]
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          simp only [k, a, characterEval, map_mul, map_inv, Circle.coe_mul,
            Circle.coe_inv_eq_conj, Complex.conj_conj]
          ac_rfl
  dsimp only
  rw [hsum, integral_complex_ofReal]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  exact integral_nonneg fun χ => Complex.normSq_nonneg _

end FourierAN06.LCA
