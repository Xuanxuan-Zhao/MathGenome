import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.GaussianNull
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal Matrix
namespace A056.GaussianNull
namespace Impl
abbrev law := GaussianNull.law
abbrev rotate {m n : ℕ} := @GaussianNull.rotate m n
end Impl

open MvPolynomial in
private theorem fin_ae {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p ≠ 0) :
    ∀ᵐ x : Fin n → ℝ, eval x p ≠ 0 := by
  induction n with
  | zero =>
    refine ae_of_all _ fun x hx => hp (MvPolynomial.funext fun y => ?_)
    rwa [Subsingleton.elim y x, map_zero]
  | succ n ih =>
    let q := finSuccEquiv ℝ n p
    have hq : q ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv ℝ n).injective).mpr hp
    have hex : ∃ i, q.coeff i ≠ 0 := by
      by_contra! h
      exact hq (Polynomial.ext fun i => by simp [h i])
    obtain ⟨i, hi⟩ := hex
    have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have hs := (isOpen_ne_fun p.continuous_eval (continuous_const (y := (0 : ℝ)))).measurableSet
    rw [← he.map_eq, ae_map_iff he.measurable.aemeasurable hs]
    have hm := he.measurable hs
    refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume) hm).mpr ?_
    refine (Measure.ae_ae_comm (μ := volume) (ν := volume) (p := fun a b => eval ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm (a,b)) p ≠ 0) hm).mpr ?_
    filter_upwards [ih _ hi] with x hx
    have hn : q.map (eval x) ≠ 0 := by
      intro h
      apply hx
      rw [← Polynomial.coeff_map, h, Polynomial.coeff_zero]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero, Equiv.coe_fn_mk, eval_eq_eval_mv_eval']
    rw [ae_iff]
    simp only [not_ne_iff]
    exact (Polynomial.finite_setOfPred_isRoot hn).measure_zero _

open MvPolynomial in
theorem polynomial_null {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    volume {x : ι → ℝ | eval x p = 0} = 0 := by
  let e := Fintype.equivFin ι
  have he := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e.symm
  rw [← he.map_eq, Measure.map_apply he.measurable
    (isClosed_eq p.continuous_eval continuous_const).measurableSet]
  have h := fin_ae (rename e p) ((map_ne_zero_iff _ (rename_injective e e.injective)).mpr hp)
  rw [ae_iff] at h
  simp only [not_ne_iff, eval_rename] at h
  convert h using 2
  ext x
  have heq : MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm x = x ∘ e := by
    funext i
    simpa [MeasurableEquiv.coe_piCongrLeft] using Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) e.symm x (e i)
  simp [heq]

private lemma pdf_prod {ι : Type} [Fintype ι] (x : ι → ℝ) :
    (∏ i, gaussianPDF 0 1 (x i)) = ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) :=
  (ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)).symm

theorem density (m n : ℕ) :
    law m n = volume.withDensity (fun x : Entries m n => ∏ i, gaussianPDF 0 1 (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, _ ∂(Measure.pi (fun _ : Fin m × Fin n => (volume : Measure ℝ))).restrict _) = _
  rw [Measure.restrict_pi_pi]
  simp_rw [pdf_prod, gaussianReal_apply_eq_integral 0 one_ne_zero]
  have hi := Integrable.fintype_prod (μ := fun i => volume.restrict (s i))
    (f := fun _ => gaussianPDFReal 0 1) (fun i => (integrable_gaussianPDFReal 0 1).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  exact fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

variable {m n : ℕ}

private lemma trace_sq (x : Entries m n) :
    (∑ i, x i ^ 2) =
    let A := Matrix.of (fun i j => x (i,j))
    (A * Aᵀ).trace := by
  simp [Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply, sq]

private lemma rotate_sq (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (hu : Uᵀ * U = 1) (hv : V * Vᵀ = 1) (x : Entries m n) :
    (∑ i, rotate U V x i ^ 2) = ∑ i, x i ^ 2 := by
  let A := Matrix.of (fun i j => x (i,j))
  rw [trace_sq, trace_sq]
  change ((U * A * V) * (U * A * V)ᵀ).trace = (A * Aᵀ).trace
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (U * A), hv, Matrix.mul_one,
    transpose_mul, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc, hu, Matrix.one_mul]

variable (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
  (hu : Uᵀ * U = 1) (hv : V * Vᵀ = 1)

include hu hv in
theorem density_invariant (x : Entries m n) :
    (∏ i, gaussianPDF 0 1 (rotate U V x i)) = ∏ i, gaussianPDF 0 1 (x i) := by
  simp only [pdf_prod, gaussianPDFReal, sub_zero, Finset.prod_mul_distrib,
    ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, rotate_sq U V hu hv]

private def rotationLinear :
    EuclideanSpace ℝ (Fin m × Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) where
  toFun x := toLp 2 (rotate U V x.ofLp)
  map_add' x y := by
    let A := Matrix.of (fun i j => x (i,j))
    let B := Matrix.of (fun i j => y (i,j))
    ext p
    change (U * (A + B) * V) p.1 p.2 = (U * A * V + U * B * V) p.1 p.2
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' a x := by
    let A := Matrix.of (fun i j => x (i,j))
    ext p
    change (U * (a • A) * V) p.1 p.2 = (a • (U * A * V)) p.1 p.2
    rw [Matrix.mul_smul, Matrix.smul_mul]

include hu hv in
theorem invariant : (law m n).map (rotate U V) = law m n := by
  let L : EuclideanSpace ℝ (Fin m × Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) :=
    { rotationLinear U V with
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        exact rotate_sq U V hu hv x.ofLp }
  let e := LinearIsometryEquiv.ofSurjective L
    (LinearMap.surjective_of_injective (f := L.toLinearMap) L.injective)
  have h := stdGaussian_map e
  rw [← map_pi_eq_stdGaussian, Measure.map_map e.continuous.measurable (measurable_toLp _ _)] at h
  have h' := congrArg (Measure.map (ofLp (p := 2) (V := Entries m n))) h
  rw [Measure.map_map (measurable_ofLp _ _) (e.continuous.measurable.comp (measurable_toLp _ _)),
    Measure.map_map (measurable_ofLp _ _) (measurable_toLp _ _)] at h'
  change (law m n).map (rotate U V) = (law m n).map id at h'
  rwa [Measure.map_id] at h'

theorem block_det {m n k : ℕ} (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n)
    (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (hu : Uᵀ * U = 1) (hv : V * Vᵀ = 1) :
    ∀ᵐ x ∂law m n, (Matrix.of (fun i j => rotate U V x (r i, c j))).det ≠ 0 := by
  classical
  let B : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m × Fin n) ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (r i, c j)
  have ev (x : Entries m n) : MvPolynomial.eval x B.det =
      (Matrix.of (fun i j => x (r i, c j))).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [B]
  have hn : B.det ≠ 0 := by
    let I : Matrix (Fin k) (Fin k) ℝ := 1
    let x : Entries m n := Function.extend (r.prodMap c) (fun p => I p.1 p.2) 0
    have hI : Matrix.of (fun i j => x (r i, c j)) = I := by
      ext i j
      exact (r.prodMap c).injective.extend_apply (fun p => I p.1 p.2) 0 (i,j)
    intro h
    have h' := ev x
    rw [h, map_zero, hI] at h'
    exact zero_ne_one (h'.trans Matrix.det_one)
  have ac : law m n ≪ volume := by
    rw [density]
    exact withDensity_absolutelyContinuous _ _
  have hm : Measurable (rotate U V) :=
    (measurable_ofLp 2 (Entries m n)).comp
      ((rotationLinear U V).continuous_of_finiteDimensional.measurable.comp (measurable_toLp 2 _))
  have h : ∀ᵐ x ∂(law m n).map (rotate U V), MvPolynomial.eval x B.det ≠ 0 := by
    rw [invariant U V hu hv, ae_iff]
    simp only [not_ne_iff]
    exact ac (polynomial_null _ hn)
  simpa only [ev] using ae_of_ae_map hm.aemeasurable h

end A056.GaussianNull
