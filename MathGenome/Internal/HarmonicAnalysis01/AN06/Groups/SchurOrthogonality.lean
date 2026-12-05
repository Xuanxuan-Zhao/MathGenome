import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.UnitaryRepresentationData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.SchurOrthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.RepresentationTheory.Irreducible

/-! Schur orthogonality for compact Hausdorff groups. -/

namespace AN06.Groups.SchurOrthogonality

open MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Elementwise

noncomputable section

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

private def matrixHom {d : ℕ} (π : MatrixRepresentation G d) :
    G →* Matrix (Fin d) (Fin d) ℂ :=
  (unitary _).subtype.comp π.toMonoidHom

private theorem matrixHom_continuous {d : ℕ} (π : MatrixRepresentation G d) :
    Continuous (matrixHom π) :=
  π.continuous.subtype_val

private theorem matrixHom_adjoint_mul {d : ℕ} (π : MatrixRepresentation G d) (x : G) :
    (matrixHom π x)ᴴ * matrixHom π x = 1 :=
  Unitary.coe_star_mul_self (π x)

private theorem matrixHom_mul_adjoint {d : ℕ} (π : MatrixRepresentation G d) (x : G) :
    matrixHom π x * (matrixHom π x)ᴴ = 1 :=
  Unitary.coe_mul_star_self (π x)

private def algebraicRepresentation {d : ℕ} (π : MatrixRepresentation G d) :
    Representation ℂ G (RepresentationSpace d) :=
  (Matrix.toLpLinAlgEquiv 2).toMonoidHom.comp (matrixHom π)

private theorem algebraicIrreducible (π : IrreducibleMatrixModel G) :
    (algebraicRepresentation π.representation).IsIrreducible := by
  let := π.2.2.2.1
  have : Nontrivial (Subrepresentation (algebraicRepresentation π.representation)) :=
    nontrivial_of_ne ⊥ ⊤ (fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h))
  refine ⟨fun S => ?_⟩
  rcases π.2.2.2.2 S.toSubmodule S.toSubmodule.closed_of_finiteDimensional
    (fun x _ hv => S.apply_mem_toSubmodule x hv) with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · exact Or.inr (Subrepresentation.toSubmodule_injective h)

private def matrixIntertwiner {d e : ℕ} {π : MatrixRepresentation G d}
    {σ : MatrixRepresentation G e} (A : Matrix (Fin d) (Fin e) ℂ)
    (hA : ∀ x, matrixHom π x * A = A * matrixHom σ x) :
    Representation.IntertwiningMap (algebraicRepresentation σ) (algebraicRepresentation π) where
  toLinearMap := A.toEuclideanLin
  isIntertwining' x := by
    change Matrix.toLpLin 2 2 A ∘ₗ Matrix.toLpLin 2 2 (matrixHom σ x) =
      Matrix.toLpLin 2 2 (matrixHom π x) ∘ₗ Matrix.toLpLin 2 2 A
    have h := congrArg (Matrix.toLpLin 2 2) (hA x).symm
    simpa only [Matrix.toLpLin_mul_same] using h

private theorem commuting_matrix_scalar (π : IrreducibleMatrixModel G)
    (A : Matrix (Fin π.dim) (Fin π.dim) ℂ)
    (hA : ∀ x, matrixHom π.representation x * A = A * matrixHom π.representation x) :
    ∃ c : ℂ, A = c • 1 := by
  let := algebraicIrreducible π
  let T := matrixIntertwiner A hA
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := algebraicRepresentation π.representation)).2 T
  refine ⟨c, Matrix.toEuclideanLin.injective ?_⟩
  rw [map_smul]
  change T.toLinearMap = c • Matrix.toLpLin 2 2 (1 : Matrix (Fin π.dim) (Fin π.dim) ℂ)
  rw [← hc, Representation.IntertwiningMap.algebraMap_apply, Matrix.toLpLin_one]
  rfl

private theorem adjoint_intertwines {d e : ℕ} {π : MatrixRepresentation G d}
    {σ : MatrixRepresentation G e} {A : Matrix (Fin d) (Fin e) ℂ}
    (hA : ∀ x, matrixHom π x * A = A * matrixHom σ x) (x : G) :
    matrixHom σ x * Aᴴ = Aᴴ * matrixHom π x := by
  have h : Aᴴ * (matrixHom π x)ᴴ = (matrixHom σ x)ᴴ * Aᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose (hA x)
  calc
    matrixHom σ x * Aᴴ =
        matrixHom σ x * (Aᴴ * ((matrixHom π x)ᴴ * matrixHom π x)) := by
          rw [matrixHom_adjoint_mul, Matrix.mul_one]
    _ = matrixHom σ x * ((Aᴴ * (matrixHom π x)ᴴ) * matrixHom π x) := by
          rw [Matrix.mul_assoc]
    _ = Aᴴ * matrixHom π x := by
          rw [h, ← Matrix.mul_assoc (matrixHom σ x),
            ← Matrix.mul_assoc (matrixHom σ x), matrixHom_mul_adjoint, Matrix.one_mul]

private theorem equivalent_of_nonzero_intertwiner (π σ : IrreducibleMatrixModel G)
    (A : Matrix (Fin π.dim) (Fin σ.dim) ℂ) (hne : A ≠ 0)
    (hA : ∀ x, matrixHom π.representation x * A = A * matrixHom σ.representation x) :
    UnitarilyEquivalent σ.representation.act π.representation.act := by
  let := algebraicIrreducible π
  let := algebraicIrreducible σ
  let T := matrixIntertwiner A hA
  have hT : T ≠ 0 := by
    intro h
    apply hne
    apply Matrix.toEuclideanLin.injective
    rw [map_zero]
    exact congrArg Representation.IntertwiningMap.toLinearMap h
  have hbij : Function.Bijective T :=
    (Representation.IsIrreducible.bijective_or_eq_zero T).resolve_right hT
  -- The positive factor of the intertwiner is scalar on the irreducible domain.
  obtain ⟨c, hc⟩ := commuting_matrix_scalar σ (Aᴴ * A) fun x => by
    rw [← Matrix.mul_assoc, adjoint_intertwines hA, Matrix.mul_assoc, hA, ← Matrix.mul_assoc]
  let f := A.toEuclideanLin
  have hgram : f.adjoint ∘ₗ f = c • (LinearMap.id : RepresentationSpace σ.dim →ₗ[ℂ] _) := by
    have h := congrArg (Matrix.toLpLin 2 2) hc
    simpa only [Matrix.toLpLin_mul_same, map_smul, Matrix.toLpLin_one,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint] using h
  have hinner (x y : RepresentationSpace σ.dim) : ⟪f x, f y⟫_ℂ = c * ⟪x, y⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, hgram]
    simp [inner_smul_right]
  let i : Fin σ.dim := ⟨0, σ.2.2.1⟩
  let b := EuclideanSpace.basisFun (Fin σ.dim) ℂ i
  have hb : ⟪b, b⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [b]
  have hf : f b ≠ 0 := by
    intro h
    have hb0 : b = 0 := hbij.1 (by change f b = f 0; rw [h, map_zero])
    simp [hb0] at hb
  let r := ‖f b‖
  have hr : 0 < r := norm_pos_iff.mpr hf
  have hcr : c = (r : ℂ) ^ 2 := by
    calc
      c = ⟪f b, f b⟫_ℂ := by simpa only [hb, mul_one] using (hinner b b).symm
      _ = (r : ℂ) ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; rfl
  let s : ℂ := (r : ℂ)⁻¹
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs : s ≠ 0 := inv_ne_zero hrc
  let U : RepresentationSpace σ.dim →ₗ[ℂ] RepresentationSpace π.dim := s • f
  have hU (x y : RepresentationSpace σ.dim) : ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := by
    simp only [U, LinearMap.smul_apply, inner_smul_left, inner_smul_right, hinner, hcr,
      s, map_inv₀, Complex.conj_ofReal]
    field_simp
  have hUsurj : Function.Surjective U := by
    intro y
    obtain ⟨x, hx⟩ := hbij.2 (s⁻¹ • y)
    refine ⟨x, ?_⟩
    change s • f x = y
    change f x = s⁻¹ • y at hx
    rw [hx, smul_inv_smul₀ hs]
  refine ⟨LinearIsometryEquiv.ofSurjective (U.isometryOfInner hU) hUsurj, fun x y => ?_⟩
  have h := congrArg (fun L : RepresentationSpace σ.dim →ₗ[ℂ] RepresentationSpace π.dim =>
    L y) (T.isIntertwining' x)
  change f (σ.representation.act x y) = π.representation.act x (f y) at h
  change s • f (σ.representation.act x y) = π.representation.act x (s • f y)
  rw [h]
  exact ((matrixHom π.representation x).toEuclideanLin.map_smul s (f y)).symm

section Averaging

local instance (d e : ℕ) : ContinuousENorm (Matrix (Fin d) (Fin e) ℂ) :=
  inferInstanceAs (ContinuousENorm (Fin d → Fin e → ℂ))

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

private def conjugated {d e : ℕ} (π : MatrixRepresentation G d)
    (σ : MatrixRepresentation G e) (A : Matrix (Fin d) (Fin e) ℂ) (x : G) :
    Matrix (Fin d) (Fin e) ℂ :=
  matrixHom π x * A * (matrixHom σ x)ᴴ

omit [IsTopologicalGroup G] [T2Space G] in
private theorem conjugated_integrable {d e : ℕ} (π : MatrixRepresentation G d)
    (σ : MatrixRepresentation G e) (A : Matrix (Fin d) (Fin e) ℂ) :
    Integrable (conjugated π σ A) μ := by
  have h : Continuous (conjugated π σ A) :=
    ((matrixHom_continuous π).matrix_mul continuous_const).matrix_mul
      (matrixHom_continuous σ).matrix_conjTranspose
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def average {d e : ℕ} (π : MatrixRepresentation G d)
    (σ : MatrixRepresentation G e) (A : Matrix (Fin d) (Fin e) ℂ) :
    Matrix (Fin d) (Fin e) ℂ :=
  ∫ x, conjugated π σ A x ∂μ

omit [T2Space G] in
private theorem average_intertwines [μ.IsMulLeftInvariant] {d e : ℕ}
    (π : MatrixRepresentation G d) (σ : MatrixRepresentation G e)
    (A : Matrix (Fin d) (Fin e) ℂ) (a : G) :
    matrixHom π a * average μ π σ A = average μ π σ A * matrixHom σ a := by
  let L : Matrix (Fin d) (Fin e) ℂ →L[ℂ] Matrix (Fin d) (Fin e) ℂ :=
    ((mulRightLinearMap (Fin d) ℂ (matrixHom σ a)ᴴ).comp
      (mulLeftLinearMap (Fin e) ℂ (matrixHom π a))).toContinuousLinearMap
  have h : matrixHom π a * average μ π σ A * (matrixHom σ a)ᴴ = average μ π σ A := by
    calc
      _ = ∫ x, L (conjugated π σ A x) ∂μ :=
        (L.integral_comp_comm (conjugated_integrable μ π σ A)).symm
      _ = ∫ x, conjugated π σ A (a * x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        change matrixHom π a * (matrixHom π x * A * (matrixHom σ x)ᴴ) *
          (matrixHom σ a)ᴴ = conjugated π σ A (a * x)
        simp only [conjugated, map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = average μ π σ A := integral_mul_left_eq_self (conjugated π σ A) a
  calc
    _ = (matrixHom π a * average μ π σ A * (matrixHom σ a)ᴴ) * matrixHom σ a := by
      rw [Matrix.mul_assoc (matrixHom π a * average μ π σ A),
        matrixHom_adjoint_mul, Matrix.mul_one]
    _ = _ := congrArg (fun M => M * matrixHom σ a) h

open SchurOrthogonalitySpecs (modelCoefficient normalizedModelCoefficientLp)

omit [IsTopologicalGroup G] [T2Space G] in
private theorem average_trace {d : ℕ} (π : MatrixRepresentation G d)
    (A : Matrix (Fin d) (Fin d) ℂ) : (average μ π π A).trace = A.trace := by
  let L : Matrix (Fin d) (Fin d) ℂ →L[ℂ] ℂ :=
    (Matrix.traceLinearMap (Fin d) ℂ ℂ).toContinuousLinearMap
  calc
    _ = ∫ x, L (conjugated π π A x) ∂μ :=
      (L.integral_comp_comm (conjugated_integrable μ π π A)).symm
    _ = ∫ _ : G, A.trace ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      change (matrixHom π x * A * (matrixHom π x)ᴴ).trace = A.trace
      rw [Matrix.trace_mul_cycle, matrixHom_adjoint_mul, Matrix.one_mul]
    _ = A.trace := by simp [integral_const, Measure.real]

omit [IsTopologicalGroup G] [T2Space G] in
private theorem average_entry (π σ : IrreducibleMatrixModel G)
    (i j : Fin π.dim) (k l : Fin σ.dim) :
    average μ π.representation σ.representation (Matrix.single j l 1) i k =
      ∫ x, modelCoefficient π i j x * conj (modelCoefficient σ k l x) ∂μ := by
  let E : Matrix (Fin π.dim) (Fin σ.dim) ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin σ.dim => ℂ) k).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin π.dim => Fin σ.dim → ℂ) i)
  calc
    _ = ∫ x, E (conjugated π.representation σ.representation (Matrix.single j l 1) x) ∂μ :=
      (E.integral_comp_comm (conjugated_integrable μ _ _ _)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      change (matrixHom π.representation x * Matrix.single j l (1 : ℂ) *
        (matrixHom σ.representation x)ᴴ) i k =
          matrixHom π.representation x i j * conj (matrixHom σ.representation x k l)
      rw [Matrix.mul_apply, Finset.sum_eq_single l]
      · simp
      · intro a _ ha
        rw [Matrix.mul_single_apply_of_ne (1 : ℂ) j l i a ha, zero_mul]
      · simp

variable [μ.IsMulLeftInvariant]

omit [T2Space G] in
private theorem average_self (π : IrreducibleMatrixModel G)
    (A : Matrix (Fin π.dim) (Fin π.dim) ℂ) :
    average μ π.representation π.representation A = (A.trace * (π.dim : ℂ)⁻¹) • 1 := by
  obtain ⟨c, hc⟩ := commuting_matrix_scalar π _ (average_intertwines μ _ _ A)
  have ht := average_trace μ π.representation A
  rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
  have hd : (π.dim : ℂ) ≠ 0 := by exact_mod_cast π.2.2.1.ne'
  rw [hc, ← ht, mul_assoc, mul_inv_cancel₀ hd, mul_one]

/-- Schur orthogonality for two entries of the same irreducible representation. -/
theorem selfOrthogonality : SchurOrthogonalitySpecs.selfOrthogonality.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _ π i j k l
  rw [← average_entry μ, average_self μ]
  by_cases hj : j = l
  · subst l
    simp [Matrix.smul_apply, Matrix.one_apply]
  · simp [Matrix.trace_single_eq_of_ne j l (1 : ℂ) hj, hj]

/-- Schur orthogonality for two inequivalent irreducible representations. -/
theorem inequivalentOrthogonality : SchurOrthogonalitySpecs.inequivalentOrthogonality.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _ π σ hne i j k l
  rw [← average_entry μ]
  have hzero : average μ π.representation σ.representation (Matrix.single j l 1) = 0 := by
    by_contra hn
    obtain ⟨U, hU⟩ :=
      equivalent_of_nonzero_intertwiner π σ _ hn (average_intertwines μ _ _ _)
    apply hne
    refine ⟨U.symm, fun x v => U.injective ?_⟩
    simp only [LinearIsometryEquiv.apply_symm_apply, hU]
  rw [hzero]
  rfl

private theorem representatives_pairing
    {I : Type v} (rep : I → IrreducibleMatrixModel G)
    (hrep : ∀ ⦃p q⦄, p ≠ q →
      ¬ UnitarilyEquivalent (rep p).representation.act (rep q).representation.act)
    (a b : Σ p : I, Fin (rep p).dim × Fin (rep p).dim) [Decidable (a = b)] :
    (∫ x, modelCoefficient (rep a.1) a.2.1 a.2.2 x *
      conj (modelCoefficient (rep b.1) b.2.1 b.2.2 x) ∂μ) =
      if a = b then ((rep a.1).dim : ℂ)⁻¹ else 0 := by
  rcases a with ⟨p, i, j⟩
  rcases b with ⟨q, k, l⟩
  by_cases hpq : p = q
  · subst q
    rw [selfOrthogonality G μ (rep p) i j k l]
    have h : (⟨p, (i, j)⟩ : Σ p : I, Fin (rep p).dim × Fin (rep p).dim) =
        ⟨p, (k, l)⟩ ↔ i = k ∧ j = l := by simp
    rw [ite_congr (propext h.symm) (fun _ => rfl) (fun _ => rfl)]
  · rw [inequivalentOrthogonality G μ (rep p) (rep q) (hrep hpq) i j k l]
    exact (ite_eq_right (fun h => hpq (congrArg Sigma.fst h))).symm

/-- The integral of the product of two coefficients on the common unitary dual. -/
theorem coefficientOrthogonality : SchurOrthogonalitySpecs.coefficientOrthogonality.{u} := by
  classical
  intro G _ _ _ _ _ _ _ μ _ _ a b
  have hpair := representatives_pairing μ UnitaryDual.representative
    (fun p q h => representativesInequivalent G p q h) a b
  calc
    _ = @ite ℂ (a = b) (Classical.propDecidable (a = b)) (a.1.dim : ℂ)⁻¹ 0 := hpair
    _ = _ := ite_congr rfl (fun _ => rfl) (fun _ => rfl)

omit [IsTopologicalGroup G] [T2Space G] [μ.IsMulLeftInvariant] in
private theorem normalized_pairing
    (π σ : IrreducibleMatrixModel G) (i j : Fin π.dim) (k l : Fin σ.dim) :
    ⟪normalizedModelCoefficientLp μ σ k l, normalizedModelCoefficientLp μ π i j⟫_ℂ =
      ((Real.sqrt (π.dim : ℝ) : ℂ) * (Real.sqrt (σ.dim : ℝ) : ℂ)) *
        (∫ x, modelCoefficient π i j x * conj (modelCoefficient σ k l x) ∂μ) := by
  rw [normalizedModelCoefficientLp, normalizedModelCoefficientLp, ContinuousMap.inner_toLp,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [ContinuousMap.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

/-- Normalized coefficients of a family of inequivalent irreducibles are orthonormal in L². -/
theorem orthonormalRepresentatives : SchurOrthogonalitySpecs.orthonormalRepresentatives.{u,v} := by
  classical
  intro G _ _ _ _ _ _ _ μ _ _ I rep hrep
  apply orthonormal_iff_ite.mpr
  intro a b
  rw [normalized_pairing, representatives_pairing μ rep hrep b a]
  by_cases h : a = b
  · subst b
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    have hd : ((rep a.1).dim : ℂ) ≠ 0 := by exact_mod_cast (rep a.1).2.2.1.ne'
    simpa using mul_inv_cancel₀ hd
  · simp [h, Ne.symm h]

/-- The normalized coefficients on the common unitary dual form an orthonormal family in L². -/
theorem orthonormalCoefficients : SchurOrthogonalitySpecs.orthonormalCoefficients.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _
  exact orthonormalRepresentatives G μ (UnitaryDual G) UnitaryDual.representative
    (fun p q h => representativesInequivalent G p q h)

end Averaging

end

end AN06.Groups.SchurOrthogonality
