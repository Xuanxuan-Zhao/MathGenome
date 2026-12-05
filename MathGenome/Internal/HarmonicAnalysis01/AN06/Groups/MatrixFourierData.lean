import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.MatrixFourierData
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.Haar
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.UnitaryRepresentationData

/-! Coefficient matrices, weighted Hilbert coordinates, and finite inverse sums. -/

namespace AN06.Groups.MatrixFourier

open MeasureTheory
open Haar (compactHaar)
open scoped BigOperators ENNReal

universe u

abbrev MatrixFamily (G : Type u) [TopologicalSpace G] [Monoid G] :=
  MatrixFourierSpecs.MatrixFamily G

noncomputable abbrev MatrixHilbertSum (G : Type u) [TopologicalSpace G] [Monoid G] : Type u :=
  MatrixFourierSpecs.MatrixHilbertSum G

/-- The sum of the squared norms of the entries. -/
noncomputable def hilbertSchmidtSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2

section Blocks

variable {G : Type u} [TopologicalSpace G] [Monoid G]

/-- At coefficient index (π,i,j), use the (j,i) matrix entry with its dimension factor. -/
noncomputable def scaledEntries (A : MatrixFamily G) (k : CoefficientIndex G) : ℂ :=
  (Real.sqrt (k.1.dim : ℝ) : ℂ) * A k.1 k.2.2 k.2.1

/-- Recover the matrix entries from the Hilbert coordinates. -/
noncomputable def toMatrices (a : MatrixHilbertSum G) : MatrixFamily G :=
  fun π i j => a ⟨π, j, i⟩ / (Real.sqrt (π.dim : ℝ) : ℂ)

private theorem dimensionFactor_ne_zero (π : UnitaryDual G) :
    (Real.sqrt (π.dim : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast representativeDimension G π))

@[simp] theorem scaledEntries_toMatrices (a : MatrixHilbertSum G) :
    scaledEntries (toMatrices a) = (a : CoefficientIndex G → ℂ) := by
  funext ⟨π, i, j⟩
  exact mul_div_cancel₀ _ (dimensionFactor_ne_zero π)

@[simp] theorem toMatrices_scaledEntries (A : MatrixFamily G) (hA : Memℓp (scaledEntries A) 2) :
    toMatrices (⟨scaledEntries A, hA⟩ : MatrixHilbertSum G) = A := by
  funext π i j
  exact mul_div_cancel_left₀ _ (dimensionFactor_ne_zero π)

private theorem sum_scaledEntries_sq (A : MatrixFamily G) (π : UnitaryDual G) :
    (∑' ij : Fin π.dim × Fin π.dim, ‖scaledEntries A ⟨π, ij⟩‖ ^ 2) =
      (π.dim : ℝ) * hilbertSchmidtSq (A π) := by
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp only [scaledEntries, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hilbertSchmidtSq, Finset.mul_sum]
  exact Finset.sum_comm

theorem scaledEntries_mem (A : MatrixFamily G) :
    Memℓp (scaledEntries A) 2 ↔
      Summable (fun π => (π.dim : ℝ) * hilbertSchmidtSq (A π)) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  simp only [htwo, Real.rpow_two]
  rw [summable_sigma_of_nonneg (fun _ => sq_nonneg _)]
  simp only [sum_scaledEntries_sq]
  exact and_iff_right (fun _ => (hasSum_fintype _).summable)

/-- The transported Hilbert norm is the dimension-weighted Hilbert–Schmidt norm. -/
theorem norm_sq (a : MatrixHilbertSum G) :
    ‖a‖ ^ 2 = ∑' π, (π.dim : ℝ) * hilbertSchmidtSq (toMatrices a π) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hnorm : ‖a‖ ^ 2 = ∑' k, ‖a k‖ ^ 2 := by
    simpa only [htwo, Real.rpow_two] using lp.norm_rpow_eq_tsum hp a
  have ha : Summable (fun k => ‖a k‖ ^ 2) := by
    simpa only [htwo, Real.rpow_two] using (memℓp_gen_iff hp).mp (lp.memℓp a)
  rw [hnorm, ha.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  simp only [← sum_scaledEntries_sq, scaledEntries_toMatrices]

end Blocks

section Transform

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The entrywise integral against the adjoint of the representative matrix. -/
noncomputable def matrixFourier (f : G → ℂ) : MatrixFamily G :=
  fun π i j => ∫ x, f x * (Matrix.conjTranspose (π.representation x).val) i j ∂(compactHaar G)

noncomputable def matrixFourierL1 (f : Lp ℂ 1 (compactHaar G)) : MatrixFamily G :=
  matrixFourier (f : G → ℂ)

noncomputable def matrixFourierL2 (f : Lp ℂ 2 (compactHaar G)) : MatrixFamily G :=
  matrixFourier (f : G → ℂ)

theorem integrable_fourierEntry {f : G → ℂ} (hf : Integrable f (compactHaar G))
    (π : UnitaryDual G) (i j : Fin π.dim) :
    Integrable (fun x => f x * (Matrix.conjTranspose (π.representation x).val) i j)
      (compactHaar G) := by
  let c : G → ℂ := fun x => (Matrix.conjTranspose (π.representation x).val) i j
  have hc : Continuous c :=
    π.representation.continuous.subtype_val.matrix_conjTranspose.matrix_elem i j
  obtain ⟨B, hB⟩ := (isCompact_range hc.norm).bddAbove
  exact hf.mul_bdd hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hB (Set.mem_range_self x))

theorem matrixFourier_congr_ae {f g : G → ℂ} (h : f =ᵐ[compactHaar G] g) :
    matrixFourier f = matrixFourier g := by
  funext π i j
  apply integral_congr_ae
  exact h.mono (fun x hx => congrArg (· * (Matrix.conjTranspose (π.representation x).val) i j) hx)

theorem matrixFourierL2_agrees (f : Lp ℂ 2 (compactHaar G)) :
    ∃ g : Lp ℂ 1 (compactHaar G), (g : G → ℂ) =ᵐ[compactHaar G] (f : G → ℂ) ∧
      matrixFourierL2 f = matrixFourierL1 g := by
  have h : MemLp (f : G → ℂ) 1 (compactHaar G) := (Lp.memLp f).mono_exponent (by norm_num)
  exact ⟨h.toLp f, h.coeFn_toLp, matrixFourier_congr_ae h.coeFn_toLp.symm⟩

end Transform

/-- The inverse partial sum over a finite set of representatives. -/
noncomputable def finiteInverse {G : Type u} [TopologicalSpace G] [Monoid G]
    (A : MatrixFamily G) (s : Finset (UnitaryDual G)) : C(G, ℂ) :=
  ⟨fun x => ∑ π ∈ s, (π.dim : ℂ) * (A π * (π.representation x).val).trace,
    continuous_finsetSum _ fun π _ =>
      continuous_const.mul
        ((continuous_const.matrix_mul π.representation.continuous.subtype_val).matrix_trace)⟩

/-- The sum of the singular values of the matrix acting on its Euclidean model. -/
noncomputable def traceNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ k : Fin d, (Matrix.toEuclideanLin A).singularValues (k : ℕ)

theorem traceNorm_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ traceNorm A :=
  Finset.sum_nonneg fun k _ => (Matrix.toEuclideanLin A).singularValues_nonneg k

/-- The dimension-weighted trace sum, allowing the value infinity. -/
noncomputable def weightedTraceSum {G : Type u} [TopologicalSpace G] [Monoid G]
    (A : MatrixFamily G) : ℝ≥0∞ :=
  ∑' π, (π.dim : ℝ≥0∞) * ENNReal.ofReal (traceNorm (A π))

end AN06.Groups.MatrixFourier
