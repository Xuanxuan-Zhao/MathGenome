import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.UniformMatrixInversion
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.MatrixPlancherel
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.Trace

/-! Uniform matrix Fourier inversion under trace-norm summability. -/

namespace AN06.Groups.MatrixFourier

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace NNReal Topology

universe u

private theorem toEuclideanLin_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ _ _ A B

/-- The trace against a unitary is bounded by the sum of singular values. -/
theorem norm_trace_mul_unitary {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : ‖(A * U.val).trace‖ ≤ traceNorm A := by
  let E := EuclideanSpace ℂ (Fin d)
  let T : E →ₗ[ℂ] E := A.toEuclideanLin
  let V : E →ₗ[ℂ] E := U.val.toEuclideanLin
  have hV : V.adjoint ∘ₗ V = LinearMap.id := by
    change U.val.toEuclideanLin.adjoint ∘ₗ U.val.toEuclideanLin = LinearMap.id
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul,
      ← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self U,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  have hVnorm (v : E) : ‖V v‖ = ‖v‖ := by
    have hinner : ⟪V v, V v⟫_ℂ = ⟪v, v⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, hV, LinearMap.id_apply]
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (V v), norm_eq_sqrt_re_inner (𝕜 := ℂ) v, hinner]
  have hd : Module.finrank ℂ E = d := finrank_euclideanSpace_fin
  let hT := T.isSymmetric_adjoint_comp_self
  let b := hT.eigenvectorBasis hd
  have hTnorm (i : Fin d) : ‖T (b i)‖ = T.singularValues (i : ℕ) := by
    have heigen : (T.adjoint ∘ₗ T) (b i) = (hT.eigenvalues hd i : ℂ) • b i :=
      hT.apply_eigenvectorBasis hd i
    have hinner : ⟪T (b i), T (b i)⟫_ℂ = (hT.eigenvalues hd i : ℂ) := by
      rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, heigen, inner_smul_right,
        inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one i]
      simp
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner, T.singularValues_fin hd]
    rfl
  have htrace : (A * U.val).trace = ∑ i : Fin d, ⟪b i, V (T (b i))⟫_ℂ := by
    calc
      (A * U.val).trace = LinearMap.trace ℂ E ((U.val * A).toEuclideanLin) := by
        rw [Matrix.trace_mul_comm A U.val, Matrix.toEuclideanLin_eq_toLin_orthonormal,
          Matrix.trace_toLin_eq]
      _ = Matrix.trace (LinearMap.toMatrixOrthonormal b (V ∘ₗ T)) := by
        rw [toEuclideanLin_mul, LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
        rfl
      _ = _ := by simp only [Matrix.trace, Matrix.diag_apply,
        LinearMap.toMatrixOrthonormal_apply_apply, LinearMap.comp_apply]
  rw [htrace]
  calc
    ‖∑ i : Fin d, ⟪b i, V (T (b i))⟫_ℂ‖ ≤ ∑ i : Fin d, ‖⟪b i, V (T (b i))⟫_ℂ‖ :=
      norm_sum_le _ _
    _ ≤ traceNorm A := by
      unfold traceNorm
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [b.orthonormal.norm_eq_one i, hVnorm, hTnorm, one_mul] using
        (norm_inner_le_norm (𝕜 := ℂ) (b i) (V (T (b i))))

/-- Finiteness of the extended sum is equivalent to ordinary summability of the weights. -/
theorem weightedTraceSum_lt_top_iff {G : Type u} [TopologicalSpace G] [Monoid G]
    (A : MatrixFamily G) :
    weightedTraceSum A < ⊤ ↔
      Summable (fun π : UnitaryDual G => (π.dim : ℝ) * traceNorm (A π)) := by
  let w (π : UnitaryDual G) : ℝ≥0 :=
    ⟨(π.dim : ℝ) * traceNorm (A π), mul_nonneg (Nat.cast_nonneg _) (traceNorm_nonneg _)⟩
  have hw (π : UnitaryDual G) :
      (w π : ℝ≥0∞) = (π.dim : ℝ≥0∞) * ENNReal.ofReal (traceNorm (A π)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ((π.dim : ℝ) * traceNorm (A π)) = _
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  unfold weightedTraceSum
  simp_rw [← hw, lt_top_iff_ne_top]
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The matrix Fourier inverse converges in supremum norm under trace summability. -/
theorem uniformInversion (f : CompactL2 G) (hf : weightedTraceSum (matrixFourierL2 f) < ⊤) :
    ∃ g : C(G, ℂ),
      Tendsto (fun s : Finset (UnitaryDual G) => finiteInverse (matrixFourierL2 f) s)
        atTop (𝓝 g) ∧
      ⇑g =ᵐ[compactHaarMeasure G] ⇑f ∧
      ∀ h : C(G, ℂ), ⇑h =ᵐ[compactHaarMeasure G] ⇑f → h = g := by
  let A := matrixFourierL2 f
  let block (π : UnitaryDual G) := finiteInverse A {π}
  have hblock (π : UnitaryDual G) (x : G) :
      block π x = (π.dim : ℂ) * (A π * (π.representation x).val).trace :=
    Finset.sum_singleton _ _
  have hsum : Summable block := by
    refine Summable.of_norm_bounded ((weightedTraceSum_lt_top_iff A).mp hf) fun π => ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (Nat.cast_nonneg _) (traceNorm_nonneg _))).mpr ?_
    intro x
    rw [hblock, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_trace_mul_unitary _ _) (Nat.cast_nonneg _)
  have hpartial (s : Finset (UnitaryDual G)) : (∑ π ∈ s, block π) = finiteInverse A s := by
    ext x
    change ContinuousMap.evalCLM ℂ x (∑ π ∈ s, block π) = _
    simp only [map_sum, ContinuousMap.evalCLM_apply, hblock]
    rfl
  let g := ∑' π, block π
  have hg : Tendsto (fun s : Finset (UnitaryDual G) => finiteInverse A s) atTop (𝓝 g) := by
    simpa only [HasSum, SummationFilter.unconditional_filter, hpartial] using hsum.hasSum
  have hclass : compactContinuousToLp G 2 g = f :=
    tendsto_nhds_unique (((compactContinuousToLp G 2).continuous.tendsto g).comp hg) (inversionL2 f)
  have hae : ⇑g =ᵐ[compactHaarMeasure G] ⇑f := by
    rw [← hclass]
    exact (compactContinuousToLp_ae G 2 g).symm
  refine ⟨g, hg, hae, fun h hh => compactContinuousToLp_injective G 2 ?_⟩
  rw [hclass]
  exact Lp.ext ((compactContinuousToLp_ae G 2 h).trans hh)

end AN06.Groups.MatrixFourier
