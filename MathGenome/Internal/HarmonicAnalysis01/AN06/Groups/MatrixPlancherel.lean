import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.MatrixPlancherel
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.MatrixFourierData
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.PeterWeyl

/-! Matrix Plancherel and inversion for normalized Haar measure. -/

namespace AN06.Groups.MatrixFourier

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

universe u

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private theorem basisCoordinate
    (b : HilbertBasis (CoefficientIndex G) ℂ (CompactL2 G))
    (hb : ∀ k, b k = compactContinuousToLp G 2
      ((Real.sqrt (k.1.dim : ℝ) : ℂ) • compactMatrixCoefficient k))
    (f : CompactL2 G) (k : CoefficientIndex G) :
    b.repr f k = scaledEntries (matrixFourierL2 f) k := by
  change b.repr f k = (Real.sqrt (k.1.dim : ℝ) : ℂ) *
    (∫ x, f x * conj (compactMatrixCoefficient k x) ∂compactHaarMeasure G)
  rw [b.repr_apply_apply, hb, map_smul]
  calc
    _ = (Real.sqrt (k.1.dim : ℝ) : ℂ) *
        ⟪compactContinuousToLp G 2 (compactMatrixCoefficient k), f⟫_ℂ := by
      exact inner_smul_real_left (𝕜 := ℂ) _ _ _
    _ = _ := by
      apply congrArg ((Real.sqrt (k.1.dim : ℝ) : ℂ) * ·)
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [compactContinuousToLp_ae G 2 (compactMatrixCoefficient k)] with x hx
      rw [hx, RCLike.inner_apply]

private theorem finiteBasisSum_eq
    (b : HilbertBasis (CoefficientIndex G) ℂ (CompactL2 G))
    (hb : ∀ k, b k = compactContinuousToLp G 2
      ((Real.sqrt (k.1.dim : ℝ) : ℂ) • compactMatrixCoefficient k))
    (A : MatrixFamily G) (s : Finset (UnitaryDual G)) :
    (∑ π ∈ s, ∑ ij : Fin π.dim × Fin π.dim, scaledEntries A ⟨π, ij⟩ • b ⟨π, ij⟩) =
      compactContinuousToLp G 2 (finiteInverse A s) := by
  simp only [hb, ← map_smul, ← map_sum]
  apply congrArg (compactContinuousToLp G 2)
  ext x
  change (ContinuousMap.evalCLM ℂ x) (∑ π ∈ s, ∑ ij : Fin π.dim × Fin π.dim,
    scaledEntries A ⟨π, ij⟩ •
      ((Real.sqrt (π.dim : ℝ) : ℂ) • compactMatrixCoefficient ⟨π, ij⟩)) = finiteInverse A s x
  simp only [map_sum]
  change (∑ π ∈ s, ∑ ij : Fin π.dim × Fin π.dim,
    (scaledEntries A ⟨π, ij⟩ •
      ((Real.sqrt (π.dim : ℝ) : ℂ) • compactMatrixCoefficient ⟨π, ij⟩)) x) =
    ∑ π ∈ s, (π.dim : ℂ) * (A π * (π.representation x).val).trace
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Fintype.sum_prod_type, Matrix.trace, Finset.mul_sum, Finset.sum_comm]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ((Real.sqrt (π.dim : ℝ) : ℂ) * A π i j) *
      ((Real.sqrt (π.dim : ℝ) : ℂ) * (π.representation x).val j i) =
    (π.dim : ℂ) * (A π i j * (π.representation x).val j i)
  have hsqrt : (Real.sqrt (π.dim : ℝ) : ℂ) * (Real.sqrt (π.dim : ℝ) : ℂ) = (π.dim : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg π.dim)
  rw [← hsqrt]
  ac_rfl

/-- The normalized, transposed matrix entries give the unitary coordinates of the
integral transform, whose inverse is the net of finite matrix trace sums. -/
theorem unitary :
    ∃ F : CompactL2 G ≃ₗᵢ[ℂ] MatrixHilbertSum G,
      (∀ f, (F f : CoefficientIndex G → ℂ) = scaledEntries (matrixFourierL2 f)) ∧
      (∀ f, toMatrices (F f) = matrixFourierL2 f) ∧
      ∀ a : MatrixHilbertSum G,
        Tendsto (fun s : Finset (UnitaryDual G) =>
          compactContinuousToLp G 2 (finiteInverse (toMatrices a) s)) atTop (𝓝 (F.symm a)) := by
  obtain ⟨b, hb⟩ := PeterWeyl.hilbertBasis G
  have hcoord (f : CompactL2 G) :
      (b.repr f : CoefficientIndex G → ℂ) = scaledEntries (matrixFourierL2 f) :=
    funext (basisCoordinate b hb f)
  refine ⟨b.repr, hcoord, ?_, ?_⟩
  · intro f
    have hmem : Memℓp (scaledEntries (matrixFourierL2 f)) 2 :=
      hcoord f ▸ lp.memℓp (b.repr f)
    have heq : b.repr f = (⟨scaledEntries (matrixFourierL2 f), hmem⟩ : MatrixHilbertSum G) :=
      Subtype.ext (hcoord f)
    rw [heq, toMatrices_scaledEntries]
  · intro a
    have hsum : HasSum (fun π : UnitaryDual G =>
        ∑ ij : Fin π.dim × Fin π.dim, a ⟨π, ij⟩ • b ⟨π, ij⟩) (b.repr.symm a) :=
      (b.hasSum_repr_symm a).sigma (fun π => hasSum_fintype _)
    have hpartial (s : Finset (UnitaryDual G)) :
        (∑ π ∈ s, ∑ ij : Fin π.dim × Fin π.dim, a ⟨π, ij⟩ • b ⟨π, ij⟩) =
          compactContinuousToLp G 2 (finiteInverse (toMatrices a) s) := by
      simpa only [scaledEntries_toMatrices] using finiteBasisSum_eq b hb (toMatrices a) s
    simpa only [HasSum, SummationFilter.unconditional_filter, hpartial] using hsum

/-- Parseval for the integral matrix transform with dimension weights. -/
theorem parseval (f : CompactL2 G) :
    Summable (fun π : UnitaryDual G => (π.dim : ℝ) * hilbertSchmidtSq (matrixFourierL2 f π)) ∧
    ‖f‖ ^ 2 = ∑' π : UnitaryDual G, (π.dim : ℝ) * hilbertSchmidtSq (matrixFourierL2 f π) := by
  obtain ⟨F, hcoord, hmatrix, _⟩ := unitary (G := G)
  refine ⟨(scaledEntries_mem _).mp (hcoord f ▸ lp.memℓp (F f)), ?_⟩
  simpa only [F.norm_map, hmatrix f] using norm_sq (F f)

/-- The inverse trace sums of the integral transform converge in Haar L². -/
theorem inversionL2 (f : CompactL2 G) :
    Tendsto (fun s : Finset (UnitaryDual G) =>
      compactContinuousToLp G 2 (finiteInverse (matrixFourierL2 f) s)) atTop (𝓝 f) := by
  obtain ⟨F, _, hmatrix, hinverse⟩ := unitary (G := G)
  simpa only [hmatrix f, F.symm_apply_apply] using hinverse (F f)

end AN06.Groups.MatrixFourier
