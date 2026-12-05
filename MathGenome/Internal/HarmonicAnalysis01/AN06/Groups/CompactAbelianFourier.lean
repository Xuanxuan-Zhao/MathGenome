import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CompactAbelianFourier
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.UniformMatrixInversion
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CompactAbelianCharacters
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.MatrixPlancherel
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.UniformMatrixInversion
/-! Scalar Fourier analysis for compact Hausdorff abelian groups. -/

namespace AN06.Groups.CompactAbelianFourier

open Filter MeasureTheory
open CompactAbelianFourierSpecs
open MatrixFourierSpecs
open scoped ComplexConjugate ENNReal Topology

universe u

theorem characterBasis_conditional : characterBasisProp.{u} :=
  ⟨CompactAbelianCharacters.discreteDual, CompactAbelianCharacters.charactersSeparatePoints,
    CompactAbelianCharacters.orthonormalCharacters, CompactAbelianCharacters.hilbertBasis⟩

private theorem traceNorm_eq_entry {d : ℕ} (hd : d = 1)
    (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    traceNormValue A = ‖A i i‖ := by
  subst d
  let T := Matrix.toEuclideanLin A
  let c := A i i
  have hA : A = c • 1 := by
    ext j k
    rw [Subsingleton.elim j i, Subsingleton.elim k i]
    simp [c]
  have hT : T = c • LinearMap.id := by
    simpa [T, Matrix.toLpLin_one] using congrArg Matrix.toEuclideanLin hA
  have hTT : LinearMap.adjoint T ∘ₗ T = (c * conj c) • LinearMap.id := by
    simp only [hT, map_smulₛₗ, LinearMap.adjoint_id, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.id_comp, smul_smul]
  let hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  let hs := T.isSymmetric_adjoint_comp_self
  let v := hs.eigenvectorBasis hn i
  have hv : v ≠ 0 := by
    intro hz
    have hnorm := hs.eigenvectorBasis hn |>.orthonormal.norm_eq_one i
    change ‖v‖ = 1 at hnorm
    simp [hz] at hnorm
  have he := hs.apply_eigenvectorBasis hn i
  change (LinearMap.adjoint T ∘ₗ T) v = (hs.eigenvalues hn i : ℂ) • v at he
  have he' : (c * conj c) • v = (hs.eigenvalues hn i : ℂ) • v := by
    have hval := congrArg (fun S : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] _ => S v) hTT
    exact hval.symm.trans he
  have heigen : (hs.eigenvalues hn i : ℂ) = (‖c‖ ^ 2 : ℝ) := calc
    _ = c * conj c := (smul_left_injective ℂ hv he').symm
    _ = _ := by simpa only [Complex.ofReal_pow] using Complex.mul_conj' c
  have hsq : T.singularValues i ^ 2 = ‖c‖ ^ 2 := by
    rw [T.sq_singularValues_fin hn i]
    exact Complex.ofReal_injective heigen
  change (∑ j : Fin 1, T.singularValues j) = ‖c‖
  rw [Fintype.sum_eq_single i (fun j hji => (hji (Subsingleton.elim j i)).elim)]
  exact (sq_eq_sq₀ (T.singularValues_nonneg i) (norm_nonneg c)).mp hsq

private theorem matrixFourier_hilbertSchmidt
    {d : ℕ} (hd : d = 1) (A : Matrix (Fin d) (Fin d) ℂ) (z : ℂ)
    (h : ∀ i j, A i j = z) : (d : ℝ) * hilbertSchmidtSqValue A = ‖z‖ ^ 2 := by
  subst d
  simp [hilbertSchmidtSqValue, h]

private theorem matrix_inverse_term {d : ℕ} (hd : d = 1)
    (A B : Matrix (Fin d) (Fin d) ℂ) (a b : ℂ)
    (hA : ∀ i j, A i j = a) (hB : ∀ i j, B i j = b) :
    (d : ℂ) * (A * B).trace = a * b := by
  subst d
  simp [Matrix.trace, Matrix.mul_apply, hA, hB]

section Counting

variable {α β : Type u} [MeasurableSpace β] [DiscreteMeasurableSpace β]

private theorem count_eLpNorm (g : β → ℂ) :
    eLpNorm g 2 Measure.count = (∑' b, ENNReal.ofReal (‖g b‖ ^ 2)) ^ (1 / (2 : ℝ)) := by
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (Measurable.of_discrete (f := g)).aestronglyMeasurable, lintegral_count, htwo]
  simp only [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

private theorem memLp_count (g : β → ℂ) :
    MemLp g 2 Measure.count ↔ Summable (fun b => ‖g b‖ ^ 2) := by
  have hpos : 0 < (1 / (2 : ℝ)) := by norm_num
  have hr (x : ℝ≥0∞) : x ^ (1 / (2 : ℝ)) ≠ ⊤ ↔ x ≠ ⊤ :=
    not_congr (ENNReal.rpow_eq_top_iff_of_pos hpos)
  rw [MemLp, count_eLpNorm, lt_top_iff_ne_top, hr]
  refine ⟨fun h => ?_, Summable.tsum_ofReal_ne_top⟩
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal h

private theorem memℓp_two (g : α → ℂ) :
    Memℓp g 2 ↔ Summable (fun a => ‖g a‖ ^ 2) := by
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by rw [htwo]; norm_num), htwo]
  simp only [Real.rpow_two]

private theorem reindex_memLp (e : α ≃ β) (a : lp (fun _ : α => ℂ) 2) :
    MemLp (fun b => a (e.symm b)) 2 Measure.count :=
  (memLp_count _).mpr (e.symm.summable_iff.mpr ((memℓp_two _).mp (lp.memℓp a)))

/-- Counting L² has exactly the square-summable coordinates, even for uncountable indices. -/
private noncomputable def countCoordinates (e : α ≃ β) :
    lp (fun _ : α => ℂ) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.count : Measure β) := by
  let F (a : lp (fun _ : α => ℂ) 2) := (reindex_memLp e a).toLp _
  have hF (a : lp (fun _ : α => ℂ) 2) (b : β) : F a b = a (e.symm b) :=
    Measure.ae_count_iff.mp (MemLp.coeFn_toLp (reindex_memLp e a)) b
  let inv (g : Lp ℂ 2 (Measure.count : Measure β)) : lp (fun _ : α => ℂ) 2 :=
    ⟨fun a => g (e a), (memℓp_two _).mpr (e.summable_iff.mpr
      ((memLp_count _).mp (Lp.memLp g)))⟩
  refine
    { toFun := F
      invFun := inv
      left_inv := fun a => Subtype.ext (funext fun i => by
        change F a (e i) = a i
        rw [hF, e.symm_apply_apply])
      right_inv := fun g => Lp.ext (Measure.ae_count_iff.mpr fun b => by
        rw [hF]
        change g (e (e.symm b)) = g b
        rw [e.apply_symm_apply])
      map_add' := fun a b => Lp.ext (Measure.ae_count_iff.mpr fun i => by
        rw [hF, Measure.ae_count_iff.mp (Lp.coeFn_add (F a) (F b)) i]
        change a (e.symm i) + b (e.symm i) = F a i + F b i
        rw [hF, hF])
      map_smul' := fun c a => Lp.ext (Measure.ae_count_iff.mpr fun i => by
        change F (c • a) i = (c • F a) i
        rw [hF, Measure.ae_count_iff.mp (Lp.coeFn_smul c (F a)) i]
        change c • a (e.symm i) = c • F a i
        rw [hF])
      norm_map' := fun a => ?_ }
  change ‖F a‖ = ‖a‖
  have hsum := (memLp_count _).mp (reindex_memLp e a)
  have hae : ⇑(F a) =ᵐ[Measure.count] (fun b => a (e.symm b)) := MemLp.coeFn_toLp (reindex_memLp e a)
  rw [Lp.norm_def, eLpNorm_congr_ae hae, count_eLpNorm,
    ← ENNReal.toReal_rpow, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _),
    e.symm.tsum_eq (fun i => ‖a i‖ ^ 2)]
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa only [htwo, Real.rpow_two] using
    (lp.norm_eq_tsum_rpow (p := 2) (by rw [htwo]; norm_num) a).symm

private theorem countCoordinates_apply (e : α ≃ β) (a : lp (fun _ : α => ℂ) 2) (b : β) :
    countCoordinates e a b = a (e.symm b) := by
  change ((reindex_memLp e a).toLp _) b = _
  exact Measure.ae_count_iff.mp (MemLp.coeFn_toLp (reindex_memLp e a)) b

end Counting

section Compact

variable {G : Type u} [TopologicalSpace G] [CommGroup G]

private theorem dual_dim (π : UnitaryDual G) : π.dim = 1 :=
  CompactAbelianCharacters.irreducibleMatrixDimension π.representative

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private theorem matrixFourier_entry (f : CompactL2 G) {χ : PontryaginDual G}
    {π : UnitaryDual G} {i j : Fin π.dim}
    (h : compactMatrixCoefficient (⟨π, j, i⟩ : CoefficientIndex G) =
      CompactAbelianCharacterSpecs.characterContinuous χ) :
    matrixFourierL2Value f π i j = coefficient f χ := by
  change (∫ x, f x * conj (compactMatrixCoefficient (⟨π, j, i⟩ : CoefficientIndex G) x)
    ∂compactHaarMeasure G) = _
  rw [h]
  rfl

private theorem finiteInverse_eq (f : CompactL2 G) (e : UnitaryDual G ≃ PontryaginDual G)
    (he : ∀ (π : UnitaryDual G) (i j : Fin π.dim),
      compactMatrixCoefficient (⟨π, i, j⟩ : CoefficientIndex G) =
        CompactAbelianCharacterSpecs.characterContinuous (e π))
    (s : Finset (UnitaryDual G)) :
    finiteInverseValue (matrixFourierL2Value f) s = ∑ π ∈ s, inverseTerm f (e π) := by
  ext x
  change (∑ π ∈ s, (π.dim : ℂ) * (matrixFourierL2Value f π * (π.representation x).val).trace) = _
  rw [ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  exact matrix_inverse_term (dual_dim π) _ _ _ _
    (fun i j => matrixFourier_entry f (he π j i))
    (fun i j => congrArg (fun g : C(G, ℂ) => g x) (he π i j))

private theorem scalarParseval (f : CompactL2 G) :
    Summable (fun χ => ‖coefficient f χ‖ ^ 2) ∧ ‖f‖ ^ 2 = ∑' χ, ‖coefficient f χ‖ ^ 2 := by
  obtain ⟨e, he⟩ := CompactAbelianCharacters.unitaryDualEquivCharacters G
  have hblock (π : UnitaryDual G) :
      (π.dim : ℝ) * hilbertSchmidtSqValue (matrixFourierL2Value f π) =
        ‖coefficient f (e π)‖ ^ 2 :=
    matrixFourier_hilbertSchmidt (dual_dim π) _ _ (fun i j => matrixFourier_entry f (he π j i))
  have hm : MatrixPlancherelSpecs.parsevalProp.{u} := @MatrixFourier.parseval
  obtain ⟨hs, hn⟩ := hm f
  simp only [hblock] at hs hn
  exact ⟨e.summable_iff.mp hs, hn.trans (e.tsum_eq (fun χ => ‖coefficient f χ‖ ^ 2))⟩

private theorem scalarInversionL2 (f : CompactL2 G) :
    HasSum (fun χ => compactContinuousToLp G 2 (inverseTerm f χ)) f := by
  obtain ⟨e, he⟩ := CompactAbelianCharacters.unitaryDualEquivCharacters G
  apply e.hasSum_iff.mp
  have hm : MatrixPlancherelSpecs.inversionL2Prop.{u} := @MatrixFourier.inversionL2
  simpa only [HasSum, SummationFilter.unconditional_filter, Function.comp_apply,
    finiteInverse_eq f e he, map_sum] using hm f

end Compact

theorem plancherel_conditional : plancherelProp.{u} := by
  intro G _ _ _ _ _ _ _
  let : MeasurableSpace (PontryaginDual G) := ⊤
  obtain ⟨e, he⟩ := CompactAbelianCharacters.coefficientIndexEquivCharacters G
  have hm : MatrixPlancherelSpecs.unitaryProp.{u} := @MatrixFourier.unitary
  obtain ⟨F, hF, _, _⟩ := hm (G := G)
  refine ⟨F.trans (countCoordinates e), ?_, ?_⟩
  · intro f χ
    change countCoordinates e (F f) χ = _
    rw [countCoordinates_apply]
    let k := e.symm χ
    change F f k = _
    rw [congrFun (hF f) k]
    have hcoeff := matrixFourier_entry f (i := k.2.2) (j := k.2.1) (he k)
    change (Real.sqrt (k.1.dim : ℝ) : ℂ) * matrixFourierL2Value f k.1 k.2.2 k.2.1 = _
    rw [hcoeff, dual_dim, e.apply_symm_apply]
    simp
  · intro f
    obtain ⟨hs, hn⟩ := scalarParseval f
    exact ⟨hs, hn, scalarInversionL2 f⟩

theorem uniformInversion_conditional
    (weightedTrace_lt_top : UniformMatrixInversionSpecs.weightedTraceSum_lt_top_iffProp.{u})
    (uniformMatrixInversion : UniformMatrixInversionSpecs.uniformInversionProp.{u}) :
    uniformInversionProp.{u} := by
  intro G _ _ _ _ _ _ _ f habs
  obtain ⟨e, he⟩ := CompactAbelianCharacters.unitaryDualEquivCharacters G
  have hblock (π : UnitaryDual G) :
      (π.dim : ℝ) * traceNormValue (matrixFourierL2Value f π) = ‖coefficient f (e π)‖ := by
    let i : Fin π.dim := ⟨0, representativeDimension G π⟩
    rw [traceNorm_eq_entry (dual_dim π) _ i, matrixFourier_entry f (he π i i), dual_dim]
    simp
  have htrace : weightedTraceSumValue (matrixFourierL2Value f) < ⊤ := by
    apply (weightedTrace_lt_top _).mpr
    simp_rw [hblock]
    change Summable ((fun χ => ‖coefficient f χ‖) ∘ e)
    exact e.summable_iff.mpr habs
  obtain ⟨g, hg, hrep, huniq⟩ := uniformMatrixInversion f htrace
  refine ⟨g, e.hasSum_iff.mp ?_, hrep, huniq⟩
  simpa only [HasSum, SummationFilter.unconditional_filter, Function.comp_apply,
    finiteInverse_eq f e he] using hg

end AN06.Groups.CompactAbelianFourier

universe v8_closure_f2c6c1b4c8e73c25_u0
theorem _root_.«AN06».«Groups».«CompactAbelianFourier».«characterBasis» : _root_.«AN06».«Groups».«CompactAbelianFourierSpecs».«characterBasisProp».{v8_closure_f2c6c1b4c8e73c25_u0} :=
  @_root_.«AN06».«Groups».«CompactAbelianFourier».«characterBasis_conditional».{v8_closure_f2c6c1b4c8e73c25_u0}
theorem _root_.«AN06».«Groups».«CompactAbelianFourier».«plancherel» : _root_.«AN06».«Groups».«CompactAbelianFourierSpecs».«plancherelProp».{v8_closure_f2c6c1b4c8e73c25_u0} :=
  @_root_.«AN06».«Groups».«CompactAbelianFourier».«plancherel_conditional».{v8_closure_f2c6c1b4c8e73c25_u0}
theorem _root_.«AN06».«Groups».«CompactAbelianFourier».«uniformInversion» : _root_.«AN06».«Groups».«CompactAbelianFourierSpecs».«uniformInversionProp».{v8_closure_f2c6c1b4c8e73c25_u0} :=
  @_root_.«AN06».«Groups».«CompactAbelianFourier».«uniformInversion_conditional».{v8_closure_f2c6c1b4c8e73c25_u0} (@_root_.«AN06».«Groups».«MatrixFourier».«weightedTraceSum_lt_top_iff».{v8_closure_f2c6c1b4c8e73c25_u0}) (@_root_.«AN06».«Groups».«MatrixFourier».«uniformInversion».{v8_closure_f2c6c1b4c8e73c25_u0})
