import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.MatrixFourierInversion
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.UniformMatrixInversion
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.MatrixPlancherel
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.MatrixConvolution

import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.UniformMatrixInversion
namespace AN06.Groups.MatrixFourier

universe u

/-- Assemble the compact-group matrix transform theorem from matrix Plancherel,
the trace-summability recovery theorem and the L¹ identities. -/
theorem matrixInversionAndPlancherel_conditional.{uMatrix}
    (uniformInversion : UniformMatrixInversionSpecs.uniformInversionProp.{uMatrix})
    (weightedTraceSum_lt_top_iff : UniformMatrixInversionSpecs.weightedTraceSum_lt_top_iffProp.{uMatrix}) :
    MatrixFourierInversionSpecs.matrixInversionAndPlancherelProp.{uMatrix} := by
  intro G _ _ _ _ _ _ _
  obtain ⟨F, hcoord, hmatrix, hinverse⟩ := unitary (G := G)
  refine ⟨fun _ _ _ _ => rfl, ⟨F, hcoord, hmatrix, norm_sq, hinverse⟩, ?_,
    fun f => (parseval f).2, inversionL2, ?_,
    MatrixConvolution.matrixFourierL1_convolution, MatrixConvolution.matrixFourierL1_involution⟩
  · intro A
    constructor
    · rintro ⟨f, rfl⟩
      exact (parseval f).1
    · intro hA
      let a : MatrixHilbertSum G := ⟨scaledEntries A, (scaledEntries_mem A).2 hA⟩
      refine ⟨F.symm a, ?_⟩
      change matrixFourierL2 (F.symm a) = A
      rw [← hmatrix (F.symm a), F.apply_symm_apply]
      exact toMatrices_scaledEntries A _
  · intro f hf
    exact uniformInversion f ((weightedTraceSum_lt_top_iff _).2 hf)

open Filter MeasureTheory MatrixFourierInversionSpecs
open MatrixFourierSpecs (hilbertSchmidtSqValue traceNormValue)
open PeterWeylSpecs (RepresentativeCoefficientIndex)
open SchurOrthogonalitySpecs (modelCoefficient)
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

universe v

section Representatives

variable {G : Type u} [TopologicalSpace G] [Group G]
  {I : Type v} {rep : I → IrreducibleMatrixModel G}

local notation "μ" => compactHaarMeasure G

private noncomputable def dimensionScale (p : I) : ℂ := (Real.sqrt ((rep p).dim : ℝ) : ℂ)

private theorem dimensionScale_ne (p : I) : dimensionScale (rep := rep) p ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr (rep p).2.2.1)).ne'

private noncomputable def weightedEntries (A : RepresentativeMatrices rep)
    (k : RepresentativeCoefficientIndex rep) : ℂ :=
  dimensionScale (rep := rep) k.1 * A k.1 k.2.2 k.2.1

private theorem sum_weightedEntries (A : RepresentativeMatrices rep) (p : I) :
    (∑' ij : Fin (rep p).dim × Fin (rep p).dim, ‖weightedEntries A ⟨p, ij⟩‖ ^ 2) =
      ((rep p).dim : ℝ) * hilbertSchmidtSqValue (A p) := by
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp only [weightedEntries, dimensionScale, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    hilbertSchmidtSqValue, Finset.mul_sum]
  exact Finset.sum_comm

private theorem weightedEntries_mem (A : RepresentativeMatrices rep) :
    Memℓp (weightedEntries A) 2 ↔
      Summable (fun p => ((rep p).dim : ℝ) * hilbertSchmidtSqValue (A p)) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [memℓp_gen_iff hp]
  simp only [htwo, Real.rpow_two]
  rw [summable_sigma_of_nonneg (fun _ => sq_nonneg _)]
  simpa only [sum_weightedEntries] using
    (and_iff_right (fun p : I => (hasSum_fintype
      (fun ij : Fin (rep p).dim × Fin (rep p).dim => ‖weightedEntries A ⟨p, ij⟩‖ ^ 2)).summable))

private theorem norm_sq_representative (a : RepresentativeHilbertSum rep) :
    ‖a‖ ^ 2 = ∑' p, ((rep p).dim : ℝ) * hilbertSchmidtSqValue (representativeMatrices rep a p) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hnorm : ‖a‖ ^ (2 : ℕ) = ∑' k, ‖a k‖ ^ (2 : ℕ) := by
    simpa only [htwo, Real.rpow_two] using lp.norm_rpow_eq_tsum hp a
  have ha : Summable (fun k => ‖a k‖ ^ 2) := by
    simpa only [htwo, Real.rpow_two] using (memℓp_gen_iff hp).mp (lp.memℓp a)
  have hentry (k : RepresentativeCoefficientIndex rep) :
      weightedEntries (representativeMatrices rep a) k = a k :=
    mul_div_cancel₀ _ (dimensionScale_ne k.1)
  calc
    ‖a‖ ^ 2 = ∑' k, ‖a k‖ ^ (2 : ℕ) := hnorm
    _ = ∑' p, ∑' ij, ‖a ⟨p, ij⟩‖ ^ (2 : ℕ) := ha.tsum_sigma' (fun _ => (hasSum_fintype _).summable)
    _ = _ := by simp only [← sum_weightedEntries, hentry]

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private theorem hilbertCoordinates
    (b : HilbertBasis (RepresentativeCoefficientIndex rep) ℂ (CompactL2 G))
    (hb : ∀ k, b k = compactContinuousToLp G 2
      (dimensionScale (rep := rep) k.1 • modelCoefficient (rep k.1) k.2.1 k.2.2))
    (f : CompactL2 G) :
    (b.repr f : RepresentativeCoefficientIndex rep → ℂ) = weightedEntries (representativeFourier rep ⇑f) := by
  funext k
  rw [b.repr_apply_apply, hb, map_smul]
  change _ = dimensionScale (rep := rep) k.1 *
    ∫ x, f x * conj (modelCoefficient (rep k.1) k.2.1 k.2.2 x) ∂μ
  calc
    _ = dimensionScale (rep := rep) k.1 *
        ⟪compactContinuousToLp G 2 (modelCoefficient (rep k.1) k.2.1 k.2.2), f⟫_ℂ :=
      inner_smul_real_left (𝕜 := ℂ) _ _ _
    _ = _ := by
      apply congrArg (dimensionScale (rep := rep) k.1 * ·)
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [compactContinuousToLp_ae G 2 (modelCoefficient (rep k.1) k.2.1 k.2.2)] with x hx
      rw [hx, RCLike.inner_apply]

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem trace_is_basis_block (a : RepresentativeHilbertSum rep) (p : I) :
    representativeTrace rep (representativeMatrices rep a) p =
      ∑ ij : Fin (rep p).dim × Fin (rep p).dim,
        a ⟨p, ij⟩ • (dimensionScale (rep := rep) p • modelCoefficient (rep p) ij.1 ij.2) := by
  ext x
  rw [Fintype.sum_prod_type]
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  let d := (rep p).dim
  change (d : ℂ) * (representativeMatrices rep a p * ((rep p).representation x).val).trace =
    ∑ i : Fin d, ∑ j : Fin d, a ⟨p, i, j⟩ * (dimensionScale (rep := rep) p * ((rep p).representation x).val i j)
  rw [Matrix.trace_mul_comm, Matrix.trace, Finset.mul_sum]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : dimensionScale (rep := rep) p * dimensionScale (rep := rep) p = (d : ℂ) := by
    unfold dimensionScale
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (rep p).dim)
  rw [← hs]
  change _ * (_ * (a ⟨p, i, j⟩ / dimensionScale (rep := rep) p)) = _
  field_simp [dimensionScale_ne p]

private theorem representativeL2Inverse
    (b : HilbertBasis (RepresentativeCoefficientIndex rep) ℂ (CompactL2 G))
    (hb : ∀ k, b k = compactContinuousToLp G 2
      (dimensionScale (rep := rep) k.1 • modelCoefficient (rep k.1) k.2.1 k.2.2))
    (a : RepresentativeHilbertSum rep) :
    Tendsto (fun s : Finset I => compactContinuousToLp G 2
      (∑ p ∈ s, representativeTrace rep (representativeMatrices rep a) p)) atTop (𝓝 (b.repr.symm a)) := by
  have hs := (b.hasSum_repr_symm a).sigma (fun p : I =>
    hasSum_fintype (fun ij : Fin (rep p).dim × Fin (rep p).dim => a ⟨p, ij⟩ • b ⟨p, ij⟩))
  simpa only [HasSum, SummationFilter.unconditional_filter, trace_is_basis_block, map_sum, map_smul, hb]
    using hs

private theorem representativeUniformInverse
    (traceBound : UniformMatrixInversionSpecs.norm_trace_mul_unitaryProp)
    (f : CompactL2 G)
    (h₂ : Tendsto (fun s : Finset I => compactContinuousToLp G 2
      (∑ p ∈ s, representativeTrace rep (representativeFourier rep ⇑f) p)) atTop (𝓝 f))
    (htr : Summable (fun p => ((rep p).dim : ℝ) * traceNormValue (representativeFourier rep ⇑f p))) :
    ∃ g : C(G, ℂ),
      Tendsto (fun s : Finset I => ∑ p ∈ s, representativeTrace rep (representativeFourier rep ⇑f) p)
        atTop (𝓝 g) ∧ ⇑g =ᵐ[μ] ⇑f ∧ ∀ h : C(G, ℂ), ⇑h =ᵐ[μ] ⇑f → h = g := by
  let term := representativeTrace rep (representativeFourier rep ⇑f)
  have hs : Summable term := htr.of_norm_bounded fun p => (term p).norm_le_of_nonempty.mpr fun x => by
    change ‖((rep p).dim : ℂ) * _‖ ≤ ((rep p).dim : ℝ) * traceNormValue _
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (traceBound _ ((rep p).representation x)) (Nat.cast_nonneg _)
  let g : C(G, ℂ) := ∑' p, term p
  have ht : Tendsto (fun s : Finset I => ∑ p ∈ s, term p) atTop (𝓝 g) := hs.hasSum
  have hmapped := (compactContinuousToLp G 2).continuous.continuousAt.tendsto.comp ht
  have heq : compactContinuousToLp G 2 g = f := tendsto_nhds_unique hmapped h₂
  have hg := compactContinuousToLp_ae G 2 g
  rw [heq] at hg
  refine ⟨g, ht, hg.symm, fun h hh => compactContinuousToLp_injective G 2 ?_⟩
  exact Lp.ext ((compactContinuousToLp_ae G 2 h).trans (hh.trans (hg.trans
    (compactContinuousToLp_ae G 2 g).symm)))

open Specs.AN06.Groups.ConvolutionData (convolutionValue involutionValue)

private theorem representativeFourier_congr {f g : G → ℂ} (h : f =ᵐ[μ] g) :
    representativeFourier rep f = representativeFourier rep g := by
  funext p i j
  exact integral_congr_ae (h.mono fun x hx => congrArg (· * _) hx)

private theorem representativeFourierL1_convolution (f g : CompactL1 G) :
    ∃! h : CompactL1 G, (⇑h =ᵐ[μ] convolutionValue μ ⇑f ⇑g) ∧
      ∀ p, representativeFourier rep ⇑h p =
        representativeFourier rep ⇑g p * representativeFourier rep ⇑f p := by
  obtain ⟨h, ⟨hh, _⟩, _⟩ := CompactConvolution.convolutionL1 G f g
  refine ⟨h, ⟨hh, ?_⟩, fun k hk => Lp.ext (hk.1.trans hh.symm)⟩
  rw [representativeFourier_congr hh]
  intro p
  let π := (rep p).representation
  let e (i j : Fin (rep p).dim) : C(G, ℂ) :=
    ⟨fun x => (Matrix.conjTranspose (π x).val) i j,
      π.continuous.subtype_val.matrix_conjTranspose.matrix_elem i j⟩
  have he (i j : Fin (rep p).dim) (y z : G) : e i j (y * z) = ∑ k, e k j y * e i k z := by
    change (Matrix.conjTranspose (π (y * z)).val) i j = _
    rw [map_mul]
    change (Matrix.conjTranspose ((π y).val * (π z).val)) i j = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  ext i j
  rw [Matrix.mul_apply]
  change (∫ x, ConvolutionData.convolution μ ⇑f ⇑g x * e i j x ∂μ) = _
  rw [CompactConvolution.integralConvolutionFinite G (rep p).dim f g (e i j)
    (fun k => e k j) (fun k => e i k) (memLp_one_iff_integrable.mp (Lp.memLp f))
    (memLp_one_iff_integrable.mp (Lp.memLp g)) (he i j)]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem representativeFourierL1_involution (f : CompactL1 G) :
    ∃! h : CompactL1 G, (⇑h =ᵐ[μ] involutionValue ⇑f) ∧
      ∀ p, representativeFourier rep ⇑h p =
        Matrix.conjTranspose (representativeFourier rep ⇑f p) := by
  have hf := memLp_one_iff_integrable.mp (Lp.memLp f)
  let hi := memLp_one_iff_integrable.mpr (CompactConvolution.involutionIntegrable G ⇑f hf).1
  let h := hi.toLp (involutionValue ⇑f)
  have hh : ⇑h =ᵐ[μ] involutionValue ⇑f := hi.coeFn_toLp
  refine ⟨h, ⟨hh, ?_⟩, fun k hk => Lp.ext (hk.1.trans hh.symm)⟩
  rw [representativeFourier_congr hh]
  intro p
  let π := (rep p).representation
  ext i j
  change (∫ x, involutionValue ⇑f x * (Matrix.conjTranspose (π x).val) i j ∂μ) =
    star (∫ x, f x * (Matrix.conjTranspose (π x).val) j i ∂μ)
  have hp : MeasurePreserving (fun x : G => x⁻¹) μ μ := Haar.compactHaar_measurePreserving_inv G
  let integrand := fun x => involutionValue ⇑f x * (Matrix.conjTranspose (π x).val) i j
  calc
    _ = ∫ x, integrand x⁻¹ ∂μ :=
      (hp.integral_comp (Homeomorph.inv G).measurableEmbedding integrand).symm
    _ = ∫ x, star (f x * (Matrix.conjTranspose (π x).val) j i) ∂μ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only [integrand, involutionValue]
      rw [inv_inv, map_inv]
      have hinv : ((π x)⁻¹).val = Matrix.conjTranspose (π x).val := rfl
      rw [hinv, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_apply, star_mul, star_star, mul_comm]
    _ = _ := integral_conj

end Representatives

/-- The matrix transform theorem holds in the coordinates of any exhaustive,
pairwise inequivalent family of irreducible representations. -/
theorem matrixInversionAndPlancherelRepresentatives_conditional.{uRep, vRep}
    (traceBound : UniformMatrixInversionSpecs.norm_trace_mul_unitaryProp) :
    MatrixFourierInversionSpecs.matrixInversionAndPlancherelRepresentativesProp.{uRep, vRep} := by
  intro G _ _ _ _ _ _ _ I rep hexhaust hinequivalent
  obtain ⟨b, hb⟩ := PeterWeyl.hilbertBasisRepresentatives G I rep hexhaust hinequivalent
  have hc (f : CompactL2 G) := hilbertCoordinates b hb f
  have hmatrix (f : CompactL2 G) : representativeMatrices rep (b.repr f) = representativeFourier rep ⇑f := by
    funext p i j
    change b.repr f ⟨p, j, i⟩ / dimensionScale (rep := rep) p = _
    rw [congrFun (hc f) ⟨p, j, i⟩]
    exact mul_div_cancel_left₀ _ (dimensionScale_ne p)
  have h₂ (f : CompactL2 G) : Tendsto (fun s : Finset I => compactContinuousToLp G 2
      (∑ p ∈ s, representativeTrace rep (representativeFourier rep ⇑f) p)) atTop (𝓝 f) := by
    simpa only [hmatrix, LinearIsometryEquiv.symm_apply_apply] using representativeL2Inverse b hb (b.repr f)
  refine ⟨⟨b.repr, hmatrix, norm_sq_representative, representativeL2Inverse b hb⟩, ?_, ?_, h₂,
    fun f => representativeUniformInverse traceBound f (h₂ f),
    representativeFourierL1_convolution, representativeFourierL1_involution⟩
  · intro A
    constructor
    · rintro ⟨f, rfl⟩
      exact (weightedEntries_mem _).1 (hc f ▸ lp.memℓp (b.repr f))
    · intro hA
      let a : RepresentativeHilbertSum rep := ⟨weightedEntries A, (weightedEntries_mem A).2 hA⟩
      refine ⟨b.repr.symm a, ?_⟩
      rw [← hmatrix, LinearIsometryEquiv.apply_symm_apply]
      funext p i j
      exact mul_div_cancel_left₀ _ (dimensionScale_ne p)
  · intro f
    simpa only [hmatrix, LinearIsometryEquiv.norm_map] using norm_sq_representative (b.repr f)

end AN06.Groups.MatrixFourier

universe v8_closure_a220839abcf82e19_u0 v8_closure_a220839abcf82e19_u1
theorem _root_.«AN06».«Groups».«MatrixFourier».«matrixInversionAndPlancherel» : _root_.«AN06».«Groups».«MatrixFourierInversionSpecs».«matrixInversionAndPlancherelProp».{v8_closure_a220839abcf82e19_u0} :=
  @_root_.«AN06».«Groups».«MatrixFourier».«matrixInversionAndPlancherel_conditional».{v8_closure_a220839abcf82e19_u0} (@_root_.«AN06».«Groups».«MatrixFourier».«uniformInversion».{v8_closure_a220839abcf82e19_u0}) (@_root_.«AN06».«Groups».«MatrixFourier».«weightedTraceSum_lt_top_iff».{v8_closure_a220839abcf82e19_u0})
theorem _root_.«AN06».«Groups».«MatrixFourier».«matrixInversionAndPlancherelRepresentatives» : _root_.«AN06».«Groups».«MatrixFourierInversionSpecs».«matrixInversionAndPlancherelRepresentativesProp».{v8_closure_a220839abcf82e19_u0, v8_closure_a220839abcf82e19_u1} :=
  @_root_.«AN06».«Groups».«MatrixFourier».«matrixInversionAndPlancherelRepresentatives_conditional».{v8_closure_a220839abcf82e19_u0, v8_closure_a220839abcf82e19_u1} (@_root_.«AN06».«Groups».«MatrixFourier».«norm_trace_mul_unitary»)
