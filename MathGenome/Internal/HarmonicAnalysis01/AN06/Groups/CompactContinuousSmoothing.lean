import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CompactContinuousSmoothing
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CompactRightRegular
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.ConvolutionData
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.UnitaryRepresentationData
import Mathlib.Topology.UrysohnsLemma

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

namespace AN06.Groups

universe u

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

local instance : IsProbabilityMeasure (compactHaarMeasure G) :=
  Haar.compactHaar_probability G

local instance : (compactHaarMeasure G).IsHaarMeasure :=
  Haar.compactHaar_isHaarMeasure G

private def leftMulInv (x : G) : G ≃ₜ G :=
  (Homeomorph.inv G).trans (Homeomorph.mulLeft x)

private theorem leftMulInv_preserving (x : G) :
    MeasurePreserving (leftMulInv x) (compactHaarMeasure G) (compactHaarMeasure G) :=
  (Haar.compactHaar_measurePreserving_mul_left G x).comp
    (Haar.compactHaar_measurePreserving_inv G)

private def kernelSection (k : C(G, ℂ)) (x : G) : C(G, ℂ) :=
  ⟨fun y => star (k (x * y⁻¹)),
    (k.continuous.comp (continuous_const.mul continuous_inv)).star⟩

omit [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_kernelSection (k : C(G, ℂ)) :
    Continuous (kernelSection k) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (k.continuous.comp (continuous_fst.mul continuous_snd.inv)).star

private noncomputable def kernelSectionL2 (k : C(G, ℂ)) (x : G) : CompactL2 G :=
  compactContinuousToLp G 2 (kernelSection k x)

private theorem continuous_kernelSectionL2 (k : C(G, ℂ)) :
    Continuous (kernelSectionL2 k) :=
  (compactContinuousToLp G 2).continuous.comp (continuous_kernelSection k)

private theorem norm_kernelSectionL2 (k : C(G, ℂ)) (x : G) :
    ‖kernelSectionL2 k x‖ = ‖compactContinuousToLp G 2 k‖ := by
  let F : G → ℂ := k ∘ leftMulInv x
  have hF : AEStronglyMeasurable F (compactHaarMeasure G) :=
    (k.continuous.comp (leftMulInv x).continuous).aestronglyMeasurable
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  calc
    eLpNorm (kernelSectionL2 k x : G → ℂ) 2 (compactHaarMeasure G) =
        eLpNorm F 2 (compactHaarMeasure G) := by
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hF ?_
      filter_upwards [compactContinuousToLp_ae G 2 (kernelSection k x)] with y hy
      change ‖kernelSectionL2 k x y‖ = ‖k (x * y⁻¹)‖
      rw [show kernelSectionL2 k x y = star (k (x * y⁻¹)) from hy, norm_star]
    _ = eLpNorm k 2 (compactHaarMeasure G) :=
      eLpNorm_comp_measurePreserving k.continuous.aestronglyMeasurable (leftMulInv_preserving x)
    _ = eLpNorm (compactContinuousToLp G 2 k : G → ℂ) 2 (compactHaarMeasure G) :=
      eLpNorm_congr_ae (compactContinuousToLp_ae G 2 k).symm

private noncomputable def smoothingContinuous (k : C(G, ℂ)) (f : CompactL2 G) : C(G, ℂ) :=
  ⟨fun x => ⟪kernelSectionL2 k x, f⟫_ℂ, (continuous_kernelSectionL2 k).inner continuous_const⟩

private theorem smoothingContinuous_apply (k : C(G, ℂ)) (f : CompactL2 G) (x : G) :
    smoothingContinuous k f x = ⟪kernelSectionL2 k x, f⟫_ℂ := rfl

private noncomputable def smoothingLinear (k : C(G, ℂ)) : CompactL2 G →ₗ[ℂ] C(G, ℂ) where
  toFun := smoothingContinuous k
  map_add' f g := ContinuousMap.ext fun x => by
    simp only [ContinuousMap.add_apply, smoothingContinuous_apply, inner_add_right]
  map_smul' c f := ContinuousMap.ext fun x => by
    simp only [RingHom.id_apply, ContinuousMap.smul_apply, smoothingContinuous_apply,
      inner_smul_right, smul_eq_mul]

private theorem smoothingLinear_apply (k : C(G, ℂ)) (f : CompactL2 G) (x : G) :
    smoothingLinear k f x = ⟪kernelSectionL2 k x, f⟫_ℂ := rfl

private theorem smoothingLinear_bound (k : C(G, ℂ)) (f : CompactL2 G) :
    ‖smoothingLinear k f‖ ≤ ‖compactContinuousToLp G 2 k‖ * ‖f‖ := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro x
  rw [smoothingLinear_apply]
  rw [← norm_kernelSectionL2 k x]
  exact norm_inner_le_norm _ _

/-- The continuous representative of convolution on the left by a continuous kernel. -/
noncomputable def compactSmoothing (k : C(G, ℂ)) : CompactL2 G →L[ℂ] C(G, ℂ) :=
  (smoothingLinear k).mkContinuous _ (smoothingLinear_bound k)

private theorem compactSmoothing_apply (k : C(G, ℂ)) (f : CompactL2 G) (x : G) :
    compactSmoothing k f x = ⟪kernelSectionL2 k x, f⟫_ℂ := rfl

private theorem kernelInner_ae (k : C(G, ℂ)) (f : CompactL2 G) (x : G) :
    (fun y => ⟪kernelSectionL2 k x y, f y⟫_ℂ) =ᵐ[compactHaarMeasure G]
      fun y => k (x * y⁻¹) * f y := by
  filter_upwards [compactContinuousToLp_ae G 2 (kernelSection k x)] with y hy
  have h : kernelSectionL2 k x y = star (k (x * y⁻¹)) := hy
  rw [h, RCLike.inner_apply']
  change star (star (k (x * y⁻¹))) * f y = _
  rw [star_star]

theorem compactSmoothing_formula (k : C(G, ℂ)) : IsCompactSmoothing k (compactSmoothing k) :=
  fun f x => by
    rw [compactSmoothing_apply, L2.inner_def]
    exact integral_congr_ae (kernelInner_ae k f x)

private theorem smoothing_unique {k : C(G, ℂ)} {T U : CompactL2 G →L[ℂ] C(G, ℂ)}
    (hT : IsCompactSmoothing k T) (hU : IsCompactSmoothing k U) : T = U :=
  ContinuousLinearMap.ext fun f => ContinuousMap.ext fun x => (hT f x).trans (hU f x).symm

theorem smoothingExists : CompactContinuousSmoothingSpecs.smoothingExistsProp := by
  intro G _ _ _ _ _ _ _ k
  exact ⟨compactSmoothing k, compactSmoothing_formula k,
    fun _ hT => smoothing_unique hT (compactSmoothing_formula k)⟩

theorem smoothingNorm : CompactContinuousSmoothingSpecs.smoothingNormProp := by
  intro G _ _ _ _ _ _ _ k T hT
  rw [smoothing_unique hT (compactSmoothing_formula k)]
  exact (smoothingLinear k).mkContinuous_norm_le (norm_nonneg _) (smoothingLinear_bound k)

theorem smoothingConvolution : CompactContinuousSmoothingSpecs.smoothingConvolutionProp := by
  intro G _ _ _ _ _ _ _ k T hT f x
  have hint : Integrable (fun y => k (x * y⁻¹) * f y) (compactHaarMeasure G) :=
    (L2.integrable_inner (𝕜 := ℂ) (kernelSectionL2 k x) f).congr (kernelInner_ae k f x)
  have hM := leftMulInv_preserving x
  have hE := (leftMulInv x).measurableEmbedding
  let g : G → ℂ := fun y => k y * f (y⁻¹ * x)
  have hg (y : G) : g (leftMulInv x y) = k (x * y⁻¹) * f y := by
    change k (x * y⁻¹) * f ((x * y⁻¹)⁻¹ * x) = _
    simp [mul_assoc]
  refine ⟨hint, ?_, ?_⟩
  · apply (hM.integrable_comp_emb hE).mp
    exact hint.congr (Eventually.of_forall fun y => (hg y).symm)
  · change T f x = ConvolutionData.convolution (compactHaarMeasure G) k f x
    change T f x = ∫ y, g y ∂compactHaarMeasure G
    rw [hT, ← hM.integral_comp hE g]
    simp_rw [hg]

theorem smoothingIntertwines : CompactContinuousSmoothingSpecs.smoothingIntertwinesProp := by
  intro G _ _ _ _ _ _ _ k T hT ρ hρ a f
  ext x
  rw [rightTranslateContinuous_apply, hT, hT]
  let g : G → ℂ := fun y => k (x * a * y⁻¹) * f y
  have hM : MeasurePreserving (fun y => y * a) (compactHaarMeasure G) (compactHaarMeasure G) :=
    Haar.compactHaar_measurePreserving_mul_right G a
  have hE := (Homeomorph.mulRight a).measurableEmbedding
  change _ = ∫ y, g y ∂compactHaarMeasure G
  rw [← hM.integral_comp hE g]
  apply integral_congr_ae
  filter_upwards [hρ a f] with y hy
  change k (x * y⁻¹) * ρ a f y = k (x * a * (y * a)⁻¹) * f (y * a)
  simp [hy, mul_assoc]

private def leftTranslate (s : G) (f : C(G, ℂ)) : C(G, ℂ) :=
  ⟨fun x => f (s⁻¹ * x), f.continuous.comp (continuous_const.mul continuous_id)⟩

omit [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_leftTranslate (f : C(G, ℂ)) :
    Continuous (fun s => leftTranslate s f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (continuous_fst.inv.mul continuous_snd)

private theorem smoothing_continuous_input {k f : C(G, ℂ)} {T : CompactL2 G →L[ℂ] C(G, ℂ)}
    (hT : IsCompactSmoothing k T) (x : G) :
    T (compactContinuousToLp G 2 f) x = ∫ y, k y * f (y⁻¹ * x) ∂compactHaarMeasure G := by
  rw [(smoothingConvolution G k T hT (compactContinuousToLp G 2 f) x).2.2]
  have hM : MeasurePreserving (fun y => y⁻¹ * x) (compactHaarMeasure G) (compactHaarMeasure G) :=
    (Haar.compactHaar_measurePreserving_mul_right G x).comp (Haar.compactHaar_measurePreserving_inv G)
  change (∫ y, k y * compactContinuousToLp G 2 f (y⁻¹ * x) ∂compactHaarMeasure G) = _
  apply integral_congr_ae
  filter_upwards [hM.quasiMeasurePreserving.ae_eq_comp (compactContinuousToLp_ae G 2 f)]
    with y hy
  exact congrArg (k y * ·) hy

private theorem exists_symmetric_normalized_kernel (V : Set G) (hV : IsOpen V)
    (hVone : (1 : G) ∈ V) (hVinv : ∀ s ∈ V, s⁻¹ ∈ V) :
    ∃ k : C(G, ℝ),
      (∀ s, 0 ≤ k s) ∧ (∀ s, k s⁻¹ = k s) ∧ tsupport k ⊆ V ∧
      (∫ y, k y ∂compactHaarMeasure G) = 1 := by
  obtain ⟨φ, hφone, _, hφV, hφ⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (K := {(1 : G)}) isCompact_singleton hV
      (Set.singleton_subset_iff.mpr hVone)
  let ψ : C(G, ℝ) :=
    ⟨fun y => φ y + φ y⁻¹, φ.continuous.add (φ.continuous.comp continuous_inv)⟩
  have hψnonneg (y : G) : 0 ≤ ψ y := add_nonneg (hφ y).1 (hφ y⁻¹).1
  have hψone : ψ 1 = 2 := by
    have h : φ 1 = 1 := hφone (Set.mem_singleton _)
    change φ 1 + φ (1 : G)⁻¹ = 2
    simp [h]
    norm_num
  let mass := ∫ y, ψ y ∂compactHaarMeasure G
  have hmass : 0 < mass :=
    integral_pos_of_integrable_nonneg_nonzero ψ.continuous
      (ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hψnonneg (x := (1 : G)) (by rw [hψone]; norm_num)
  let k : C(G, ℝ) := ⟨fun y => ψ y / mass, ψ.continuous.div_const mass⟩
  refine ⟨k, fun y => div_nonneg (hψnonneg y) hmass.le, ?_, ?_, ?_⟩
  · intro y
    change (φ y⁻¹ + φ (y⁻¹)⁻¹) / mass = (φ y + φ y⁻¹) / mass
    rw [inv_inv, add_comm]
  · apply Set.Subset.trans (b := tsupport φ ∪ Inv.inv ⁻¹' tsupport φ)
    · apply closure_minimal _ ((isClosed_tsupport φ).union ((isClosed_tsupport φ).preimage continuous_inv))
      intro y hy
      by_contra hn
      simp only [Set.mem_union, Set.mem_preimage, not_or] at hn
      have hleft : φ y = 0 := by
        by_contra h
        exact hn.1 (subset_closure h)
      have hright : φ y⁻¹ = 0 := by
        by_contra h
        exact hn.2 (subset_closure h)
      apply hy
      change (φ y + φ y⁻¹) / mass = 0
      rw [hleft, hright, add_zero, zero_div]
    · rintro y (hy | hy)
      · exact hφV hy
      · simpa only [inv_inv] using hVinv y⁻¹ (hφV hy)
  · change (∫ y, ψ y / mass ∂compactHaarMeasure G) = 1
    rw [integral_div, div_self hmass.ne']

private theorem smoothing_error (f : C(G, ℂ)) (k : C(G, ℝ)) {ε : ℝ}
    (hnonneg : ∀ s, 0 ≤ k s) (hmass : (∫ y, k y ∂compactHaarMeasure G) = 1)
    (hsmall : ∀ s ∈ tsupport k, ‖leftTranslate s f - f‖ ≤ ε) :
    let kC : C(G, ℂ) := ⟨fun y => (k y : ℂ), Complex.continuous_ofReal.comp k.continuous⟩
    ‖compactSmoothing kC (compactContinuousToLp G 2 f) - f‖ ≤ ε := by
  let kC : C(G, ℂ) := ⟨fun y => (k y : ℂ), Complex.continuous_ofReal.comp k.continuous⟩
  change ‖compactSmoothing kC (compactContinuousToLp G 2 f) - f‖ ≤ ε
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro x
  let F : G → ℂ := fun s => kC s * f (s⁻¹ * x)
  let H : G → ℂ := fun s => kC s * f x
  have hintF : Integrable F (compactHaarMeasure G) :=
    (kC.continuous.mul (f.continuous.comp (continuous_inv.mul continuous_const)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintH : Integrable H (compactHaarMeasure G) :=
    (kC.continuous.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hH : (∫ y, H y ∂compactHaarMeasure G) = f x := by
    change (∫ y, (k y : ℂ) * f x ∂compactHaarMeasure G) = f x
    rw [integral_mul_const, integral_complex_ofReal (f := (k : G → ℝ)), hmass, Complex.ofReal_one, one_mul]
  change ‖compactSmoothing kC (compactContinuousToLp G 2 f) x - f x‖ ≤ ε
  rw [smoothing_continuous_input (compactSmoothing_formula kC), ← hH, ← integral_sub hintF hintH]
  calc
    ‖∫ y, F y - H y ∂compactHaarMeasure G‖ ≤ ∫ y, ε * k y ∂compactHaarMeasure G := by
      apply norm_integral_le_of_norm_le
      · exact (continuous_const.mul k.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · apply Eventually.of_forall
        intro s
        change ‖(k s : ℂ) * f (s⁻¹ * x) - (k s : ℂ) * f x‖ ≤ ε * k s
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg s), mul_comm ε]
        by_cases hs : s ∈ tsupport k
        · have hpoint := (ContinuousMap.norm_coe_le_norm (leftTranslate s f - f) x).trans (hsmall s hs)
          exact mul_le_mul_of_nonneg_left hpoint (hnonneg s)
        · have hz : k s = 0 := by
            by_contra h
            exact hs (subset_closure h)
          rw [hz, zero_mul, zero_mul]
    _ = ε := by rw [integral_const_mul, hmass, mul_one]

theorem smoothingApproximation : CompactContinuousSmoothingSpecs.smoothingApproximationProp := by
  intro G _ _ _ _ _ _ _ f ε hε U hU hUone
  let W : Set G := U ∩ {s | ‖leftTranslate s f - f‖ < ε}
  have hW : IsOpen W :=
    hU.inter (isOpen_lt (((continuous_leftTranslate f).sub continuous_const).norm) continuous_const)
  have hWone : (1 : G) ∈ W := by
    refine ⟨hUone, ?_⟩
    have h : leftTranslate 1 f = f := ContinuousMap.ext fun x => by
      change f ((1 : G)⁻¹ * x) = f x
      simp
    simpa only [Set.mem_ofPred_eq, h, sub_self, norm_zero] using hε
  let V : Set G := W ∩ Inv.inv ⁻¹' W
  have hV : IsOpen V := hW.inter (hW.preimage continuous_inv)
  have hVone : (1 : G) ∈ V := ⟨hWone, by simpa only [Set.mem_preimage, inv_one] using hWone⟩
  have hVinv : ∀ s ∈ V, s⁻¹ ∈ V := by
    rintro s ⟨hs, hs'⟩
    exact ⟨hs', by simpa only [Set.mem_preimage, inv_inv] using hs⟩
  obtain ⟨k, hk, hkinv, hksupp, hmass⟩ := exists_symmetric_normalized_kernel V hV hVone hVinv
  let kC : C(G, ℂ) := ⟨fun y => (k y : ℂ), Complex.continuous_ofReal.comp k.continuous⟩
  have hnear : ∀ s ∈ tsupport k, ‖leftTranslate s f - f‖ ≤ ε := fun s hs => (hksupp hs).1.2.le
  exact ⟨k, hk, hkinv, fun s hs => (hksupp hs).1.1, hmass, compactSmoothing kC,
    compactSmoothing_formula kC, smoothing_error f k hk hmass hnear⟩

private theorem unitary_apply_one (ρ : UnitaryRepresentation G (CompactL2 G)) (v : CompactL2 G) :
    ρ 1 v = v := by
  rw [map_one]
  rfl

private theorem unitary_apply_mul (ρ : UnitaryRepresentation G (CompactL2 G))
    (a b : G) (v : CompactL2 G) : ρ (a * b) v = ρ a (ρ b v) := by
  rw [map_mul]
  rfl

private noncomputable def restrictedRightEquiv
    (ρ : UnitaryRepresentation G (CompactL2 G)) (S : Submodule ℂ (CompactL2 G))
    (hS : ρ.IsInvariant S) (a : G) : S ≃ₗᵢ[ℂ] S where
  toLinearEquiv :=
    { (ρ a).toLinearMap.restrict (hS a) with
      invFun := compactRightActionOn ρ S hS a⁻¹
      left_inv := fun v => Subtype.ext (show ρ a⁻¹ (ρ a v) = (v : CompactL2 G) by
        rw [← unitary_apply_mul, inv_mul_cancel, unitary_apply_one])
      right_inv := fun v => Subtype.ext (show ρ a (ρ a⁻¹ v) = (v : CompactL2 G) by
        rw [← unitary_apply_mul, mul_inv_cancel, unitary_apply_one]) }
  norm_map' v := (ρ a).norm_map v

private noncomputable def restrictedRightRepresentation
    (ρ : UnitaryRepresentation G (CompactL2 G)) (S : Submodule ℂ (CompactL2 G))
    (hS : ρ.IsInvariant S) : UnitaryRepresentation G S where
  toMonoidHom :=
    { toFun := restrictedRightEquiv ρ S hS
      map_one' := LinearIsometryEquiv.ext fun v => Subtype.ext (unitary_apply_one ρ v)
      map_mul' := fun a b => LinearIsometryEquiv.ext fun v => Subtype.ext (unitary_apply_mul ρ a b v) }
  continuous_orbit v := (ρ.continuous_orbit v).subtype_mk _

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem matrixAction_function_mem_span (π : UnitaryDual G)
    (ℓ : RepresentationSpace π.dim →ₗ[ℂ] ℂ) (v : RepresentationSpace π.dim)
    (h : C(G, ℂ)) (hh : ∀ x, h x = ℓ (π.representation.act x v)) :
    h ∈ Submodule.span ℂ (Set.range (compactMatrixCoefficient (G := G))) := by
  let b := EuclideanSpace.basisFun (Fin π.dim) ℂ
  have hexp : h = ∑ i : Fin π.dim, ∑ j : Fin π.dim,
      (v j * ℓ (b i)) • compactMatrixCoefficient ⟨π, i, j⟩ := by
    ext x
    rw [hh]
    let w := π.representation.act x v
    change ℓ w = _
    have hw : ℓ w = ∑ i : Fin π.dim, w i * ℓ (b i) := by
      conv_lhs => rw [← b.sum_repr w]
      simp only [map_sum, map_smul, smul_eq_mul, b, EuclideanSpace.basisFun_repr]
    rw [hw]
    change _ = (ContinuousMap.evalCLM ℂ x) _
    simp only [map_sum, map_smul, smul_eq_mul, ContinuousMap.evalCLM_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j : Fin π.dim, (π.representation x).val i j * v j) * ℓ (b i) = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change (π.representation x).val i j * v j * ℓ (b i) =
      (v j * ℓ (b i)) * (π.representation x).val i j
    ac_rfl
  rw [hexp]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  exact Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self (⟨π, i, j⟩ : CoefficientIndex G)))

theorem smoothingIrreducibleImage : CompactContinuousSmoothingSpecs.smoothingIrreducibleImageProp := by
  intro G _ _ _ _ _ _ _ k T hT ρ hρ S _ hS hirr
  let A := compactRightActionOn ρ S hS
  let F := T.domRestrict S
  have hF (a : G) (v : S) : F (A a v) = rightTranslateContinuous a (F v) :=
    smoothingIntertwines G k T hT ρ hρ a v
  refine ⟨?_, ?_, ?_⟩
  · intro a h hh
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hh
    exact Submodule.mem_map.mpr ⟨ρ a v, hS a v hv, hF a ⟨v, hv⟩⟩
  · have hinv : IsInvariant A F.ker := by
      intro a v hv
      change F v = 0 at hv
      change F (A a v) = 0
      rw [hF, hv]
      rfl
    rcases hirr.2 F.ker F.isClosed_ker hinv with hker | hker
    · right
      have hinj : Function.Injective F :=
        LinearMap.ker_eq_bot.mp hker
      let F' := T.toLinearMap.submoduleMap S
      have hF'inj : Function.Injective F' := fun v w h => hinj (congrArg Subtype.val h)
      let e := LinearEquiv.ofBijective F' ⟨hF'inj, T.toLinearMap.submoduleMap_surjective S⟩
      refine ⟨e.toContinuousLinearEquiv, fun _ => rfl, fun a v => ?_⟩
      exact hF a v
    · left
      apply le_antisymm _ bot_le
      intro h hh
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hh
      have hv' : (⟨v, hv⟩ : S) ∈ F.ker := hker.symm ▸ Submodule.mem_top
      exact (Submodule.mem_bot ℂ).mpr (LinearMap.mem_ker.mp hv')
  · intro h hh
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hh
    let ρS := restrictedRightRepresentation ρ S hS
    obtain ⟨π, U, hU⟩ := representativesExhaust G S ρS hirr
    let vS : S := ⟨v, hv⟩
    let ℓ : RepresentationSpace π.dim →ₗ[ℂ] ℂ :=
      (ContinuousMap.evalCLM ℂ (1 : G)).toLinearMap.comp (F.toLinearMap.comp U.symm.toLinearMap)
    apply matrixAction_function_mem_span π ℓ (U vS)
    intro x
    have hact : U (A x vS) = π.representation.act x (U vS) := hU x vS
    rw [← hact]
    change T v x = F (U.symm (U (A x vS))) 1
    rw [U.symm_apply_apply, hF, rightTranslateContinuous_apply, one_mul]
    rfl

end AN06.Groups
