import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CanonicalTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Monotone
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TraceData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TraceClass
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.TraceIdeals.HilbertSchmidtDefinitions

noncomputable section
namespace IndexGeometry.AN10.CanonicalTrace
open IndexGeometry.AN10.Star.Spec TraceData ExpandedFA.TraceIdeals
open HilbertSchmidtDefinitions Filter Topology
open scoped ENNReal InnerProductSpace ComplexOrder
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type v}

abbrev value : Spec.valueType.{u} := Spec.value

private abbrev base (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  TraceClassDefinitions.Spec.chosenBasis (𝕜 := ℂ) (H := H)

private def d (T : Operator H) (z : H) := ENNReal.ofReal (⟪z, T z⟫_ℂ).re
private def diag (b : HilbertBasis ι ℂ H) (T : Operator H) := ∑' i, d T (b i)

private lemma asDiag (x : Cone (Spec.Full H)) : Spec.value H x = diag (base H) x.val.val :=
  (ENNReal.tsum_eq_iSup_sum (f := fun i => d x.val.val (base H i))).symm

private lemma total (b : HilbertBasis ι ℂ H) :
    HilbertSchmidtDefinitions.Spec.IsBasis (𝕜 := ℂ) b :=
  (ExpandedFA.Hilbert.OrthonormalExpansion.maximal_iff_total ℂ H ι b b.orthonormal).mpr
    b.dense_span

private lemma factor {T : Operator H} (h : 0 ≤ T) : ∃ S : Operator H, T = star S * S := by
  refine ⟨CFC.sqrt T, ?_⟩
  rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)).star_eq, CFC.sqrt_mul_sqrt_self T h]

private lemma square (b : HilbertBasis ι ℂ H) (S : Operator H) :
    diag b (star S * S) = basisSquareSum S b := by
  apply tsum_congr
  intro i
  change ENNReal.ofReal (⟪b i, (ContinuousLinearMap.adjoint S) (S (b i))⟫_ℂ).re =
    ENNReal.ofReal (‖S (b i)‖ ^ 2)
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  change ENNReal.ofReal (((‖S (b i)‖ : ℂ) ^ 2).re) = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem formula : Spec.formula.{u,v} := by
  intro H _ _ _ ι b x
  rw [asDiag]
  change _ = ⨆ F : Finset ι, ∑ i ∈ F, d x.val.val (b i)
  rw [← ENNReal.tsum_eq_iSup_sum]
  change _ = diag b x.val.val
  obtain ⟨S,h⟩ := factor x.property
  rw [h, square, square]
  exact basis_independence S _ _ (total _) (total _)

private lemma cycle (b : HilbertBasis ι ℂ H) (S : Operator H) :
    diag b (star S * S) = diag b (S * star S) := by
  rw [square]
  refine (adjoint_basis_identity S b b (total b) (total b)).trans ?_
  change basisSquareSum (star S) b = _
  rw [← square, star_star]

private lemma pos {T : Operator H} (h : 0 ≤ T) (z : H) : 0 ≤ (⟪z, T z⟫_ℂ).re :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp h).re_inner_nonneg_right z

private lemma tr (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    IsTrace (Spec.Full H) (Spec.value H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [asDiag]
    change diag (base H) 0 = 0
    simp [diag,d]
  · intro x y
    rw [asDiag, asDiag, asDiag]
    change diag (base H) (x.val.val + y.val.val) = _
    unfold diag
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro i
    simp only [d, add_apply, inner_add_right, Complex.add_re]
    exact ENNReal.ofReal_add (pos x.property _) (pos y.property _)
  · intro r x
    rw [asDiag, asDiag]
    change diag (base H) ((r.val : ℂ) • x.val.val) = _
    unfold diag
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro i
    simp only [d, smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ENNReal.ofReal_mul r.property]
    exact congrArg (fun t : ℝ≥0∞ => t * d x.val.val (base H i)) (ENNReal.ofReal_coe_nnreal (p := r))
  · intro x
    rw [asDiag, asDiag]
    exact cycle (base H) x.val

private lemma faithful (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : IsFaithful (Spec.Full H) (Spec.value H) := by
  intro x hx
  obtain ⟨S,h⟩ := factor x.property
  rw [asDiag, h, square] at hx
  have hz (i) : S (base H i) = 0 := by
    have hi : ENNReal.ofReal (‖S (base H i)‖ ^ 2) = 0 := ENNReal.tsum_eq_zero.mp hx i
    exact norm_eq_zero.mp (by nlinarith [ENNReal.ofReal_eq_zero.mp hi])
  have hs : S = 0 := by
    ext z
    apply (((base H).hasSum_repr z).mapL S).unique
    simp [hz]
  apply Subtype.ext
  change x.val.val = 0
  rw [h, hs, mul_zero]

theorem compatibility : Spec.compatibility.{u} := by
  intro H _ _ _ s h
  let T := TraceClass.op s
  let b := base H
  have hs := (TraceClassDefinitions.diagonal_trace ℂ H T (TraceClass.mem s) _ b).2
  have hr := Complex.hasSum_re hs
  have he : diag b T = ENNReal.ofReal (TraceClassDefinitions.trace T).re := by
    rw [← hr.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => pos h (b i)) hr.summable]
    rfl
  dsimp only
  rw [asDiag, he]
  refine ⟨ENNReal.ofReal_lt_top, ?_⟩
  rw [ENNReal.toReal_ofReal (hr.nonneg (fun i => pos h _))]
  apply (hr.mapL Complex.ofRealCLM).unique
  apply hs.congr_fun
  intro i
  obtain ⟨S,e⟩ := factor (show 0 ≤ T from h)
  change ((⟪b i, T (b i)⟫_ℂ).re : ℂ) = ⟪b i, T (b i)⟫_ℂ
  rw [e, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  change ((((‖S (b i)‖ : ℂ) ^ 2).re) : ℂ) = (‖S (b i)‖ : ℂ) ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma mono {x y : Cone (Spec.Full H)} (h : x.val.val ≤ y.val.val) :
    Spec.value H x ≤ Spec.value H y := by
  rw [asDiag, asDiag]
  exact ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal
    (ExpandedFA.Hilbert.MonotoneOperatorLimits.quadratic_mono h (base H i))

private lemma normal (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : IsNormal.{u,v} (Spec.Full H) (Spec.value H) := by
  intro ι _ _ _ a hm hb x hx
  let A := fun i => (a i).val.val
  obtain ⟨L,_,hl,ht⟩ := MonotoneNets.strongSupremum H ι A (fun i => (a i).property) hm hb
  have hu (i) : A i ≤ x.val.val := hx.1 (Set.mem_range_self i)
  have he : L = x.val.val := by
    apply le_antisymm
    · exact hl.2 (by rintro _ ⟨i,rfl⟩; exact hu i)
    · change x.val ≤ (⟨L, by trivial⟩ : Spec.Full H)
      apply hx.2
      rintro _ ⟨i,rfl⟩
      exact hl.1 (Set.mem_range_self i)
  rw [he] at ht
  unfold C05.Spec.sot at ht
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds] at ht
  have hd (z : H) : Tendsto (fun i => d (A i) z) atTop (𝓝 (d x.val.val z)) := by
    have hv : Tendsto (fun i => A i z) atTop (𝓝 (x.val.val z)) := ht z
    exact ENNReal.tendsto_ofReal (Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := z)).inner (𝕜 := ℂ) hv))
  refine le_antisymm ?_ (iSup_le fun i => mono (hu i))
  rw [asDiag, diag, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => le_of_tendsto
    (tendsto_finsetSum F (fun j _ => hd (base H j))) (Eventually.of_forall fun i => ?_)
  apply le_iSup_of_le i
  rw [asDiag, diag, ENNReal.tsum_eq_iSup_sum]
  exact le_iSup_of_le F le_rfl

private lemma compress (b : HilbertBasis ι ℂ H) (S : Operator H) (F : Finset ι) :
    ∃ Y : Operator H, 0 ≤ Y ∧ Y ≤ star S * S ∧
      diag b Y = ∑ i ∈ F, d (S * star S) (b i) := by
  classical
  let U := Submodule.span ℂ (b '' (F : Set ι))
  have : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (F.finite_toSet.image b)
  let P := U.starProjection
  have hp : IsStarProjection P := isStarProjection_starProjection
  have he : star P * P = P := by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  refine ⟨star (P * S) * (P * S), star_mul_self_nonneg _, ?_, ?_⟩
  · rw [star_mul, ← mul_assoc, mul_assoc (star S) (star P), he]
    simpa only [mul_one] using star_left_conjugate_le_conjugate hp.le_one S
  rw [cycle, star_mul, mul_assoc P S, ← mul_assoc S, hp.isSelfAdjoint.star_eq]
  unfold diag
  rw [tsum_eq_sum (s := F)]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' : P (b i) = b i := (U.starProjection_eq_self_iff).mpr
      (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hs (z : H) : ⟪b i, P z⟫_ℂ = ⟪b i, z⟫_ℂ := by
      calc
        _ = ⟪b i, (star P) z⟫_ℂ := by rw [hp.isSelfAdjoint.star_eq]
        _ = _ := by rw [ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, hi']
    simp only [d, mul_apply_eq_comp, hi', hs]
  · intro i hi
    have hi' : P (b i) = 0 := by
      apply (U.starProjection_apply_eq_zero_iff).mpr
      have hu : U ≤ (Submodule.span ℂ {b i})ᗮ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
          (b.orthonormal.2 (show i ≠ j from fun e => hi (e.symm ▸ hj)))
      exact (U.mem_orthogonal _).mpr fun z hz =>
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hu hz)
    simp [d, mul_apply_eq_comp, hi']

private lemma semifinite (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : IsSemifinite (Spec.Full H) (Spec.value H) := by
  intro x
  refine le_antisymm ?_ (iSup_le fun y => iSup_le fun h => iSup_le fun _ => mono h)
  obtain ⟨S,h⟩ := factor x.property
  have e : Spec.value H x = diag (base H) (S * star S) := by rw [asDiag, h, cycle]
  rw [e, diag, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  obtain ⟨Y, hy, hl, he⟩ := compress (base H) S F
  let y : Cone (Spec.Full H) := ⟨⟨Y, by trivial⟩, hy⟩
  have ey := (asDiag y).trans he
  have hf : Spec.value H y < ⊤ := by
    rw [ey]
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  exact le_iSup_of_le y (le_iSup_of_le (hl.trans_eq h.symm) (le_iSup_of_le hf ey.ge))

theorem properties : Spec.properties.{u,v} := fun H _ _ _ =>
  ⟨tr H, faithful H, normal H, semifinite H⟩

end IndexGeometry.AN10.CanonicalTrace
