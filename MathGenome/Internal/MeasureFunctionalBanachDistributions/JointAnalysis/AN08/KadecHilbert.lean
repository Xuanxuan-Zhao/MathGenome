import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.KadecHilbert
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.KadecLower
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.KadecUpper
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C04_HAAR
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_GLIDING
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_BLOCK
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_MULTIPLIERS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C04_CANONICAL
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.EquivalentBases
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section
namespace JointAnalysis.AN08.KadecHilbert
open MeasureTheory Filter KadecLower ExpandedFA.P1 EquivalentBases.Spec
open scoped ENNReal unitInterval Topology RealInnerProductSpace
open _root_.Specs.JointAnalysis.AN08.SignLaw

private abbrev X (p : ℝ≥0∞) := Lp ℝ p (volume : Measure I)
private abbrev unitVec (n : ℕ) : lp (fun _ : ℕ => ℝ) 2 := lp.single 2 n 1

section Signs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def Signs (x : ℕ → E) (C : ℝ) : Prop :=
  ∀ (N : ℕ) (k : Fin N → ℕ), Function.Injective k →
    ∀ (b : Fin N → ℝ) (ω : Fin N → Bool),
      ‖∑ i, (sign i ω * b i) • x (k i)‖ ≤ C * ‖∑ i, b i • x (k i)‖

private lemma transfer {u z : ℕ → E}
    (hu : Bases.Spec.IsUnconditionalBasisValue (𝕜 := ℝ) (spanVector (𝕜 := ℝ) u))
    (he : EquivalentFamilies (𝕜 := ℝ) u z) :
    ∃ C, 0 ≤ C ∧ Signs z C := by
  obtain ⟨U,hU⟩ := he
  let h := Classical.choose hu
  obtain ⟨hp,hm,_⟩ := Bases.multipliers h
  obtain ⟨C,hC,hT⟩ := hm.mp (hp.mp hu)
  refine ⟨‖U.toContinuousLinearMap‖ * (C * ‖U.symm.toContinuousLinearMap‖), by positivity, ?_⟩
  intro N k hk b ω
  let a := Function.extend k (fun i => sign i ω) (fun _ => 0)
  have ha (i) : a (k i) = sign i ω := hk.extend_apply _ _ _
  let s := Finset.univ.image k
  have hs (i) : k i ∈ s := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨T,ht,ht'⟩ := hT s a (by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    rw [ha]
    unfold sign
    split <;> simp)
  have act (i) : T (spanVector u (k i)) = sign i ω • spanVector u (k i) := by
    rw [ht', C15CoordinateContinuity.rawCoordinates_basis h]
    simp [Pi.single_apply, hs i, ha]
  let V := U.toContinuousLinearMap.comp (T.comp U.symm.toContinuousLinearMap)
  have va (i) : V (spanVector z (k i)) = sign i ω • spanVector z (k i) := by
    rw [← hU]
    simp [V, act]
  have vn := (ContinuousLinearMap.opNorm_comp_le U.toContinuousLinearMap
    (T.comp U.symm.toContinuousLinearMap)).trans
    (mul_le_mul_of_nonneg_left ((T.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _))
  let w := ∑ i, b i • spanVector (𝕜 := ℝ) z (k i)
  have hw := (V.le_opNorm w).trans (mul_le_mul_of_nonneg_right vn (norm_nonneg _))
  rw [show V w = ∑ i, (sign i ω * b i) • spanVector z (k i) by
    simp [w, va, smul_smul, mul_comm]] at hw
  have norm_coe (y : closedSpan (𝕜 := ℝ) z) : ‖y‖ = ‖(y : E)‖ := rfl
  simpa only [w, norm_coe, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    spanVector] using hw

end Signs

private lemma unitsNorm (a : ℕ →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ unitVec a‖ = Real.sqrt (∑ i ∈ a.support, a i ^ 2) := by
  have ho : Orthonormal ℝ unitVec := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases h : i = j <;> simp [unitVec, lp.inner_single_left, lp.single_apply, h]
  have he := ho.inner_finsupp_eq_sum_left a a
  rw [real_inner_self_eq_norm_sq] at he
  rw [← Real.sqrt_sq (norm_nonneg (Finsupp.linearCombination ℝ unitVec a)), he]
  simp [Finsupp.sum, sq]

private lemma unitsTotal : closedSpan (𝕜 := ℝ) unitVec = ⊤ := by
  obtain ⟨h,_⟩ := (Canonical.lpBasis ℝ 2 (by simp)).1
  apply top_unique
  intro x _
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (C15Basis.rawCoordinates_tendsto h x)
  exact Eventually.of_forall fun n => Submodule.le_topologicalClosure _
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_range_self i)))

private lemma upperBound {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hf : p < ∞)
    (v : ℕ → X p) (hv : ∀ i, ‖v i‖ = 1) {C : ℝ} (hc : 0 ≤ C) (hs : Signs v C) :
    ∃ D : ℝ, ∀ a : ℕ →₀ ℝ, ‖Finsupp.linearCombination ℝ v a‖ ≤
      D * ‖Finsupp.linearCombination ℝ unitVec a‖ := by
  have ht : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by simp) hf.ne).mpr hp
  obtain ⟨B,_,_,hB⟩ := KadecUpper.upper p.toReal ht
  rw [ENNReal.ofReal_toReal hf.ne] at hB
  refine ⟨C * B, fun a => ?_⟩
  let s := a.support
  let k : Fin s.card → ℕ := fun i => (s.equivFin.symm i).val
  have hk : Function.Injective k := Subtype.val_injective.comp s.equivFin.symm.injective
  have reindex {M : Type} [AddCommMonoid M] (f : ℕ → M) :
      ∑ i ∈ s, f i = ∑ i, f (k i) := by
    rw [← s.sum_attach f]
    exact Fintype.sum_equiv s.equivFin _ _ (by intro i; simp [k])
  rw [unitsNorm, Finsupp.linearCombination_apply, Finsupp.sum, reindex, reindex (fun i => a i ^ 2)]
  exact hB volume _ (v ∘ k) (fun i => hv _) C hc (hs _ k hk) (a ∘ k)

private lemma complemented {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : E →L[ℝ] H) (v : ℕ → E)
    (he : EquivalentFamilies (𝕜 := ℝ) v (J ∘ v)) :
    ∃ P : E →L[ℝ] E, P.comp P = P ∧ LinearMap.range P.toLinearMap = closedSpan v := by
  obtain ⟨U,hU⟩ := he
  let A := closedSpan (𝕜 := ℝ) v
  let B := closedSpan (𝕜 := ℝ) (J ∘ v)
  have eq : J ∘ A.subtypeL = B.subtypeL ∘ U := by
    apply (EquivalentBases.synthesis_dense (𝕜 := ℝ) v).equalizer
      (J.continuous.comp A.subtypeL.continuous) (B.subtypeL.continuous.comp U.continuous)
    funext a
    simp only [Function.comp_apply, EquivalentBases.synthesis, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum, map_smul, hU]
    rfl
  let R := U.symm.toContinuousLinearMap.comp (B.orthogonalProjectionOnto.comp J)
  have fixR (x : A) : R x = x := by
    have hx : J x = (U x : H) := congrFun eq x
    change U.symm (B.orthogonalProjectionOnto (J x)) = x
    rw [hx, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, U.symm_apply_apply]
  refine ⟨A.subtypeL.comp R, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    exact congrArg A.subtypeL (fixR (R x))
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact (R x).property
    · intro x hx
      exact ⟨x, congrArg A.subtypeL (fixR ⟨x,hx⟩)⟩

private lemma compareSums {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : ℕ → E) {c D : ℝ} (hc : 0 < c)
    (lo : ∀ a : ℕ →₀ ℝ, c * ‖Finsupp.linearCombination ℝ unitVec a‖ ≤
      ‖Finsupp.linearCombination ℝ v a‖)
    (hi : ∀ a : ℕ →₀ ℝ, ‖Finsupp.linearCombination ℝ v a‖ ≤
      D * ‖Finsupp.linearCombination ℝ unitVec a‖) :
    EquivalentFamilies (𝕜 := ℝ) unitVec v := by
  apply (EquivalentBases.equivalentFamilies_iff _ _).mpr
  exact ⟨c, max c D, hc, le_max_left _ _, fun a => ⟨lo a,
    (hi a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩⟩

private lemma selectSigns {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hf : p < ∞)
    (x : ℕ → X p) (hn : ∀ i, ‖x i‖ = 1)
    (hw : ∀ φ : X p →L[ℝ] ℝ, Tendsto (fun n => φ (x n)) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ C, 0 ≤ C ∧ Signs (x ∘ s) C := by
  obtain ⟨_,hb,_,hu⟩ := Bases.dyadicBases ℝ
  obtain ⟨h,hk⟩ := hb p hf.ne
  obtain ⟨s,u,hs,⟨m,hm,hm',hu'⟩,_,_,_,_,he,_⟩ :=
    Bases.gliding h x ⟨1,one_pos,fun i => (hn i).ge⟩ (Bases.weakNullProjections h x hw)
      1 one_pos
  have hblock := Bases.blockBasicity h 1 (by intro n f; rw [one_mul]; exact hk n f) m hm hm' u
    (fun i => (hu' i).1) (fun i => (hu' i).2)
  exact ⟨s,hs,transfer (hblock.2 (hu p (lt_of_le_of_lt one_le_two hp) hf.ne)) he⟩

theorem extract : Spec.extract := by
  intro p hp hf
  let _ : Fact (1 ≤ p) := ⟨le_trans one_le_two hp.le⟩
  intro x hn hw b hb hl
  obtain ⟨s,hs,C,hc,hsg⟩ := selectSigns hp hf x hn hw
  obtain ⟨k,hk,hlo⟩ := lower p hp hf (x ∘ s) (fun i => hn _)
    (fun φ => (hw φ).comp hs.tendsto_atTop) b hb (fun i => hl _)
  let v := x ∘ (s ∘ k)
  have hsv : Signs v C := fun N j hj => hsg N (k ∘ j) (hk.injective.comp hj)
  obtain ⟨D,hhi⟩ := upperBound hp hf v (fun i => hn _) hc hsv
  let L : X p →ₗ[ℝ] X 2 :=
    { toFun := intoTwo hp.le
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have contract (f : X p) : ‖L f‖ ≤ ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_le_eLpNorm_of_exponent_le hp.le (f := ⇑f))
  let J := L.mkContinuous 1 (fun f => by rw [one_mul]; exact contract f)
  have cmp (a : ℕ →₀ ℝ) : ‖Finsupp.linearCombination ℝ (J ∘ v) a‖ ≤
      ‖Finsupp.linearCombination ℝ v a‖ := by
    have h : ‖J (Finsupp.linearCombination ℝ v a)‖ ≤ ‖Finsupp.linearCombination ℝ v a‖ :=
      contract _
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
      Function.comp_apply] using h
  have low (a : ℕ →₀ ℝ) : b / 2 * ‖Finsupp.linearCombination ℝ unitVec a‖ ≤
      ‖Finsupp.linearCombination ℝ (J ∘ v) a‖ := by
    rw [unitsNorm, Finsupp.linearCombination_apply, Finsupp.sum]
    exact hlo a.support a
  obtain ⟨U,hU⟩ := compareSums v (half_pos hb) (fun a => (low a).trans (cmp a)) hhi
  obtain ⟨V,hV⟩ := compareSums (J ∘ v) (half_pos hb) low (fun a => (cmp a).trans (hhi a))
  refine ⟨s ∘ k, hs.comp hk, ?_, complemented J v ⟨U.symm.trans V, ?_⟩⟩
  · let W := (LinearIsometryEquiv.ofTop _ _ unitsTotal).toContinuousLinearEquiv
    refine ⟨W.symm.trans U, fun i => ?_⟩
    have hi : W (spanVector unitVec i) = unitVec i := rfl
    change U (W.symm (unitVec i)) = spanVector v i
    rw [← hi, W.symm_apply_apply, hU]
  · intro i
    change V (U.symm (spanVector v i)) = _
    rw [← hU, U.symm_apply_apply, hV]

end JointAnalysis.AN08.KadecHilbert
