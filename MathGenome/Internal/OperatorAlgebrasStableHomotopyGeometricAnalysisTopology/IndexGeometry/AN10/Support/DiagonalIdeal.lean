import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DiagonalIdeal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.SchmidtModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Monotone
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies

noncomputable section
namespace IndexGeometry.AN10.DiagonalIdeal
open SchmidtModel Filter Topology InnerProductSpace
open scoped Classical ENNReal InnerProductSpace
universe u v w
variable {I : Type u} {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] (b : HilbertBasis I ℂ K) (d : I → ℝ)
set_option maxHeartbeats 800000

omit [CompleteSpace K] in
lemma basis_ext {A B : K →L[ℂ] K} (h : ∀ j, A (b j) = B (b j)) : A = B := by
  ext x
  apply HasSum.unique ((b.hasSum_repr x).mapL A)
  simpa only [Function.comp_def, map_smul, h] using (b.hasSum_repr x).mapL B

def columns (A : K →L[ℂ] K) (j : I) := (Real.sqrt (d j) : ℂ) • A (b j)

def ideal : Submodule ℂ (K →L[ℂ] K) where
  carrier := {A | Memℓp (columns b d A) 2}
  zero_mem' := by
    have e : columns b d 0 = 0 := by ext; simp [columns]
    exact show Memℓp (columns b d 0) 2 from e.symm ▸ (show Memℓp (0 : I → K) 2 from
      lp.memℓp (0 : HS I K))
  add_mem' := by
    intro A B ha hb
    have e : columns b d (A+B) = columns b d A + columns b d B := by
      ext; simp [columns, smul_add]
    change Memℓp (columns b d (A+B)) 2
    rw [e]
    exact Memℓp.add ha hb
  smul_mem' := by
    intro c A ha
    have e : columns b d (c • A) = c • columns b d A := by
      ext; simp [columns, smul_comm c]
    change Memℓp (columns b d (c • A)) 2
    rw [e]
    exact Memℓp.const_smul ha c

def lambda : ideal b d →ₗ[ℂ] HS I K where
  toFun A := ⟨columns b d A.val, A.property⟩
  map_add' A B := by
    apply lp.ext
    funext j
    exact smul_add _ _ _
  map_smul' c A := by
    apply lp.ext
    funext j
    exact smul_comm (Real.sqrt (d j) : ℂ) c (A.val (b j))

omit [CompleteSpace K] in
lemma lam (A : ideal b d) (j : I) : lambda b d A j = columns b d A.val j := rfl

lemma square (hd : ∀ j, 0 < d j) (A : K →L[ℂ] K) :
    weight b d (star A * A) = ∑' j, ENNReal.ofReal (‖columns b d A j‖ ^ 2) := by
  apply tsum_congr
  intro j
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, columns, norm_smul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hd j).le]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

lemma mem_ideal (hd : ∀ j, 0 < d j) (A : K →L[ℂ] K) :
    A ∈ ideal b d ↔ weight b d (star A * A) < ∞ := by
  rw [square b d hd]
  have e : A ∈ ideal b d ↔ Summable (fun j => ‖columns b d A j‖ ^ 2) := by
    simpa [ideal] using (memℓp_gen_iff (f := columns b d A) (p := 2) (by norm_num))
  rw [e]
  refine ⟨fun h => h.tsum_ofReal_lt_top, fun h => ?_⟩
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal h.ne

lemma norm_lambda (hd : ∀ j, 0 < d j) (A : ideal b d) :
    weight b d (star A.val * A.val) = ENNReal.ofReal (‖lambda b d A‖ ^ 2) := by
  let X := lambda b d A
  have hs : Summable (fun j => ‖X j‖ ^ 2) := by
    simpa using (lp.memℓp X).summable (by norm_num)
  have e : ‖X‖ ^ 2 = ∑' j, ‖X j‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) X
  rw [square b d hd, e, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs]
  rfl

omit [CompleteSpace K] in
lemma dense_lambda (hd : ∀ j, 0 < d j) : DenseRange (lambda b d) := by
  intro X
  apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top X)
  apply Eventually.of_forall
  intro s
  change (∑ j ∈ s, lp.single 2 j (X j)) ∈ LinearMap.range (lambda b d)
  apply Submodule.sum_mem
  intro j _
  let A := rankOne ℂ ((Real.sqrt (d j) : ℂ)⁻¹ • X j) (b j)
  have e : columns b d A = ⇑(lp.single 2 j (X j) : HS I K) := by
    funext k
    have hn : (Real.sqrt (d j) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hd j)).ne'
    by_cases h : j = k
    · subst k
      simp [columns,A,rankOne_apply,b.orthonormal.norm_eq_one, smul_inv_smul₀ hn]
    · simp [columns,A,rankOne_apply,orthonormal_iff_ite.mp b.orthonormal,h]
  have ha : A ∈ ideal b d := by
    change Memℓp (columns b d A) 2
    rw [e]
    exact lp.memℓp _
  exact ⟨⟨A,ha⟩, lp.ext e⟩

lemma extension_eq (A : ideal b d) (x y : K)
    (h : diagonalGraph b (fun j => Real.sqrt (d j)) x y) :
    op b (lambda b d A) x = A.val y := by
  apply HasSum.unique ((b.hasSum_repr x).mapL (op b (lambda b d A)))
  convert! (b.hasSum_repr y).mapL A.val using 1
  funext j
  simp only [map_smul, col, lam, columns, h j, smul_smul, mul_comm]

lemma intertwines (T : K →L[ℂ] K) (A : ideal b d) :
    ∃ h : T * A.val ∈ ideal b d,
      op b (lambda b d ⟨T * A.val,h⟩) = T.comp (op b (lambda b d A)) := by
  have e (j) : columns b d (T * A.val) j = T (lambda b d A j) := by
    rw [lam, columns, columns, map_smul, mul_apply_eq_comp]
  have hm : T * A.val ∈ ideal b d := by
    change Memℓp (columns b d (T * A.val)) 2
    apply ((lp.memℓp (lambda b d A)).norm.const_mul ‖T‖).mono
    intro j
    rw [e]
    exact T.le_opNorm _
  refine ⟨hm, basis_ext b fun j => ?_⟩
  rw [col, ContinuousLinearMap.comp_apply, col, lam]
  exact e j

theorem realization : Spec.realization.{u,v} := by
  intro I K _ _ _ _ _ b d hd
  refine ⟨ideal b d, lambda b d, mem_ideal b d hd, ?_, dense_lambda b d hd,
    norm_lambda b d hd, fun _ _ => rfl, extension_eq b d, intertwines b d⟩
  intro A B h
  apply Subtype.ext
  apply basis_ext b
  intro j
  have hn : (Real.sqrt (d j) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hd j)).ne'
  exact smul_right_injective K hn (congrArg (fun X : HS I K => X j) h)

open ExpandedFA.Hilbert
lemma faithful (hd : ∀ j, 0 < d j) (A : K →L[ℂ] K) (ha : 0 ≤ A)
    (hz : weight b d A = 0) : A = 0 := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp ha
  apply basis_ext b
  intro j
  have h := ENNReal.ofReal_eq_zero.mp (ENNReal.tsum_eq_zero.mp hz j)
  have hq : RCLike.re ⟪b j,A (b j)⟫_ℂ ≤ 0 :=
    nonpos_of_mul_nonpos_right h (hd j)
  have he := PositiveQuadraticEstimates.positive_norm_quadratic_estimate ℂ K
    A hp.isSelfAdjoint hp.re_inner_nonneg_right (b j)
  have hn := he.trans (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hq)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A (b j))])

lemma normal (hd : ∀ j, 0 < d j) (ι : Type w) [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] (A : ι → K →L[ℂ] K) (hp : ∀ i, 0 ≤ A i) (hm : Monotone A)
    (hb : ∃ C : ℝ, ∀ i, ‖A i‖ ≤ C) :
    ∃ L, IsLUB (Set.range A) L ∧ weight b d L = ⨆ i, weight b d (A i) := by
  obtain ⟨L,_,hl,ht⟩ := MonotoneNets.strongSupremum K ι A hp hm hb
  refine ⟨L,hl,le_antisymm ?_ ?_⟩
  · unfold C05.Spec.sot at ht
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds] at ht
    let f := fun (j : I) (B : K →L[ℂ] K) => ENNReal.ofReal (d j * (⟪b j,B (b j)⟫_ℂ).re)
    have hc (j : I) : Tendsto (fun i => f j (A i)) atTop (𝓝 (f j L)) := by
      have hv : Tendsto (fun i => A i (b j)) atTop (𝓝 (L (b j))) := ht (b j)
      have hr : Tendsto (fun i => (⟪b j,A i (b j)⟫_ℂ).re) atTop (𝓝 (⟪b j,L (b j)⟫_ℂ).re) :=
        Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner hv)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hr.const_mul (d j))
    unfold weight
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => le_of_tendsto (tendsto_finsetSum s (fun j _ => hc j)) ?_
    exact Eventually.of_forall fun i => le_iSup_of_le i (ENNReal.sum_le_tsum s)
  · refine iSup_le fun i => ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_left
      (MonotoneOperatorLimits.quadratic_mono (hl.1 (Set.mem_range_self i)) (b j)) (hd j).le

def cut (s : Finset I) : K →L[ℂ] K := ∑ j ∈ s, rankOne ℂ (b j) (b j)

omit [CompleteSpace K] in
lemma cut_basis (s : Finset I) (j : I) :
    cut b s (b j) = if j ∈ s then b j else 0 := by
  simp [cut, sum_apply, rankOne_apply, orthonormal_iff_ite.mp b.orthonormal, ite_smul]

lemma cut_proj (s : Finset I) : IsStarProjection (cut b s) := by
  rw [isStarProjection_iff']
  constructor
  · apply basis_ext b
    intro j
    rw [mul_apply_eq_comp, cut_basis]
    split <;> simp_all [cut_basis]
  · simp [ContinuousLinearMap.star_eq_adjoint, cut]

lemma finite_cut (A : K →L[ℂ] K) (s : Finset I) :
    0 ≤ A → 0 ≤ cut b s * A * cut b s ∧ weight b d (cut b s * A * cut b s) < ∞ := by
  intro ha
  constructor
  · simpa only [(cut_proj b s).isSelfAdjoint.star_eq] using star_left_conjugate_nonneg ha (cut b s)
  · unfold weight
    rw [tsum_eq_sum (s := s)]
    · exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
    · intro j hj
      simp [mul_apply_eq_comp,cut_basis,hj]

lemma semifinite (A : K →L[ℂ] K) (ha : 0 ≤ A) :
    A ∈ @closure _ (C05.Spec.ultraweak K) {B | 0 ≤ B ∧ weight b d B < ∞} := by
  have bound (s : Finset I) : ‖cut b s‖ ≤ 1 := (cut_proj b s).norm_le _
  have ba (s : Finset I) : ‖cut b s * A‖ ≤ ‖A‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (bound s))
  have bb (s : Finset I) : ‖cut b s * A * cut b s‖ ≤ ‖A‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (bound s)).trans (ba s))
  have pt (x : K) : Tendsto (fun s => cut b s x) atTop (𝓝 x) := by
    simp only [cut, sum_apply, rankOne_apply, ← b.repr_apply_apply]
    exact b.hasSum_repr x
  have st : Tendsto (cut b) atTop (@nhds _ (C05.Spec.sot K) 1) := by
    unfold C05.Spec.sot
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    exact pt
  have sta : Tendsto (fun s => cut b s * A) atTop (@nhds _ (C05.Spec.sot K) A) := by
    unfold C05.Spec.sot
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    exact fun x => pt (A x)
  let f := fun s => cut b s * A * cut b s
  have hs : Tendsto f atTop (@nhds _ (C05.Spec.sot K) A) := by
    have h := ((C05.boundedConvergence K (Finset I) atTop (fun s => cut b s * A)
      A ‖A‖ (Eventually.of_forall ba)).2.2.2 (cut b) 1 1 (Eventually.of_forall bound)).1 sta st
    rwa [mul_one] at h
  have hw : Tendsto f atTop (@nhds _ (C05.Spec.wot K) A) := by
    unfold C05.Spec.sot at hs
    unfold C05.Spec.wot
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds] at hs ⊢
    exact fun p => tendsto_const_nhds.inner (hs p.1)
  have hu := (C05.boundedConvergence K (Finset I) atTop f A ‖A‖ (Eventually.of_forall bb)).1.mp hw
  exact @mem_closure_of_tendsto _ (C05.Spec.ultraweak K) _ _ _ _ _ _ hu
    (Eventually.of_forall fun s => finite_cut b d A s ha)

theorem laws : Spec.laws.{u,v,w} := by
  intro I K _ _ _ _ _ b d hd
  refine ⟨by simp [weight], ?_, ?_, faithful b d hd, normal b d hd, semifinite b d⟩
  · intro A B ha hb
    unfold weight
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro j
    rw [add_apply, inner_add_right, Complex.add_re, mul_add]
    exact ENNReal.ofReal_add
      (mul_nonneg (hd j).le ((ContinuousLinearMap.nonneg_iff_isPositive.mp ha).re_inner_nonneg_right _))
      (mul_nonneg (hd j).le ((ContinuousLinearMap.nonneg_iff_isPositive.mp hb).re_inner_nonneg_right _))
  · intro r A hr _
    unfold weight
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro j
    rw [smul_apply, inner_smul_right, Complex.re_ofReal_mul,
      mul_left_comm, ENNReal.ofReal_mul hr]

end IndexGeometry.AN10.DiagonalIdeal
