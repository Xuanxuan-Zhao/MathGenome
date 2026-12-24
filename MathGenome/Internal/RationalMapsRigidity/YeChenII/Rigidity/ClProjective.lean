import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClProjective
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClParamdefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClResultant
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Homogeneous
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Calculus.FDeriv.WithLp

noncomputable section

open Set Topology

namespace YeChenII

open ClProjectiveSpec hiding coefficientTopology rationalCoefficientLocus coefficientComplement coefficientLine

@[instance_reducible] def coefficientTopology : ClProjectiveSpec.coefficientTopology_type :=
  ClProjectiveSpec.coefficientTopology

abbrev rationalCoefficientLocus : ClProjectiveSpec.rationalCoefficientLocus_type :=
  ClProjectiveSpec.rationalCoefficientLocus

abbrev coefficientComplement : ClProjectiveSpec.coefficientComplement_type :=
  @ClProjectiveSpec.coefficientComplement

abbrev coefficientLine : ClProjectiveSpec.coefficientLine_type := @ClProjectiveSpec.coefficientLine

private abbrev CoeffVector (d : ℕ) := CoefficientIndex d → ℂ
private abbrev Punctured (d : ℕ) := {v : CoeffVector d // v ≠ 0}

private theorem coefficientQuotient (d : ℕ) :
    IsQuotientMap (Projectivization.mk' ℂ : Punctured d → ProjectiveCoefficients d) := by
  exact ⟨⟨rfl⟩, fun p => ⟨⟨p.rep, p.rep_nonzero⟩, Projectivization.mk_rep p⟩⟩

private theorem coeffPair_smul {d : ℕ} (a : ℂ) (v : CoeffVector d) :
    (pairCoefficients d).symm (a • v) = a • (pairCoefficients d).symm v := by
  rfl

private theorem pairCoeff_smul {d : ℕ} (a : ℂ) (M : HomogeneousPair d) :
    pairCoefficients d (a • M) = a • pairCoefficients d M := by
  apply (pairCoefficients d).symm.injective
  rw [Equiv.symm_apply_apply, coeffPair_smul, Equiv.symm_apply_apply]

private theorem evalBinaryForm_coeff_smul {d : ℕ} (a : ℂ) (A : BinaryForm d) (X Y : ℂ) :
    evalBinaryForm (a • A) X Y = a * evalBinaryForm A X Y := by
  change (∑ i : Fin (d + 1), (a * A i) * (X ^ (i : ℕ) * Y ^ (d - (i : ℕ)))) = _
  simp only [evalBinaryForm, evalBinaryForm_conditional, RatdefsSpec.evalBinaryForm,
    Finset.mul_sum, mul_assoc]

private theorem admissible_smul_iff {d : ℕ} {a : ℂ} (ha : a ≠ 0) (M : HomogeneousPair d) :
    IsAdmissible (a • M) ↔ IsAdmissible M := by
  change (∀ X Y : ℂ, (X, Y) ≠ 0 →
    evalBinaryForm (a • M.1) X Y ≠ 0 ∨ evalBinaryForm (a • M.2) X Y ≠ 0) ↔
    (∀ X Y : ℂ, (X, Y) ≠ 0 → evalBinaryForm M.1 X Y ≠ 0 ∨ evalBinaryForm M.2 X Y ≠ 0)
  simp [evalBinaryForm_coeff_smul, ha]

theorem rationalCoefficientLocus_mk : rationalCoefficientLocus_mk_type := by
  intro d v hv
  change IsAdmissible ((pairCoefficients d).symm (Projectivization.mk ℂ v hv).rep) ↔ _
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ha]
  change IsAdmissible ((pairCoefficients d).symm ((a : ℂ) • v)) ↔ _
  rw [coeffPair_smul, admissible_smul_iff a.ne_zero]
  rfl

theorem rationalCoefficientLocus_resultant : rationalCoefficientLocus_resultant_type := by
  intro n p
  exact (binaryResultant_ne_zero_iff_admissible _ _).symm

private theorem normalizedCoefficients_differentiable {d : ℕ} (i j : CoefficientIndex d) :
    Differentiable ℂ (fun t : ParameterSpace (2 * d + 1) => normalizedCoefficients i t j) := by
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simp [normalizedCoefficients, ClParamdefsSpec.normalizedCoefficients]
  · simp only [normalizedCoefficients, ClParamdefsSpec.normalizedCoefficients, Fin.insertNth_apply_succAbove]
    exact (PiLp.proj 2 (fun _ : Fin (2 * d + 1) => ℂ) k).differentiable

private theorem chartPoint_continuous {d : ℕ} (i : CoefficientIndex d) :
    Continuous (coefficientChartPoint i) := by
  apply (coefficientQuotient d).continuous.comp
  apply Continuous.subtype_mk
  exact continuous_pi fun j => (normalizedCoefficients_differentiable i j).continuous

theorem coefficientChart_open : coefficientChart_open_type := by
  intro d i
  apply (coefficientQuotient d).isOpen_preimage.mp
  have he : (Projectivization.mk' ℂ : Punctured d → _) ⁻¹' coefficientChartSource i =
      {v | (v.val : CoeffVector d) i ≠ 0} := by
    ext v
    exact coefficientChartSource_mk i v.val v.property
  change IsOpen ((Projectivization.mk' ℂ : Punctured d → _) ⁻¹' coefficientChartSource i)
  rw [he]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

/-- Every projective coefficient vector has a nonzero entry that can be normalized. -/
theorem coefficientChart_cover {d : ℕ} (p : ProjectiveCoefficients d) :
    ∃ i : CoefficientIndex d, p ∈ coefficientChartSource i := by
  by_contra! h
  apply p.rep_nonzero
  funext i
  exact not_ne_iff.mp (h i)

theorem coefficientChart_homeomorph : coefficientChart_homeomorph_type := by
  intro d i
  let e : coefficientChartSource i ≃ ParameterSpace (2 * d + 1) :=
    { toFun := fun p => coefficientCoordinates i p.val
      invFun := fun t => ⟨coefficientChartPoint i t, coefficientChartPoint_mem_source i t⟩
      left_inv := fun p => Subtype.ext (coefficientChartPoint_left_inv i p.val p.property)
      right_inv := coefficientChartPoint_right_inv i }
  refine ⟨⟨e, ?_, (chartPoint_continuous i).subtype_mk _⟩, fun _ => rfl, fun _ => rfl⟩
  have hq := (coefficientQuotient d).restrictPreimage_isOpen (coefficientChart_open i)
  apply hq.continuous_iff.mpr
  have he : e ∘ ((coefficientChartSource i).restrictPreimage (Projectivization.mk' ℂ)) =
      fun v : (Projectivization.mk' ℂ : Punctured d → _) ⁻¹' coefficientChartSource i =>
        WithLp.toLp 2 (fun j => v.val.val (i.succAbove j) / v.val.val i) := by
    funext v
    exact coefficientCoordinates_mk i v.val.val v.val.property
      ((coefficientChartSource_mk i v.val.val v.val.property).mp v.property)
  change Continuous (⇑e ∘ (coefficientChartSource i).restrictPreimage (Projectivization.mk' ℂ))
  rw [he]
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  exact ((continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)).div
    ((continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val))
    (fun v => (coefficientChartSource_mk i v.val.val v.val.property).mp v.property)

theorem coefficientChart_restrict : coefficientChart_restrict_type := by
  intro d i t
  unfold ClParamdefsSpec.coefficientChartPoint
  exact rationalCoefficientLocus_mk _ _

theorem coefficientChart_transition : coefficientChart_transition_type := by
  intro d i j t ht
  have hden : normalizedCoefficients i t j ≠ 0 :=
    (coefficientChartSource_mk j _ _).mp ht
  have he : (coefficientCoordinates j ∘ coefficientChartPoint i) =ᶠ[𝓝 t]
      (fun s => WithLp.toLp 2 (fun k => normalizedCoefficients i s (j.succAbove k) /
        normalizedCoefficients i s j)) := by
    filter_upwards [((normalizedCoefficients_differentiable i j).continuous.isOpen_preimage _
      isOpen_compl_singleton).mem_nhds hden] with s hs
    exact coefficientCoordinates_mk j _ _ hs
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.congr_of_eventuallyEq _ he
  refine (differentiableAt_piLp 2).mpr (fun k => ?_)
  change DifferentiableAt ℂ (fun s => normalizedCoefficients i s (j.succAbove k) /
    normalizedCoefficients i s j) t
  rw [show (fun s => normalizedCoefficients i s (j.succAbove k) / normalizedCoefficients i s j) =
      (fun s => normalizedCoefficients i s (j.succAbove k) * (normalizedCoefficients i s j)⁻¹) from
    funext fun _ => div_eq_mul_inv _ _]
  exact (normalizedCoefficients_differentiable i (j.succAbove k)).differentiableAt.mul
    ((differentiableAt_inv hden).comp t (normalizedCoefficients_differentiable i j).differentiableAt)

private theorem admissible_coeff_ne_zero {d : ℕ} (M : AdmissiblePair d) :
    pairCoefficients d M.val ≠ 0 := by
  intro hz
  have hM : M.val = 0 := by
    rw [← (pairCoefficients d).symm_apply_apply M.val, hz]
    apply Prod.ext <;> rfl
  have h := M.property 1 0 (by simp)
  rw [hM] at h
  simp [RatdefsSpec.evalBinaryForm] at h

private def ratOfCoefficients {d : ℕ} (hd : 1 ≤ d) (p : rationalCoefficientLocus d) : Rat d :=
  representedRat hd ⟨(pairCoefficients d).symm p.val.rep, p.property⟩

private theorem ratOfCoefficients_mk {d : ℕ} (hd : 1 ≤ d) (M : AdmissiblePair d)
    (h : Projectivization.mk ℂ (pairCoefficients d M.val) (admissible_coeff_ne_zero M) ∈
      rationalCoefficientLocus d) :
    ratOfCoefficients hd ⟨_, h⟩ = representedRat hd M := by
  apply Subtype.ext
  symm
  apply evalHomogeneousPair_eq_of_scalarEquivalent
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ _ (admissible_coeff_ne_zero M)
  refine ⟨a, a.ne_zero, ?_⟩
  change (pairCoefficients d).symm
      (Projectivization.mk ℂ _ (admissible_coeff_ne_zero M)).rep = _
  rw [← ha]
  change (pairCoefficients d).symm ((a : ℂ) • pairCoefficients d M.val) = _
  rw [coeffPair_smul, Equiv.symm_apply_apply]

theorem rat_equiv_coefficientLocus : rat_equiv_coefficientLocus_type := by
  intro d hd
  have hbij : Function.Bijective (ratOfCoefficients hd) := by
    constructor
    · intro p q he
      obtain ⟨hdd, hs⟩ := admissiblePair_unique hd hd
        ⟨(pairCoefficients d).symm p.val.rep, p.property⟩
        ⟨(pairCoefficients d).symm q.val.rep, q.property⟩ (congrArg Subtype.val he)
      have heq : hdd = rfl := Subsingleton.elim _ _
      subst heq
      obtain ⟨a, _, ha⟩ := hs
      apply Subtype.ext
      rw [← Projectivization.mk_rep q.val, ← Projectivization.mk_rep p.val]
      symm
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      refine ⟨a, ?_⟩
      rw [← Equiv.apply_symm_apply (pairCoefficients d) p.val.rep, ← pairCoeff_smul, ← ha]
      exact Equiv.apply_symm_apply (pairCoefficients d) q.val.rep
    · rintro ⟨f, _, M, rfl⟩
      have hm : Projectivization.mk ℂ (pairCoefficients d M.val) (admissible_coeff_ne_zero M) ∈
          rationalCoefficientLocus d := (rationalCoefficientLocus_mk _ _).mpr (by
        change IsAdmissible ((pairCoefficients d).symm (pairCoefficients d M.val))
        rw [Equiv.symm_apply_apply]
        exact M.property)
      exact ⟨⟨_, hm⟩, ratOfCoefficients_mk hd M hm⟩
  refine ⟨Equiv.ofBijective _ hbij, fun i t => ⟨(coefficientChart_restrict i t.val).mpr t.property, ?_⟩⟩
  let M : AdmissiblePair d := ⟨(pairCoefficients d).symm (normalizedCoefficients i t.val), t.property⟩
  have he : pairCoefficients d M.val = normalizedCoefficients i t.val :=
    Equiv.apply_symm_apply _ _
  have hmk : Projectivization.mk ℂ (pairCoefficients d M.val) (admissible_coeff_ne_zero M) =
      coefficientChartPoint i t.val := by
    change Projectivization.mk ℂ _ _ = Projectivization.mk ℂ _ _
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by rw [he, one_smul]; rfl⟩
  have hm : Projectivization.mk ℂ (pairCoefficients d M.val) (admissible_coeff_ne_zero M) ∈
      rationalCoefficientLocus d := hmk ▸ (coefficientChart_restrict i t.val).mpr t.property
  change ratOfCoefficients hd ⟨ClParamdefsSpec.coefficientChartPoint i t.val, _⟩ =
    representedRat hd M
  exact (congrArg (ratOfCoefficients hd) (Subtype.ext hmk)).symm.trans (ratOfCoefficients_mk hd M hm)


private theorem resultantPolynomial (n : ℕ) :
    ∃ R : MvPolynomial (CoefficientIndex (n + 1)) ℂ,
      ∀ v, MvPolynomial.eval v R ≠ 0 ↔ IsAdmissible ((pairCoefficients (n + 1)).symm v) := by
  obtain ⟨F, _, hF⟩ := binaryResultant_polynomial n
  let j : Fin (n + 2) ⊕ Fin (n + 2) ≃ CoefficientIndex (n + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  refine ⟨MvPolynomial.rename j F, fun v => ?_⟩
  rw [MvPolynomial.eval_rename]
  have hv : v ∘ j = Sum.elim ((pairCoefficients (n + 1)).symm v).1
      ((pairCoefficients (n + 1)).symm v).2 := by
    funext k
    cases k <;> rfl
  rw [hv, hF]
  exact binaryResultant_ne_zero_iff_admissible _ _

theorem rationalCoefficientLocus_open : rationalCoefficientLocus_open_type := by
  rintro (_ | n) hd
  · omega
  obtain ⟨R, hR⟩ := resultantPolynomial n
  apply (coefficientQuotient (n + 1)).isOpen_preimage.mp
  have h : (Projectivization.mk' ℂ : Punctured (n + 1) → _) ⁻¹'
      rationalCoefficientLocus (n + 1) = {v | MvPolynomial.eval (v.val : CoeffVector (n + 1)) R ≠ 0} := by
    ext v
    exact (rationalCoefficientLocus_mk v.val v.property).trans (hR v.val).symm
  rw [h]
  exact isOpen_ne_fun (R.continuous_eval.comp continuous_subtype_val) continuous_const

theorem rationalChartDomain_open : rationalChartDomain_open_type := by
  intro d hd i
  have h : rationalChartDomain i = coefficientChartPoint i ⁻¹' rationalCoefficientLocus d :=
    Set.ext fun t => (coefficientChart_restrict i t).symm
  change IsOpen (rationalChartDomain i)
  rw [h]
  exact (rationalCoefficientLocus_open hd).preimage (chartPoint_continuous i)

private theorem homogeneous_eval_smul {σ : Type*} {F : MvPolynomial σ ℂ} {m : ℕ}
    (hF : F.IsHomogeneous m) (a : ℂ) (v : σ → ℂ) :
    MvPolynomial.eval (a • v) F = a ^ m * MvPolynomial.eval v F := by
  classical
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [MvPolynomial.eval_monomial]
  have hdeg : ∑ i ∈ s.support, s i = m := by
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
    exact hF (MvPolynomial.mem_support_iff.mp hs)
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem coefficientComplement_mk {d k : ℕ}
    {F : Fin k → MvPolynomial (CoefficientIndex d) ℂ}
    (hF : ∀ j, ∃ m, (F j).IsHomogeneous m) (v : CoeffVector d) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ coefficientComplement F ↔
      IsAdmissible ((pairCoefficients d).symm v) ∧ ∀ j, MvPolynomial.eval v (F j) ≠ 0 := by
  change (_ ∈ rationalCoefficientLocus d ∧ ∀ j, MvPolynomial.eval _ (F j) ≠ 0) ↔ _
  rw [rationalCoefficientLocus_mk v hv]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  obtain ⟨m, hm⟩ := hF j
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ha]
  change MvPolynomial.eval ((a : ℂ) • v) (F j) ≠ 0 ↔ _
  simp [homogeneous_eval_smul hm, a.ne_zero]

private def lineVector {d : ℕ} (p q : ProjectiveCoefficients d) (z : ℂ) : CoeffVector d :=
  (1 - z) • p.rep + z • q.rep

private theorem lineVector_ne_zero {d : ℕ} {p q : ProjectiveCoefficients d} (hpq : p ≠ q)
    (z : ℂ) : lineVector p q z ≠ 0 := by
  intro h
  by_cases hz : z = 0
  · exact p.rep_nonzero (by simpa [lineVector, hz] using h)
  have hv : z • q.rep = (z - 1) • p.rep := by
    have hh : z • q.rep = -((1 - z) • p.rep) := eq_neg_of_add_eq_zero_right h
    rwa [← neg_smul, neg_sub] at hh
  apply hpq
  rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q]
  symm
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨z⁻¹ * (z - 1), ?_⟩
  rw [mul_smul, ← hv, ← mul_smul, inv_mul_cancel₀ hz, one_smul]

private def linePoint {d : ℕ} {p q : ProjectiveCoefficients d} (hpq : p ≠ q) (z : ℂ) :
    ProjectiveCoefficients d :=
  Projectivization.mk ℂ (lineVector p q z) (lineVector_ne_zero hpq z)

private theorem linePoint_continuous {d : ℕ} {p q : ProjectiveCoefficients d} (hpq : p ≠ q) :
    Continuous (linePoint hpq) := by
  apply (coefficientQuotient d).continuous.comp
  exact (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)).subtype_mk _

private theorem linePoint_zero {d : ℕ} {p q : ProjectiveCoefficients d} (hpq : p ≠ q) :
    linePoint hpq 0 = p := by
  unfold linePoint
  calc
    _ = Projectivization.mk ℂ p.rep p.rep_nonzero :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [lineVector]⟩
    _ = p := Projectivization.mk_rep p


private theorem linePoint_one {d : ℕ} {p q : ProjectiveCoefficients d} (hpq : p ≠ q) :
    linePoint hpq 1 = q := by
  unfold linePoint
  calc
    _ = Projectivization.mk ℂ q.rep q.rep_nonzero :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [lineVector]⟩
    _ = q := Projectivization.mk_rep q


private theorem linePoint_mem_line {d : ℕ} {p q : ProjectiveCoefficients d} (hpq : p ≠ q)
    (z : ℂ) : linePoint hpq z ∈ coefficientLine p q := by
  change (Projectivization.mk ℂ _ _).submodule ≤ p.submodule ⊔ q.submodule
  rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
  apply Submodule.mem_sup.mpr
  refine ⟨_, ?_, _, ?_, rfl⟩
  · rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton.mpr ⟨1 - z, rfl⟩
  · rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton.mpr ⟨z, rfl⟩

private theorem eval_line_polynomial {d : ℕ} (p q : ProjectiveCoefficients d)
    (F : MvPolynomial (CoefficientIndex d) ℂ) :
    ∃ P : Polynomial ℂ, ∀ z, P.eval z = MvPolynomial.eval (lineVector p q z) F := by
  let v (i : CoefficientIndex d) : Polynomial ℂ :=
    (1 - Polynomial.X) * Polynomial.C (p.rep i) + Polynomial.X * Polynomial.C (q.rep i)
  refine ⟨MvPolynomial.eval₂ Polynomial.C v F, fun z => ?_⟩
  change Polynomial.evalRingHom z (MvPolynomial.eval₂ Polynomial.C v F) = _
  rw [MvPolynomial.hom_eval₂]
  unfold MvPolynomial.eval
  congr 2
  · ext; simp
  · funext i
    simp [v, lineVector, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _


private theorem line_bad_countable {d k : ℕ} (hd : 1 ≤ d)
    {p q : ProjectiveCoefficients d} (hpq : p ≠ q)
    {F : Fin k → MvPolynomial (CoefficientIndex d) ℂ}
    (hF : ∀ j, ∃ m, (F j).IsHomogeneous m)
    (hq : q ∈ coefficientComplement F) :
    {z | linePoint hpq z ∉ coefficientComplement F}.Countable := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨R, hR⟩ := resultantPolynomial n
  obtain ⟨P, hP⟩ := eval_line_polynomial p q R
  choose Q hQ using fun j => eval_line_polynomial p q (F j)
  have hq' := (coefficientComplement_mk hF q.rep q.rep_nonzero).mp
    (show Projectivization.mk ℂ q.rep q.rep_nonzero ∈ coefficientComplement F by
      rw [Projectivization.mk_rep]; exact hq)
  have hP1 : P.eval 1 ≠ 0 := by
    rw [hP, show lineVector p q 1 = q.rep by simp [lineVector]]
    exact (hR _).mpr hq'.1
  have hQ1 (j : Fin k) : (Q j).eval 1 ≠ 0 := by
    rw [hQ, show lineVector p q 1 = q.rep by simp [lineVector]]
    exact hq'.2 j
  have hPc := (Polynomial.finite_setOfPred_isRoot
    (show P ≠ 0 by intro h; simp [h] at hP1)).countable
  have hQc := countable_iUnion fun j => (Polynomial.finite_setOfPred_isRoot
    (show Q j ≠ 0 by intro h; exact hQ1 j (by simp [h]))).countable
  apply (hPc.union hQc).mono
  intro z hz
  by_contra h
  apply hz
  refine (coefficientComplement_mk hF _ _).mpr ⟨(hR _).mp ?_, fun j => ?_⟩
  · rw [← hP]
    exact fun hz' => h (Or.inl hz')
  · rw [← hQ]
    exact fun hz' => h (Or.inr (mem_iUnion.mpr ⟨j, hz'⟩))

theorem coefficientComplement_by_lines : coefficientComplement_by_lines_type := by
  intro d k hd F hF p hp q hq
  by_cases hpq : p = q
  · subst q
    apply JoinedIn.refl
    exact ⟨hp, (show p.submodule ≤ p.submodule ⊔ p.submodule from le_sup_left)⟩
  let s : Set ℂ := {z | linePoint hpq z ∉ coefficientComplement F}ᶜ
  have hs : IsPathConnected s := (line_bad_countable hd hpq hF hq).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  have h0 : (0 : ℂ) ∈ s := by simpa [s, linePoint_zero] using hp
  have h1 : (1 : ℂ) ∈ s := by simpa [s, linePoint_one] using hq
  have hpath := hs.joinedIn 0 h0 1 h1
  have hpath' := hpath.map (linePoint_continuous hpq).continuousOn
  rw [linePoint_zero, linePoint_one] at hpath'
  apply hpath'.mono
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨by simpa [s] using hz, linePoint_mem_line hpq z⟩

theorem coefficientComplement_dense : coefficientComplement_dense_type := by
  intro d k hd F hF hn p
  rw [closure_subtype]
  have himage : ((↑) : rationalCoefficientLocus d → ProjectiveCoefficients d) ''
      ((↑) ⁻¹' coefficientComplement F) = coefficientComplement F := by
    ext x
    exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨⟨x, hx.1⟩, hx, rfl⟩⟩
  rw [himage]
  obtain ⟨q, hq⟩ := hn
  by_cases hpq : p.val = q
  · exact subset_closure (hpq ▸ hq)
  let s : Set ℂ := {z | linePoint hpq z ∉ coefficientComplement F}ᶜ
  have hs : Dense s := (line_bad_countable hd hpq hF hq).dense_compl ℂ
  have h := image_closure_subset_closure_image (s := s) (linePoint_continuous hpq)
    ⟨0, hs 0, rfl⟩
  rw [linePoint_zero] at h
  exact closure_mono (by rintro _ ⟨z, hz, rfl⟩; simpa [s] using hz) h

theorem rationalCoefficientLocus_pathConnected : rationalCoefficientLocus_pathConnected_type := by
  intro d hd
  let A : BinaryForm d := fun i => if i = Fin.last d then 1 else 0
  let B : BinaryForm d := fun i => if i = 0 then 1 else 0
  have hA (X Y : ℂ) : evalBinaryForm A X Y = X ^ d := by
    classical
    change (∑ i : Fin (d + 1), A i * (X ^ (i : ℕ) * Y ^ (d - (i : ℕ)))) = _
    rw [Finset.sum_eq_single (Fin.last d)]
    · simp [A]
    · intro i _ hi
      simp [A, hi]
    · simp
  have hB (X Y : ℂ) : evalBinaryForm B X Y = Y ^ d := by
    classical
    change (∑ i : Fin (d + 1), B i * (X ^ (i : ℕ) * Y ^ (d - (i : ℕ)))) = _
    rw [Finset.sum_eq_single 0]
    · simp [B]
    · intro i _ hi
      simp [B, hi]
    · simp
  have hM : IsAdmissible (A, B) := by
    intro X Y hxy
    change evalBinaryForm A X Y ≠ 0 ∨ evalBinaryForm B X Y ≠ 0
    rw [hA, hB]
    by_cases hx : X = 0
    · right
      exact pow_ne_zero _ (by intro hy; exact hxy (by simp [hx, hy]))
    · exact Or.inl (pow_ne_zero _ hx)
  let M : AdmissiblePair d := ⟨(A, B), hM⟩
  let p := Projectivization.mk ℂ (pairCoefficients d M.val) (admissible_coeff_ne_zero M)
  have hp : p ∈ rationalCoefficientLocus d := by
    apply (rationalCoefficientLocus_mk _ _).mpr
    change IsAdmissible ((pairCoefficients d).symm (pairCoefficients d M.val))
    rw [Equiv.symm_apply_apply]
    exact hM
  let F : Fin 0 → MvPolynomial (CoefficientIndex d) ℂ := Fin.elim0
  have he : coefficientComplement F = rationalCoefficientLocus d := by
    ext x
    change (_ ∧ (∀ j : Fin 0, _)) ↔ _
    simp
  refine ⟨p, hp, fun y hy => ?_⟩
  have hp' : p ∈ coefficientComplement F := by rw [he]; exact hp
  have hy' : y ∈ coefficientComplement F := by rw [he]; exact hy
  have h := coefficientComplement_by_lines hd F (fun j => Fin.elim0 j) p hp' y hy'
  apply h.mono
  change coefficientComplement F ∩ coefficientLine p y ⊆ rationalCoefficientLocus d
  rw [he]
  exact inter_subset_left


open D12Complex (SphereCoordinate sphereCoordinate)

private def chartRepresentative (c : SphereCoordinate) (z : ℂ) : ℂ × ℂ :=
  match c with
  | .finite => (z, 1)
  | .reciprocal => (1, z)

private theorem chartRepresentative_ne_zero (c : SphereCoordinate) (z : ℂ) :
    chartRepresentative c z ≠ 0 := by
  cases c <;> simp [chartRepresentative]

private theorem chartRepresentative_eq (c : SphereCoordinate) (z : ℂ) :
    projectivePoint (chartRepresentative c z).1 (chartRepresentative c z).2 =
      (sphereCoordinate c).symm z := by
  cases c
  · change (if (1 : ℂ) = 0 then DiskSpec.sphereInfty else DiskSpec.sphereFinite (z / 1)) =
      D12Complex.sphereFinite z
    simp
  · change (if z = 0 then DiskSpec.sphereInfty else DiskSpec.sphereFinite (1 / z)) =
      D12Complex.infinityParametrization z
    by_cases hz : z = 0
    · rw [hz, D12Complex.infinityParametrization_zero, ite_eq_left rfl]
    · rw [D12Complex.infinityParametrization_ne_zero z hz, ite_eq_right hz, one_div]

private abbrev JointParameter (d : ℕ) := ParameterSpace (2 * d + 1) × ℂ

private def chartPair {d : ℕ} (i : CoefficientIndex d) (t : ParameterSpace (2 * d + 1)) :
    HomogeneousPair d := (pairCoefficients d).symm (normalizedCoefficients i t)

private def iterateRepresentative {d : ℕ} (i : CoefficientIndex d) (c : SphereCoordinate) :
    ℕ → JointParameter d → ℂ × ℂ
  | 0, u => chartRepresentative c u.2
  | n + 1, u =>
    let xy := iterateRepresentative i c n u
    let M := chartPair i u.1
    (evalBinaryForm M.1 xy.1 xy.2, evalBinaryForm M.2 xy.1 xy.2)

private theorem evalBinaryForm_differentiable {d : ℕ} {A : JointParameter d → BinaryForm d}
    {X Y : JointParameter d → ℂ} (hA : ∀ j, Differentiable ℂ (fun u => A u j))
    (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y) :
    Differentiable ℂ (fun u => evalBinaryForm (A u) (X u) (Y u)) := by
  change Differentiable ℂ (fun u =>
    ∑ j : Fin (d + 1), A u j * (X u ^ (j : ℕ) * Y u ^ (d - (j : ℕ))))
  exact Differentiable.fun_sum fun j _ => (hA j).mul ((hX.pow _).mul (hY.pow _))

private theorem iterateRepresentative_differentiable {d : ℕ} (i : CoefficientIndex d)
    (c : SphereCoordinate) (n : ℕ) : Differentiable ℂ (iterateRepresentative i c n) := by
  induction n with
  | zero =>
    cases c <;> simp only [iterateRepresentative, chartRepresentative] <;> fun_prop
  | succ n ih =>
    let j : Fin (d + 1) ⊕ Fin (d + 1) ≃ CoefficientIndex d :=
      finSumFinEquiv.trans (finCongr (by omega))
    have hleft (k : Fin (d + 1)) :
        Differentiable ℂ (fun u : JointParameter d => (chartPair i u.1).1 k) := by
      change Differentiable ℂ (fun u : JointParameter d => normalizedCoefficients i u.1 (j (.inl k)))
      exact (normalizedCoefficients_differentiable i _).comp differentiable_fst
    have hright (k : Fin (d + 1)) :
        Differentiable ℂ (fun u : JointParameter d => (chartPair i u.1).2 k) := by
      change Differentiable ℂ (fun u : JointParameter d => normalizedCoefficients i u.1 (j (.inr k)))
      exact (normalizedCoefficients_differentiable i _).comp differentiable_fst
    exact (evalBinaryForm_differentiable hleft ih.fst ih.snd).prodMk
      (evalBinaryForm_differentiable hright ih.fst ih.snd)

private theorem iterateRepresentative_agrees {d : ℕ} (hd : 1 ≤ d) (i : CoefficientIndex d)
    (c : SphereCoordinate) (n : ℕ) (t : rationalChartDomain i) (z : ℂ) :
    let xy := iterateRepresentative i c n (t.val, z)
    xy ≠ 0 ∧ projectivePoint xy.1 xy.2 =
      RatdefsSpec.ratIterate (ratInCoefficientChart hd i t) n ((sphereCoordinate c).symm z) := by
  let M : AdmissiblePair d := ⟨chartPair i t.val, t.property⟩
  induction n with
  | zero => exact ⟨chartRepresentative_ne_zero c z, chartRepresentative_eq c z⟩
  | succ n ih =>
    rcases ih with ⟨hne, he⟩
    let xy := iterateRepresentative i c n (t.val, z)
    have hne' : (xy.1, xy.2) ≠ 0 := hne
    have hnz := M.property xy.1 xy.2 hne'
    constructor
    · intro hz
      rcases hnz with hnz | hnz
      · exact hnz (congrArg Prod.fst hz)
      · exact hnz (congrArg Prod.snd hz)
    · have he' : RatdefsSpec.projectivePoint xy.1 xy.2 =
        (RatdefsSpec.evalHomogeneousPair M)^[n] ((sphereCoordinate c).symm z) := he
      change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm M.val.1 xy.1 xy.2)
          (RatdefsSpec.evalBinaryForm M.val.2 xy.1 xy.2) =
        (RatdefsSpec.evalHomogeneousPair M)^[n + 1] ((sphereCoordinate c).symm z)
      rw [← evalHomogeneousPair_projectivePoint M xy.1 xy.2 hne']
      rw [he', Function.iterate_succ_apply']

private theorem finiteChart_projective {X Y : ℂ} (hY : Y ≠ 0) :
    projectivePoint X Y ∈ (sphereCoordinate .finite).source ∧
      sphereCoordinate .finite (projectivePoint X Y) = X / Y := by
  have he : projectivePoint X Y = D12Complex.sphereFinite (X / Y) := ite_eq_right hY
  rw [he]
  exact ⟨OnePoint.coe_ne_infty _, D12Complex.finiteCoordinate_sphereFinite _⟩

private theorem reciprocalChart_projective {X Y : ℂ} (hX : X ≠ 0) :
    projectivePoint X Y ∈ (sphereCoordinate .reciprocal).source ∧
      sphereCoordinate .reciprocal (projectivePoint X Y) = Y / X := by
  have he : projectivePoint X Y = D12Complex.infinityParametrization (Y / X) := by
    by_cases hY : Y = 0
    · change (if Y = 0 then DiskSpec.sphereInfty else DiskSpec.sphereFinite (X / Y)) = _
      rw [ite_eq_left hY, hY, zero_div, D12Complex.infinityParametrization_zero]
    · change (if Y = 0 then DiskSpec.sphereInfty else DiskSpec.sphereFinite (X / Y)) = _
      rw [ite_eq_right hY, D12Complex.infinityParametrization_ne_zero _ (div_ne_zero hY hX), inv_div]
  rw [he]
  exact ⟨(sphereCoordinate .reciprocal).map_target (mem_univ (Y / X)),
    (sphereCoordinate .reciprocal).right_inv (mem_univ (Y / X))⟩

theorem ratIterate_jointHolomorphic : ratIterate_jointHolomorphic_type := by
  intro d hd i n c
  let g := iterateRepresentative i c n
  let U := rationalChartDomain i ×ˢ (sphereCoordinate c).target
  refine ⟨fun u => projectivePoint (g u).1 (g u).2,
    fun t z => (iterateRepresentative_agrees hd i c n t z).2, ?_⟩
  intro u hu
  have hU : IsOpen U := (rationalChartDomain_open hd i).prod
    (by cases c <;> exact isOpen_univ)
  have hg := iterateRepresentative_differentiable i c n
  have hne := (iterateRepresentative_agrees hd i c n ⟨u.1, hu.1⟩ u.2).1
  have diff_div (a b : JointParameter d → ℂ) (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
      (v : JointParameter d) (hne : b v ≠ 0) :
      DifferentiableAt ℂ (fun w => a w / b w) v := by
    rw [show (fun w => a w / b w) = (fun w => a w * (b w)⁻¹) from
      funext fun _ => div_eq_mul_inv _ _]
    exact ha.differentiableAt.mul ((differentiableAt_inv hne).comp v hb.differentiableAt)
  by_cases hY : (g u).2 = 0
  · have hX : (g u).1 ≠ 0 := by
      intro hx
      exact hne (Prod.ext hx hY)
    let V := U ∩ {v | (g v).1 ≠ 0}
    refine ⟨.reciprocal, V, hU.inter (isOpen_ne_fun hg.fst.continuous continuous_const),
      ⟨hu, hX⟩, inter_subset_left, fun v hv => (reciprocalChart_projective hv.2).1, ?_⟩
    refine DifferentiableOn.congr (fun v hv => (diff_div _ _ hg.snd hg.fst v hv.2).differentiableWithinAt) ?_
    exact fun v hv => (reciprocalChart_projective hv.2).2
  · let V := U ∩ {v | (g v).2 ≠ 0}
    refine ⟨.finite, V, hU.inter (isOpen_ne_fun hg.snd.continuous continuous_const),
      ⟨hu, hY⟩, inter_subset_left, fun v hv => (finiteChart_projective hv.2).1, ?_⟩
    refine DifferentiableOn.congr (fun v hv => (diff_div _ _ hg.fst hg.snd v hv.2).differentiableWithinAt) ?_
    exact fun v hv => (finiteChart_projective hv.2).2

end YeChenII
