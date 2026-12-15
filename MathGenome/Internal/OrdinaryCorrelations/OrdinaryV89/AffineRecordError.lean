import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecordError
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecordAccess
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineThinning
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingScale
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

set_option linter.style.haveILetI false

namespace OrdinaryV89.AffineRecordError

open AffineRecords AffineModelSpec AffineRecordCodeSpec AffineRecordAccessSpec
  AffineCentreSpec AffineGroupsSpec CodingModelSpec CodingSeedSpec AffineRecordErrorSpec

noncomputable section

private theorem integrable_bounded {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ)
    (C : ℝ) (hb : ∀ᵐ x ∂μ, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb)

private theorem square_integrable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ x, |g x| ≤ 1) :
    Integrable (fun x => |f x - g x| ^ 2) μ := by
  refine integrable_bounded (μ := μ) ?_ 4 ?_
  · simpa only [sq_abs, Pi.sub_apply] using (hf.sub hg).pow_const (2 : ℕ)
  · exact ae_of_all _ fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h := (abs_sub _ _).trans (add_le_add (hfb x) (hgb x))
      nlinarith [abs_nonneg (f x - g x)]

private theorem conditionalSquare {Ω : Type*} [m₀ : MeasurableSpace Ω] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    {X g : Ω → ℝ} (hX : Measurable[m₀] X) (hg : Measurable[m] g)
    (hXb : ∀ x, |X x| ≤ 1) (hgb : ∀ x, |g x| ≤ 1) :
    μ[(fun x => |X x - g x| ^ 2) | m] =ᵐ[μ]
      fun x => μ[(fun x => X x ^ 2) | m] x - 2 * g x * μ[X | m] x + g x ^ 2 := by
  have hXint := integrable_bounded (μ := μ) hX.aemeasurable 1 (ae_of_all _ hXb)
  let a : Ω → ℝ := fun x => X x ^ 2
  let b : Ω → ℝ := fun x => 2 * g x
  let d : Ω → ℝ := fun x => g x ^ 2
  have ha : Integrable a μ := by
    simpa [a, sq_abs] using square_integrable (μ := μ) hX.aemeasurable aemeasurable_const
      hXb (fun _ => abs_zero.le.trans zero_le_one)
  have hd : Integrable d μ := by
    simpa [d, sq_abs] using square_integrable (μ := μ) (hg.mono hm le_rfl).aemeasurable
      aemeasurable_const hgb (fun _ => abs_zero.le.trans zero_le_one)
  have hb : Measurable[m] b := measurable_const.mul hg
  have hbX : Integrable (b * X) μ := by
    apply integrable_bounded ((hb.mono hm le_rfl).mul hX).aemeasurable 2
    exact ae_of_all _ fun x => by
      change |(2 * g x) * X x| ≤ 2
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        2 * |g x| * |X x| ≤ 2 * 1 * 1 := by gcongr <;> first | apply hgb | apply hXb
        _ = 2 := by norm_num
  have heq : (fun x => |X x - g x| ^ 2) = (a - b * X) + d := by
    funext x
    change |X x - g x| ^ 2 = X x ^ 2 - (2 * g x) * X x + g x ^ 2
    rw [sq_abs]
    ring
  rw [heq]
  have hd' : μ[d | m] = d := condExp_of_stronglyMeasurable hm
    (hg.pow_const 2).stronglyMeasurable hd
  filter_upwards [condExp_add (ha.sub hbX) hd m, condExp_sub ha hbX m,
    condExp_mul_of_stronglyMeasurable_left (m := m) hb.stronglyMeasurable hbX hXint] with x h₁ h₂ h₃
  simpa [hd', a, b, d, Pi.add_apply, Pi.sub_apply, Pi.mul_apply] using
    calc
      μ[a - b * X + d | m] x = μ[a - b * X | m] x + μ[d | m] x := h₁
      _ = μ[a | m] x - μ[b * X | m] x + μ[d | m] x := by rw [h₂]; rfl
      _ = μ[a | m] x - b x * μ[X | m] x + μ[d | m] x := by rw [h₃]; rfl

private theorem multiply_conditional_integral {Ω : Type*} [m₀ : MeasurableSpace Ω] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    {w f : Ω → ℝ} (hw : Measurable[m] w) (hf : Integrable f μ)
    (hwf : Integrable (w * f) μ) :
    (∫ x, w x * μ[f | m] x ∂μ) = ∫ x, w x * f x ∂μ := by
  exact (integral_congr_ae
    (condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable hwf hf).symm).trans
      (integral_condExp (m₀ := m₀) (μ := μ) (f := w * f) hm)

/-- Extending the prefix law to the common completion preserves integrals
of functions measurable in that completion. -/
theorem integral_completedPrefix {Ω : Type*} [m : MeasurableSpace Ω]
    (P : PrefixData Ω) (t : Cutoff) {f : Ω → ℝ} (hf : Measurable[P.completedSpace] f) :
    (integral (completedPrefix P t) f) = ∫ x, f x ∂P.M t := by
  have hId : @Measurable Ω Ω
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M t))))
      P.completedSpace id := fun s hs =>
    NullMeasurableSet.mono_ac hs (CodingModel.prefix_absolutelyContinuous P t)
  have amp : AEMeasurable f (P.M t) :=
    (show NullMeasurable f P.reference from hf).aemeasurable.mono_ac
      (CodingModel.prefix_absolutelyContinuous P t)
  calc
    (integral (completedPrefix P t) f) = integral (P.M t).completion f :=
      @integral_map (NullMeasurableSpace Ω (P.M t)) ℝ _ _ _ (P.M t).completion
        Ω P.completedSpace id (@Measurable.aemeasurable _ _ _ P.completedSpace _ _ hId)
        f (by
          letI := P.completedSpace
          exact hf.aestronglyMeasurable)
    _ = ∫ x, f x ∂P.M t := by
      rw [integral_congr_ae (show f =ᵐ[(P.M t).completion] amp.mk f from amp.ae_eq_mk),
        integral_congr_ae amp.ae_eq_mk]
      have hid : @Measurable Ω Ω
          (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M t))))
          m id := fun s hs => hs.nullMeasurableSet
      have hmap : @Measure.map
          (NullMeasurableSpace Ω (P.M t)) Ω _ m id
          (P.M t).completion = P.M t := by
        ext s hs
        exact Measure.map_apply hid hs
      have hm : @AEMeasurable (NullMeasurableSpace Ω (P.M t)) Ω m _ id
          (P.M t).completion := @Measurable.aemeasurable _ _ _ m _ _ hid
      have hmk : @AEStronglyMeasurable Ω ℝ _ m m (amp.mk f)
          (@Measure.map (NullMeasurableSpace Ω (P.M t)) Ω _ m id (P.M t).completion) := by
        rw [hmap]
        exact amp.measurable_mk.aestronglyMeasurable
      have hInt := @integral_map (NullMeasurableSpace Ω (P.M t)) ℝ _ _ _
        (P.M t).completion Ω m id hm (amp.mk f) hmk
      exact hInt.symm.trans (congrArg (fun ν => integral ν (amp.mk f)) hmap)

private theorem aemeasurable_down {Ω : Type*} [MeasurableSpace Ω]
    (P : PrefixData Ω) {f : Ω → ℝ} (hf : Measurable[P.completedSpace] f) (t : Cutoff) :
    AEMeasurable f (P.M t) :=
  (show NullMeasurable f P.reference from hf).aemeasurable.mono_ac
    (CodingModel.prefix_absolutelyContinuous P t)

private theorem scaled_prefix_bound {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    {s t : Cutoff} (hst : s.val ≤ t.val) (h : t.val / s.val ≤ 5 / 4) :
    P.M s ≤ (ENNReal.ofReal (5 / 4)) • P.M t := by
  rw [CodingRaw.prefixDensity P s t hst]
  intro E
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal h) (Measure.restrict_le_self E)


variable {k r : ℕ} {v : Factors k} {A : Model v}

open private shift_coords usable_divides ae_inverse_properties from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecordAccess
open private phase_mass haar_map inverse_preserving from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
open private eligible measurableSet_eligible from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineGroups
open private gateAverage_mem_Icc from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineBadGate

private theorem dataCompletedV (O : Observable A) :
    Measurable[A.prefixModel.toPrefixData.completedSpace] O.V := by
  intro s hs
  exact NullMeasurableSet.mono_ac
    (AffineFields.testField_le_completedSpace A _ (O.measurable_V hs))
    (AffineReference.reference_equivalence A).2.2

private theorem dataCompletedF (R : ReadingFamily A r) (O : Observable A) (B : Cutoff)
    {q : ℕ+} {ε : ℝ} {f : PositiveRecord k → ℝ}
    (hf : IsApproximant O R B q ε f) :
    Measurable[A.prefixModel.toPrefixData.completedSpace] f := by
  obtain ⟨_, _, φ, hφ, rfl⟩ := hf
  apply hφ.comp
  let P := A.prefixModel.toPrefixData
  have hread (l : Fin r) : Measurable[P.completedSpace]
      (readAt R l (R.forms l).intercept) := by
    have hw : NullMeasurable (R.W l) P.reference := fun s hs =>
      NullMeasurableSet.mono_ac (R.measurable_W l hs).1
        (AffineReference.reference_equivalence A).2.2
    have hd := (CodingRaw.dilationNonsingular P (R.forms l).slope
      (A.prefixModel.dilation_law _)).2
    have hs := (CodingObservable.shift_preserves A.prefixModel (R.forms l).intercept).2
    exact (hw.comp_quasiMeasurePreserving (hs.quasiMeasurePreserving.comp hd)).measurable'
  letI : NeZero q.val := ⟨q.ne_zero⟩
  have ht : Measurable (scaledTime A B) := P.measurable_u.div_const _
  have hp : Measurable (fun y : PositiveRecord k => y.val.2.2.1) :=
    measurable_snd.fst.comp (measurable_snd.comp measurable_subtype_coe)
  have hz : Measurable (fun y => ProfiniteInt.residue q.val (P.z y)) :=
    (ProfiniteInt.continuous_residue q.val).measurable.comp P.measurable_z
  have lift : (inferInstance : MeasurableSpace (PositiveRecord k)) ≤ P.completedSpace :=
    fun s hs => hs.nullMeasurableSet
  letI : MeasurableSpace (PositiveRecord k) := P.completedSpace
  exact (ht.mono lift le_rfl).prodMk ((hp.mono lift le_rfl).prodMk
    ((hz.mono lift le_rfl).prodMk (measurable_pi_iff.mpr hread)))

/-- The inverse sends the restricted prefix to the divided cutoff with mass `1/e`. -/
private theorem divided_integral (B T : Cutoff) (e : ℕ+)
    (J : PositiveRecord k → ℝ) (hJ : ∀ t, AEMeasurable J (A.prefixModel.M t)) :
    let P := A.prefixModel.toPrefixData
    let D := ⟨B.val * T.val / (e.val : ℝ),
      div_pos (mul_pos B.property T.property) (Nat.cast_pos.mpr e.property)⟩
    let inv := CodingRawSpec.inverse P e (A.prefixModel.dilationInverse e)
    (∫ y in P.phase e, J (inv y) ∂P.M (scaledCutoff B T)) =
      (e.val : ℝ)⁻¹ * ∫ x, J x ∂P.M D := by
  dsimp only
  let P := A.prefixModel.toPrefixData
  let D : Cutoff := ⟨B.val * T.val / (e.val : ℝ),
    div_pos (mul_pos B.property T.property) (Nat.cast_pos.mpr e.property)⟩
  let inv := CodingRawSpec.inverse P e (A.prefixModel.dilationInverse e)
  let U := scaledCutoff B T
  have he : (e.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr e.ne_zero
  have hU : scaleCutoff e D = U := by
    apply Subtype.ext
    change (e.val : ℝ) * (B.val * T.val / e.val) = B.val * T.val
    field_simp
  have hm : Measurable inv :=
    (inverse_preserving P e (A.prefixModel.dilation_law e) _).measurable
  have hmap := A.prefixModel.dilation_law e D
  change Measure.map (P.D e) (P.M D) = cond (P.M (scaleCutoff e D)) (P.phase e) at hmap
  rw [hU, ProbabilityTheory.cond, phase_mass, inv_inv] at hmap
  have hrestrict : (P.M U).restrict (P.phase e) =
      (e.val : ℝ≥0∞)⁻¹ • Measure.map (P.D e) (P.M D) := by
    have hn : (e.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast e.ne_zero
    rw [hmap, smul_smul, ENNReal.inv_mul_cancel hn
      (ENNReal.natCast_ne_top _), one_smul]
  have hleft : inv ∘ P.D e =ᵐ[P.M D] id := by
    classical
    filter_upwards [(CodingModel.prefix_absolutelyContinuous P D).ae_le
      (A.prefixModel.dilationInverse e).left_inverse] with x hx
    obtain ⟨hx, h⟩ := hx
    change P.D e x ∈ P.phase e at hx
    simpa only [inv, Function.comp_apply, id_eq, CodingRawSpec.inverse, dite_eq_left hx] using h
  change ∫ y, J (inv y) ∂((P.M U).restrict (P.phase e)) =
    (e.val : ℝ)⁻¹ * ∫ x, J x ∂P.M D
  rw [hrestrict, integral_smul_measure, ← integral_map hm.aemeasurable]
  · rw [Measure.map_map hm (P.measurable_D e), Measure.map_congr hleft, Measure.map_id]
    simp [ENNReal.toReal_inv, smul_eq_mul]
  · rw [Measure.map_map hm (P.measurable_D e), Measure.map_congr hleft, Measure.map_id]
    exact (hJ D).aestronglyMeasurable


/-- Conditional squared loss is minimized by the conditional mean. A predictor
identically zero gives the upper bound of one for input in `[-1,1]`. -/
private theorem conditionalVariance {Ω : Type*} [m₀ : MeasurableSpace Ω] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    {X Z : Ω → ℝ} (hX : Measurable[m₀] X) (hZ : Measurable[m] Z)
    (hXb : ∀ x, |X x| ≤ 1) (hZb : ∀ x, |Z x| ≤ 1)
    (hmean : Z =ᵐ[μ] μ[X | m]) :
    let R := μ[(fun x => |X x - Z x| ^ 2) | m]
    (∀ᵐ x ∂μ, R x ∈ Icc 0 1) ∧
      ∀ {g : Ω → ℝ}, Measurable[m] g → (∀ x, |g x| ≤ 1) →
        R ≤ᵐ[μ] μ[(fun x => |X x - g x| ^ 2) | m] := by
  dsimp only
  have hZeq := conditionalSquare (m₀ := m₀) hm μ hX hZ hXb hZb
  have hmin {g : Ω → ℝ} (hg : Measurable[m] g) (hgb : ∀ x, |g x| ≤ 1) :
      μ[(fun x => |X x - Z x| ^ 2) | m] ≤ᵐ[μ] μ[(fun x => |X x - g x| ^ 2) | m] := by
    filter_upwards [hZeq, hmean, conditionalSquare (m₀ := m₀) hm μ hX hg hXb hgb] with x h₁ h₂ h₃
    rw [h₁, h₃, ← h₂]
    nlinarith [sq_nonneg (g x - Z x)]
  refine ⟨?_, fun hg hb => hmin hg hb⟩
  have hupper := condExp_mono (m := m)
    (square_integrable (μ := μ) hX.aemeasurable aemeasurable_const hXb
      (fun _ => by norm_num : ∀ x : Ω, |(0 : ℝ)| ≤ 1)) (integrable_const (1 : ℝ))
    (ae_of_all μ fun x => by
      simp only [sub_zero]
      nlinarith [hXb x, abs_nonneg (X x)])
  rw [condExp_const (m₀ := m₀) (μ := μ) hm] at hupper
  filter_upwards [hmin (g := fun _ => 0) measurable_const (fun _ => by norm_num),
    hupper, condExp_nonneg (m := m) (μ := μ) (f := fun x => |X x - Z x| ^ 2)
      (ae_of_all _ fun x => sq_nonneg _)] with x hminx hux hnon
  exact ⟨hnon, hminx.trans hux⟩


private theorem completed_le {Ω : Type*} [m : MeasurableSpace Ω] (P : PrefixData Ω) :
    m ≤ P.completedSpace := fun _ hs => hs.nullMeasurableSet

private theorem divisorLoss (O : Observable A) (R : ReadingFamily A r)
    (B T : Cutoff) (lam Y F : ℝ) (q : ℕ+) (ε : ℝ) (f : PositiveRecord k → ℝ)
    (part : PrimePartition (primeWindow lam Y) r (extraCount lam))
    (hcov : Covers (primeWindow lam Y) q F) (hf : IsApproximant O R B q ε f)
    (n : ℕ) (i : Fin n) (e : ℕ+)
    (he : e ∈ divisorSet (primeWindow lam Y) (productLength Y) T.val)
    (hU : MeasurableSet[information R lam Y T n F] {y | usable R lam Y T part e (i.val : ℤ) y})
    (hm : information R lam Y T n F ≤ A.prefixModel.toPrefixData.completedSpace) :
    let P := A.prefixModel.toPrefixData
    let t := scaledCutoff B T
    let μ : Measure[P.completedSpace] _ := completedPrefix P t
    (∫ y in {y | usable R lam Y T part e (i.val : ℤ) y},
      conditionalLoss O R lam Y B T n F i y ∂μ) ≤
      (e.val : ℝ)⁻¹ * ((5 / 4 : ℝ) *
        ∫ x, gate part R.forms (P.z x) * |O.V x - f x| ^ 2 ∂P.M B) := by
  classical
  dsimp only
  let P := A.prefixModel.toPrefixData
  let t := scaledCutoff B T
  let μ : Measure[P.completedSpace] _ := completedPrefix P t
  let S := AffineFieldsSpec.shiftAt A (i.val : ℤ)
  let X := O.V ∘ S
  let Z := fun y => reconstruction O R lam Y B T n F y i
  let U := {y | usable R lam Y T part e (i.val : ℤ) y}
  let I := U.indicator (fun _ => (1 : ℝ))
  let H := fun x => gate part R.forms (P.z x) * |O.V x - f x| ^ 2
  let Rᵢ := conditionalLoss O R lam Y B T n F i
  letI : IsProbabilityMeasure μ := CodingSeed.completedPrefix_probability P t
  have hS := (CodingObservable.shift_preserves A.prefixModel (i.val : ℤ))
  have hX : Measurable[P.completedSpace] X :=
    ((show NullMeasurable O.V P.reference from dataCompletedV O).comp_quasiMeasurePreserving
      hS.2.quasiMeasurePreserving).measurable'
  have hRec := AffineRecordCode.reconstruction_properties O R lam Y B T n F
  have hZ : Measurable[information R lam Y T n F] Z := by
    letI := information R lam Y T n F
    exact (measurable_pi_iff.mp hRec.1) i
  have hZb : ∀ y, |Z y| ≤ 1 := fun y => hRec.2.1 y i
  have hmean : Z =ᵐ[μ] condExp (m₀ := P.completedSpace) (information R lam Y T n F) μ X :=
    hRec.2.2.mono fun x hx => hx i
  have hVar := conditionalVariance (m₀ := P.completedSpace) hm μ hX hZ
    (fun x => O.abs_le_one (S x)) hZb hmean
  obtain ⟨_, _, _, _, g, hg, hgEq⟩ :=
    AffineRecordAccess.approximant_readable O R lam Y F B T n i part e q ε f hcov hf he
  let g' := fun y => max (-1) (min 1 (g y))
  have hg' : Measurable[information R lam Y T n F] g' := by
    letI := information R lam Y T n F
    exact measurable_const.max (measurable_const.min hg)
  have hgb : ∀ y, |g' y| ≤ 1 := fun y =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hI : Measurable[information R lam Y T n F] I := by
    letI := information R lam Y T n F
    exact measurable_const.indicator hU
  have hIb : ∀ y, |I y| ≤ 1 := fun y => by by_cases hy : y ∈ U <;> simp [I, hy]
  let J := fun y => |X y - g' y| ^ 2
  have hJ : Measurable[P.completedSpace] J := by
    simpa only [J, sq_abs, Pi.sub_apply] using (hX.sub (hg'.mono hm le_rfl)).pow_const (2 : ℕ)
  have hJi := square_integrable hX.aemeasurable (hg'.mono hm le_rfl).aemeasurable
    (μ := μ) (fun y => O.abs_le_one (S y)) hgb
  have hIR : Integrable (I * Rᵢ) μ := by
    have hr : Integrable Rᵢ μ := integrable_condExp
    exact hr.bdd_mul (hI.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs] using hIb y))
  have hIC : Integrable (I * μ[J | information R lam Y T n F]) μ :=
    integrable_condExp.bdd_mul (hI.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs] using hIb y))
  have hIJ : Integrable (I * J) μ :=
    hJi.bdd_mul (hI.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs] using hIb y))
  have hmin : (∫ y in U, Rᵢ y ∂μ) ≤ ∫ y, I y * J y ∂μ := by
    letI := P.completedSpace
    rw [← integral_indicator (hm U hU), ← multiply_conditional_integral hm μ hI hJi hIJ]
    have hUR : U.indicator Rᵢ = I * Rᵢ := by
      funext y
      by_cases hy : y ∈ U <;> simp [I, hy]
    rw [hUR]
    exact integral_mono_ae hIR hIC (by
      filter_upwards [hVar.2 hg' hgb] with y hy
      by_cases hu : y ∈ U
      · have hLossEq : squareLoss O R lam Y B T n F i =
            (fun x => |X x - Z x| ^ 2) := rfl
        have hIone : I y = 1 := indicator_of_mem hu _
        have hReq : Rᵢ y =
            μ[squareLoss O R lam Y B T n F i | information R lam Y T n F] y := rfl
        simp only [Pi.mul_apply, hIone, one_mul]
        rw [hReq, hLossEq]
        exact hy
      · simp [I, hu])
  have hH : Measurable[P.completedSpace] H := by
    have hgate := (((AffineGroups.measurable_gate part R.forms).comp P.measurable_z).mono
        (completed_le P) le_rfl)
    have hsq := (((dataCompletedV O).sub (dataCompletedF R O B hf)).pow_const (2 : ℕ))
    rw [show H = (gate part R.forms ∘ P.z) * (fun x => (O.V - f) x ^ 2) from by
      funext x
      simp only [H, Pi.mul_apply, Pi.sub_apply, Function.comp_apply, sq_abs]]
    exact hgate.mul hsq
  have hH0 : ∀ x, 0 ≤ H x := fun x => by
    apply mul_nonneg _ (sq_nonneg _)
    unfold gate
    split <;> norm_num
  have hHb : ∀ x, |H x| ≤ 4 := fun x => by
    rw [abs_of_nonneg (hH0 x)]
    have hb := (abs_sub (O.V x) (f x)).trans (add_le_add (O.abs_le_one x) (hf.1 x))
    dsimp [H]
    unfold gate
    split <;> simp only [one_mul, zero_mul]
    · nlinarith [abs_nonneg (O.V x - f x)]
    · norm_num
  have hIntegralH (s : Cutoff) (c : ℝ≥0∞) (hc : c ≠ ∞) :
      Integrable H (c • P.M s) := by
    haveI : IsProbabilityMeasure (P.M s) := P.probability s
    exact (integrable_bounded (aemeasurable_down P hH s) 4 (ae_of_all _ hHb)).smul_measure hc
  let inv := CodingRawSpec.inverse P e (A.prefixModel.dilationInverse e)
  let s : Cutoff := ⟨B.val * T.val / (e.val : ℝ),
    div_pos (mul_pos B.property T.property) (Nat.cast_pos.mpr e.property)⟩
  have hdom : P.M s ≤ ENNReal.ofReal (5 / 4) • P.M B := by
    obtain ⟨⟨he₁, he₂⟩, _⟩ := (AffineCentre.mem_divisorSet _ _ _ _).mp he
    apply scaled_prefix_bound
    · change B.val * T.val / (e.val : ℝ) ≤ B.val
      rw [div_le_iff₀ (Nat.cast_pos.mpr e.property)]
      exact mul_le_mul_of_nonneg_left he₁ B.property.le
    · rw [div_le_iff₀ s.property]
      change B.val ≤ (5 / 4) * (B.val * T.val / (e.val : ℝ))
      rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr e.property)]
      nlinarith [mul_le_mul_of_nonneg_left he₂ B.property.le]
  have hDown : (∫ x, H x ∂P.M s) ≤ (5 / 4 : ℝ) * ∫ x, H x ∂P.M B := by
    calc
      _ ≤ ∫ x, H x ∂(ENNReal.ofReal (5 / 4) • P.M B) :=
        integral_mono_measure hdom (ae_of_all _ hH0) (hIntegralH B _ ENNReal.ofReal_ne_top)
      _ = _ := by rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  have hphase : (∫ y, I y * J y ∂μ) ≤
       ∫ y in P.phase e, H (inv y) ∂P.M t := by
    let Vphase := S ⁻¹' P.phase e
    have hph := CodingModel.measurable_phase P e
    have hVphase : MeasurableSet Vphase := hS.2.measurable hph
    have hUphase : U ⊆ Vphase := fun y hy =>
      usable_divides R lam Y T part e i.val y hy
    have hshiftmap : Measure.map S ((P.M t).restrict Vphase) =
        (P.M t).restrict (P.phase e) := by
      change Measure.map (CodingObservableSpec.shift A.prefixModel (i.val : ℤ))
        ((P.M t).restrict (CodingObservableSpec.shift A.prefixModel (i.val : ℤ) ⁻¹' P.phase e)) = _
      rw [← Measure.restrict_map hS.2.measurable hph, (hS.1 t).map_eq]
    have hinv := (CodingRaw.inverseNonsingular P e (A.prefixModel.dilation_law e)
      (A.prefixModel.dilationInverse e)).2
    have hHcomp : AEMeasurable (H ∘ inv) ((P.M t).restrict (P.phase e)) :=
      (show NullMeasurable H P.reference from hH).aemeasurable.comp_quasiMeasurePreserving
        (hinv.mono_left ((CodingModel.prefix_absolutelyContinuous P t).restrict _))
    have hHshift : AEMeasurable (fun y => H (inv (S y))) ((P.M t).restrict Vphase) :=
      (hshiftmap.symm ▸ hHcomp).comp_measurable hS.2.measurable
    haveI : IsProbabilityMeasure (P.M t) := P.probability t
    have hvf := (CodingModel.prefix_absolutelyContinuous P t).trans
      (AffineReference.reference_equivalence A).2.2
    have hae : ∀ᵐ y ∂P.M t, y ∈ U → J y ≤ H (inv (S y)) := by
      filter_upwards [hvf.ae_le (AffineRecordAccess.probe O R lam Y T n i part e).2,
        hvf.ae_le hgEq, hvf.ae_le (ae_inverse_properties A e (fun _ => True)
          (ae_of_all _ fun _ => trivial) (i.val : ℤ))] with y hv hgx hdx
      intro hu
      have hv' := (hv hu).1
      have hgx' := (hgx hu).2.2.2
      have hd : P.D e (inv (S y)) = S y := (hdx (hUphase hu)).1
      have hz : shiftedResidue A (i.val : ℤ) y =
          (e.val : ProfiniteInt) * P.z (inv (S y)) := by
        calc
          _ = P.z (S y) := (shift_coords A i.val y).1.symm
          _ = P.z (P.D e (inv (S y))) := congrArg P.z hd.symm
          _ = _ := P.dilate_z e (inv (S y))
      have hG := AffinePartition.divisionGateMulLeGate part R.forms e (P.z (inv (S y)))
      rw [← hz, hu.2] at hG
      have hgclip : g' y = f (inv (S y)) := by
        change f (inv (S y)) = g y at hgx'
        have h := abs_le.mp (hf.1 (inv (S y)))
        change max (-1) (min 1 (g y)) = _
        rw [← hgx', min_eq_right h.2, max_eq_right h.1]
      change O.V (inv (S y)) = X y at hv'
      change |X y - g' y| ^ 2 ≤ gate part R.forms (P.z (inv (S y))) *
        |O.V (inv (S y)) - f (inv (S y))| ^ 2
      rw [hgclip, ← hv']
      exact le_mul_of_one_le_left (sq_nonneg _) hG
    have hcalc : (∫ y, I y * J y ∂P.M t) =
        ∫ y in Vphase, I y * J y ∂P.M t := by
      rw [← integral_indicator hVphase]
      apply congrArg (integral (P.M t))
      funext y
      by_cases hy : y ∈ Vphase
      · simp [hy]
      · have hnot : y ∉ U := fun hu => hy (hUphase hu)
        simp [hy, I, hnot]
    rw [integral_completedPrefix P t (f := fun y => I y * J y)
      ((hI.mono hm le_rfl).mul hJ), hcalc]
    calc
      _ ≤ ∫ y in Vphase, H (inv (S y)) ∂P.M t := by
        apply integral_mono_ae
        · exact ((integrable_bounded (aemeasurable_down P hJ t) 4
            (ae_of_all _ fun y => by
              have h := (abs_sub (X y) (g' y)).trans
                (add_le_add (O.abs_le_one (S y)) (hgb y))
              rw [show J y = |X y - g' y| ^ 2 from rfl, abs_of_nonneg (sq_nonneg _)]
              nlinarith [abs_nonneg (X y - g' y)] )).bdd_mul
                (aemeasurable_down P (hI.mono hm le_rfl) t).aestronglyMeasurable
                (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hIb y)).restrict
        · exact integrable_bounded hHshift 4 (ae_of_all _ fun y => hHb _)
        · filter_upwards [Measure.absolutelyContinuous_restrict.ae_le hae] with y hy
          by_cases hmem : y ∈ U
          · simpa [I, hmem] using hy hmem
          · simpa [I, hmem] using hH0 (inv (S y))
      _ = _ := by rw [← hshiftmap]; exact (integral_map hS.2.measurable.aemeasurable
        (hshiftmap.symm ▸ hHcomp).aestronglyMeasurable).symm
  exact hmin.trans (hphase.trans (by
    rw [divided_integral B T e H (aemeasurable_down P hH)]
    exact mul_le_mul_of_nonneg_left hDown (by positivity)))


private theorem weight_gate_sum {P : Finset Nat.Primes} {h b : ℕ}
    (part : PrimePartition P r h) (readings : Fin r → Reading)
    (E : Finset ℕ+) (z : ProfiniteInt) :
    centreWeight E P b z * gateAverage part readings E b z =
      (reciprocalMass E)⁻¹ * ∑ e ∈ E,
        if e ∈ eligibleDivisors E P b z ∧ divisionGate part readings e z = 1
        then 1 else 0 := by
  classical
  have hsub : eligibleDivisors E P b z ⊆ E := Finset.filter_subset _ _
  have heq : ∑ e ∈ E, (if e ∈ eligibleDivisors E P b z ∧
      divisionGate part readings e z = 1 then (1 : ℝ) else 0) =
      ∑ e ∈ eligibleDivisors E P b z, divisionGate part readings e z := by
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro e he
      simp only [he, true_and]
      unfold divisionGate
      split <;> norm_num
    · intro e _ he
      simp [he]
  rw [heq]
  unfold centreWeight gateAverage eligibleCount
  by_cases hz : eligibleDivisors E P b z = ∅
  · simp [hz]
  · have hn : ((eligibleDivisors E P b z).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hz))
    field_simp

private theorem reciprocalMass_nonneg (E : Finset ℕ+) : 0 ≤ reciprocalMass E := by
  unfold reciprocalMass
  positivity

private theorem weightedSplit {Ω : Type*} [m₀ : MeasurableSpace Ω] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    {ρ L loss : Ω → ℝ} (hρ : Measurable[m] ρ) (hL : Measurable[m] L)
    (hloss : Integrable loss μ) {c C D : ℝ} (hc : 0 < c)
    (hρb : ∀ x, ρ x ∈ Icc 0 C) (hLb : ∀ x, L x ∈ Icc 0 D)
    (hR : ∀ᵐ x ∂μ, μ[loss | m] x ∈ Icc 0 1) :
    (∫ x, ρ x * loss x ∂μ) ≤
      (∫ x in {x | L x < c / 2}, ρ x ∂μ) + (2 / c) * ∫ x, ρ x * L x * μ[loss | m] x ∂μ := by
  letI : MeasurableSpace Ω := m₀
  let bad := {x | L x < c / 2}
  have hb : MeasurableSet bad := measurableSet_lt (hL.mono hm le_rfl) measurable_const
  have hρ' := (hρ.mono hm le_rfl).aestronglyMeasurable (μ := μ)
  have hρb' : ∀ᵐ x ∂μ, ‖ρ x‖ ≤ C := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hρb x).1]
    exact (hρb x).2
  have hρi := integrable_bounded hρ'.aemeasurable C
    (by simpa only [Real.norm_eq_abs] using hρb')
  have hL' := (hL.mono hm le_rfl).aestronglyMeasurable (μ := μ)
  have hLb' : ∀ᵐ x ∂μ, ‖L x‖ ≤ D := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hLb x).1]
    exact (hLb x).2
  have hprod : Integrable (fun x => ρ x * L x * μ[loss | m] x) μ := by
    simpa only [mul_assoc] using ((integrable_condExp (μ := μ) (m := m) (f := loss)).bdd_mul
      hL' hLb').bdd_mul hρ' hρb'
  rw [← multiply_conditional_integral hm μ hρ hloss (hloss.bdd_mul hρ' hρb'),
    ← integral_indicator hb, ← integral_const_mul,
    ← integral_add (hρi.indicator hb) (hprod.const_mul _)]
  apply integral_mono_ae (integrable_condExp.bdd_mul hρ' hρb')
    ((hρi.indicator hb).add (hprod.const_mul _))
  filter_upwards [hR] with x hx
  change ρ x * μ[loss | m] x ≤ bad.indicator ρ x + (2 / c) *
    (ρ x * L x * μ[loss | m] x)
  have hρ0 := (hρb x).1
  have hL0 := (hLb x).1
  by_cases h : x ∈ bad
  · rw [indicator_of_mem h]
    have h₁ : ρ x * μ[loss | m] x ≤ ρ x := mul_le_of_le_one_right hρ0 hx.2
    exact h₁.trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (by norm_num) hc.le) (mul_nonneg (mul_nonneg hρ0 hL0) hx.1)))
  · rw [indicator_of_notMem h, zero_add]
    have hh : 1 ≤ (2 / c) * L x := by
      have hhalf : c / 2 ≤ L x := le_of_not_gt h
      calc
        1 = (2 / c) * (c / 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (by positivity)
    calc
      _ ≤ ((2 / c) * L x) * (ρ x * μ[loss | m] x) :=
        le_mul_of_one_le_left (mul_nonneg hρ0 hx.1) hh
      _ = _ := by ring

theorem weightedLoss : weightedLossStatement := by
  intro k r v A O R B T lam Y F part q ε f hc hcov hf
  dsimp only
  intro n i
  let P := A.prefixModel.toPrefixData
  let t := scaledCutoff B T
  let μ : Measure[P.completedSpace] _ := completedPrefix P t
  let W := primeWindow lam Y
  let E := divisorSet W (productLength Y) T.val
  let b := cutoffCount lam
  let c := gateConstant lam r
  let zᵢ := shiftedResidue A (i.val : ℤ)
  let ρ := centreWeight E W b
  let L := gateAverage part R.forms E b
  let loss := squareLoss O R lam Y B T n F i
  let J := conditionalLoss O R lam Y B T n F i
  let d := ∫ x, gate part R.forms (P.z x) * |O.V x - f x| ^ 2 ∂P.M B
  have hm : information R lam Y T n F ≤ P.completedSpace :=
    sup_le (CodingModel.information_le_completed P F)
      (AffineRecordCode.measurable_message R lam Y T n).comap_le
  obtain ⟨hFlags, _, hL, hρ⟩ := AffineRecordAccess.flags_readable R lam Y F T n i part hcov.1
  have hU (e : ℕ+) (he : e ∈ E) :
      MeasurableSet[information R lam Y T n F] {y | usable R lam Y T part e (i.val : ℤ) y} :=
    (hFlags e he).1.inter ((hFlags e he).2 (measurableSet_singleton 1))
  have hdiv (e : ℕ+) (he : e ∈ E) :=
    divisorLoss O R B T lam Y F q ε f part hcov hf n i e he (hU e he) hm
  have haar : Measure.map zᵢ (P.M t) = ProfiniteInt.haar := by
    have hs := (CodingObservable.shift_preserves A.prefixModel (i.val : ℤ)).1 t
    have hz : zᵢ = P.z ∘ AffineFieldsSpec.shiftAt A (i.val : ℤ) :=
      funext fun y => (shift_coords A i.val y).1.symm
    rw [hz]
    change Measure.map (P.z ∘ CodingObservableSpec.shift A.prefixModel (i.val : ℤ))
      (P.M t) = ProfiniteInt.haar
    rw [← Measure.map_map P.measurable_z hs.measurable, hs.map_eq, haar_map]
  have hlaw : ∫ y in {y | L (zᵢ y) < c / 2}, ρ (zᵢ y) ∂μ =
      ∫ z in {z | L z < c / 2}, ρ z ∂ProfiniteInt.haar := by
    classical
    let bad := {z | L z < c / 2}
    have hb : MeasurableSet bad :=
      measurableSet_lt (AffineGroups.measurable_gateAverage part R.forms E b) measurable_const
    have hr : Measurable ρ := by
      have hsum : Measurable (fun z => ∑ e ∈ E,
          if eligible W b e z then (1 : ℝ) else 0) :=
        Finset.measurable_sum E fun e _ => Measurable.ite
          (measurableSet_eligible W b e) measurable_const measurable_const
      convert hsum.div_const (reciprocalMass E) using 1
      funext z
      simp only [ρ, centreWeight, eligibleCount, eligibleDivisors]
      rw [Finset.sum_boole]
    have hz : Measurable zᵢ := P.measurable_z.add measurable_const
    have hpre : MeasurableSet[P.completedSpace] (zᵢ ⁻¹' bad) :=
      (hz hb).nullMeasurableSet
    have hInt : (∫ y in {y | L (zᵢ y) < c / 2}, ρ (zᵢ y) ∂μ) =
        integral μ (bad.indicator ρ ∘ zᵢ) := by
      letI := P.completedSpace
      change integral (μ.restrict (zᵢ ⁻¹' bad)) (ρ ∘ zᵢ) = _
      rw [← integral_indicator hpre]
      apply congrArg (integral μ)
      funext y
      by_cases hy : zᵢ y ∈ bad <;> simp [hy, Function.comp_def]
    rw [hInt, integral_completedPrefix P t (((hr.indicator hb).comp hz).mono (completed_le P) le_rfl),
      ← integral_indicator hb, ← haar]
    exact (integral_map hz.aemeasurable (hr.indicator hb).aestronglyMeasurable).symm
  letI : IsProbabilityMeasure μ := CodingSeed.completedPrefix_probability P t
  let X := O.V ∘ AffineFieldsSpec.shiftAt A (i.val : ℤ)
  let Z := fun y => reconstruction O R lam Y B T n F y i
  have hRec := AffineRecordCode.reconstruction_properties O R lam Y B T n F
  have hX : Measurable[P.completedSpace] X :=
    ((show NullMeasurable O.V P.reference from dataCompletedV O).comp_quasiMeasurePreserving
      (CodingObservable.shift_preserves A.prefixModel (i.val : ℤ)).2.quasiMeasurePreserving).measurable'
  letI : MeasurableSpace (PositiveRecord k) := P.completedSpace
  have hZ : Measurable[information R lam Y T n F] Z := by
    letI := information R lam Y T n F
    exact (measurable_pi_iff.mp hRec.1) i
  have hloss : Integrable loss μ :=
    square_integrable hX.aemeasurable (hZ.mono hm le_rfl).aemeasurable
      (fun _ => O.abs_le_one _) (fun y => hRec.2.1 y i)
  have hJ : ∀ᵐ y ∂μ, J y ∈ Icc 0 1 :=
    (conditionalVariance hm μ hX hZ (fun _ => O.abs_le_one _)
      (fun y => hRec.2.1 y i) (hRec.2.2.mono fun y hy => hy i)).1
  have hFirst : (∫ y, ρ (zᵢ y) * L (zᵢ y) * J y ∂μ) ≤ (5 / 4 : ℝ) * d := by
    classical
    let U := fun e => {y | usable R lam Y T part e (i.val : ℤ) y}
    have hji : Integrable J μ := integrable_condExp
    have hint (e : ℕ+) (he : e ∈ E) : Integrable ((U e).indicator J) μ :=
      hji.indicator (hm _ (hU e he))
    have hfun : (fun y => ρ (zᵢ y) * L (zᵢ y) * J y) =
        fun y => (reciprocalMass E)⁻¹ * ∑ e ∈ E, (U e).indicator J y := by
      funext y
      rw [weight_gate_sum part R.forms E (zᵢ y), mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      by_cases hy : y ∈ U e
      · have h := hy
        change e ∈ eligibleDivisors E W b (zᵢ y) ∧
          divisionGate part R.forms e (zᵢ y) = 1 at h
        rw [ite_eq_left h, indicator_of_mem hy, one_mul]
      · have h := hy
        change ¬(e ∈ eligibleDivisors E W b (zᵢ y) ∧
          divisionGate part R.forms e (zᵢ y) = 1) at h
        rw [ite_eq_right h, indicator_of_notMem hy, zero_mul]
    rw [hfun, integral_const_mul, integral_finsetSum E hint]
    calc
      _ ≤ (reciprocalMass E)⁻¹ * ∑ e ∈ E, (e.val : ℝ)⁻¹ * ((5 / 4) * d) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (reciprocalMass_nonneg E))
        apply Finset.sum_le_sum
        intro e he
        rw [integral_indicator (hm _ (hU e he))]
        exact hdiv e he
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        change (reciprocalMass E)⁻¹ * (reciprocalMass E * ((5 / 4) * d)) ≤ _
        by_cases hmass : reciprocalMass E = 0
        · simp [hmass]
          apply integral_nonneg
          intro x
          apply mul_nonneg _ (sq_nonneg _)
          unfold gate
          split <;> norm_num
        · rw [← mul_assoc, inv_mul_cancel₀ hmass, one_mul]
  have hρb (y) : ρ (zᵢ y) ∈ Icc 0 (E.card / reciprocalMass E) := by
    classical
    unfold ρ centreWeight eligibleCount
    exact ⟨div_nonneg (Nat.cast_nonneg _) (reciprocalMass_nonneg _),
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
        (reciprocalMass_nonneg _)⟩
  have hLb (y) : L (zᵢ y) ∈ Icc 0 1 :=
    gateAverage_mem_Icc part R.forms E b (zᵢ y)
  refine ⟨hJ, hFirst, ?_⟩
  have hsplit := weightedSplit hm μ hρ hL hloss hc hρb hLb hJ
  change (∫ y, ρ (zᵢ y) * loss y ∂μ) ≤
    (∫ y in {y | L (zᵢ y) < c / 2}, ρ (zᵢ y) ∂μ) +
      (2 / c) * (∫ y, ρ (zᵢ y) * L (zᵢ y) * J y ∂μ) at hsplit
  rw [hlaw] at hsplit
  have hmul : 0 ≤ 2 / c := div_nonneg (by norm_num) hc.le
  exact hsplit.trans (add_le_add_right (mul_le_mul_of_nonneg_left hFirst hmul) _)


theorem uniformLoss : uniformLossStatement := by
  intro η hη hηsmall
  obtain ⟨Λ, hΛ, hlaws⟩ := AffineThinning.samplingLaws η hη hηsmall
  refine ⟨Λ, hΛ, ?_⟩
  intro k r v A O R B q f hr hf lam hlam C hC parts hparts δ hδ
  let P := A.prefixModel
  let c := gateConstant lam r
  let D := fun x => |O.V x - f x| ^ 2
  let a := min δ (η / 2)
  have ha : 0 < a := lt_min hδ (half_pos hη)
  have hc : 0 < c := AffineGroups.gateConstant_pos lam r (by linarith) hr
  obtain ⟨Q, hQ, hQB⟩ := CodingScale.rescale P B.val B.property
  have hμ : Q.M ⟨1, by norm_num⟩ = P.M B := by
    have hOne : (⟨1, by norm_num⟩ : Cutoff) = CodingRawSpec.integerCutoff 0 := by
      apply Subtype.ext
      norm_num [CodingRawSpec.integerCutoff]
    exact (congrArg Q.M hOne).trans hQB
  obtain ⟨hbad, hmix, _⟩ := hlaws lam hlam C hC Q r hr R.forms parts hparts
  have hD : Measurable[P.toPrefixData.completedSpace] D := by
    simpa only [D, sq_abs, Pi.sub_apply] using
      ((dataCompletedV O).sub (dataCompletedF R O B hf)).pow_const (2 : ℕ)
  have hDb : ∀ x, ‖D x‖ ≤ 4 := fun x => by
    change |(|O.V x - f x| ^ 2)| ≤ 4
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := (abs_sub (O.V x) (f x)).trans (add_le_add (O.abs_le_one x) (hf.1 x))
    nlinarith [abs_nonneg (O.V x - f x)]
  have hlim : Tendsto (fun Y => ∫ x, gate (parts Y) R.forms (P.z x) * D x ∂P.M B)
      atTop (𝓝 (c * ∫ x, D x ∂P.M B)) := by
    have hd : AEMeasurable D (Q.M ⟨1, by norm_num⟩) :=
      hμ.symm ▸ aemeasurable_down P.toPrefixData hD B
    simpa only [hμ, hQ.residue, mul_comm (D _)] using hmix D hd ⟨4, ae_of_all _ hDb⟩
  have hmix' := hlim.eventually_lt_const
    (show c * (∫ x, D x ∂P.M B) < c * (∫ x, D x ∂P.M B) + c * a / 5 by
      linarith [mul_pos hc ha])
  filter_upwards [hbad (a / 2) (half_pos ha), hmix'] with Y hbadY hmixY
  intro T F hMass hcover n i
  have hbound := (weightedLoss O R B T lam Y F (parts Y) q (η / 20) f hc hcover hf n i).2.2
  have hb := hbadY T.val hMass
  let w := ∫ x, D x ∂P.M B
  let d := ∫ x, gate (parts Y) R.forms (P.z x) * D x ∂P.M B
  change d < c * w + c * a / 5 at hmixY
  have herror : (2 / c) * ((5 / 4 : ℝ) * d) ≤ (5 / 2) * w + a / 2 := by
    calc
      _ ≤ (2 / c) * ((5 / 4 : ℝ) * (c * w + c * a / 5)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmixY.le (by norm_num))
          (by positivity)
      _ = _ := by field_simp; ring
  have hsum := hbound.trans (add_le_add hb herror)
  have hw : w < η / 20 := hf.2.1
  dsimp only
  constructor
  · have hle : η / 10 + a / 2 + ((5 / 2) * w + a / 2) ≤
        η / 10 + (5 / 2) * w + δ := by linarith [min_le_left δ (η / 2)]
    exact hsum.trans hle
  · exact hsum.trans_lt (by linarith [min_le_right δ (η / 2)])

end
end OrdinaryV89.AffineRecordError
