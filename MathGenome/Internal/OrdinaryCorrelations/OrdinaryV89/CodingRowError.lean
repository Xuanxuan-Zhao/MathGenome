import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRowError
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDescent
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace OrdinaryV89.CodingRowError

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingDescentSpec CodingRowsSpec

noncomputable section

abbrev blockWeightedError : CodingRowErrorSpec.blockWeightedErrorType :=
  @CodingRowErrorSpec.blockWeightedError

abbrev rowWeightedError : CodingRowErrorSpec.rowWeightedErrorType :=
  @CodingRowErrorSpec.rowWeightedError

open private descend_preserving downstairs_le measurable_phaseValue from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDescent
open private haar_map from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}

private theorem translatedResidueLaw (t : Cutoff) (i : ℕ) :
    MeasurePreserving (fun x => P.z x + (i : ProfiniteInt)) (P.M t) ProfiniteInt.haar := by
  have hz : MeasurePreserving P.z (P.M t) ProfiniteInt.haar :=
    ⟨P.measurable_z, haar_map P.toPrefixData t⟩
  have hAdd : MeasurePreserving (fun z : ProfiniteInt => (i : ProfiniteInt) + z)
      ProfiniteInt.haar ProfiniteInt.haar :=
    ⟨measurable_const.add measurable_id, ProfiniteInt.haar_translation _⟩
  simpa only [Function.comp_def, add_comm (i : ProfiniteInt)] using hAdd.comp hz

private theorem integral_comp_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Integrable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq]
  exact (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg.aestronglyMeasurable)).symm

/-- Each row index is sent to its unique index in the original block. -/
private theorem sum_le_blockSum {L : ℕ} (s : ℕ+) (α : Fin s.val) (I : Finset (Fin L))
    (a : Fin L → ℝ) (b : Fin N.val → ℝ) (hb : ∀ l, 0 ≤ b l)
    (h : ∀ i ∈ I, ∃ l : Fin N.val, i.val = α.val + s.val * l.val ∧ a i = b l) :
    ∑ i ∈ I, a i ≤ ∑ l : Fin N.val, b l := by
  classical
  let e (i : Fin L) : Fin N.val :=
    if hi : i.val / s.val < N.val then ⟨i.val / s.val, hi⟩ else ⟨0, N.property⟩
  have he (i : Fin L) (hi : i ∈ I) :
      i.val = α.val + s.val * (e i).val ∧ a i = b (e i) := by
    obtain ⟨l, hl, hval⟩ := h i hi
    have hdiv : i.val / s.val = l.val := by
      rw [hl]
      exact (Nat.add_mul_div_left α.val l.val s.property).trans ((congrArg (fun k : ℕ => k + l.val) (Nat.div_eq_of_lt α.isLt)).trans (Nat.zero_add _))
    have heq : e i = l := by
      unfold e
      rw [dite_eq_left (show i.val / s.val < N.val from hdiv ▸ l.isLt)]
      exact Fin.ext hdiv
    rw [heq]
    exact ⟨hl, hval⟩
  refine Finset.sum_le_sum_of_injOn e ?_ (Finset.subset_univ _) ?_ ?_
  · intro i hi j hj hij
    exact Fin.ext (by rw [(he i hi).1, (he j hj).1, hij])
  · exact fun i hi => (he i hi).2.le
  · exact fun l _ _ => hb l

private theorem rowSum_aestronglyMeasurable (s : ℕ+) {L : ℕ} {μ : Measure Ω}
    (a : Ω → Fin L → ℝ) (ha : ∀ i, AEMeasurable (fun x => a x i) μ) :
    let : NeZero s.val := ⟨s.property.ne'⟩
    AEStronglyMeasurable (fun x => ∑ i ∈ rowIndices L s.val (P.z x), a x i) μ := by
  classical
  let : NeZero s.val := ⟨s.property.ne'⟩
  let A (i : Fin L) := {x : Ω | (phase s.val (P.z x)).val = i.val % s.val}
  have hA (i : Fin L) : MeasurableSet (A i) :=
    ((measurable_of_countable Fin.val).comp (measurable_phaseValue P s)) (measurableSet_singleton _)
  have hEq (x : Ω) : (∑ i ∈ rowIndices L s.val (P.z x), a x i) =
      ∑ i : Fin L, (A i).indicator (fun y => a y i) x := by
    have hPhase := CodingRows.rowIndicesAtPhase L s.val (P.z x)
    change rowIndices L s.val (P.z x) = phaseIndices L (phase s.val (P.z x)) at hPhase
    rw [hPhase]
    simp only [phaseIndices, Finset.sum_filter, Set.indicator, A, Set.mem_ofPred_eq, eq_comm]
  simp_rw [hEq]
  convert Finset.aestronglyMeasurable_sum Finset.univ
    (fun i _ => ((ha i).indicator (hA i)).aestronglyMeasurable) using 1
  funext x
  rw [Finset.sum_apply]

private theorem rowWord_aemeasurable (D : Block P N) (O : Observable P) (p s : ℕ+)
    (hps : p.val ≤ s.val) (i : Fin (N.val * p.val)) :
    AEMeasurable (fun x => rowWord D O p s x i) (P.M (scaleCutoff p D.T)) := by
  classical
  let : NeZero s.val := ⟨s.property.ne'⟩
  have hlt : i.val / s.val < N.val := (Nat.div_lt_iff_lt_mul s.property).2
    (i.isLt.trans_le (Nat.mul_le_mul_left _ hps))
  let l : Fin N.val := ⟨i.val / s.val, hlt⟩
  let A := {x : Ω | i.val % s.val = (phase s.val (P.z x)).val}
  have hA : MeasurableSet A := by
    have hm := (measurable_of_countable Fin.val).comp (measurable_phaseValue P s)
    convert hm (measurableSet_singleton (i.val % s.val)) using 1
    ext x
    exact eq_comm
  have hB := (((measurable_pi_apply l).comp_aemeasurable
    (CodingCode.word_nullMeasurable D).aemeasurable).mono_ac
      (downstairs_le D p s hps)).comp_quasiMeasurePreserving
        (descend_preserving D p s).quasiMeasurePreserving
  have hDecoded : AEMeasurable (fun x => O.χ s * D.B (descend P s x) l)
      (P.M (scaleCutoff p D.T)) := aemeasurable_const.mul hB
  convert hDecoded.indicator hA using 1
  funext x
  by_cases h : i.val % s.val = (phase s.val (P.z x)).val <;>
    simp [rowWord, A, l, hlt, h, Set.indicator]

private theorem integrable_blockWeightedError (D : Block P N) (O : Observable P)
    (W : ProfiniteInt → ℝ) (hW : ∀ z, 0 ≤ W z) (hWI : Integrable W ProfiniteInt.haar) :
    Integrable (blockWeightedError D O W) (P.M D.T) := by
  unfold blockWeightedError CodingRowErrorSpec.blockWeightedError
  apply Integrable.div_const
  apply integrable_finsetSum Finset.univ
  intro l _
  let z (x : Ω) := P.z x + (l.val : ProfiniteInt)
  have hz : MeasurePreserving z (P.M D.T) ProfiniteInt.haar :=
    translatedResidueLaw D.T l.val
  have hWInt : Integrable (W ∘ z) (P.M D.T) :=
    (hz.integrable_comp hWI.aestronglyMeasurable).2 hWI
  have hU : AEMeasurable (fun x => blockWeight D (z x)) (P.M D.T) := ((CodingWeight.measurable_weight D.law D.w₀).comp hz.measurable).aemeasurable
  have hV := ((measurable_pi_apply l).comp_aemeasurable
    (CodingObservable.word_properties O N.val).1.aemeasurable).mono_ac
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData D.T)
  have hB : AEMeasurable (fun x => D.B x l) (P.M D.T) :=
    (measurable_pi_apply l).comp_aemeasurable
    (CodingCode.word_nullMeasurable D).aemeasurable
  apply (hWInt.const_mul (D.M * 2)).mono_nonneg
  · exact (hU.mul hWInt.aemeasurable |>.mul
      (continuous_abs.measurable.comp_aemeasurable (hV.sub hB))).aestronglyMeasurable
  · exact ae_of_all _ fun x =>
      mul_nonneg (mul_nonneg (CodingCode.weight_nonneg D _) (hW _)) (abs_nonneg _)
  · exact ae_of_all _ fun x => by
      have hE : |word O N.val x l - D.B x l| ≤ 2 :=
        (abs_sub _ _).trans (by
          linarith [(CodingObservable.word_properties O N.val).2.2 x l, D.bounded_B x l])
      change blockWeight D (z x) * W (z x) * |word O N.val x l - D.B x l| ≤
        (D.M * 2) * W (z x)
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (D.weight_le _) hE (abs_nonneg _) (zero_le_one.trans D.M_ge_one)) (hW _)

theorem weightedError : CodingRowErrorSpec.weightedErrorStatement := by
  classical
  intro Ω _ P N D p s O c F W hps hc hd hF hW hWI hDiv
  let : NeZero s.val := ⟨s.property.ne'⟩
  let μ := P.M (scaleCutoff p D.T)
  let ν := P.M (downstairsCutoff D p s)
  let r : ℝ := (s.val : ℝ) / p.val
  let a (x : Ω) (i : Fin (N.val * p.val)) :=
    blockWeight D (P.z x + (i.val : ProfiniteInt)) *
      W (P.z x + (i.val : ProfiniteInt)) *
      |word O (N.val * p.val) x i - rowWord D O p s x i|
  let b (x : Ω) (l : Fin N.val) :=
    blockWeight D (P.z x + (l.val : ProfiniteInt)) *
      W (P.z x + (l.val : ProfiniteInt)) * |word O N.val x l - D.B x l|
  have ha (x i) : 0 ≤ a x i :=
    mul_nonneg (mul_nonneg (CodingCode.weight_nonneg D _) (hW _)) (abs_nonneg _)
  have hb (x l) : 0 ≤ b x l :=
    mul_nonneg (mul_nonneg (CodingCode.weight_nonneg D _) (hW _)) (abs_nonneg _)
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property
  have hN : (0 : ℝ) < N.val := Nat.cast_pos.mpr N.property
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hp.le
  have hrc : r ≤ c := (div_le_iff₀ hp).2 hc
  have hRow : ∀ᵐ x ∂μ, rowWeightedError D p s O W x ≤
      r * blockWeightedError D O W (descend P s x) := by
    filter_upwards [CodingDescent.coordinates D p s O hps hd] with x hx
    have hsum := sum_le_blockSum s (phase s.val (P.z x))
      (rowIndices (N.val * p.val) s.val (P.z x)) (a x) (b (descend P s x))
      (hb (descend P s x)) (fun i hi => by
        obtain ⟨l, hl, hv, hword, hw, hprime⟩ := hx i hi
        refine ⟨l, hl, ?_⟩
        have hW' := hDiv (P.z x + (i.val : ProfiniteInt))
          (P.z (descend P s x) + (l.val : ProfiniteInt)) (fun q hq => hprime q (hF q hq))
        dsimp [a, b]
        rw [hv, hword, hw, hW', ← mul_sub, abs_mul]
        rcases O.sign s with hs | hs <;> simp [hs])
    change ((s.val : ℝ) / ((N.val * p.val : ℕ) : ℝ)) *
      (∑ i ∈ rowIndices (N.val * p.val) s.val (P.z x), a x i) ≤
      r * ((∑ l : Fin N.val, b (descend P s x) l) / (N.val : ℝ))
    rw [Nat.cast_mul, show r * ((∑ l : Fin N.val, b (descend P s x) l) / (N.val : ℝ)) =
      ((s.val : ℝ) / ((N.val : ℝ) * p.val)) * (∑ l : Fin N.val, b (descend P s x) l) by
        dsimp [r]
        field_simp]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hRow₀ (x : Ω) : 0 ≤ rowWeightedError D p s O W x :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ => ha x i)
  have hAvg₀ (x : Ω) : 0 ≤ blockWeightedError D O W x :=
    div_nonneg (Finset.sum_nonneg fun l _ => hb x l) hN.le
  have hAvg := integrable_blockWeightedError D O W hW hWI
  have hDensity := (CodingDescent.density D p s c hps hc).2
  have hScaled := hAvg.smul_measure (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top
  have hDown : Integrable (blockWeightedError D O W) ν := hScaled.mono_measure hDensity
  have hDescend := descend_preserving D p s
  have hComp := (hDescend.integrable_comp hDown.aestronglyMeasurable).2 hDown
  have hRowMeas : AEStronglyMeasurable (rowWeightedError D p s O W) μ := by
    have hs := rowSum_aestronglyMeasurable (P := P) (μ := μ) s a (fun i => by
      have hz := translatedResidueLaw (P := P) (scaleCutoff p D.T) i.val
      have hU := ((CodingWeight.measurable_weight D.law D.w₀).comp hz.measurable).aemeasurable
        (μ := μ)
      have hWi := hWI.aemeasurable.comp_quasiMeasurePreserving hz.quasiMeasurePreserving
      have hV : AEMeasurable (fun x => word O (N.val * p.val) x i) μ :=
        ((measurable_pi_apply i).comp_aemeasurable
          (CodingObservable.word_properties O _).1.aemeasurable).mono_ac
            (CodingModel.prefix_absolutelyContinuous P.toPrefixData _)
      exact (hU.mul hWi).mul
        (continuous_abs.measurable.comp_aemeasurable (hV.sub (rowWord_aemeasurable D O p s hps i))))
    exact aestronglyMeasurable_const.mul hs
  have hRowInt := (hComp.const_mul r).mono_nonneg hRowMeas (ae_of_all _ hRow₀) hRow
  constructor
  · change (∫ x, rowWeightedError D p s O W x ∂μ) ≤
      r * ∫ x, blockWeightedError D O W x ∂ν
    calc
      _ ≤ ∫ x, r * blockWeightedError D O W (descend P s x) ∂μ :=
        integral_mono_ae hRowInt (hComp.const_mul r) hRow
      _ = _ := by rw [integral_const_mul, integral_comp_eq hDescend hDown]
  · have hBound :
        (∫ x, blockWeightedError D O W x ∂ν) ≤
          c * ∫ x, blockWeightedError D O W x ∂P.M D.T := by
      calc
        _ ≤ ∫ x, blockWeightedError D O W x ∂ENNReal.ofReal c • P.M D.T :=
          integral_mono_measure hDensity (ae_of_all _ hAvg₀) hScaled
        _ = _ := by rw [integral_smul_measure, ENNReal.toReal_ofReal (hr.trans hrc), smul_eq_mul]
    change r * (∫ x, blockWeightedError D O W x ∂ν) ≤ _
    rw [sq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hBound hr).trans
      (mul_le_mul_of_nonneg_right hrc (mul_nonneg (hr.trans hrc) (integral_nonneg hAvg₀)))

theorem error : CodingRowErrorSpec.errorStatement := by
  intro Ω _ P N D p s O c hps hc hd
  let : IsProbabilityMeasure ProfiniteInt.haar := ProfiniteInt.haar_probability
  obtain ⟨h₁, h₂⟩ := weightedError D p s O c ∅ (fun _ => 1) hps hc hd
    (by simp) (fun _ => zero_le_one) (integrable_const _) (fun _ _ _ => rfl)
  simpa [blockWeightedError, CodingRowErrorSpec.blockWeightedError, absoluteError,
    CodingCodeSpec.error, PrefixData.expectation] using h₁.trans h₂

private def constantObservable (P : PrefixModel Ω) : Observable P where
  V := fun _ => 0
  measurable_V := measurable_const.nullMeasurable
  finite_range := by
    exact (Set.finite_singleton 0).subset (by rintro _ ⟨x, rfl⟩; rfl)
  abs_le_one := by simp
  χ := fun _ => 1
  sign := fun _ => Or.inr rfl
  dilate := by simp

theorem secondMoment : CodingRowErrorSpec.secondMomentStatement := by
  classical
  intro Ω _ P N D p s hps hd
  let : NeZero s.val := ⟨s.property.ne'⟩
  let μ := P.M (scaleCutoff p D.T)
  let ν := P.M (downstairsCutoff D p s)
  let g (z : ProfiniteInt) := blockWeight D z ^ 2
  let G (x : Ω) := ∑ l : Fin N.val, g (P.z x + (l.val : ProfiniteInt))
  have hG₀ (z : ProfiniteInt) : 0 ≤ g z := sq_nonneg _
  have hRow : ∀ᵐ x ∂μ,
      (∑ i ∈ rowIndices (N.val * p.val) s.val (P.z x), g (P.z x + (i.val : ProfiniteInt))) ≤
        G (descend P s x) := by
    filter_upwards [CodingDescent.coordinates D p s (constantObservable P) hps hd] with x hx
    exact sum_le_blockSum s (phase s.val (P.z x)) _
      (fun i => g (P.z x + (i.val : ProfiniteInt)))
      (fun l => g (P.z (descend P s x) + (l.val : ProfiniteInt))) (fun _ => hG₀ _)
      (fun i hi => by
        obtain ⟨l, hl, _, _, hw, _⟩ := hx i hi
        exact ⟨l, hl, congrArg (fun a : ℝ => a ^ 2) hw⟩)
  let : IsProbabilityMeasure ProfiniteInt.haar := ProfiniteInt.haar_probability
  have hg : Integrable g ProfiniteInt.haar := by
    refine Integrable.of_bound
      ((CodingWeight.measurable_weight D.law D.w₀).pow_const 2).aestronglyMeasurable
      (D.M ^ 2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG₀ z)]
    exact pow_le_pow_left₀ (CodingCode.weight_nonneg D z) (D.weight_le z) _
  have hEach (l : Fin N.val) :
      Integrable (fun x => g (P.z x + (l.val : ProfiniteInt))) ν :=
    ((translatedResidueLaw (P := P) (downstairsCutoff D p s) l.val).integrable_comp
      hg.aestronglyMeasurable).2 hg
  have hG : Integrable G ν := integrable_finsetSum Finset.univ (fun l _ => hEach l)
  have hDescend := descend_preserving D p s
  have hComp := (hDescend.integrable_comp hG.aestronglyMeasurable).2 hG
  have hRowMeas := rowSum_aestronglyMeasurable (P := P) (μ := μ) s
    (fun x (i : Fin (N.val * p.val)) => g (P.z x + (i.val : ProfiniteInt)))
    (fun i => hg.aemeasurable.comp_quasiMeasurePreserving
      (translatedResidueLaw (P := P) (scaleCutoff p D.T) i.val).quasiMeasurePreserving)
  have hRowInt := hComp.mono_nonneg hRowMeas
    (ae_of_all _ fun x => Finset.sum_nonneg fun i _ => hG₀ _) hRow
  have hHaar : (∫ z, g z ∂ProfiniteInt.haar) ≤ D.M :=
    CodingBounds.second_moment D.law D.w₀ D.M D.weight_le
  change (∫ x, ∑ i ∈ rowIndices (N.val * p.val) s.val (P.z x),
    g (P.z x + (i.val : ProfiniteInt)) ∂μ) ≤ _
  calc
    _ ≤ ∫ x, G (descend P s x) ∂μ :=
      integral_mono_ae hRowInt hComp hRow
    _ = ∫ x, G x ∂ν := integral_comp_eq hDescend hG
    _ = ∑ _ : Fin N.val, ∫ z, g z ∂ProfiniteInt.haar := by
      unfold G
      rw [integral_finsetSum _ (fun l _ => hEach l)]
      exact Finset.sum_congr rfl fun l _ =>
        integral_comp_eq (translatedResidueLaw (P := P) (downstairsCutoff D p s) l.val) hg
    _ ≤ _ := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin N.val =>
        ∫ z, g z ∂ProfiniteInt.haar) (g := fun _ => D.M) (fun _ _ => hHaar)

end
end OrdinaryV89.CodingRowError
