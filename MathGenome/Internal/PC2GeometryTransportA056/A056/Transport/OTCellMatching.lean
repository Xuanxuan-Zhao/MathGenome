import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTCellMatching

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace A056.OT

variable {X : Type*} [MeasurableSpace X]

private lemma normProb (u : Measure X) [IsFiniteMeasure u] (s : Set X) (h : u s ≠ 0) :
    IsProbabilityMeasure ((u s)⁻¹ • u.restrict s) := by
  constructor
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h (measure_ne_top u s)]

private lemma normBound (u : Measure X) [IsFiniteMeasure u] (s : Set X)
    (m : ℝ≥0∞) (hm : m ≤ u s) (h : u s ≠ 0) :
    m • ((u s)⁻¹ • u.restrict s) ≤ u.restrict s := by
  rw [smul_smul]
  have hle : m * (u s)⁻¹ ≤ 1 :=
    (mul_le_mul_left hm _).trans_eq (ENNReal.mul_inv_cancel h (measure_ne_top u s))
  intro t
  rw [Measure.smul_apply, smul_eq_mul]
  exact (mul_le_mul_left hle _).trans_eq (one_mul _)

private lemma cellBounds (u v : Measure X) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (s : Set X) :
    let m := min (u s) (v s)
    let C := m • (((u s)⁻¹ • u.restrict s).prod ((v s)⁻¹ • v.restrict s))
    C.fst ≤ u.restrict s ∧ C.snd ≤ v.restrict s ∧ C univ = m := by
  intro m C
  by_cases hz : m = 0
  · simp [C, hz]
    exact ⟨bot_le, bot_le⟩
  have hu : u s ≠ 0 := fun e => hz (le_zero_iff.mp ((min_le_left _ _).trans_eq e))
  have hv : v s ≠ 0 := fun e => hz (le_zero_iff.mp ((min_le_right _ _).trans_eq e))
  have := normProb u s hu
  have := normProb v s hv
  constructor
  · unfold C Measure.fst
    rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, measure_univ, one_smul]
    exact normBound u s m (min_le_left _ _) hu
  constructor
  · unfold C Measure.snd
    rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, measure_univ, one_smul]
    exact normBound v s m (min_le_right _ _) hv
  · unfold C
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]

private lemma squareSupport (u v : Measure X) (s : Set X) (hs : MeasurableSet s)
    (C : Measure (X × X)) (hf : C.fst ≤ u.restrict s) (hg : C.snd ≤ v.restrict s) :
    C ((s ×ˢ s)ᶜ) = 0 := by
  have h₁ := hf sᶜ
  have h₂ := hg sᶜ
  rw [Measure.fst_apply hs.compl, Measure.restrict_apply hs.compl, compl_inter_self,
    measure_empty, le_zero_iff] at h₁
  rw [Measure.snd_apply hs.compl, Measure.restrict_apply hs.compl, compl_inter_self,
    measure_empty, le_zero_iff] at h₂
  apply measure_mono_null _ (measure_union_null h₁ h₂)
  intro x hx
  exact not_and_or.mp hx

private lemma sumBound {ι : Type*} [Fintype ι] (u : Measure X) (A : ι → Set X)
    (ha : ∀ i, MeasurableSet (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (B : ι → Measure X) (h : ∀ i, B i ≤ u.restrict (A i)) :
    Measure.sum B ≤ u := by
  apply le_trans _ (Measure.restrict_le_self (s := ⋃ i, A i))
  rw [Measure.restrict_iUnion hd ha]
  intro t
  rw [Measure.sum_apply_of_countable, Measure.sum_apply_of_countable]
  exact ENNReal.tsum_le_tsum fun i => h i t

private lemma pairRest (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (r : ℝ≥0∞) (ha : a univ = r) (hb : b univ = r) :
    ∃ R : Measure (X × X), R.fst = a ∧ R.snd = b ∧
      R = r⁻¹ • (R.fst.prod R.snd) ∧ (r = 0 → R = 0) := by
  by_cases h : r = 0
  · have ea := Measure.measure_univ_eq_zero.mp (ha.trans h)
    have eb := Measure.measure_univ_eq_zero.mp (hb.trans h)
    exact ⟨0, by simp [ea, eb]⟩
  have ht : r ≠ ∞ := ha ▸ measure_ne_top a univ
  let R := r⁻¹ • (a.prod b)
  have hf : R.fst = a := by
    unfold R Measure.fst
    rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, hb,
      smul_smul, ENNReal.inv_mul_cancel h ht, one_smul]
  have hg : R.snd = b := by
    unfold R Measure.snd
    rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, ha,
      smul_smul, ENNReal.inv_mul_cancel h ht, one_smul]
  exact ⟨R, hf, hg, by rw [hf, hg], fun e => (h e).elim⟩

theorem cellMatching : Spec.cellMatching := by
  unfold Spec.cellMatching
  intro X ι _ _ μ ν A ha hd u v m r
  let C := fun i => m i • (((u (A i))⁻¹ • u.restrict (A i)).prod
    ((v (A i))⁻¹ • v.restrict (A i)))
  have hc (i : ι) : (C i).fst ≤ u.restrict (A i) ∧ (C i).snd ≤ v.restrict (A i) ∧
      C i univ = m i := cellBounds u v (A i)
  let S := Measure.sum C
  have hf : S.fst ≤ u := by
    unfold S
    rw [Measure.fst_sum]
    exact sumBound u A ha hd _ fun i => (hc i).1
  have hg : S.snd ≤ v := by
    unfold S
    rw [Measure.snd_sum]
    exact sumBound v A ha hd _ fun i => (hc i).2.1
  have hS : S univ = ∑ i, m i := by
    unfold S
    rw [Measure.sum_apply_of_countable, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => (hc i).2.2
  have := isFiniteMeasure_of_le u hf
  have := isFiniteMeasure_of_le v hg
  have hu : (u - S.fst) univ = r := by
    rw [Measure.sub_apply MeasurableSet.univ hf, measure_univ, Measure.fst_univ, hS]
  have hv : (v - S.snd) univ = r := by
    rw [Measure.sub_apply MeasurableSet.univ hg, measure_univ, Measure.snd_univ, hS]
  obtain ⟨R, h₁, h₂, hprod, hz⟩ := pairRest _ _ r hu hv
  have hp : (R + S).fst = u := by
    rw [Measure.fst_add, h₁, Measure.sub_add_cancel_of_le hf]
  have hq : (R + S).snd = v := by
    rw [Measure.snd_add, h₂, Measure.sub_add_cancel_of_le hg]
  have hπ : IsProbabilityMeasure (R + S) := by
    constructor
    rw [← Measure.fst_univ, hp, measure_univ]
  refine ⟨⟨R + S, hπ⟩, C, R, ⟨ProbabilityMeasure.toMeasure_injective hp,
    ProbabilityMeasure.toMeasure_injective hq⟩, rfl, ?_, ?_, ?_, ?_, hprod, hz⟩
  · intro i
    exact ⟨rfl, (hc i).2.2, squareSupport u v _ (ha i) _ (hc i).1 (hc i).2.1,
      fun e => Measure.measure_univ_eq_zero.mp ((hc i).2.2.trans e)⟩
  · rw [← Measure.fst_univ, h₁, hu]
  · rw [h₁]
    exact Measure.sub_le
  · rw [h₂]
    exact Measure.sub_le

end A056.OT
