import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D02_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D02_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.TagSteps

open Set MeasureTheory

namespace FourVolumes.AN01.TagSteps

variable {a b : ℝ}

noncomputable def step (P : Partition a b) (t : Tagging P) (f : ℝ → ℝ) (c x : ℝ) : ℝ :=
  ({a} : Set ℝ).indicator (fun _ => c) x +
    ∑ i : Fin P.n, (Ioc (P.point i.castSucc) (P.point i.succ)).indicator (fun _ => f (t i)) x

private theorem bounds (P : Partition a b) (i : Fin (P.n + 1)) :
    P.point i ∈ Icc a b :=
  ⟨by simpa only [P.first] using P.strictMono.monotone (Fin.zero_le i),
   by simpa only [P.last] using P.strictMono.monotone (Fin.le_last i)⟩

theorem cover (P : Partition a b) :
    let S := fun i : Fin P.n => Ioc (P.point i.castSucc) (P.point i.succ)
    (∀ i, MeasurableSet (S i)) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (⋃ i, S i) = Ioc a b := by
  intro S
  have sep {i j : Fin P.n} (h : i < j) : Disjoint (S i) (S j) := by
    have he : P.point i.succ ≤ P.point j.castSucc := P.strictMono.monotone (show i.succ ≤ j.castSucc from h)
    exact disjoint_left.mpr fun _ hi hj => hj.1.not_ge (hi.2.trans he)
  refine ⟨fun _ => measurableSet_Ioc, fun i j hij => ?_, subset_antisymm ?_ ?_⟩
  · exact (lt_or_gt_of_ne hij).elim sep (fun h => (sep h).symm)
  · exact iUnion_subset fun i => Ioc_subset_Ioc (bounds P i.castSucc).1 (bounds P i.succ).2
  · intro x hx
    have aux (j : Fin (P.n + 1)) : x ≤ P.point j → x ∈ ⋃ i, S i := by
      induction j using Fin.induction with
      | zero => rw [P.first]; exact fun h => (hx.1.not_ge h).elim
      | succ i ih =>
        intro h
        rcases le_or_gt x (P.point i.castSucc) with h' | h'
        · exact ih h'
        · exact mem_iUnion.mpr ⟨i, h', h⟩
    exact aux (Fin.last _) (by rw [P.last]; exact hx.2)

theorem values (P : Partition a b) (t : Tagging P) (f : ℝ → ℝ) (c : ℝ) :
    step P t f c a = c ∧
    (∀ x ∉ Icc a b, step P t f c x = 0) ∧
    (∀ i : Fin P.n, ∀ x ∈ Ioc (P.point i.castSucc) (P.point i.succ),
      step P t f c x = f (t i) ∧ dist x (t i : ℝ) ≤ mesh P) ∧
    Measurable (step P t f c) := by
  have outside (x : ℝ) (hx : x ∉ Ioc a b) :
      step P t f c x = ({a} : Set ℝ).indicator (fun _ => c) x := by
    unfold step
    rw [← (cover P).2.2, mem_iUnion] at hx
    exact add_eq_left.mpr (Finset.sum_eq_zero fun i _ =>
      indicator_of_notMem (fun h => hx ⟨i, h⟩) _)
  refine ⟨by rw [outside a (by simp), indicator_of_mem (by simp)], ?_, ?_, ?_⟩
  · intro x hx
    rw [outside x (fun h => hx (Ioc_subset_Icc_self h))]
    apply indicator_of_notMem
    rintro (rfl : x = a)
    exact hx ⟨le_rfl, by simpa only [P.first] using (bounds P 0).2⟩
  · intro i x hx
    refine ⟨?_, (SingleVariableAnalysis.Riemann.dist_le_cellLength P i
      (Ioc_subset_Icc_self hx) (t i).property).trans ((maximumWidth P).1 i)⟩
    have hxa : x ≠ a := ((bounds P i.castSucc).1.trans_lt hx.1).ne'
    unfold step
    rw [indicator_of_notMem (show x ∉ ({a} : Set ℝ) from hxa), zero_add,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _), indicator_of_mem hx]
    intro j _ hji
    exact indicator_of_notMem (fun hj => disjoint_left.mp ((cover P).2.1 hji) hj hx) _
  · unfold step
    exact (measurable_const.indicator (measurableSet_singleton a)).add
      (Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ioc)

theorem integral (h : a < b) (F : ℝ → ℝ) (hbv : BV F a b)
    (hc : RightContinuousOn F a b) (P : Partition a b) (t : Tagging P) (f : ℝ → ℝ) (c : ℝ) :
    Integrable (step P t f c) (dF F a b).totalVariation ∧
    (∫ᵛ x, step P t f c x ∂•(dF F a b)) = D02_10.taggedSum h P t f F := by
  let μ := dF F a b
  letI : IsFiniteMeasure μ.variation := by
    rw [← totalVariation_eq_variation]
    exact totalVariation_finite μ
  let A := ({a} : Set ℝ).indicator (fun _ => c)
  let B := fun i : Fin P.n =>
    (Ioc (P.point i.castSucc) (P.point i.succ)).indicator (fun _ => f (t i))
  have hA : μ.Integrable A :=
    (integrable_const c).indicator (measurableSet_singleton a)
  have hB : ∀ i ∈ Finset.univ, μ.Integrable (B i) :=
    fun i _ => (integrable_const (f (t i))).indicator measurableSet_Ioc
  have hs := VectorMeasure.Integrable.fun_finsetSum _ hB
  constructor
  · rw [totalVariation_eq_variation]
    exact MeasureTheory.Integrable.add hA hs
  · have hd := (compactStieltjes F a b h hbv hc).1
    change (∫ᵛ x, A x + ∑ i, B i x ∂•μ) = _
    rw [VectorMeasure.integral_fun_add hA hs, VectorMeasure.integral_finsetSum _ hB,
      D02_10.sumFormula]
    unfold A B μ
    rw [VectorMeasure.integral_indicator_const c (measurableSet_singleton a),
      hd.2.1, map_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [VectorMeasure.integral_indicator_const _ measurableSet_Ioc,
      hd.2.2 _ _ (bounds P i.castSucc).1 (P.strictMono (Fin.castSucc_lt_succ (i := i)))
        (bounds P i.succ).2]
    rfl

end FourVolumes.AN01.TagSteps
