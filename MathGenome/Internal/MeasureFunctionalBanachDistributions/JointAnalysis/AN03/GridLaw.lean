import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.GridLaw
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.UniformGrid
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.LoebMeasurability
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.UnitVolume

open Filter MeasureTheory MeasurableSpace JointAnalysis.Loeb JointAnalysis.Loeb.Grid
open scoped unitInterval Topology
namespace JointAnalysis.AN03.GridLaw

variable {U : Ultrafilter ℕ}

private theorem cut (N : StarNat U) (h : InfiniteSize N) (r : I) :
    ∃ A : InternalSet U ℕ, realize A ⊆ realize (H N) ∧
      (∀ j : realize (H N), j.val ∈ realize A ↔
        toReal j.val / toReal N ≤ standard U (r : ℝ)) ∧
      st (hfSum A (weight N)) = (r : ℝ) := by
  obtain ⟨n,rfl⟩ := representative U _ N
  let k := fun i => ⌊(r : ℝ) * (n i : ℝ)⌋₊
  have hn : ∀ᶠ i in (U : Filter ℕ), 0 < n i := Germ.coe_lt.mp (h 0)
  refine ⟨H (starMk U k), ?_, ?_, ?_⟩
  · change realize (UniformGrid.H _) ⊆ realize (UniformGrid.H _)
    rw [UniformGrid.realize_grid, UniformGrid.realize_grid]
    apply Set.Icc_subset_Icc le_rfl
    change ∀ᶠ i in (U : Filter ℕ), k i ≤ n i
    exact Eventually.of_forall fun i => by
      simpa using Nat.floor_mono (mul_le_of_le_one_left
        (Nat.cast_nonneg (α := ℝ) (n i)) r.property.2)
  · rintro ⟨j,hj⟩
    obtain ⟨x,rfl⟩ := representative U _ j
    change ∀ᶠ i in (U : Filter ℕ), x i ∈ Finset.Icc 1 (n i) at hj
    change (∀ᶠ i in (U : Filter ℕ), x i ∈ Finset.Icc 1 (k i)) ↔
      (∀ᶠ i in (U : Filter ℕ), (x i : ℝ) / (n i : ℝ) ≤ (r : ℝ))
    apply eventually_congr
    filter_upwards [hn,hj] with i hi hx
    rw [Finset.mem_Icc, and_iff_right (Finset.mem_Icc.mp hx).1,
      div_le_iff₀ (Nat.cast_pos.mpr hi)]
    exact Nat.le_floor_iff (mul_nonneg r.property.1 (Nat.cast_nonneg _))
  · have ht : Tendsto n (U : Filter ℕ) atTop :=
      tendsto_atTop.2 fun l => (show ∀ᶠ i in (U : Filter ℕ), l < n i from
        Germ.coe_lt.mp (h l)).mono fun _ hi => hi.le
    change st (hfSum (starMk U (fun i => (↑(Finset.Icc 1 (k i)) : Set ℕ)))
      (starMk U (fun i (_ : ℕ) => 1 / (n i : ℝ)))) = _
    rw [Hyperfinite.sumMk]
    apply (finite_and_st_of_tendsto (V := U) _).2
    refine ((tendsto_nat_floor_mul_div_atTop r.property.1).comp
      (tendsto_natCast_atTop_atTop.comp ht)).congr' ?_
    exact Eventually.of_forall fun i => by
      simp [Function.comp_def, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, k, div_eq_mul_inv]

private theorem measurable_grid (N : StarNat U) [MeasurableSpace (realize (H N))]
    (htr : ∀ A : InternalSet U ℕ, realize A ⊆ realize (H N) →
      MeasurableSet (InternalMass.trace (H N) A))
    (f : realize (H N) → I) (hf : ∀ j, (f j : ℝ) = T N j) : Measurable f := by
  let F : InternalFun U ℕ ℝ := Germ.map (fun n : ℕ => fun j : ℕ => (j : ℝ) / n) N
  have ev (j : StarNat U) : evalFun F j = toReal j / toReal N := by
    unfold F
    obtain ⟨n,rfl⟩ := representative U _ N
    obtain ⟨x,rfl⟩ := representative U _ j
    rfl
  have fin (j : realize (H N)) : IsFiniteReal (evalFun F j.val) := by
    rw [ev]
    exact (UniformGrid.ratio N j).1
  have hi : infiniteSet (H N) F = ∅ := Set.eq_empty_of_forall_notMem fun j hj => hj (fin j)
  have he : (fun j => (f j : ℝ)) = standardPartOn (H N) F := by
    funext j
    rw [hf, standardPartOn, ite_eq_left (fin j), ev]
    rfl
  have hm := measurable_standardPartOn (H N) F htr (by rw [hi]; exact MeasurableSet.empty)
  rw [← he] at hm
  exact hm.subtype_mk (h := fun j => (f j).property)

private theorem law_borel (N : StarNat U) [MeasurableSpace (realize (H N))]
    (μ : Measure (realize (H N))) [IsProbabilityMeasure μ]
    (mass : ∀ r : I, μ {j | toReal j.val / toReal N ≤ standard U (r : ℝ)} =
      ENNReal.ofReal (r : ℝ))
    (f : realize (H N) → I) (hf : ∀ j, (f j : ℝ) = T N j) (hm : Measurable f) :
    MeasurePreserving f μ UnitVolume.borelVolume := by
  refine ⟨hm, Measure.ext_of_Iic _ _ fun t => ?_⟩
  rw [Measure.map_apply hm measurableSet_Iic, UnitVolume.borelVolume, unitInterval.volume_Iic]
  have cmp (j : realize (H N)) (r : I) :
      toReal j.val / toReal N ≤ standard U (r : ℝ) → (f j : ℝ) ≤ (r : ℝ) := by
    intro hj
    rw [hf]
    have hs := finite_standard (U := U) (r : ℝ)
    exact (stMono (UniformGrid.ratio N j).1 hs.1 hj).trans_eq hs.2
  apply le_antisymm
  · rcases t.property.2.eq_or_lt with ht | ht
    · rw [ht, ENNReal.ofReal_one]
      exact prob_le_one
    have lim : Tendsto (fun r : ℝ => ENNReal.ofReal r) (𝓝[>] (t : ℝ))
        (𝓝 (ENNReal.ofReal (t : ℝ))) :=
      ENNReal.tendsto_ofReal nhdsWithin_le_nhds
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
      with r hr hr'
    have htr : (t : ℝ) < r := hr
    let s : I := ⟨r, t.property.1.trans htr.le, le_of_lt hr'⟩
    change μ _ ≤ ENNReal.ofReal (s : ℝ)
    rw [← mass s]
    apply measure_mono
    intro j hj
    have hjt : (f j : ℝ) ≤ (t : ℝ) := hj
    rw [hf] at hjt
    change toReal j.val / toReal N ≤ standard U r
    apply le_of_not_gt
    intro hgt
    have hs := finite_standard (U := U) r
    exact (not_le_of_gt htr) (hs.2.symm.trans_le
      ((stMono hs.1 (UniformGrid.ratio N j).1 hgt.le).trans hjt))
  · rw [← mass t]
    exact measure_mono fun j hj => cmp j t hj

private theorem law_complete {X : Type} [MeasurableSpace X] {μ : Measure X}
    [μ.IsComplete] {f : X → I} (hp : MeasurePreserving f μ UnitVolume.borelVolume) :
    MeasurePreserving (β := UnitVolume.Completed) f μ UnitVolume.lebesgueVolume := by
  have hm : Measurable (β := UnitVolume.Completed) f := by
    intro s hs
    have hn : @NullMeasurableSet I _ s UnitVolume.borelVolume := hs
    exact (hn.preimage hp.quasiMeasurePreserving).measurable_of_complete
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  exact hp.measure_preimage hs

theorem gridLaw :
  ∀ {U : Ultrafilter ℕ} (N : StarNat U), InfiniteSize N →
    ∀ M : InternalMass U (H N), M.family = subFamily (H N) →
    (∀ A ∈ realize M.family, evalFun M.map A = hfSum A (weight N)) →
    ∀ ν : @Measure (realize (H N)) (generateFrom M.algebra),
    (∀ E ∈ M.algebra, ν E = M.cost E) →
    ∀ f : realize (H N) → I, (∀ j, (f j : ℝ) = T N j) →
    @MeasurePreserving _ UnitVolume.Completed
      (eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)) _
      f ν.completion UnitVolume.lebesgueVolume := by
  intro U N h M hfamily hmap ν agree f hf
  have extn := @C01_05.complete_extension _ (generateFrom M.algebra) ν
  let _ : MeasurableSpace (realize (H N)) :=
    eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
  have member (A : InternalSet U ℕ) (hs : realize A ⊆ realize (H N)) :
      A ∈ realize M.family := by rwa [hfamily, Hyperfinite.subsets]
  have mass (A : InternalSet U ℕ) (ha : A ∈ realize M.family) :
      ν.completion (InternalMass.trace (H N) A) = ENNReal.ofReal (st (hfSum A (weight N))) := by
    change ν (InternalMass.trace (H N) A) = _
    rw [agree _ ⟨A,ha,rfl⟩, M.cost_trace ha, hmap A ha]
  have hprob : IsProbabilityMeasure ν.completion := by
    have hall : InternalMass.trace (H N) (H N) = Set.univ :=
      Set.eq_univ_of_forall fun j => j.property
    constructor
    change ν.completion (Set.univ : Set (realize (H N))) = 1
    rw [← hall, mass _ M.whole, show hfSum (H N) (weight N) = 1 from UniformGrid.total N h]
    exact (congrArg ENNReal.ofReal (finite_standard (U := U) 1).2).trans ENNReal.ofReal_one
  refine @law_complete (realize (H N)) _ ν.completion extn.1 f ?_
  refine @law_borel U N _ ν.completion hprob ?_ f hf (measurable_grid N ?_ f hf)
  · intro r
    obtain ⟨A,ha,he,hs⟩ := cut N h r
    have eq : {j : realize (H N) | toReal j.val / toReal N ≤ standard U (r : ℝ)} =
        InternalMass.trace (H N) A := Set.ext fun j => (he j).symm
    rw [eq]
    exact (mass A (member A ha)).trans (congrArg ENNReal.ofReal hs)
  · exact fun A ha => extn.2.1 _ (measurableSet_generateFrom ⟨A,member A ha,rfl⟩)

theorem unitMap_preserving (N : StarNat U) (h : InfiniteSize N)
    (M : InternalMass U (H N)) (hm : M.family = subFamily (H N))
    (hw : ∀ A, evalFun M.map A = hfSum A (weight N))
    (ν : @Measure (realize (H N)) (generateFrom M.algebra))
    (ha : ∀ E ∈ M.algebra, ν E = M.cost E) :
    @MeasurePreserving _ UnitVolume.Completed
      (eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)) _
      (UniformGrid.unitMap N) ν.completion UnitVolume.lebesgueVolume :=
  gridLaw N h M hm (fun A _ => hw A) ν ha _ (fun _ => rfl)

end JointAnalysis.AN03.GridLaw
