import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PartitionMeasure
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.PartitionData
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Analysis.Normed.Group.Tannery

open MeasureTheory Filter Set Function
open scoped Topology ENNReal

namespace JointAnalysis.AN08

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem nestedCells (p : RefiningPartitions Ω) {i j : ℕ} (h : i ≤ j)
    {A B : Set Ω} (ha : A ∈ p.cells i) (hb : B ∈ p.cells j)
    (hi : (A ∩ B).Nonempty) : B ⊆ A := by
  obtain ⟨x, hx, hy⟩ := hi
  induction j, h using Nat.le_induction generalizing B with
  | base =>
    by_cases e : A = B
    · exact e.ge
    exact False.elim (Set.disjoint_left.mp (p.disjoint i ha hb e) hx hy)
  | succ n hn ih =>
    obtain ⟨C, hc, hbc⟩ := p.refine n B hb
    exact hbc.trans (ih hc (hbc hy))

private theorem cellsPi (p : RefiningPartitions Ω) :
    IsPiSystem {A | ∃ n, A ∈ p.cells n} := by
  rintro A ⟨i, ha⟩ B ⟨j, hb⟩ hi
  rcases le_total i j with h|h
  · rw [inter_eq_self_of_subset_right (nestedCells p h ha hb hi)]
    exact ⟨j, hb⟩
  · rw [inter_comm] at hi
    rw [inter_eq_self_of_subset_left (nestedCells p h hb ha hi)]
    exact ⟨i, ha⟩

variable (d : PartitionMartingale μ X)

private theorem stableIntegral (A : Set Ω) (i : ℕ)
    (ha : A = univ ∨ A ∈ d.partitions.cells i) :
    Tendsto (fun n => ∫ ω in A, d.u n ω ∂μ) atTop (𝓝 (∫ ω in A, d.u i ω ∂μ)) := by
  classical
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop i] with n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    let t := (d.partitions.cells n).filter (· ⊆ A)
    have ht : ∀ B ∈ t, B ∈ d.partitions.cells n :=
      fun B h => (Finset.mem_filter.mp h).1
    have cover : (⋃ B ∈ t, B) = A := by
      refine Subset.antisymm (iUnion₂_subset fun B h => (Finset.mem_filter.mp h).2) ?_
      intro x hx
      have h : x ∈ ⋃ B ∈ d.partitions.cells n, B := by rw [d.partitions.cover]; trivial
      obtain ⟨B,hB,hxB⟩ := mem_iUnion₂.mp h
      refine mem_iUnion₂.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, ?_⟩, hxB⟩
      rcases ha with rfl|ha
      · exact subset_univ _
      · exact nestedCells _ hn ha hB ⟨x,hx,hxB⟩
    have split (k : ℕ) : (∫ ω in A, d.u k ω ∂μ) = ∑ B ∈ t, ∫ ω in B, d.u k ω ∂μ := by
      exact cover ▸ integral_biUnion_finset (s := id) t
        (fun B h => d.partitions.measurable n B (ht B h))
        (Set.Pairwise.mono (fun B h => ht B h) (d.partitions.disjoint n))
        (fun _ _ => (d.integrable k).integrableOn)
    exact (split (n+1)).trans ((Finset.sum_congr rfl fun B h =>
      d.consistent n B (ht B h)).trans ((split n).symm.trans ih))

private theorem integralBound (A : Set Ω) (n : ℕ) :
    ‖∫ ω in A, d.u n ω ∂μ‖ ≤ d.bound * μ.real A :=
  norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ A)
    (ae_restrict_of_ae (d.bounded n))

/-- Disjoint unions have a single summable majorant, independent of the level. -/
private theorem unionLimit (f : ℕ → Set Ω) (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Disjoint on f)) (g : ℕ → X)
    (hg : ∀ i, Tendsto (fun n => ∫ ω in f i, d.u n ω ∂μ) atTop (𝓝 (g i))) :
    Summable g ∧ Tendsto (fun n => ∫ ω in ⋃ i, f i, d.u n ω ∂μ)
      atTop (𝓝 (∑' i, g i)) := by
  have hs : Summable (fun i => d.bound * μ.real (f i)) := by
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using
      (hasSum_integral_iUnion hf hd (integrable_const (μ := μ) d.bound).integrableOn).summable
  refine ⟨hs.of_norm_bounded fun i => le_of_tendsto (hg i).norm
    (.of_forall fun n => integralBound d (f i) n), ?_⟩
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun n i => ∫ ω in f i, d.u n ω ∂μ) hs hg
    (.of_forall fun n i => integralBound d (f i) n)
  exact ht.congr (fun n =>
    (integral_iUnion hf hd (d.integrable n).integrableOn).symm)

private theorem generatedLimit
    (A : Set Ω) (ha : MeasurableSet[MeasurableSpace.generateFrom
      {B | ∃ n, B ∈ d.partitions.cells n}] A) :
    ∃ x, Tendsto (fun n => ∫ ω in A, d.u n ω ∂μ) atTop (𝓝 x) := by
  have hle : MeasurableSpace.generateFrom {B | ∃ n, B ∈ d.partitions.cells n} ≤ mΩ := by
    apply MeasurableSpace.generateFrom_le
    rintro B ⟨n,h⟩
    exact d.partitions.measurable n B h
  refine MeasurableSpace.induction_on_inter
    (C := fun B _ => ∃ x, Tendsto (fun n => ∫ ω in B, d.u n ω ∂μ) atTop (𝓝 x))
    rfl (cellsPi d.partitions) ?_ ?_ ?_ ?_ A ha
  · exact ⟨0, by simp⟩
  · rintro B ⟨n,h⟩
    exact ⟨_, stableIntegral d B n (.inr h)⟩
  · rintro B hb ⟨x,hx⟩
    have ht := stableIntegral d univ 0 (.inl rfl)
    simp only [setIntegral_univ] at ht
    exact ⟨_, (ht.sub hx).congr (fun n =>
      (setIntegral_compl (hle B hb) (d.integrable n)).symm)⟩
  · intro f hd hf ih
    choose g hg using ih
    exact ⟨_, (unionLimit d f (fun i => hle _ (hf i)) hd g hg).2⟩

/-- The limit measure on the σ-algebra generated by all partition cells. -/
theorem partitionMeasure :
    let G : MeasurableSpace Ω := MeasurableSpace.generateFrom {A | ∃ n, A ∈ d.partitions.cells n}
    letI := mΩ
    ∃ (h : G ≤ mΩ) (m : @VectorMeasure Ω G X _ _),
      m.variation ≤ ENNReal.ofReal d.bound • μ.trim h ∧
      (∀ n A, A ∈ d.partitions.cells n → m A = ∫ ω in A, d.u n ω ∂μ) ∧
      ∀ A, MeasurableSet[G] A →
        Tendsto (fun n => ∫ ω in A, d.u n ω ∂μ) atTop (𝓝 (m A)) := by
  classical
  intro G
  let := mΩ
  have h : G ≤ mΩ := by
    apply MeasurableSpace.generateFrom_le
    rintro A ⟨n,ha⟩
    exact d.partitions.measurable n A ha
  let v (A : Set Ω) := if ha : MeasurableSet[G] A then
    (generatedLimit d A ha).choose else 0
  have hv (A : Set Ω) (ha : MeasurableSet[G] A) :
      Tendsto (fun n => ∫ ω in A, d.u n ω ∂μ) atTop (𝓝 (v A)) := by
    simp only [v, dite_eq_left ha]
    exact (generatedLimit d A ha).choose_spec
  let m : @VectorMeasure Ω G X _ _ := @VectorMeasure.mk Ω G X _ _ v
    (tendsto_nhds_unique (hv ∅ (@MeasurableSet.empty Ω G)) (by simp))
    (by
      intro A ha
      exact dite_eq_right ha)
    (by
      intro f hf hd
      obtain ⟨hs,ht⟩ := unionLimit d f (fun i => h _ (hf i)) hd
        (fun i => v (f i)) (fun i => hv _ (hf i))
      rw [tendsto_nhds_unique (hv _ (@MeasurableSet.iUnion _ _ _ _ _ hf)) ht]
      exact hs.hasSum)
  refine ⟨h, m, ?_, ?_, hv⟩
  · apply VectorMeasure.variation_le_of_forall_enorm_le
    intro A ha
    have hb : ‖v A‖ ≤ d.bound * μ.real A :=
      le_of_tendsto (hv A ha).norm (.of_forall (integralBound d A))
    have he := ENNReal.ofReal_le_ofReal hb
    rw [ofReal_norm, ENNReal.ofReal_mul d.bound_nonneg, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ A)] at he
    rw [Measure.smul_apply, smul_eq_mul, trim_measurableSet_eq h ha]
    exact he
  · intro n A ha
    exact tendsto_nhds_unique (hv A (MeasurableSpace.measurableSet_generateFrom
      ⟨n,ha⟩)) (stableIntegral d A n (.inr ha))

end JointAnalysis.AN08
