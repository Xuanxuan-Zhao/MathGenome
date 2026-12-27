import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Variation
import MathGenome.Internal.RealAnalysis.D11.Ch14.TotalVariation
open MeasureTheory Filter Set
open scoped ENNReal Topology

universe u v
namespace JointAnalysis.AN03.Variation
open Specs.JointAnalysis.AN03.Variation

variable {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]

def OrderedAdditive (m : Set X → E) : Prop := OrderedAdditiveValue m
def AbsolutelyContinuous (m : VectorMeasure X E) (μ : Measure X) : Prop :=
  AbsolutelyContinuousValue m μ
def BoundedVariation (m : VectorMeasure X E) : Prop := BoundedVariationValue m

variable {m : Set X → E}

theorem OrderedAdditive.tendsto_zero (hm : OrderedAdditive m)
    (A : ℕ → Set X) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    Tendsto (fun i => m (A i)) atTop (𝓝 0) := by
  have h := hm A ha hd
  have h' := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simpa only [Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left, sub_self] using h'

theorem OrderedAdditive.empty (hm : OrderedAdditive m) : m ∅ = 0 :=
  tendsto_nhds_unique tendsto_const_nhds
    (hm.tendsto_zero (fun _ => ∅) (fun _ => MeasurableSet.empty) (fun _ _ _ => disjoint_bot_left))

theorem OrderedAdditive.finite (hm : OrderedAdditive m)
    (A : ℕ → Set X) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (s : Finset ℕ) :
    m (⋃ i ∈ s, A i) = ∑ i ∈ s, m (A i) := by
  let B := fun i => if i ∈ s then A i else ∅
  have sub (i) : B i ⊆ A i := by simp [B]; split <;> simp
  have hb (i) : MeasurableSet (B i) := by
    unfold B
    split
    · exact ha i
    · exact MeasurableSet.empty
  have h := hm B hb (fun i j hij => (hd hij).mono (sub i) (sub j))
  have hu : (⋃ i, B i) = ⋃ i ∈ s, A i := by ext; simp [B]
  rw [hu] at h
  apply tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds
  filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop s)] with n hn
  change s ⊆ Finset.range n at hn
  calc
    _ = ∑ i ∈ s, m (B i) := (Finset.sum_subset hn (by
      intro i _ hi
      simp [B, hi, hm.empty])).symm
    _ = _ := Finset.sum_congr rfl fun i hi => by simp [B, hi]

private theorem blocks {p : Finset ℕ → Prop}
    (h : ∀ s : Finset ℕ, ∃ t, Disjoint t s ∧ p t) :
    ∃ b : ℕ → Finset ℕ, Pairwise (fun i j => Disjoint (b i) (b j)) ∧ ∀ n, p (b n) := by
  choose f hf hp using h
  let s : ℕ → Finset ℕ := Nat.rec ∅ (fun _ a => a ∪ f a)
  have mono : Monotone s := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  have d {i j : ℕ} (hij : i < j) : Disjoint (f (s i)) (f (s j)) :=
    (hf (s j)).symm.mono_left (le_trans (show f (s i) ≤ s (i+1) from
      Finset.subset_union_right) (mono hij))
  exact ⟨fun i => f (s i), fun i j hij => (lt_or_gt_of_ne hij).elim
    (fun h => d h) (fun h => (d h).symm), fun n => hp _⟩

/-- Failure of unconditional convergence would give disjoint blocks whose
measures stay away from zero, contradicting ordered additivity on their unions. -/
theorem OrderedAdditive.hasSum [CompleteSpace E] (hm : OrderedAdditive m)
    (A : ℕ → Set X) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    HasSum (fun i => m (A i)) (m (⋃ i, A i)) := by
  have summ : Summable (fun i => m (A i)) := by
    apply summable_iff_vanishing_norm.mpr
    intro ε he
    by_contra! bad
    obtain ⟨b, db, hb⟩ := blocks (p := fun t => ε ≤ ‖∑ i ∈ t, m (A i)‖) bad
    let B := fun n => ⋃ i ∈ b n, A i
    have meas (n) : MeasurableSet (B n) :=
      MeasurableSet.biUnion (b n).countable_toSet fun i _ => ha i
    have dis : Pairwise fun i j => Disjoint (B i) (B j) := by
      intro i j hij
      unfold B
      simp only [Set.disjoint_iUnion_left]
      simp only [Set.disjoint_iUnion_right]
      intro k hk l hl
      apply hd
      rintro rfl
      exact Finset.disjoint_left.mp (db hij) hk hl
    have lim := (hm.tendsto_zero B meas dis).norm
    rw [norm_zero] at lim
    obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds he)).exists
    change ‖m (⋃ i ∈ b n, A i)‖ < ε at hn
    rw [hm.finite A ha hd] at hn
    exact (hb n).not_gt hn
  obtain ⟨a, h⟩ := summ
  exact (tendsto_nhds_unique h.tendsto_sum_nat (hm A ha hd)) ▸ h

theorem ordered_iff [CompleteSpace E] (m : Set X → E) :
    OrderedAdditive m ↔ ∃! ν : VectorMeasure X E, ∀ A, MeasurableSet A → ν A = m A := by
  classical
  constructor
  · intro hm
    let f := fun A => if MeasurableSet A then m A else 0
    have eq (A) (h : MeasurableSet A) : f A = m A := ite_eq_left h
    let ν : VectorMeasure X E := {
      measureOf' := f
      empty' := (eq _ MeasurableSet.empty).trans hm.empty
      not_measurable' := fun _ h => ite_eq_right h
      m_iUnion' := by
        intro A ha hd
        rw [eq _ (MeasurableSet.iUnion ha), show (fun i => f (A i)) =
          (fun i => m (A i)) from funext fun i => eq _ (ha i)]
        exact hm.hasSum A ha hd
    }
    exact ⟨ν, eq, fun _ h => VectorMeasure.ext fun A ha => (h A ha).trans (eq A ha).symm⟩
  · rintro ⟨ν, eq, _⟩ A ha hd
    rw [← eq _ (MeasurableSet.iUnion ha), show (fun i => m (A i)) =
      (fun i => ν (A i)) from funext fun i => (eq _ (ha i)).symm]
    exact (VectorMeasure.hasSum_of_disjoint_iUnion (v := ν) ha hd).tendsto_sum_nat

theorem off_measurable (m : VectorMeasure X E) (A : Set X) (h : ¬MeasurableSet A) :
    m A = 0 := m.not_measurable h

theorem partition_formula (m : VectorMeasure X E) (A : Set X) (h : MeasurableSet A) :
    m.variation A = ⨆ P : Finpartition (⟨A,h⟩ : Subtype MeasurableSet),
      ∑ B ∈ P.parts, ENNReal.ofReal ‖m B‖ :=
  D11.Ch14.TotalVariation.totalVariation_partition_formula m A h

end JointAnalysis.AN03.Variation
