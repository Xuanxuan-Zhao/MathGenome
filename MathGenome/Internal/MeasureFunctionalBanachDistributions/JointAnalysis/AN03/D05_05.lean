import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_04

open Function Set MeasureTheory MeasurableSpace Filter
open scoped symmDiff ENNReal Topology
namespace JointAnalysis.Loeb.InternalMass
universe u v
variable {U : Ultrafilter ℕ} {S : Type u} [Nonempty S] {Ω : InternalSet U S}
  (M : InternalMass U Ω)

private theorem traceSubset {A B : InternalSet U S} (ha : A ∈ realize M.family) :
    trace Ω A ⊆ trace Ω B ↔ realize A ⊆ realize B :=
  ⟨fun h x hx => h (show (⟨x, M.inside ha hx⟩ : realize Ω) ∈ trace Ω A from hx),
    fun h => preimage_mono h⟩

private theorem constraint (A B : Set (realize Ω)) (ha : A ∈ M.algebra) (hb : B ∈ M.algebra) :
    ∃ D : InternalFamily U S, ∀ C : InternalSet U S, C ∈ realize D ↔
      C ∈ realize M.family ∧ A ⊆ trace Ω C ∧ trace Ω C ⊆ B := by
  obtain ⟨P, hp, rfl⟩ := ha
  obtain ⟨Q, _, rfl⟩ := hb
  obtain ⟨p, rfl⟩ := representative U (Set S) P
  obtain ⟨q, rfl⟩ := representative U (Set S) Q
  obtain ⟨f, hf⟩ := representative U (Set (Set S)) M.family
  refine ⟨starMk U (fun i => {c | c ∈ f i ∧ p i ⊆ c ∧ c ⊆ q i}), ?_⟩
  intro C
  rw [M.traceSubset hp]
  suffices C ∈ realize (starMk U (fun i => {c | c ∈ f i ∧ p i ⊆ c ∧ c ⊆ q i})) ↔
      C ∈ realize M.family ∧ realize (starMk U p) ⊆ realize C ∧
        realize C ⊆ realize (starMk U q) by
    rw [this]
    exact and_congr_right fun hc => and_congr_right fun _ => (M.traceSubset hc).symm
  obtain ⟨c, rfl⟩ := representative U (Set S) C
  rw [← hf, familyMembership, familyMembership, inclusion, inclusion]
  change (∀ᶠ i in (U : Filter ℕ), c i ∈ f i ∧ p i ⊆ c i ∧ c i ⊆ q i) ↔ _
  rw [eventually_and, eventually_and]
  rfl

theorem internalRepresentative (hU : IsFree U)
    (ν : @Measure (realize Ω) (generateFrom M.algebra))
    (agree : ∀ A ∈ M.algebra, ν A = M.cost A)
    (E : Set (realize Ω))
    (he : MeasurableSet[eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)] E) :
    ∃ C ∈ M.algebra, ν.completion (C ∆ E) = 0 := by
  let _ : MeasurableSpace (realize Ω) := generateFrom M.algebra
  obtain ⟨ρ, _, _, uniq, _, _, bracket⟩ := M.loebExtension hU
  have eq := uniq ν agree
  subst ρ
  obtain ⟨δ, _, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose A ha B hb hA hB herr using fun n => (bracket E).mp he (δ n) (hp n)
  choose D hd using fun n => M.constraint (A n) (B n) (ha n) (hb n)
  have sub (n : ℕ) : realize (D n) ⊆ realize M.family :=
    fun C hc => ((hd n C).mp hc).1
  have fip (F : Finset ℕ) : ∃ C : InternalSet U S, ∀ n ∈ F, C ∈ realize (D n) := by
    obtain ⟨C, hc, eqC⟩ := M.isSetAlgebra.biUnion_mem F (fun n _ => ha n)
    refine ⟨C, fun n hn => (hd n C).mpr ⟨hc, ?_⟩⟩
    rw [eqC]
    exact ⟨subset_iUnion₂_of_subset n hn Subset.rfl,
      iUnion₂_subset fun j _ => (hA j).trans (hB n)⟩
  obtain ⟨C, hc, hall⟩ := countableSaturation U hU (Set S) M.family D sub fip
  refine ⟨trace Ω C, ⟨C, hc, rfl⟩, ?_⟩
  change ν (trace Ω C ∆ E) = 0
  apply le_zero_iff.mp
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  apply ge_of_tendsto ht'
  refine Eventually.of_forall fun n => ?_
  obtain ⟨_, hl, hu⟩ := (hd n C).mp (hall n)
  have hs : trace Ω C ∆ E ⊆ B n \ A n := by
    rw [symmDiff_def]
    exact union_subset (sdiff_subset_sdiff hu (hA n)) (sdiff_subset_sdiff (hB n) hl)
  exact (measure_mono hs).trans ((agree _ (M.isSetAlgebra.sdiff_mem (hb n) (ha n))).le.trans
    (herr n).le)

theorem internalPartition (hU : IsFree U)
    (ν : @Measure (realize Ω) (generateFrom M.algebra))
    (agree : ∀ A ∈ M.algebra, ν A = M.cost A)
    (I : Type v) [Finite I] (E : I → Set (realize Ω))
    (he : ∀ i, MeasurableSet[eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)] (E i))
    (hd : Pairwise (Disjoint on E)) (hu : (⋃ i, E i) = univ) :
    ∃ C : I → Set (realize Ω), (∀ i, C i ∈ M.algebra) ∧
      Pairwise (Disjoint on C) ∧ (⋃ i, C i) = univ ∧
      ∀ i, ν.completion (C i ∆ E i) = 0 := by
  classical
  rcases isEmpty_or_nonempty I with h | hn
  · exact ⟨E, fun i => isEmptyElim i, hd, hu, fun i => isEmptyElim i⟩
  obtain ⟨d⟩ := hn
  let _ : MeasurableSpace (realize Ω) := generateFrom M.algebra
  let _ := Fintype.ofFinite I
  choose R hr hnull using fun i => M.internalRepresentative hU ν agree (E i) (he i)
  let F (i : I) := Finset.univ.erase i
  let D (i : I) := R i \ ⋃ j ∈ F i, R j
  have hm (i : I) : D i ∈ M.algebra :=
    M.isSetAlgebra.sdiff_mem (hr i) (M.isSetAlgebra.biUnion_mem (F i) (fun j _ => hr j))
  have hall : (⋃ i, D i) ∈ M.algebra := by
    simpa using M.isSetAlgebra.biUnion_mem Finset.univ (fun i _ => hm i)
  let C (i : I) := D i ∪ {x | i = d ∧ x ∉ ⋃ j, D j}
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro i
    apply M.isSetAlgebra.union_mem (hm i)
    by_cases hi : i = d
    · simpa only [hi, true_and] using (show {x | x ∉ ⋃ j, D j} ∈ M.algebra from
        M.isSetAlgebra.compl_mem hall)
    · simpa [hi] using M.isSetAlgebra.empty_mem
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with hx | ⟨hi, hx⟩ <;> rcases hy with hy | ⟨hj, hy⟩
    · exact hx.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩, hy.1⟩)
    · exact hy (mem_iUnion.mpr ⟨i, hx⟩)
    · exact hx (mem_iUnion.mpr ⟨j, hy⟩)
    · exact hij (hi.trans hj.symm)
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ⋃ i, D i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, Or.inl hi⟩
    · exact mem_iUnion.mpr ⟨d, Or.inr ⟨rfl, hx⟩⟩
  · intro i
    change ν (C i ∆ E i) = 0
    apply measure_symmDiff_eq_zero_iff.mpr
    have good : ∀ᵐ x ∂ν, ∀ j, R j x = E j x :=
      ae_all_iff.mpr fun j => measure_symmDiff_eq_zero_iff.mp
        (show ν (R j ∆ E j) = 0 from hnull j)
    filter_upwards [good] with x hx
    have hR (j : I) : x ∈ R j ↔ x ∈ E j := Iff.of_eq (hx j)
    have hD (j : I) : x ∈ D j ↔ x ∈ E j := by
      refine ⟨fun h => (hR j).mp h.1, fun h => ⟨(hR j).mpr h, ?_⟩⟩
      intro hbad
      obtain ⟨k, hk, hmem⟩ := mem_iUnion₂.mp hbad
      exact Set.disjoint_left.mp (hd (Finset.mem_erase.mp hk).1) ((hR k).mp hmem) h
    obtain ⟨k, hk⟩ := mem_iUnion.mp (show x ∈ ⋃ j, E j by rw [hu]; trivial)
    have hcov : x ∈ ⋃ j, D j := mem_iUnion.mpr ⟨k, (hD k).mpr hk⟩
    exact propext ⟨fun h => h.elim (hD i).mp (fun z => False.elim (z.2 hcov)),
      fun h => Or.inl ((hD i).mpr h)⟩

end JointAnalysis.Loeb.InternalMass
