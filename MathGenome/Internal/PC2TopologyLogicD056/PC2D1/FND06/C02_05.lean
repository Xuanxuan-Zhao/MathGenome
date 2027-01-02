import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01

namespace PC2D1.FND06.C02_05
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic Set Filter
open scoped Topology
universe u v
variable {X : Type u} {ι : Type v} [MeasurableSpace X]

private def Bad (A : ι → Set X) : Prop :=
  ∀ B : ι → Set X, (∀ i, MeasurableSet (B i)) → (∀ i, A i ⊆ B i) →
    ∃ x, ∀ i, x ∈ B i

private theorem refineBad {A : ι → Set X} (h : Bad A) (i : ι)
    (P : ℕ → ι → Set X) (cover : ∀ x ∈ A i, ∃ n, x ∈ P n i)
    (other : ∀ n j, j ≠ i → A j ⊆ P n j) : ∃ n, Bad (P n) := by
  classical
  by_contra! hn
  unfold Bad at hn
  push Not at hn
  choose B hm hs he using hn
  let C := fun j => if j = i then ⋃ n, B n j else ⋂ n, B n j
  have cm : ∀ j, MeasurableSet (C j) := by
    intro j
    unfold C
    split
    · exact MeasurableSet.iUnion fun n => hm n j
    · exact MeasurableSet.iInter fun n => hm n j
  have cs : ∀ j, A j ⊆ C j := by
    intro j x hx
    unfold C
    split
    · subst j
      obtain ⟨n, hn⟩ := cover x hx
      exact mem_iUnion.mpr ⟨n, hs n i hn⟩
    · next hj => exact mem_iInter.mpr fun n => hs n j (other n j hj hx)
  obtain ⟨x, hx⟩ := h C cm cs
  have xi := hx i
  simp only [C, if_pos, mem_iUnion] at xi
  obtain ⟨n, hni⟩ := xi
  obtain ⟨j, hj⟩ := he n x
  apply hj
  by_cases e : j = i
  · exact e.symm ▸ hni
  · have xj := hx j
    simp only [C, if_neg e, mem_iInter] at xj
    exact xj n

private theorem restrictDigit (f : ι → Baire → X) (D : ι → Set Baire)
    (h : Bad fun i => f i '' D i) (i : ι) (k : ℕ) :
    ∃ E : ι → Set Baire, Bad (fun j => f j '' E j) ∧ E ≤ D ∧
      ∃ d, ∀ z ∈ E i, z k = d := by
  classical
  let E := fun (d : ℕ) (j : ι) => {z ∈ D j | j = i → z k = d}
  obtain ⟨d, hd⟩ := refineBad h i (fun d j => f j '' E d j)
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z k, z, ⟨hz, fun _ => rfl⟩, rfl⟩)
    (by
      rintro n j hj _ ⟨z, hz, rfl⟩
      exact ⟨z, ⟨hz, fun e => (hj e).elim⟩, rfl⟩)
  exact ⟨E d, hd, fun _ _ hz => hz.1, d, fun _ hz => hz.2 rfl⟩

private theorem fusion [Countable ι] [Nonempty ι] (f : ι → Baire → X)
    (h : Bad fun i => range (f i)) :
    ∃ D : ℕ → ι → Set Baire, (∀ n, Bad fun i => f i '' D n i) ∧ Antitone D ∧
      ∀ i k, ∃ N d, ∀ z ∈ D N i, z k = d := by
  obtain ⟨s, hs⟩ := exists_surjective_nat (ι × ℕ)
  let S := {D : ι → Set Baire // Bad fun i => f i '' D i}
  have step (n : ℕ) (D : S) :
      ∃ E : S, E.val ≤ D.val ∧ ∃ d, ∀ z ∈ E.val (s n).1, z (s n).2 = d := by
    obtain ⟨E, he, hl, hd⟩ := restrictDigit f D.val D.property (s n).1 (s n).2
    exact ⟨⟨E, he⟩, hl, hd⟩
  choose F hl hd using step
  let start : S := ⟨fun _ => univ, by simpa only [image_univ] using h⟩
  let p : ℕ → S := Nat.rec start F
  refine ⟨fun n => (p n).val, fun n => (p n).property,
    antitone_nat_of_succ_le (fun n => hl n (p n)), ?_⟩
  intro i k
  obtain ⟨n, hn⟩ := hs (i,k)
  refine ⟨n+1, ?_⟩
  have a := hd n (p n)
  rw [hn] at a
  exact a

omit [MeasurableSpace X] in
private theorem commonLimit [TopologicalSpace X] [PolishSpace X]
    (f : Baire → X) (hf : Continuous f) (D : ℕ → Set Baire) (hm : Antitone D)
    (fixes : ∀ k, ∃ N d, ∀ z ∈ D N, z k = d)
    (x : ℕ → X) (hx : ∀ n, x n ∈ closure (f '' D n)) :
    ∃ y ∈ range f, Tendsto x atTop (𝓝 y) := by
  choose N a ha using fixes
  refine ⟨f a, mem_range_self _, tendsto_def.mpr ?_⟩
  intro U hU
  obtain ⟨V, hv, hc, hsub⟩ := exists_mem_nhds_isClosed_subset hU
  have small : ∃ n, f '' D n ⊆ V := by
    by_contra h
    have outside (n : ℕ) : ∃ z ∈ D n, f z ∉ V := by
      by_contra! hall
      exact h ⟨n, image_subset_iff.mpr hall⟩
    choose z hz hout using outside
    have hzlim : Tendsto z atTop (𝓝 a) := by
      apply tendsto_pi_nhds.mpr
      intro k
      apply tendsto_const_nhds.congr'
      exact eventually_atTop.mpr ⟨N k, fun n hn => (ha k _ (hm hn (hz n))).symm⟩
    obtain ⟨n, hn⟩ := ((hf.continuousAt.tendsto.comp hzlim).eventually
      (show ∀ᶠ y in 𝓝 (f a), y ∈ V from hv)).exists
    exact hout n hn
  obtain ⟨n, hn⟩ := small
  exact eventually_atTop.mpr ⟨n, fun m hnm =>
    hsub (closure_minimal ((image_mono (hm hnm)).trans hn) hc (hx m))⟩

theorem simultaneousSeparation {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {ι : Type v} [Countable ι] {A : ι → Set X}
    (ha : ∀ i, analytic (A i)) (he : (⋂ i, A i) = ∅) :
    ∃ B : ι → Set X, (∀ i, MeasurableSet (B i)) ∧
      (∀ i, A i ⊆ B i) ∧ (⋂ i, B i) = ∅ := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨A, fun i => isEmptyElim i, fun i => Subset.rfl, he⟩
  | inr h =>
    by_contra hn
    have bad : Bad A := by
      intro B hm hs
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr
        (show (⋂ i, B i) ≠ ∅ from fun e => hn ⟨B, hm, hs, e⟩)
      exact ⟨x, mem_iInter.mp hx⟩
    obtain ⟨x, hx⟩ := bad (fun i => closure (A i))
      (fun _ => isClosed_closure.measurableSet) (fun _ => subset_closure)
    have ne (i : ι) : (A i).Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      intro e
      simpa [e] using hx i
    choose f hf hr using fun i => (C02_01.analytic_iff_range (ne i)).mp (ha i)
    obtain ⟨D, hb, hm, hd⟩ := fusion f (by simpa only [hr] using bad)
    choose y hy using fun n => hb n (fun i => closure (f i '' D n i))
      (fun _ => isClosed_closure.measurableSet) (fun _ => subset_closure)
    choose z hz ht using fun i => commonLimit (f i) (hf i) (fun n => D n i)
      (fun _ _ hle => hm hle i) (hd i) y (fun n => hy n i)
    obtain ⟨i⟩ := h
    apply Set.eq_empty_iff_forall_notMem.mp he (z i)
    apply mem_iInter.mpr
    intro j
    rw [tendsto_nhds_unique (ht i) (ht j), ← hr j]
    exact hz j

theorem standardSimultaneousSeparation {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {ι : Type v} [Countable ι] {A : ι → Set X} (ha : ∀ i, standardAnalytic (A i))
    (he : (⋂ i, A i) = ∅) :
    ∃ B : ι → Set X, (∀ i, MeasurableSet (B i)) ∧
      (∀ i, A i ⊆ B i) ∧ (⋂ i, B i) = ∅ := by
  letI := upgradeStandardBorel X
  exact simultaneousSeparation (fun i => (C02_01.standardAnalytic_iff _).mp (ha i)) he

end PC2D1.FND06.C02_05
