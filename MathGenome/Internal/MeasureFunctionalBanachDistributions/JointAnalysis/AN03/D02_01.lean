import MathGenome.Internal.RealAnalysis.D11.Ch20.PairingNormEndpoint
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C01_01

open Set MeasureTheory D11.Ch20.PairingNormEndpoint
open scoped ENNReal
universe u v

namespace JointAnalysis.AN03.D02_01

def essentialLE {X : Type u} [MeasurableSpace X] (μ : Measure X) (E F : Set X) : Prop :=
  μ (E \ F) = 0

def essentialSup {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (A : Set (Set X)) (G : Set X) : Prop :=
  MeasurableSet G ∧ (∀ E ∈ A, essentialLE μ E G) ∧
    ∀ H, MeasurableSet H → (∀ E ∈ A, essentialLE μ E H) → essentialLE μ G H

def localizable {X : Type u} [MeasurableSpace X] (μ : Measure X) : Prop :=
  semifinite μ ∧ ∀ A : Set (Set X), (∀ E ∈ A, MeasurableSet E) →
    ∃ G, essentialSup μ A G

def strictDecomposition {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {ι : Type v} (P : ι → Set X) : Prop :=
  (∀ i, MeasurableSet (P i) ∧ μ (P i) < ∞) ∧
  Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = univ ∧
  (∀ E, MeasurableSet E ↔ ∀ i, MeasurableSet (E ∩ P i)) ∧
  ∀ E, MeasurableSet E → μ E = ∑' i, μ (E ∩ P i)

def strictlyLocalizable {X : Type u} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∃ (ι : Type u) (P : ι → Set X), strictDecomposition μ P

def locallyDetermined {X : Type u} [MeasurableSpace X] (μ : Measure X) : Prop :=
  semifinite μ ∧ ∀ E : Set X,
    (∀ F, MeasurableSet F → μ F < ∞ → MeasurableSet (E ∩ F)) → MeasurableSet E

theorem sigmaFinite_iff {X : Type u} [MeasurableSpace X] (μ : Measure X) :
    SigmaFinite μ ↔ ∃ E : ℕ → Set X,
      (∀ n, MeasurableSet (E n) ∧ μ (E n) < ∞) ∧ (⋃ n, E n) = univ :=
  C01_01.sigmaFinite_iff μ

theorem arbitrarySum {ι : Type v} (f : ι → ℝ≥0∞) :
    ∑' i, f i = ⨆ I : Finset ι, ∑ i ∈ I, f i :=
  ENNReal.tsum_eq_iSup_sum

theorem essentialSup_unique {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {A : Set (Set X)} {G H : Set X} (hG : essentialSup μ A G) (hH : essentialSup μ A H) :
    G =ᵐ[μ] H :=
  ae_eq_set.mpr ⟨hG.2.2 H hH.1 hH.2.1, hH.2.2 G hG.1 hG.2.1⟩

theorem essentialSup_iUnion {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {ι : Type v} [Countable ι] (E : ι → Set X) (hE : ∀ i, MeasurableSet (E i)) :
    essentialSup μ (range E) (⋃ i, E i) := by
  refine ⟨MeasurableSet.iUnion hE, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [essentialLE, sdiff_eq_empty.mpr (subset_iUnion E i), measure_empty]
  · intro H _ hH
    rw [essentialLE, iUnion_sdiff]
    exact measure_iUnion_null fun i => hH _ (mem_range_self i)

theorem semifinite_iff {X : Type u} [MeasurableSpace X] (μ : Measure X) :
    semifinite μ ↔ ∀ E, MeasurableSet E → μ E = ∞ →
      ∃ F, F ⊆ E ∧ MeasurableSet F ∧ 0 < μ F ∧ μ F < ∞ := by
  constructor
  · intro h E hE hinf
    exact exists_finite_positive_subset h hE (by rw [hinf]; exact ENNReal.zero_lt_top)
  intro h E hE
  apply le_antisymm _ (iSup_le fun A => iSup_le fun hA => iSup_le fun _ =>
    iSup_le fun _ => measure_mono hA)
  let S : Set ℝ≥0∞ := {r | ∃ F, F ⊆ E ∧ MeasurableSet F ∧ μ F < ∞ ∧ μ F = r}
  suffices μ E ≤ sSup S by
    refine this.trans (sSup_le ?_)
    rintro _ ⟨F, hF, hm, hf, rfl⟩
    exact le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le hm (le_iSup_of_le hf le_rfl)))
  by_contra! hlt
  have hs : sSup S < ∞ := hlt.trans_le le_top
  have htop : μ E = ∞ := by
    by_contra hn
    exact hlt.not_ge (le_sSup (s := S) ⟨E, Subset.rfl, hE, (lt_top_iff_ne_top.mpr hn), rfl⟩)
  have hne : S.Nonempty := ⟨μ ∅, ∅, empty_subset _, MeasurableSet.empty, by simp, rfl⟩
  obtain ⟨r, _, hr, hrS⟩ := exists_seq_tendsto_sSup hne (OrderTop.bddAbove S)
  choose F hsub hm hf heq using (show ∀ n, ∃ F, F ⊆ E ∧ MeasurableSet F ∧
    μ F < ∞ ∧ μ F = r n from hrS)
  let G := ⋃ n, F n
  have hG : MeasurableSet G := MeasurableSet.iUnion hm
  have hGE : G ⊆ E := iUnion_subset hsub
  have hmass : μ G = sSup S := by
    apply le_antisymm
    · unfold G
      rw [measure_iUnion_eq_iSup_accumulate]
      refine iSup_le fun n => le_sSup (s := S) ⟨accumulate F n, ?_, ?_, ?_, rfl⟩
      · exact iUnion₂_subset fun i _ => hsub i
      · exact MeasurableSet.biUnion (finite_le_nat n).countable fun i _ => hm i
      · exact measure_biUnion_lt_top (finite_le_nat n) fun i _ => hf i
    · apply le_of_tendsto hr
      exact Filter.Eventually.of_forall fun n => (heq n).symm.le.trans
        (measure_mono (subset_iUnion F n))
  have hfin : μ G < ∞ := hmass.trans_lt hs
  have hrem : μ (E \ G) = ∞ := by
    by_contra hn
    have hf' := measure_union_lt_top (lt_top_iff_ne_top.mpr hn) hfin
    rw [sdiff_union_of_subset hGE, htop] at hf'
    exact lt_irrefl _ hf'
  obtain ⟨B, hb, mb, pb, fb⟩ := h _ (MeasurableSet.diff hE hG) hrem
  have hle : μ (G ∪ B) ≤ sSup S := le_sSup (s := S)
    ⟨_, union_subset hGE (hb.trans sdiff_subset), hG.union mb, measure_union_lt_top hfin fb, rfl⟩
  have hd : Disjoint G B := disjoint_left.mpr fun _ hg hb' => (hb hb').2 hg
  rw [measure_union hd mb, ← hmass] at hle
  exact (show μ G < μ G + μ B by simpa using ENNReal.add_lt_add_left hfin.ne pb).not_ge hle

end JointAnalysis.AN03.D02_01
