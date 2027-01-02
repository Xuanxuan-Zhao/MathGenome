import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CategoryKernel
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BaireAlgebra
import Mathlib.Topology.Baire.CompleteMetrizable

namespace PC2D1.FND06
open Spaces Set TopologicalSpace
open scoped symmDiff
universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [PolishSpace X] [PolishSpace Y]

private theorem complement_test {s V : Set Y} (hs : BaireMeasurableSet s) (hV : IsOpen V) :
    ¬ IsMeagre (sᶜ ∩ V) ↔
      ∃ W ∈ countableBasis Y, W ⊆ V ∧ IsMeagre (s ∩ W) := by
  constructor
  · intro h
    obtain ⟨U, ho, he⟩ := (baire_iff_open_symmDiff _).mp hs.compl
    have hn : (U ∩ V).Nonempty := by
      by_contra hem
      apply h
      apply he.mono
      intro y hy
      exact mem_symmDiff.mpr (.inl ⟨hy.1, fun hu => hem ⟨y, hu, hy.2⟩⟩)
    obtain ⟨y, hy⟩ := hn
    obtain ⟨W, hw, _, hsub⟩ :=
      (isBasis_countableBasis Y).exists_subset_of_mem_open hy (ho.inter hV)
    refine ⟨W, hw, hsub.trans inter_subset_right, he.mono ?_⟩
    intro z hz
    exact mem_symmDiff.mpr (.inr ⟨(hsub hz.2).1, fun hc => hc hz.1⟩)
  · rintro ⟨W, hw, hsub, hm⟩ hc
    apply not_isMeagre_of_isOpen (isOpen_of_mem_countableBasis hw)
      (nonempty_of_mem_countableBasis hw)
    apply (hm.union hc).mono
    intro y hy
    by_cases h : y ∈ s
    · exact .inl ⟨h, hy⟩
    · exact .inr ⟨h, hsub hy⟩

omit [PolishSpace X] in
private theorem open_test {P : Set (X × Y)} (hp : IsOpen P) {V : Set Y} (hv : IsOpen V) :
    IsOpen {x | ¬ IsMeagre (sectionAt P x ∩ V)} := by
  have eq : {x | ¬ IsMeagre (sectionAt P x ∩ V)} =
      Prod.fst '' (P ∩ Prod.snd ⁻¹' V) := by
    ext x
    constructor
    · intro h
      have hn : (sectionAt P x ∩ V).Nonempty := by
        by_contra hem
        exact h (IsMeagre.empty.mono fun y hy => (hem ⟨y, hy⟩).elim)
      obtain ⟨y, hy⟩ := hn
      exact ⟨(x, y), hy, rfl⟩
    · rintro ⟨⟨a, b⟩, hb, rfl⟩
      have ho : IsOpen (sectionAt P a) :=
        hp.preimage (continuous_const.prodMk continuous_id)
      exact not_isMeagre_of_isOpen (ho.inter hv) ⟨b, hb⟩
  rw [eq]
  exact isOpenMap_fst _ (hp.inter (hv.preimage continuous_snd))

theorem borel_nonmeagre_sections {P : Set (X × Y)}
    (hp : @MeasurableSet _ (borel (X × Y)) P) :
    ∀ {V : Set Y}, IsOpen V →
      @MeasurableSet X (borel X) {x | ¬ IsMeagre (sectionAt P x ∩ V)} := by
  classical
  borelize X
  borelize Y
  change MeasurableSpace.GenerateMeasurable {s | IsOpen s} P at hp
  induction hp with
  | basic P ho => exact fun hv => (open_test ho hv).measurableSet
  | empty => exact fun hv => (open_test isOpen_empty hv).measurableSet
  | compl P hp ih =>
    intro V hv
    have hb (x : X) : BaireMeasurableSet (sectionAt P x) := by
      have hc : Continuous (fun y : Y => (x, y)) := continuous_const.prodMk continuous_id
      exact (hc.borel_measurable hp).baireMeasurableSet
    let B := {W ∈ countableBasis Y | W ⊆ V}
    have hB : B.Countable := (countable_countableBasis Y).mono fun _ h => h.1
    have eq : {x | ¬ IsMeagre (sectionAt Pᶜ x ∩ V)} =
        ⋃ W ∈ B, {x | ¬ IsMeagre (sectionAt P x ∩ W)}ᶜ := by
      ext x
      change (¬ IsMeagre ((sectionAt P x)ᶜ ∩ V)) ↔ _
      rw [complement_test (hb x) hv]
      simp only [B, mem_iUnion, mem_ofPred_eq, mem_compl_iff, not_not]
      exact ⟨fun ⟨w, hw, hs, hm⟩ => ⟨w, ⟨hw, hs⟩, hm⟩,
        fun ⟨w, ⟨hw, hs⟩, hm⟩ => ⟨w, hw, hs, hm⟩⟩
    rw [eq]
    exact MeasurableSet.biUnion hB fun W hw => (ih (isOpen_of_mem_countableBasis hw.1)).compl
  | iUnion f _ ih =>
    intro V hv
    have eq : {x | ¬ IsMeagre (sectionAt (⋃ n, f n) x ∩ V)} =
        ⋃ n, {x | ¬ IsMeagre (sectionAt (f n) x ∩ V)} := by
      ext x
      have hs : sectionAt (⋃ n, f n) x ∩ V = ⋃ n, sectionAt (f n) x ∩ V := by
        ext y
        simp [sectionAt, exists_and_right]
      simp only [mem_ofPred_eq, hs, mem_iUnion]
      constructor
      · intro h
        by_contra! hn
        exact h (isMeagre_iUnion hn)
      · rintro ⟨n, hn⟩ hm
        exact hn (hm.mono (subset_iUnion (fun i => sectionAt (f i) x ∩ V) n))
    rw [eq]
    exact MeasurableSet.iUnion fun n => ih n hv

end PC2D1.FND06
