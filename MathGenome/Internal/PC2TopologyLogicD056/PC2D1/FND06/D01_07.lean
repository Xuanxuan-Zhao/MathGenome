import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CoverGame
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

namespace PC2D1.FND06.D01_07
open FND05.SequenceTrees GameRules MeasureTheory Projective C06_07 Set TopologicalSpace
open Analytic C02_01 C06_01
open private closedBody closedLive from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_07
universe u v

private abbrev AD := ∀ A : Set Baire, Analytic.analytic A → Determined (full A)

section
variable {X : Type u} [TopologicalSpace X] [PolishSpace X]
  {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]

private lemma anUnion {A B : Set X} (ha : Analytic.analytic A) (hb : Analytic.analytic B) :
    Analytic.analytic (A ∪ B) := by
  rw [union_eq_iUnion]
  apply analytic_iUnion
  rintro (_|_)
  · exact hb
  · exact ha

private lemma coInter {A B : Set X} (ha : coanalytic A) (hb : IsClosed B) :
    coanalytic (A ∩ B) := by
  borelize X
  rw [coanalytic_iff, compl_inter]
  exact anUnion ha (analytic_of_borel hb.isOpen_compl.measurableSet)

private lemma coRead {D P : Set X} {F : Set Y} {f : D → Y} (d : IsClosed D)
    (h : coanalytic F) (c : Continuous f) (sub : P ⊆ D)
    (read : ∀ r : D, r.val ∈ P ↔ f r ∈ F) : coanalytic P := by
  haveI := d.polishSpace
  borelize X Y
  have e : Pᶜ = Dᶜ ∪ Subtype.val '' (f ⁻¹' Fᶜ) := by
    ext x
    constructor
    · intro hx
      by_cases hd : x ∈ D
      · exact Or.inr ⟨⟨x,hd⟩,fun hf => hx ((read _).mpr hf),rfl⟩
      · exact Or.inl hd
    · rintro (hd | ⟨r,hr,rfl⟩) hp
      · exact hd (sub hp)
      · exact hr ((read r).mp hp)
  rw [coanalytic_iff,e]
  exact anUnion (analytic_of_borel d.isOpen_compl.measurableSet)
    (analytic_image measurable_subtype_coe (analytic_preimage c.measurable h))
end

private theorem solve (ad : AD) {M : Type} [Countable M] [TopologicalSpace M]
    [DiscreteTopology M] [PolishSpace M] (G : Game M) (h : coanalytic G.payoff) :
    Determined G := by
  obtain ⟨d,_⟩ := G.pruned [] G.root
  apply (interchange G d).2.mp
  apply reduction (dummy G d) {A | Analytic.analytic A} ad
  intro e
  borelize (Stream M)
  have ht : Continuous (fun x : Stream M => fun n => x (n+1)) :=
    continuous_pi fun _ => continuous_apply _
  have hp : Analytic.analytic (dummy G d).payoff := by
    change Analytic.analytic (body (dummy G d).tree ∩
      (fun x : Stream M => fun n => x (n+1)) ⁻¹' G.payoffᶜ)
    rw [inter_eq_iInter]
    apply analytic_iInter
    rintro (_|_)
    · exact analytic_preimage ht.measurable h
    · exact analytic_of_borel (closedBody _).measurableSet
  have he : Continuous (fun x : Stream M => e ∘ x) :=
    continuous_pi fun n => (continuous_of_discreteTopology (f := e)).comp (continuous_apply n)
  exact anUnion (analytic_image he.measurable hp)
    (analytic_of_borel (codingTopology (dummy G d) e).2.2.measurableSet)

private theorem topological (ad : AD) {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {A : Set X} (ha : sigma 2 A) : PerfectSetProperty A ∧ BaireMeasurableSet A := by
  obtain ⟨F,hF,rfl⟩ := (sigma_succ 1 A).mp ha
  change coanalytic F at hF
  cases isEmpty_or_nonempty X with
  | inl h =>
    rw [Set.eq_empty_of_isEmpty (Prod.fst '' F)]
    exact ⟨Or.inl countable_empty, isOpen_empty.baireMeasurableSet⟩
  | inr h =>
    let := upgradeIsCompletelyMetrizable X
    obtain ⟨B,b⟩ := CategoryGame.existsBasis X
    obtain ⟨G,g⟩ := PerfectGame.exists_game B F
    obtain ⟨H,k⟩ := CategoryGame.existsGame b (CategoryGame.localized F)
    refine ⟨splitting b g (solve ad G ?_), category b k (solve ad H ?_)⟩
    · obtain ⟨f,cf,hf⟩ := PerfectGame.reading B b g
      refine coRead (closedLive G) hF cf (fun r hr => ((g.2 r).mp hr).1) ?_
      intro r
      rw [g.2]
      constructor
      · rintro ⟨_,p,hp,hr⟩
        rwa [← (hf r p).mp hr]
      · intro hr
        exact ⟨r.property,f r,hr,(hf r _).mpr rfl⟩
    · obtain ⟨f,cf,hf⟩ := CategoryGame.limit k
      have ho : IsOpen (CategoryGame.domainOpen (Spaces.dom F)) :=
        isOpen_sUnion fun _ hu => hu.1
      have hl : coanalytic (CategoryGame.localized F) :=
        coInter hF (ho.isClosed_compl.prod isClosed_univ)
      exact coRead (closedBody H) hl cf H.legal fun r => (hf r).2.2.2

private theorem discretePolish (M : Type) [TopologicalSpace M] [DiscreteTopology M]
    [Countable M] : PolishSpace M := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat M
  apply Topology.IsClosedEmbedding.polishSpace (f := e)
  apply Metric.isClosedEmbedding_of_pairwise_le_dist (show (0 : ℝ) < 1 by norm_num)
  intro x y h
  rw [Nat.dist_eq, le_abs]
  rcases lt_or_gt_of_ne (he.ne h) with h' | h'
  · right
    have : (e x : ℝ) + 1 ≤ e y := by exact_mod_cast h'
    linarith
  · left
    have : (e y : ℝ) + 1 ≤ e x := by exact_mod_cast h'
    linarith

open CoverGame in
private theorem coverDetermined (ad : AD) (μ : Measure Cantor)
    {F : Set (Cantor × Cantor)} (hf : coanalytic F) (ε : ℝ) :
    Determined (game μ F ε) := by
  letI : TopologicalSpace Move := ⊥
  letI : DiscreteTopology Move := ⟨rfl⟩
  letI : Countable (Clopens Cantor) := Clopens.countable_iff_secondCountable.mpr inferInstance
  letI := discretePolish Move
  apply solve ad
  have cp : Continuous pair := by
    apply Continuous.prodMk <;> apply continuous_pi <;> intro i
    · exact (continuous_of_discreteTopology
        (f := fun j : Move => (j.elim id (fun _ => (false,false))).1)).comp (continuous_apply (2*i))
    · exact (continuous_of_discreteTopology
        (f := fun j : Move => (j.elim id (fun _ => (false,false))).2)).comp (continuous_apply (2*i))
  let D := {z : Stream Move | z ∈ body (positions μ ε) ∧ ∀ i, (pair z).1 ∉ reply z i}
  have hd : IsClosed D := by
    apply (closedBody (game μ F ε)).inter
    change IsClosed {z : Stream Move | ∀ i, (pair z).1 ∉ reply z i}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro z hz
    have hm : (pair z).1 ∈ reply z i := not_not.mp hz
    refine ⟨{w | w (2*i+1) = z (2*i+1)} ∩
      (fun w => (pair w).1) ⁻¹' (reply z i : Set Cantor), ?_, ?_, ⟨rfl,hm⟩⟩
    · rintro w ⟨hw,hmem⟩ hn
      apply hn
      simpa [reply, show w (2*i+1) = z (2*i+1) from hw] using
        (show (pair w).1 ∈ reply z i from hmem)
    · exact ((isOpen_discrete {z (2*i+1)}).preimage (continuous_apply _)).inter
        ((reply z i).isOpen.preimage cp.fst)
  refine coRead hd hf (cp.comp continuous_subtype_val) (fun _ hz => ⟨hz.1,hz.2.2⟩) ?_
  exact fun r => ⟨fun h => h.2.1, fun h => ⟨r.property.1,h,r.property.2⟩⟩

private theorem cantorUncountable : Uncountable Cantor := by
  constructor
  intro hc
  obtain ⟨e,he⟩ := exists_surjective_nat Cantor
  obtain ⟨n,hn⟩ := he (fun i => !(e i i))
  have h := congrFun hn n
  change e n n = !(e n n) at h
  cases h' : e n n <;> simp [h'] at h

/-- The complement of the measurable hull of the complement realizes
the inner measure. Every measurable subset of the leftover part is null. -/
private theorem cantorMeasurable (ad : AD) {A : Set Cantor} (ha : sigma 2 A)
    (μ : Measure Cantor) [IsProbabilityMeasure μ] : NullMeasurableSet A μ := by
  letI := cantorUncountable
  let D := toMeasurable μ Aᶜ
  have md : MeasurableSet D := measurableSet_toMeasurable _ _
  have hr : sigma 2 (A ∩ D) := by
    rw [inter_eq_iInter]
    apply D01_01.sigma_iInter
    rintro (_|_)
    · exact (D01_01.promotion 1 (A := D) (Or.inl (analytic_of_borel md))).1
    · exact ha
  obtain ⟨F,hf,eq⟩ := (D01_01.sigma_witness (Y := Cantor) 1 (A ∩ D)).mp hr
  have hn : μ (A ∩ D) = 0 := by
    rw [eq]
    apply CoverGame.outer_null μ F _ (fun ε _ => coverDetermined ad μ hf ε)
    intro B mb hb
    rw [← eq] at hb
    have hsub : B ⊆ D := fun _ hx => (hb hx).2
    have hem : Aᶜ ∩ B = ∅ := eq_empty_of_forall_notMem fun _ hx => hx.1 (hb hx.2).1
    calc
      μ B = μ (D ∩ B) := by rw [inter_eq_self_of_subset_right hsub]
      _ = μ (Aᶜ ∩ B) := Measure.measure_toMeasurable_inter mb (measure_ne_top μ Aᶜ)
      _ = 0 := by rw [hem,measure_empty]
  have hdecomp : A = Dᶜ ∪ (A ∩ D) := by
    have hs : Aᶜ ⊆ D := subset_toMeasurable _ _
    ext x
    constructor
    · intro hx
      by_cases hd : x ∈ D
      · exact Or.inr ⟨hx,hd⟩
      · exact Or.inl hd
    · rintro (hd|h)
      · exact not_not.mp fun hx => hd (hs hx)
      · exact h.1
  rw [hdecomp]
  exact md.compl.nullMeasurableSet.union (NullMeasurableSet.of_null hn)

private theorem universal (ad : AD) {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} (ha : sigma 2 A) :
    ∀ μ : Measure X, SigmaFinite μ → NullMeasurableSet A μ := by
  apply (universalMeasurabilityTests A).mp
  intro μ hμ
  by_cases hc : Countable X
  · exact (Set.to_countable A).measurableSet.nullMeasurableSet
  obtain ⟨e⟩ := C03_02.uncountable_equiv_cantor X hc
  have h := cantorMeasurable ad (D01_01.sigma_preimage 2 e.symm.measurable ha) (μ.map e)
  simpa [Set.preimage_preimage, Function.comp_def] using
    h.preimage (e.measurable.quasiMeasurePreserving μ)

theorem regularity : Expected.regularity.{u} := by
  intro ad X t p m b A
  constructor
  · intro ha
    exact ⟨(topological ad ha).1, (topological ad ha).2, universal ad ha⟩
  · intro ha
    change sigma 2 Aᶜ at ha
    exact ⟨(topological ad ha).2.of_compl, fun μ hμ => (universal ad ha μ hμ).of_compl⟩

end PC2D1.FND06.D01_07
