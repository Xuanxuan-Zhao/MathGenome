import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D04_03

namespace PC2D1.FND06.C02_01
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic
universe u v w
open JointAnalysis.AN03

theorem analytic_iff_closed {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X) :
    analytic A ↔ ∃ F : Set (X × Baire), IsClosed F ∧ A = Prod.fst '' F :=
  Iff.rfl

theorem analytic_empty {X : Type u} [TopologicalSpace X] [PolishSpace X] : analytic (∅ : Set X) :=
  ⟨∅, isClosed_empty, by simp⟩

theorem analytic_iff_range {X : Type u} [TopologicalSpace X] [PolishSpace X] {A : Set X} :
    A.Nonempty → (analytic A ↔ ∃ f : Baire → X, Continuous f ∧ Set.range f = A) :=
  D04_02.analyticSet_iff_range

theorem analytic_of_borel {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} : MeasurableSet A → analytic A :=
  D04_03.analytic_of_borel

theorem analytic_iUnion {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {ι : Type w} [Countable ι] {A : ι → Set X} :
    (∀ i, analytic (A i)) → analytic (⋃ i, A i) :=
  D04_03.analytic_iUnion

theorem analytic_iInter {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {ι : Type w} [Countable ι] {A : ι → Set X} :
    (∀ i, analytic (A i)) → analytic (⋂ i, A i) :=
  D04_03.analytic_iInter

theorem analytic_projection {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] {A : Set (X × Y)} :
    analytic A → analytic (Prod.fst '' A) :=
  D04_03.analytic_projection

theorem analytic_image {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {A : Set X} : Measurable f → analytic A → analytic (f '' A) :=
  D04_03.analytic_image

theorem analytic_image_subspace {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {D A : Set X} {g : D → Y} : analytic D → Measurable g → A ⊆ D →
    analytic A → analytic (g '' (Subtype.val ⁻¹' A)) :=
  D04_03.analytic_image_subspace

theorem analytic_preimage {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {A : Set Y} : Measurable f → analytic A → analytic (f ⁻¹' A) :=
  by
  intro hf hA
  rcases A.eq_empty_or_nonempty with rfl | h
  · rw [Set.preimage_empty]
    exact analytic_empty
  obtain ⟨g, hg, rfl⟩ := (analytic_iff_range h).mp hA
  let E : Set (X × Baire) := {p | f p.1 = g p.2}
  have hE : MeasurableSet E :=
    measurableSet_eq_fun (hf.comp measurable_fst) (hg.measurable.comp measurable_snd)
  have heq : f ⁻¹' Set.range g = Prod.fst '' E := by
    ext x
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨(x, u), hu.symm, rfl⟩
    · rintro ⟨⟨y, u⟩, hy, rfl⟩
      exact ⟨u, Eq.symm hy⟩
  rw [heq]
  exact analytic_projection (analytic_of_borel hE)

theorem standardAnalytic_iff {X : Type u} [t₀ : TopologicalSpace X] [p₀ : PolishSpace X]
    [m : MeasurableSpace X] [b : BorelSpace X]
    [StandardBorelSpace X] (A : Set X) : standardAnalytic A ↔ analytic A :=
  by
  constructor
  · rintro ⟨t, p, he, ha⟩
    have hi := @analytic_image X t p X t₀ p₀ m ⟨he⟩ m b id A measurable_id ha
    rwa [Set.image_id] at hi
  · exact fun ha => ⟨_, _, BorelSpace.measurable_eq, ha⟩

theorem coanalytic_iff {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X) : coanalytic A ↔ analytic Aᶜ :=
  Iff.rfl

theorem standardCoanalytic_iff {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [StandardBorelSpace X] (A : Set X) : standardCoanalytic A ↔ coanalytic A :=
  standardAnalytic_iff Aᶜ

end PC2D1.FND06.C02_01
