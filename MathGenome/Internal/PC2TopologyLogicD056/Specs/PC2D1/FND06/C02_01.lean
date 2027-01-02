import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic

namespace PC2D1.FND06.C02_01
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic
universe u v w

namespace Expected

def analytic_iff_closed : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X),
    analytic A ↔ ∃ F : Set (X × Baire), IsClosed F ∧ A = Prod.fst '' F

def analytic_empty : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X], analytic (∅ : Set X)

def analytic_iff_range : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {A : Set X},
    A.Nonempty → (analytic A ↔ ∃ f : Baire → X, Continuous f ∧ Set.range f = A)

def analytic_of_borel : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X}, MeasurableSet A → analytic A

def analytic_iUnion : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {ι : Type w} [Countable ι] {A : ι → Set X},
    (∀ i, analytic (A i)) → analytic (⋃ i, A i)

def analytic_iInter : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {ι : Type w} [Countable ι] {A : ι → Set X},
    (∀ i, analytic (A i)) → analytic (⋂ i, A i)

def analytic_projection : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] {A : Set (X × Y)},
    analytic A → analytic (Prod.fst '' A)

def analytic_image : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {A : Set X}, Measurable f → analytic A → analytic (f '' A)

def analytic_image_subspace : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {D A : Set X} {g : D → Y}, analytic D → Measurable g → A ⊆ D →
    analytic A → analytic (g '' (Subtype.val ⁻¹' A))

def analytic_preimage : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {A : Set Y}, Measurable f → analytic A → analytic (f ⁻¹' A)

def standardAnalytic_iff : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [StandardBorelSpace X] (A : Set X), standardAnalytic A ↔ analytic A

def coanalytic_iff : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X), coanalytic A ↔ analytic Aᶜ

def standardCoanalytic_iff : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [StandardBorelSpace X] (A : Set X), standardCoanalytic A ↔ coanalytic A

end Expected
end PC2D1.FND06.C02_01
