import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D04_02

universe u v w

namespace Specs.JointAnalysis.AN03.D04_03

open D04_01

def analytic_iUnion : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {ι : Type w} [Countable ι]
    {A : ι → Set X}, (∀ i, analyticSetValue (A i)) → analyticSetValue (⋃ i, A i)

def analytic_iInter : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {ι : Type w} [Countable ι]
    {A : ι → Set X}, (∀ i, analyticSetValue (A i)) → analyticSetValue (⋂ i, A i)

def analytic_preimage : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] {f : X → Y} {A : Set Y},
    Continuous f → analyticSetValue A → analyticSetValue (f ⁻¹' A)

def analytic_of_borel : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X}, MeasurableSet A → analyticSetValue A

def analytic_projection : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] {A : Set (X × Y)},
    analyticSetValue A → analyticSetValue (Prod.fst '' A)

def analytic_image : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {A : Set X}, Measurable f → analyticSetValue A → analyticSetValue (f '' A)

def analytic_image_subspace : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {D A : Set X} {g : D → Y}, analyticSetValue D → Measurable g → A ⊆ D →
    analyticSetValue A → analyticSetValue (g '' (Subtype.val ⁻¹' A))

end Specs.JointAnalysis.AN03.D04_03
