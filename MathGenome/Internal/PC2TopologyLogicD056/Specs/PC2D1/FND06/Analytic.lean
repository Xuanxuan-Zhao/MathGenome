import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D04_01

namespace PC2D1.FND06.Analytic
open PC2D1.FND05.SequenceTrees
universe u
variable {X : Type u}

/-- Complement convention for the dual pointclass. -/
def dual (Γ : Set X → Prop) (A : Set X) : Prop := Γ Aᶜ

/-- Projection convention for existential real quantification. -/
def project (Γ : Set (X × Baire) → Prop) (A : Set X) : Prop :=
  ∃ F : Set (X × Baire), Γ F ∧ A = Prod.fst '' F

abbrev analytic [TopologicalSpace X] [PolishSpace X] (A : Set X) : Prop :=
  JointAnalysis.AN03.D04_01.analyticSet A

def coanalytic [TopologicalSpace X] [PolishSpace X] (A : Set X) : Prop :=
  dual analytic A

/-- Existence of a compatible Polish presentation witnessing analyticity.
Presentation independence is the separate C02-01 assertion. -/
def standardAnalytic [m : MeasurableSpace X] [StandardBorelSpace X] (A : Set X) : Prop :=
  ∃ (t : TopologicalSpace X) (p : @PolishSpace X t),
    m = @borel X t ∧ @analytic X t p A

def standardCoanalytic [MeasurableSpace X] [StandardBorelSpace X] (A : Set X) : Prop :=
  dual standardAnalytic A

namespace Expected
def dualType := {X : Type u} → (Set X → Prop) → Set X → Prop
def projectType := {X : Type u} → (Set (X × Baire) → Prop) → Set X → Prop
def polishType := {X : Type u} → [TopologicalSpace X] → [PolishSpace X] → Set X → Prop
def standardType := {X : Type u} → [MeasurableSpace X] → [StandardBorelSpace X] → Set X → Prop

def analytic_iff_project : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X),
    analytic A ↔ project IsClosed A
end Expected
end PC2D1.FND06.Analytic
