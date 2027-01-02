import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocPresentation

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height.GeometricRoute.Selection
open Filtration ConvolutionSpec

variable {D : Index ⥤ Sp.{0}} {T S H : Sp.{0}}

def SectionAt (c : Cocone D) (π : T ⟶ c.pt) (i : Index) :=
  {x : D.obj i ⟶ T // x ≫ π = c.ι.app i}

section
variable [ModelCategory Sp.{0}]

def Move (π : T ⟶ S) (f g : H ⟶ T) : Prop :=
  ∃ (A B : Sp.{0}) (p : A ⟶ B), Fibration p ∧ WeakEquivalence p ∧
    ∃ (t : A ⟶ T) (v : B ⟶ S), t ≫ π = p ≫ v ∧
      ∃ h k : H ⟶ A, h ≫ p = k ≫ p ∧ f = h ≫ t ∧ g = k ≫ t

def Vertical (π : T ⟶ S) : (H ⟶ T) → (H ⟶ T) → Prop :=
  Relation.ReflTransGen (Move π)

def Recurs (c : Cocone D) (π : T ⟶ c.pt) (x : ∀ i, SectionAt c π i) : Prop :=
  ∀ (i : Index) (n : ℕ → Index), StrictMono n → ∀ hi : ∀ m, i ≤ n m,
    ∃ a b : ℕ, a < b ∧ ∃ e : T ⟶ T, e ≫ π = π ∧
      Vertical π (D.map (homOfLE (hi a)) ≫ (x (n a)).val)
        (D.map (homOfLE (hi b)) ≫ (x (n b)).val ≫ e)

end

def precompSpec : Prop :=
  ∀ [ModelCategory Sp.{0}],
  ∀ {T S H L : Sp.{0}} (π : T ⟶ S) {f g : H ⟶ T}, Vertical π f g →
    ∀ u : L ⟶ H, Vertical π (u ≫ f) (u ≫ g)

def postcompSpec : Prop :=
  ∀ [ModelCategory Sp.{0}],
  ∀ {T S H : Sp.{0}} (π : T ⟶ S) {f g : H ⟶ T}, Vertical π f g →
    ∀ e : T ⟶ T, e ≫ π = π → Vertical π (f ≫ e) (g ≫ e)

def selectSpec : Prop :=
  ∀ [ModelCategory Sp.{0}],
  ∀ {D : Index ⥤ Sp.{0}} (c : Cocone D) {T : Sp.{0}} (π : T ⟶ c.pt)
    (x : ∀ i, SectionAt c π i), Recurs c π x →
    ∃ y : ∀ i, SectionAt c π i, ∀ i, Vertical π (y i).val
      (D.map (TelescopeSpec.step i) ≫ (y (TelescopeSpec.next i)).val)

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height.GeometricRoute.Selection
