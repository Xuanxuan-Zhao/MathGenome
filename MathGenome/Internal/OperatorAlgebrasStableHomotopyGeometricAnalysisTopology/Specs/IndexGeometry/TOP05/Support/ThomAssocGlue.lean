import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorDerived
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Telescope
import Mathlib.AlgebraicTopology.ModelCategory.RightHomotopy

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Glue
open OrthogonalComparison ConvolutionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev SeqDiagram := TelescopeSpec.J.{0} ⥤ Sp.{0}

section
variable [ModelCategory Sp.{0}] {Y X : Sp.{0}} (J : PathObject Y)

/-- Compare underlying path maps. Each move fixes both endpoints,
so the relation restricts to every pair of prescribed endpoints. -/
def Move (h k : X ⟶ J.P) : Prop :=
  ∃ (E : Sp.{0}) (a : X ⟶ E) (p q : E ⟶ J.P),
    Fibration p ∧ WeakEquivalence p ∧ Fibration q ∧ WeakEquivalence q ∧
    p ≫ J.p₀ = q ≫ J.p₀ ∧ p ≫ J.p₁ = q ≫ J.p₁ ∧ a ≫ p = h ∧ a ≫ q = k

def Related : (X ⟶ J.P) → (X ⟶ J.P) → Prop := Relation.ReflTransGen (Move J)

def Compatible {R : SeqDiagram} {Z : Sp.{0}} (b : ∀ i, R.obj i ⟶ Z)
    (f g : Z ⟶ Y) (s : ∀ i, J.RightHomotopy (b i ≫ f) (b i ≫ g)) : Prop :=
  ∀ i, Related J (s i).h (R.map (TelescopeSpec.step i) ≫ (s (TelescopeSpec.next i)).h)
end

namespace Spec
def signature {α : Sort*} (_ : α) := α
def MoveType := signature (@Move)
def RelatedType := signature (@Related)
def CompatibleType := signature (@Compatible)

def restrict : Prop :=
  ∀ [ModelCategory Sp.{0}] {Y X A : Sp.{0}} (J : PathObject Y) (i : A ⟶ X)
    {h k : X ⟶ J.P}, Related J h k → Related J (i ≫ h) (i ≫ k)

def endpoints : Prop :=
  ∀ [ModelCategory Sp.{0}] {Y X : Sp.{0}} (J : PathObject Y)
    {h k : X ⟶ J.P}, Related J h k → h ≫ J.p₀ = k ≫ J.p₀ ∧ h ≫ J.p₁ = k ≫ J.p₁

def extend : Prop :=
  ∀ [ModelCategory Sp.{0}] {Y X A : Sp.{0}} (J : PathObject Y) (i : A ⟶ X)
    [Cofibration i] (h : X ⟶ J.P) (k : A ⟶ J.P), Related J (i ≫ h) k →
      ∃ l : X ⟶ J.P, Related J h l ∧ i ≫ l = k

/-- Abstract over the replacement and its colimit, which are constructed
in the upstream implementation. -/
def glueDiagram : Prop :=
  ∀ (D : DayModel), letI := D.mc
    ∀ (R : SeqDiagram) (t : Cocone R), IsColimit t →
      (∀ i, LevelSpec.cof LevelSpec.orth (R.map (TelescopeSpec.step i))) →
      ∀ {Z Y : Sp.{0}} (a : t.pt ⟶ Z), IsIso (orthQ.map a) →
      ∀ (b : ∀ i, R.obj i ⟶ Z), (∀ i, t.ι.app i ≫ a = b i) →
      ∀ (J : PathObject Y) (f g : Z ⟶ Y),
      (∃ s : ∀ i, J.RightHomotopy (b i ≫ f) (b i ≫ g), Compatible (R := R) J b f g s) →
        orthQ.map f = orthQ.map g
end Spec
end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Glue
