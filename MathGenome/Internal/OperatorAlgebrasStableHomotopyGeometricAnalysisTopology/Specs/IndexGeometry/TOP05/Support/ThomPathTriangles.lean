import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomRouteSelection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocPresentation

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height.GeometricRoute.Selection.TrianglesOfPaths
open ConvolutionSpec
set_option backward.isDefEq.respectTransparency false

section
variable [ModelCategory Sp.{0}] {Y : Sp.{0}}

structure Triangle (J : PathObject Y) where
  W : Sp.{0}
  a : W ⟶ J.P
  b : W ⟶ J.P
  t : W ⟶ J.P
  ab : a ≫ J.p₀ = b ≫ J.p₀
  at₀ : a ≫ J.p₁ = t ≫ J.p₀
  bt : b ≫ J.p₁ = t ≫ J.p₁
  fibC : Fibration (pullback.lift a t at₀)
  weakC : WeakEquivalence (pullback.lift a t at₀)
  fibR : Fibration (pullback.lift a b ab)
  weakR : WeakEquivalence (pullback.lift a b ab)
  d : J.P ⟶ W
  da : d ≫ a = 𝟙 _
  db : d ≫ b = 𝟙 _
  dt : d ≫ t = J.p₁ ≫ J.ι

def Triangle.Fills {J : PathObject Y} (T : Triangle J) {H : Sp.{0}}
    (x l y : H ⟶ J.P) : Prop :=
  ∃ v : H ⟶ T.W, v ≫ T.a = x ∧ v ≫ T.t = l ∧ v ≫ T.b = y
end

def triangle_existsSpec : Prop :=
  ∀ [ModelCategory Sp.{0}] {Y : Sp.{0}} [IsFibrant Y] (J : PathObject Y) [J.IsGood],
    Nonempty (Triangle J)

def fills_of_startSpec : Prop :=
  ∀ [ModelCategory Sp.{0}] {Y : Sp.{0}} {J : PathObject Y} (T : Triangle J) {H : Sp.{0}}
    [IsCofibrant H] (x y : H ⟶ J.P) (_e : x ≫ J.p₀ = y ≫ J.p₀),
    ∃ l, T.Fills x l y

def fills_of_composableSpec : Prop :=
  ∀ [ModelCategory Sp.{0}] {Y : Sp.{0}} {J : PathObject Y} (T : Triangle J) {H : Sp.{0}}
    [IsCofibrant H] (x l : H ⟶ J.P) (_e : x ≫ J.p₁ = l ≫ J.p₀),
    ∃ y, T.Fills x l y

def fills_precompSpec : Prop :=
  ∀ [ModelCategory Sp.{0}] {Y : Sp.{0}} {J : PathObject Y} (T : Triangle J) {H : Sp.{0}}
    {x l y : H ⟶ J.P} (_h : T.Fills x l y) {L : Sp.{0}} (u : L ⟶ H),
    T.Fills (u ≫ x) (u ≫ l) (u ≫ y)

def fills_endpointsSpec : Prop :=
  ∀ [ModelCategory Sp.{0}] {Y : Sp.{0}} {J : PathObject Y} (T : Triangle J) {H : Sp.{0}}
    {x l y : H ⟶ J.P} (_h : T.Fills x l y),
    x ≫ J.p₀ = y ≫ J.p₀ ∧ x ≫ J.p₁ = l ≫ J.p₀ ∧ y ≫ J.p₁ = l ≫ J.p₁

def fills_loopSpec : Prop :=
  ∀ [ModelCategory Sp.{0}] {Y : Sp.{0}} {J : PathObject Y} (T : Triangle J) {H : Sp.{0}}
    {x l y : H ⟶ J.P} (_h : T.Fills x l y) (_e : x ≫ J.p₁ = y ≫ J.p₁),
    l ≫ J.p₀ = x ≫ J.p₁ ∧ l ≫ J.p₁ = x ≫ J.p₁

def fills_congrSpec : Prop :=
  ∀ [ModelCategory Sp.{0}] {Y : Sp.{0}} {J : PathObject Y} (T : Triangle J) {H : Sp.{0}}
    [IsCofibrant H] {x l y x' l' y' : H ⟶ J.P}
    (_h : T.Fills x l y) (_h' : T.Fills x' l' y')
    (_hx : Vertical J.p x x') (_hl : Vertical J.p l l'),
    Vertical J.p y y'

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height.GeometricRoute.Selection.TrianglesOfPaths
