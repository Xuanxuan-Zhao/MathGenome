import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Lines
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.Cohomology

set_option autoImplicit false
set_option linter.checkUnivs false

noncomputable section

namespace Specs.Geo0702.Spin.OrientationClass

open CategoryTheory
open P202Specs.SingularChains P202Specs.CohomologyPairs
open P202Specs.UniversalCoefficientsCohomology (cycleClass)
open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lines
open Geo0702.Cohomology.Spec (Absolute eval pullback)

universe u v w
abbrev F₂ := ZMod 2
abbrev SignBundle (X P : Type u) [TopologicalSpace X] [TopologicalSpace P] :=
  PrincipalBundle (ULift.{u} Sign) X P

variable {X Y P Q : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Q]

/-- The endpoint bit of the lift starting at the chosen initial unit vector. -/
def discrepancy (B : SignBundle X P) (s : UnitVectorChoice B)
    (e : Simplex (TopCat.of X) 1) : F₂ := by
  classical
  exact if ∃ L : C(unitInterval, P), B.proj ∘ L = edgePath e ∧
      L 0 = s.vector (edgePath e 0) ∧ L 1 = s.vector (edgePath e 1) then 0 else 1

/-- The unrestricted singular cochain determined by its simplex values. -/
def cochain (B : SignBundle X P) (s : UnitVectorChoice B) :
    (ordinaryCochains F₂ F₂ (TopCat.of X)).X 1 :=
  (ordinaryCochainsEquiv F₂ F₂ (TopCat.of X) 1).symm
    (Finsupp.llift F₂ F₂ F₂ _ (discrepancy B s))

def IsCocycle (B : SignBundle X P) (s : UnitVectorChoice B) : Prop :=
  ((ordinaryCochains F₂ F₂ (TopCat.of X)).d 1 ((ComplexShape.up ℤ).next 1)).hom (cochain B s) = 0

/-- Quotient the discrepancy cocycle in ordinary singular cohomology.
The cocycle theorem shows the first branch applies to every choice. -/
def classFromChoice (B : SignBundle X P) (s : UnitVectorChoice B) :
    Absolute F₂ (TopCat.of X) 1 := by
  classical
  exact if h : IsCocycle B s then
    cycleClass F₂ (ordinaryCochains F₂ F₂ (TopCat.of X)) 1
      ⟨cochain B s, by exact LinearMap.mem_ker.mpr h⟩
  else 0

/-- The first Stiefel–Whitney class of a real line, in its unit-frame description. -/
def w1 (B : SignBundle X P) : Absolute F₂ (TopCat.of X) 1 :=
  classFromChoice B (chooseUnitVectors B)

abbrev discrepancyType := type_of% @discrepancy
abbrev discrepancyValue : discrepancyType := @discrepancy
abbrev w1Type := type_of% @w1
abbrev w1Value : w1Type := @w1

def DiscrepancyFormula : Prop :=
  ∀ {X P : Type u} [TopologicalSpace X] [TopologicalSpace P],
  ∀ (B : SignBundle X P), EdgeDiscrepancyFormula B (discrepancy B)

def Cocycle : Prop :=
  ∀ {X P : Type u} [TopologicalSpace X] [TopologicalSpace P],
  ∀ (B : SignBundle X P) (s : UnitVectorChoice B), IsCocycle B s

def ChoiceIndependent : Prop :=
  ∀ {X P : Type u} [TopologicalSpace X] [TopologicalSpace P],
  ∀ (B : SignBundle X P) (s : UnitVectorChoice B), classFromChoice B s = w1 B

/-- Equivariant maps over a base map include the map from the actual pulled-back
unit-frame bundle and all isomorphisms of unit-frame bundles. -/
def Natural : Prop :=
  ∀ {X Y P Q : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q],
  ∀ (f : C(Y, X)) (B : SignBundle X P) (A : SignBundle Y Q) (F : C(Q, P)),
    (∀ q, B.proj (F q) = f (A.proj q)) →
    (∀ q g, F (A.action.act q g) = B.action.act (F q) g) →
    w1 A = pullback F₂ (TopCat.ofHom f) 1 (w1 B)

def Trivial : Prop :=
  ∀ {X P : Type u} [TopologicalSpace X] [TopologicalSpace P],
  ∀ (B : SignBundle X P) (_ : PrincipalSection B), w1 B = 0

def VanishesOnOpen : Prop :=
  ∀ {X P : Type u} [TopologicalSpace X] [TopologicalSpace P],
  ∀ (B : SignBundle X P) (U : Set X) (_ : IsOpen U) (s : C(U, P)),
    (∀ x : U, B.proj (s x) = x.val) →
    pullback F₂ (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of U ⟶ TopCat.of X) 1 (w1 B) = 0

def Tensor : Prop :=
  ∀ {X : Type u} [TopologicalSpace X],
  ∀ {ι : Type v} {κ : Type w} (T : RealMetricLine X ι) (U : RealMetricLine X κ)
    (B : FramePrincipalType (liftTransitions T))
    (A : FramePrincipalType (liftTransitions U))
    (D : FramePrincipalType (liftTransitions (tensor T U))),
    FramePrincipalFormula (liftTransitions T) B →
    FramePrincipalFormula (liftTransitions U) A →
    FramePrincipalFormula (liftTransitions (tensor T U)) D →
    w1 D = w1 B + w1 A

def Dual : Prop :=
  ∀ {X : Type u} [TopologicalSpace X],
  ∀ {ι : Type v} (T : RealMetricLine X ι)
    (B : FramePrincipalType (liftTransitions T))
    (D : FramePrincipalType (liftTransitions (dual T))),
    FramePrincipalFormula (liftTransitions T) B →
    FramePrincipalFormula (liftTransitions (dual T)) D →
    w1 D = w1 B

/-- The actual singular one-simplex with a loop as its interval parametrization. -/
def loopSimplex (l : C(unitInterval, X)) : Simplex (TopCat.of X) 1 :=
  (simplexEquiv (TopCat.of X) 1).symm
    (l.comp ⟨Convexity.StdSimplex.homeomorphI, Convexity.StdSimplex.homeomorphI.continuous⟩)

def LoopEvaluation : Prop :=
  ∀ {X P : Type u} [TopologicalSpace X] [TopologicalSpace P],
  ∀ (B : SignBundle X P) (l : C(unitInterval, X)) (_hl : l 0 = l 1)
    (L : C(unitInterval, P)) (_ : B.proj ∘ L = l) (g : ULift.{u} Sign)
    (_ : L 1 = B.action.act (L 0) g),
    ∃ z : P202Specs.UniversalCoefficientsCohomology.Algebraic.cycles
        (ordinaryComplex F₂ F₂ (TopCat.of X)) 1,
      z.val = (ordinaryNonnegativeIso F₂ F₂ (TopCat.of X) 1).inv
        (Finsupp.single (loopSimplex l) 1) ∧
      eval F₂ (TopCat.of X) 1 (w1 B)
        (cycleClass F₂ (ordinaryComplex F₂ F₂ (TopCat.of X)) 1 z) = signBit g.down

end Specs.Geo0702.Spin.OrientationClass
