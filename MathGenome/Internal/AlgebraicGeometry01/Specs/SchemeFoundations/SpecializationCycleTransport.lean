import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AssociativityOfProperIntersections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.SpecializationCycleTransport

open _root_.SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open Specs.SchemeFoundations.AssociativityOfProperIntersections (cycleSupport)

noncomputable section

private theorem closedPointDim {X Y : Scheme.{u}} (j : X ⟶ Y) [IsClosedImmersion j]
    (x : X) : pointDim (j x) = pointDim x := by
  change topologicalKrullDim (closure ({j x} : Set Y)) =
    topologicalKrullDim (closure ({x} : Set X))
  rw [← Set.image_singleton, j.isClosedEmbedding.closure_image_eq]
  exact ((j.isClosedEmbedding.isEmbedding.homeomorphImage _).isHomeomorph.topologicalKrullDim_eq
    _).symm

/-- The map on dimension-graded cycle generators induced by a closed immersion. -/
def closedCyclePoint {X Y : Scheme.{u}} (j : X ⟶ Y) [IsClosedImmersion j] (d : ℤ) :
    CyclePoint X d ↪ CyclePoint Y d where
  toFun x := ⟨j x.1, (closedPointDim j x.1).symm ▸ x.2⟩
  inj' x y h := Subtype.ext (j.isClosedEmbedding.injective (congrArg Subtype.val h))

def pushClosedCycleType :=
  ∀ {X Y : Scheme.{u}} (j : X ⟶ Y) [IsClosedImmersion j] (d : ℤ),
    Cycles X d →+ Cycles Y d

/-- Extend a graded cycle by zero along the injective map of points. -/
def pushClosedCycle : pushClosedCycleType.{u} :=
  fun j _ d ↦ Finsupp.mapDomain.addMonoidHom (closedCyclePoint j d)

def pushClosedCycleInjectiveType : Prop :=
  ∀ {X Y : Scheme.{u}} (j : X ⟶ Y) [IsClosedImmersion j] (d : ℤ),
    Function.Injective (pushClosedCycle j d)

def closedProductEqIntersectionType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P U V : Scheme.{u}}
    [IsIntegral P] [IsNoetherian P] (p : P ⟶ Spec (.of k))
    [Smooth p] [QuasiCompact p] [IsSeparated p]
    (n : ℕ), topologicalKrullDim P = (n : WithBot ℕ∞) →
    ∀ (r s : ℤ) (i : U ⟶ P) [IsClosedImmersion i] (j : V ⟶ P) [IsClosedImmersion j],
    topologicalKrullDim ↥(Set.range i) ≤ dimBound r →
    topologicalKrullDim ↥(Set.range j) ≤ dimBound s →
    topologicalKrullDim (IntersectionSupport i j) ≤ dimBound (r + s - n) →
    cycleProduct n (closedCycle r i) (closedCycle s j) = intersectionCycle (r + s - n) i j

def cycleSupportClosedCycleSubsetType : Prop :=
  ∀ {Z X : Scheme.{u}} [IsNoetherian X] (d : ℤ) (i : Z ⟶ X) [IsClosedImmersion i],
    cycleSupport (closedCycle d i) ⊆ Set.range i

def closedCycleCompType : Prop :=
  ∀ {Z X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (d : ℤ) (i : Z ⟶ X) [IsClosedImmersion i] (j : X ⟶ Y) [IsClosedImmersion j],
    topologicalKrullDim ↥(Set.range i) ≤ dimBound d →
    pushClosedCycle j d (closedCycle d i) = closedCycle d (i ≫ j)

def closedCycleIsoType : Prop :=
  ∀ {Z Z' X : Scheme.{u}} [IsNoetherian X]
    (d : ℤ) (i : Z ⟶ X) [IsClosedImmersion i] (i' : Z' ⟶ X) [IsClosedImmersion i']
    (e : Z ≅ Z'), e.hom ≫ i' = i → closedCycle d i = closedCycle d i'

def pointDimOpenImmersionType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p]
    (j : X ⟶ Y) [IsOpenImmersion j] (x : X), pointDim (j x) = pointDim x

def pushOpenCycleType :=
  ∀ {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (d : ℤ),
    Cycles X d →+ Cycles Y d

/-- Extend by closure and keep the coefficients in dimension d.
The dimension comparison ensures every generator is retained over a field in finite type. -/
def pushOpenCycle : pushOpenCycleType.{u} := fun j _ d ↦
  (Finsupp.comapDomain.addMonoidHom
    (f := (Subtype.val : CyclePoint _ d → _)) Subtype.val_injective).comp
    (Finsupp.mapDomain.addMonoidHom fun x : CyclePoint _ d ↦ j x.1)

def pushOpenCycleSingleType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p]
    (j : X ⟶ Y) [IsOpenImmersion j] (d : ℤ) (x : CyclePoint X d) (m : ℤ),
    ∃ y : CyclePoint Y d, y.1 = j x.1 ∧
      pushOpenCycle j d (Finsupp.single x m) = Finsupp.single y m

/-- Restriction of the reduced closure of an open point is its reduced closure in the open.
Both maps of the square are specified by their maps to the two ambient schemes. -/
def reducedClosureBaseChangeType : Prop :=
  ∀ {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (x : X),
    ∃ e : reducedClosure x ≅ pullback j (reducedClosureι (j x)),
      e.hom ≫ pullback.fst j (reducedClosureι (j x)) = reducedClosureι x ∧
      e.hom ≫ pullback.snd j (reducedClosureι (j x)) ≫ reducedClosureι (j x) =
        reducedClosureι x ≫ j

end
end Specs.SchemeFoundations.SpecializationCycleTransport
