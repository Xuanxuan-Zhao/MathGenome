import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCycleGroups

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

namespace SchemeFoundations.CartierCycleLocalitySpecs

open ChowCycleSpecs

noncomputable section

variable {U X : Scheme.{u}}

/-- Restriction retains exactly the coefficients indexed by points of the open subscheme. -/
def openRestrictCycle (f : U ⟶ X) [IsOpenImmersion f] (r : ℤ) :
    Cycles X r →+ Cycles U r where
  toFun c := (c.embDomain ⟨Subtype.val, Subtype.val_injective⟩).comapDomain
    (fun x ↦ f x.1) (f.isOpenEmbedding.injective.comp Subtype.val_injective).injOn
  map_zero' := by ext x; simp
  map_add' c d := by
    ext x
    simp only [Finsupp.comapDomain_apply, Finsupp.add_apply, Finsupp.embDomain_add]

def openRestrictCycleType :=
  ∀ {U X : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f] (r : ℤ),
    Cycles X r →+ Cycles U r

def OpenImmersionPointDim : Prop :=
  ∀ {k : Type u} [Field k] {U X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : U ⟶ X) [IsOpenImmersion f] (x : U),
    pointDim (f x) = pointDim x

def OpenRestrictCycleApply : Prop :=
  ∀ {U X : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f] {r : ℤ}
    (c : Cycles X r) (x : CyclePoint U r) (hx : HasDimension (pointDim (f x.1)) r),
    openRestrictCycle f r c x = c ⟨f x.1, hx⟩

def OpenImmersionStalkLength : Prop :=
  ∀ {U X : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f] (F : X.Modules) (x : U),
    Module.length (U.presheaf.stalk x) (ModuleStalk (F.restrict f) x) =
      Module.length (X.presheaf.stalk (f x)) (ModuleStalk F (f x))

def OpenRestrictModuleCycle : Prop :=
  ∀ {k : Type u} [Field k] {U X : Scheme.{u}} [IsNoetherian X] [IsNoetherian U]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : U ⟶ X) [IsOpenImmersion f] (r : ℤ) (F : X.Modules), IsCoherent F →
    openRestrictCycle f r (moduleCycle r F) = moduleCycle r (F.restrict f)

def OpenRestrictClosedCycle : Prop :=
  ∀ {k : Type u} [Field k] {U X Z W : Scheme.{u}} [IsNoetherian X] [IsNoetherian U]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : U ⟶ X) [IsOpenImmersion f] (i : Z ⟶ X) [IsClosedImmersion i]
    (j : W ⟶ U) [IsClosedImmersion j] (g : W ⟶ Z)
    (_ : IsPullback j g f i) (r : ℤ),
    openRestrictCycle f r (closedCycle r i) = closedCycle r j

def OpenRestrictClosedCycleComap : Prop :=
  ∀ {k : Type u} [Field k] {U X : Scheme.{u}} [IsNoetherian X] [IsNoetherian U]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : U ⟶ X) [IsOpenImmersion f] (I : X.IdealSheafData) (r : ℤ),
    openRestrictCycle f r (closedCycle r I.subschemeι) =
      closedCycle r (I.comap f).subschemeι

/-- The cut is the cycle of the intersection with each reduced integral generator. -/
def ambientCut [IsNoetherian X] (I : X.IdealSheafData) (r : ℤ) :
    Cycles X r →+ Cycles X (r - 1) :=
  Finsupp.liftAddHom fun y ↦ zmultiplesHom _
    (closedCycle (r - 1) (I ⊔ reducedClosureIdeal y.1).subschemeι)

def OpenRestrictReducedClosure : Prop :=
  ∀ {U X : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f] (x : U),
    f ⁻¹' closure ({f x} : Set X) = closure ({x} : Set U) ∧
      (reducedClosureIdeal (f x)).comap f = reducedClosureIdeal x

def OpenRestrictReducedClosureOutside : Prop :=
  ∀ {U X : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f]
    (y : X), y ∉ Set.range f →
    f ⁻¹' closure ({y} : Set X) = ∅ ∧ (reducedClosureIdeal y).comap f = ⊤

def OpenRestrictCartierCut : Prop :=
  ∀ {k : Type u} [Field k] {U X : Scheme.{u}} [IsNoetherian X] [IsNoetherian U]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : U ⟶ X) [IsOpenImmersion f] (I : X.IdealSheafData) (r : ℤ),
    (openRestrictCycle f (r - 1)).comp (ambientCut I r) =
      (ambientCut (I.comap f) r).comp (openRestrictCycle f r)

def PointDimStep : Prop :=
  ∀ {X : Scheme.{u}} {x y : X}, y ⤳ x → x ≠ y → pointDim x + 1 ≤ pointDim y

def TopSupportGeneric : Prop :=
  ∀ {X : Scheme.{u}} {s : Set X} (_hs : IsClosed s) {x : X} (_hx : x ∈ s)
    {r : ℤ}, topologicalKrullDim s ≤ dimBound r →
    HasDimension (pointDim x) r → x ∈ genericPointsIn s

/-- The strict generalizations in the support that can contribute to a cut. -/
def TopSupportGeneralizations : Prop :=
  ∀ {X : Scheme.{u}} [IsNoetherian X] {s : Set X} (_hs : IsClosed s) {x : X}
    {r : ℤ}, topologicalKrullDim s ≤ dimBound r →
    HasDimension (pointDim x) (r - 1) →
    let t := {y ∈ s | y ⤳ x ∧ y ≠ x}
    t.Finite ∧ (∀ y ∈ t, y ∈ genericPointsIn s ∧ HasDimension (pointDim y) r) ∧
      t.Pairwise (fun y z ↦ ¬ y ⤳ z)

end

end SchemeFoundations.CartierCycleLocalitySpecs
