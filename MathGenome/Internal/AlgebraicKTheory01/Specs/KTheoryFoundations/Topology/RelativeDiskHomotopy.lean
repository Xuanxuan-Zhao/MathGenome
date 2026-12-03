import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.PrismHomotopy

/-! Cubical relative homotopy classes computed with the based path fiber. -/

noncomputable section

open CategoryTheory Set
open scoped unitInterval Topology

universe u
namespace KTheoryFoundations.RelativeDiskHomotopySpec

open TopologyModelSpec P202Specs.PrismHomotopy

def pointedInclusion {P : SpacePair.{u}} (a : P.sub) : BasedMap a a.val :=
  ⟨P.inclusion.hom, rfl⟩

abbrev RelativeFiber {P : SpacePair.{u}} (a : P.sub) :=
  HomotopyFiber (pointedInclusion a).map a.val

abbrev relativeBasepoint {P : SpacePair.{u}} (a : P.sub) : RelativeFiber a :=
  fiberBasepoint (pointedInclusion a)

/-- The relative group in degree `n + 2`. -/
abbrev RelativePi (n : ℕ) {P : SpacePair.{u}} (a : P.sub) :=
  PiSucc n (relativeBasepoint a)

abbrev RelativeLoop (n : ℕ) {P : SpacePair.{u}} (a : P.sub) :=
  ↥(GenLoop (Fin (n + 1)) (RelativeFiber a) (relativeBasepoint a))

def prismPair (k : ℕ) : SpacePair.{u} where
  space := TopCat.of (ULift.{u} ((I^Fin k) × I))
  subspace := {z | z.down.1 ∈ Cube.boundary (Fin k) ∨ z.down.2 = 0 ∨ z.down.2 = 1}

def relativeDisk {n : ℕ} {P : SpacePair.{u}} {a : P.sub}
    (g : RelativeLoop n a) : prismPair.{u} (n + 1) ⟶ P where
  map := TopCat.ofHom
    ⟨fun z ↦ (g z.down.1).val.2 z.down.2, by
      have h : Continuous (fun z : (prismPair.{u} (n + 1)).space ↦
          (g z.down.1).val.2) :=
        continuous_snd.comp (continuous_subtype_val.comp
          (g.val.continuous.comp (continuous_fst.comp Homeomorph.ulift.continuous)))
      exact continuous_eval.comp (h.prodMk
        (continuous_snd.comp Homeomorph.ulift.continuous))⟩
  mapsTo := by
    intro z hz
    change z.down.1 ∈ Cube.boundary (Fin (n + 1)) ∨ z.down.2 = 0 ∨ z.down.2 = 1 at hz
    change (g z.down.1).val.2 z.down.2 ∈ P.subspace
    rcases hz with h | h | h
    · rw [GenLoop.boundary g _ h]
      exact a.property
    · rw [h, (g z.down.1).property.1]
      exact (g z.down.1).val.1.property
    · rw [h, (g z.down.1).property.2]
      exact a.property

/-- The normalized based class represented by a disk up to pair homotopy. -/
def Represents {n : ℕ} {P : SpacePair.{u}} {a : P.sub}
    (f : prismPair.{u} (n + 1) ⟶ P) (q : RelativePi n a) : Prop :=
  ∃ g : RelativeLoop n a, (Quotient.mk _ g : RelativePi n a) = q ∧
    Nonempty (PairHomotopy f (relativeDisk g))

def normalizedDiskClass : Prop :=
  ∀ {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub] (a : P.sub)
    (f : prismPair.{u} (n + 1) ⟶ P), ∃! q : RelativePi n a, Represents f q

open Classical
/-- Select a based class represented by the disk. Normalization supplies a
unique such class for simply connected subspaces. -/
def prismDiskClass {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub] (a : P.sub)
    (f : prismPair.{u} (n + 1) ⟶ P) : RelativePi n a :=
  if h : ∃ q : RelativePi n a, Represents f q then h.choose else 1

def prismDiskClass_spec : Prop :=
  ∀ {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub] (a : P.sub)
    (f : prismPair.{u} (n + 1) ⟶ P), Represents f (prismDiskClass a f)

def prismDiskClass_homotopy : Prop :=
  ∀ {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub] (a : P.sub)
    {f g : prismPair.{u} (n + 1) ⟶ P}, PairHomotopy f g →
      prismDiskClass a f = prismDiskClass a g

def prismDiskClass_relativeDisk : Prop :=
  ∀ {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub] (a : P.sub)
    (g : RelativeLoop n a), prismDiskClass a (relativeDisk g) = Quotient.mk _ g

def prismDiskClass_trivial : Prop :=
  ∀ {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub] (a : P.sub)
    (f : prismPair.{u} (n + 1) ⟶ P), (∀ z, f.map z ∈ P.subspace) →
      prismDiskClass a f = 1

def relativePi_mul_comm : Prop :=
  ∀ (n : ℕ) {P : SpacePair.{u}} [SimplyConnectedSpace P.sub] (a : P.sub)
    (p q : RelativePi n a), p * q = q * p

/-- Affine parametrization of either half of the interval. -/
def halfInterval (right : Bool) (t : I) : I :=
  ⟨((t : ℝ) + if right then 1 else 0) / 2, by
    have ht₀ := t.property.1
    have ht₁ := t.property.2
    cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith⟩

def halfPrism {k : ℕ} (i : Fin k) (right : Bool) (z : (prismPair.{u} k).space) :
    (prismPair.{u} k).space :=
  ULift.up (Function.update z.down.1 i (halfInterval right (z.down.1 i)), z.down.2)

/-- A disk obtained by inserting one of the affine half-prism charts. -/
def HalfRestriction {k : ℕ} {P : SpacePair.{u}}
    (f : prismPair.{u} k ⟶ P) (i : Fin k) (right : Bool)
    (g : prismPair.{u} k ⟶ P) : Prop :=
  ∀ z, g.map z = f.map (halfPrism i right z)

def prismDiskClass_cut : Prop :=
  ∀ {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub] (a : P.sub)
    (f : prismPair.{u} (n + 1) ⟶ P) (i : Fin (n + 1)),
    (∀ z : (prismPair.{u} (n + 1)).space, (z.down.1 i : ℝ) = 1 / 2 → f.map z ∈ P.subspace) →
    ∃ l r : prismPair.{u} (n + 1) ⟶ P,
      HalfRestriction f i false l ∧ HalfRestriction f i true r ∧
      prismDiskClass a f = prismDiskClass a r * prismDiskClass a l

def reflectedPrism {k : ℕ} (i : Fin k) (z : (prismPair.{u} k).space) :
    (prismPair.{u} k).space :=
  ULift.up (Function.update z.down.1 i (unitInterval.symm (z.down.1 i)), z.down.2)

def prismDiskClass_reflection : Prop :=
  ∀ {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub] (a : P.sub)
    (f : prismPair.{u} (n + 1) ⟶ P) (i : Fin (n + 1)),
    ∃ g : prismPair.{u} (n + 1) ⟶ P,
      (∀ z, g.map z = f.map (reflectedPrism i z)) ∧
      prismDiskClass a g = (prismDiskClass a f)⁻¹

def prismPairType := type_of% (@prismPair)
def RelativePiType := type_of% (@RelativePi)
def RelativeLoopType := type_of% (@RelativeLoop)
def relativeDiskType := type_of% (@relativeDisk)
def RepresentsType := type_of% (@Represents)
def prismDiskClassType := type_of% (@prismDiskClass)

end KTheoryFoundations.RelativeDiskHomotopySpec
