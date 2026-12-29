import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.WeakFunctions
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
open CategoryTheory TopologicalSpace Filter Topology
open scoped nonZeroDivisors
universe u
namespace FourVolumes.AN05.Endo
variable {X : TopCat.{u}} (A : ComplexSpace X) {U : Opens X}

abbrev atGerm (s : Scalars A.ring U) (x : U) : LocalAnalyticRing A x.val :=
  TopCat.Presheaf.germ A.ring.obj U x.val x.property s

/-- Étale description of a subsheaf of O on U. The spanning equality at every
nearby stalk also realizes every member by a local section. Relations between
sections of a subsheaf of O are precisely their relations in O. -/
def CoherentOn (P : ∀ x : U, LocalAnalyticRing A x.val → Prop) : Prop :=
  (∀ x : U, ∃ (V : Opens X) (i : V ≤ U), x.val ∈ V ∧
    ∃ (m : ℕ) (s : Fin m → Scalars A.ring V), ∀ y : V, ∀ a,
      P ⟨y.val,i y.property⟩ a ↔
        a ∈ Ideal.span (Set.range fun j => atGerm A (s j) y)) ∧
  ∀ (V : Opens X) (i : V ≤ U) (m : ℕ) (s : Fin m → Scalars A.ring V),
    (∀ j (y : V), P ⟨y.val,i y.property⟩ (atGerm A (s j) y)) →
    ∀ x ∈ V, ∃ (W : Opens X) (k : W ≤ V), x ∈ W ∧
      finiteRelationsOn (SheafOfModules.unit A.ring) s k

def Vanishing (h : Scalars A.ring U) (x : U) (a : LocalAnalyticRing A x.val) : Prop :=
  ∃ (V : Opens X) (i : V ≤ U) (hx : x.val ∈ V) (s : Scalars A.ring V),
    atGerm A s ⟨x.val,hx⟩ = a ∧
    ∀ y : V, VanishesAt A h ⟨y.val,i y.property⟩ → VanishesAt A s y

variable {R : Type u} [CommRing R]

def rootIdeal (b : R) := (Ideal.span {b}).radical

/-- The numerator ideal h End(I) in the common denominator presentation. -/
def Numerator (b a : R) : Prop :=
  ∀ s ∈ rootIdeal b, ∃ t ∈ rootIdeal b, a * s = b * t

abbrev embed := algebraMap R (FractionRing R)

def Preserves (I : Ideal R) (q : FractionRing R) : Prop :=
  ∀ s ∈ I, ∃ t ∈ I, q * embed s = embed t

def Acts (I : Ideal R) (q : FractionRing R) (f : Module.End R I) : Prop :=
  ∀ s : I, q * embed s.val = embed (f s).val

def StalkDescription (b : R) : Prop :=
  let I := rootIdeal b
  (∀ f : Module.End R I, ∃! q : FractionRing R, Acts I q f) ∧
  (∀ q : FractionRing R, Preserves I q ↔ ∃! f : Module.End R I, Acts I q f) ∧
  (∀ q : FractionRing R, Preserves I q ↔ ∃ a, Numerator b a ∧ q * embed b = embed a) ∧
  (∀ q : FractionRing R, Preserves I q → IsIntegral R q)

end FourVolumes.AN05.Endo
namespace FourVolumes.AN05.Expected
open Endo

def endomorphisms : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X), SpaceReduced A →
    ∀ (U : Opens X) (h : Scalars A.ring U), (∀ x : U, atGerm A h x ∈ (LocalAnalyticRing A x.val)⁰) →
    CoherentOn A (Vanishing A h) ∧
    (∀ (x : U) a, Vanishing A h x a ↔ a ∈ rootIdeal (atGerm A h x)) ∧
    CoherentOn A (fun x : U => Numerator (atGerm A h x)) ∧
    ∀ x : U, StalkDescription (atGerm A h x)

end FourVolumes.AN05.Expected
