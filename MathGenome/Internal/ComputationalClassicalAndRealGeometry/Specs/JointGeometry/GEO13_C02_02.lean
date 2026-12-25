import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Topology.Inseparable

namespace Specs.JointGeometry.GEO13

universe u v

def RealSpectrumType := ∀ (A : Type u) [CommRing A], Type u

/-- The points are the prime cones of a commutative ring. -/
def RealSpectrum (A : Type u) [CommRing A] :=
  {P : Set A // IsPrimeCone P}

namespace RealSpectrum

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B]

def HarrisonOpenType := ∀ {A : Type u} [CommRing A], A → Set (RealSpectrum A)

/-- The Harrison subbasic open on which an element is strictly positive. -/
def harrisonOpen (a : A) : Set (RealSpectrum A) :=
  {P | a ∈ P.val ∧ -a ∉ P.val}

def HarrisonTopologyType := ∀ (A : Type u) [CommRing A], TopologicalSpace (RealSpectrum A)

@[instance_reducible]
def harrisonTopology (A : Type u) [CommRing A] : TopologicalSpace (RealSpectrum A) :=
  TopologicalSpace.generateFrom (Set.range (harrisonOpen (A := A)))

attribute [local instance] harrisonTopology

set_option linter.checkUnivs false in
def ComapType :=
  ∀ {A : Type u} [CommRing A] {B : Type v} [CommRing B],
    (A →+* B) → RealSpectrum B → RealSpectrum A

/-- Inverse image of a prime cone along a unital ring homomorphism. -/
def comap (f : A →+* B) (P : RealSpectrum B) : RealSpectrum A :=
  ⟨f ⁻¹' P.val, by
    rcases P.property with ⟨⟨⟨sq, add, mul⟩, proper⟩, total, I, prime, support⟩
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, I.comap f, prime.comap f, ?_⟩
    · intro a
      simpa only [Set.mem_preimage, map_pow] using sq (f a)
    · intro a b ha hb
      simpa only [Set.mem_preimage, map_add] using add ha hb
    · intro a b ha hb
      simpa only [Set.mem_preimage, map_mul] using mul ha hb
    · simpa only [Set.mem_preimage, map_neg, map_one] using proper
    · intro a
      simpa only [Set.mem_preimage, map_neg] using total (f a)
    · ext a
      change f a ∈ (I : Set B) ↔ f a ∈ P.val ∧ f (-a) ∈ P.val
      rw [support, map_neg]
      rfl⟩

def mem_closure_singleton_iff : Prop :=
  ∀ {A : Type u} [CommRing A] (P Q : RealSpectrum A),
    Q ∈ closure ({P} : Set (RealSpectrum A)) ↔ P.val ⊆ Q.val

def eq_of_specialization_of_support_eq : Prop :=
  ∀ {A : Type u} [CommRing A] (P Q : RealSpectrum A),
    Q ∈ closure ({P} : Set (RealSpectrum A)) →
    coneSupport P.val = coneSupport Q.val → P = Q

def continuous_comap : Prop :=
  ∀ {A : Type u} [CommRing A] {B : Type v} [CommRing B] (f : A →+* B),
    Continuous (comap f)

end RealSpectrum
end Specs.JointGeometry.GEO13
