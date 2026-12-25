import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SpaceCofibers

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.CohomologyPairs P202Specs.GoodPairQuotient
open HomologicalComplex

universe u r

namespace JointGeometry.SpaceCofibers.Specs.Foundations

abbrev reducedPairCohomologyMap (R : Type r) [CommRing R] {P Q : Pair.{u}}
    (f : P ⟶ Q) (k : ℤ) :=
  (JointGeometry.Homology.Specs.reducedRelativeCohomologyFunctor R k).map f.op

def reducedPairProjection (R : Type r) [CommRing R] (P : Pair.{u}) (k : ℤ) :
    JointGeometry.Homology.Specs.reducedHCR R P k ⟶
      JointGeometry.Homology.Specs.reducedHC R P.space k :=
  homologyMap ((dualComplexFunctor R R (ComplexShape.down ℤ)).map
    (projection (reducedFunctor R R) P).op) k

def quotientMapOfPair {P Q : Pair.{u}} (f : P ⟶ Q) :
    quotientSpace P ⟶ quotientSpace Q :=
  TopCat.ofHom ⟨Quotient.lift (quotientProjection Q ∘ f.map) (by
    intro x y h
    rcases h with h | ⟨hx,hy⟩
    · rw [h]
    · exact Quotient.sound (Or.inr ⟨f.mapsTo hx, f.mapsTo hy⟩)),
    continuous_quot_lift _ ((quotientProjection Q).hom.continuous.comp f.map.hom.continuous)⟩

def quotientPairMapOfPair {P Q : Pair.{u}} (f : P ⟶ Q) :
    quotientPair P ⟶ quotientPair Q :=
  ⟨quotientMapOfPair f, by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨f.map x, f.mapsTo hx, rfl⟩⟩

namespace Expected

def reducedPairCohomologyMap_type :=
  ∀ (R : Type r) [CommRing R] {P Q : Pair.{u}}, (P ⟶ Q) → ∀ k : ℤ,
    JointGeometry.Homology.Specs.reducedHCR R Q k ⟶
      JointGeometry.Homology.Specs.reducedHCR R P k
def reducedPairProjection_type :=
  ∀ (R : Type r) [CommRing R] (P : Pair.{u}) (k : ℤ),
    JointGeometry.Homology.Specs.reducedHCR R P k ⟶
      JointGeometry.Homology.Specs.reducedHC R P.space k
def quotientMapOfPair_type :=
  ∀ {P Q : Pair.{u}}, (P ⟶ Q) → (quotientSpace P ⟶ quotientSpace Q)
def quotientPairMapOfPair_type :=
  ∀ {P Q : Pair.{u}}, (P ⟶ Q) → (quotientPair P ⟶ quotientPair Q)

def reducedCochainSequence_shortExact : Prop :=
  ∀ (R : Type r) [CommRing R] (P : Pair.{u}),
    (reducedPairSequence R P).ShortExact

set_option maxHeartbeats 600000 in
/-- A single comparison family is compatible with the canonical relative
quotient map and with pullback for every map of good pairs. -/
def reducedQuotientComparison_exists : Prop :=
  ∀ (R : Type r) [CommRing R],
    ∃ e : ∀ (D : Data.{u}) (k : ℤ),
        JointGeometry.Homology.Specs.reducedHC R (quotientSpace D.pair) k ≅
          JointGeometry.Homology.Specs.reducedHCR R D.pair k,
      (∀ (D : Data.{u}) (k : ℤ), reducedPairProjection R (quotientPair D.pair) k ≫ (e D k).hom =
        reducedPairCohomologyMap R (quotientPairMap D.pair) k) ∧
      ∀ (D E : Data.{u}) (f : D.pair ⟶ E.pair) (k : ℤ),
        (JointGeometry.Homology.Specs.reducedCohomologyFunctor R k).map
            (quotientMapOfPair f).op ≫ (e D k).hom =
          (e E k).hom ≫ reducedPairCohomologyMap R f k

end Expected
end JointGeometry.SpaceCofibers.Specs.Foundations
