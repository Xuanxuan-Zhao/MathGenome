import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.RingPlusModel
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.FreeStabilization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.CoverHomologyComparison

/-! The comparison from the actual ring plus space to the zero component of
the projective stabilization in C07. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open P202Specs.Topology

namespace KTheoryFoundations.StabilizationPlusComparisonSpec

open PlusCellModelSpec PlusExtensionSpec GroupClassifyingSpec TopologyModelSpec
open FreeStabilizationSpec CoverHomologyComparisonSpec

universe u

/-- The target of the comparison, with the topology of the zero component
of the realized stabilization category. -/
abbrev ZeroSpace (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)] :
    TopCat.{u} := TopCat.of (ZeroComponent R)

/-- The forward map extends the given free-stage map. Its effect on the
fundamental group is the elementary quotient via the chosen plus pair. -/
def Compares {R : Type u} [Ring R] [HasFiniteBiproducts (Projectives R)]
    (M : PlusPair R) (d : Comparison R)
    (F : BasedMap M.point (zeroPoint R)) : Prop :=
  letI := M.normal
  F.map.comp M.incl = d.map.map ∧
  (∃ e : Q R ≃* Pi1 (ZeroSpace R) (zeroPoint R),
    (∀ g : G R, d.map.induced (sourcePiOne M.piBG g) =
      e (QuotientGroup.mk' (P R) g)) ∧
    (∀ q : Q R, F.induced (M.piPlus q) = e q)) ∧
  (∀ n : ℤ, IsIso ((integralHomology n).map (TopCat.ofHom F.map))) ∧
  TrivialUniversalDeckAction M.point ∧ TrivialUniversalDeckAction (X := ZeroSpace R) (zeroPoint R) ∧
  HasHomotopyInverse F.map

/-- A family of comparisons for the given plus pairs and free-stage maps. -/
def HasNaturalComparison
    (M : ∀ (R : Type u) [Ring R], PlusPair R)
    (d : ∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)], Comparison R) : Prop :=
    ∃ (F : ∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)],
          BasedMap (M R).point (zeroPoint R))
      (plusMap : ∀ {R S : Type u} [Ring R] [Ring S], (R →+* S) →
        BasedMap (M R).point (M S).point),
      (∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)],
        Compares (M R) (d R) (F R)) ∧
      (∀ {R S : Type u} [Ring R] [Ring S] (f : R →+* S),
        (plusMap f).map.comp (M R).incl = (M S).incl.comp (classifyingRingMap f)) ∧
      (∀ (R : Type u) [Ring R],
        (plusMap (RingHom.id R)).map.HomotopicRel (ContinuousMap.id (M R).space)
          (range (M R).incl)) ∧
      (∀ {R S T : Type u} [Ring R] [Ring S] [Ring T]
        (f : R →+* S) (g : S →+* T),
        (plusMap (g.comp f)).map.HomotopicRel ((plusMap g).map.comp (plusMap f).map)
          (range (M R).incl)) ∧
      ∀ {R S : Type u} [Ring R] [Ring S] [HasFiniteBiproducts (Projectives R)]
        [HasFiniteBiproducts (Projectives S)] (f : R →+* S),
        ∃ a : ScalarExtension R f,
          ((a.onZeroComponent.map.comp (d R).map.map).HomotopicRel
            ((d S).map.map.comp (classifyingRingMap f)) {stablePoint R}) ∧
          ((a.onZeroComponent.map.comp (F R).map).HomotopicRel
            ((F S).map.comp (plusMap f).map) {(M R).point})


/-- The actual free-stage comparison extends across the common plus model
and gives a homotopy equivalence that is natural up to based homotopy. -/
def stabilizationPlusComparison : Prop :=
  ∀ (M : ∀ (R : Type u) [Ring R], PlusPair R)
    (d : ∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)], Comparison R),
    (∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)], (d R).Homology) →
    (∀ {R S : Type u} [Ring R] [Ring S] [HasFiniteBiproducts (Projectives R)]
      [HasFiniteBiproducts (Projectives S)] (f : R →+* S), (d R).Natural R (d S) f) →
    HasNaturalComparison M d

/-- The comparison can be realized for every unital ring simultaneously,
using the CW plus pairs and the maps through the free-stage telescopes. -/
def stabilizationPlusComparisonExists : Prop :=
  ∃ (M : ∀ (R : Type u) [Ring R], PlusPair R)
    (d : ∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)], Comparison R),
    (∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)], (d R).Homology) ∧
    HasNaturalComparison M d

end KTheoryFoundations.StabilizationPlusComparisonSpec
