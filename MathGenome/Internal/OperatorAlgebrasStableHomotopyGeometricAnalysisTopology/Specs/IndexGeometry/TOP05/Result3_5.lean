import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottInverse

noncomputable section
namespace IndexGeometry.TOP05.BottProductSpec
open Products BottSpec GluingSpec BundleKSpec
universe u
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Present the smash with the sphere in the second coordinate, by the factor swap. -/
def wedge (x : X) : ProductSpec.Pair.{u} where
  space := X × S2
  sub := {p : X × S2 | p.1 = x ∨ p.2 = OnePoint.infty}
  closed := by
    change IsClosed ({p : X × S2 | p.1 = x} ∪ {p | p.2 = OnePoint.infty})
    exact (isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_snd continuous_const)

abbrev red (x : X) := ↥(evaluation ℂ x).ker
abbrev smashK (x : X) := reduced ℂ (space (wedge x))

/-- The external product is characterized by its pullback to the product. -/
def reducedFormula (t : Binary.{u}) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y : Y)
    (p : K0 Y →+ K0 (Y × S2)) (r : K0 S2 →+ K0 (Y × S2))
    (q : BundleKSpec.Group ℂ (space (wedge y)) →+ K0 (Y × S2)),
    BundleGroup.Pulls ContinuousMap.fst p → BundleGroup.Pulls ContinuousMap.snd r →
    (∀ E, q (ofBundle E) = ofBundle (E.pullback (collapse (wedge y).sub (wedge y).closed))) →
    Function.Injective (fun a : smashK y => q a.val) ∧
    ∃ e : red y ≃+ smashK y, ∀ a, q (e a).val = t _ (p a.val) (r beta)

/-- Dual numbers in constant and linear coordinates, with the full product law. -/
def ringFormula (t : Binary.{u}) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (p : K0 Y →+ K0 (Y × S2)) (r : K0 S2 →+ K0 (Y × S2)),
    BundleGroup.Pulls ContinuousMap.fst p → BundleGroup.Pulls ContinuousMap.snd r →
    ∃ e : K0 Y × K0 Y ≃+ K0 (Y × S2),
      (∀ a b, e (a,b) = p a + t _ (p b) (r beta)) ∧
      e (Products.line Y,0) = Products.line (Y × S2) ∧
      e (0,Products.line Y) = r beta ∧
      ∀ a b c d, t _ (e (a,b)) (e (c,d)) =
        e (t Y a c,t Y a d + t Y b c)

def bottType : Prop :=
  ∀ t : Binary.{u}, TensorRing t →
    reducedFormula t ∧ ringFormula t ∧ (reducedFormula t ↔ ringFormula t)
end IndexGeometry.TOP05.BottProductSpec
