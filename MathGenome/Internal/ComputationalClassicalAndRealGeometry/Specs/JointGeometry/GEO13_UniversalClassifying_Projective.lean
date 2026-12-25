import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_UniversalClassifying
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RPInfinite

namespace Specs.JointGeometry.GEO13_UniversalClassifying_Projective

open _root_.JointGeometry.UniversalBundle (BO ofStage coordinateInclusion)
open _root_.JointGeometry.UniversalClassifying
  (FiniteFrames Frames includeFrame finiteSpan span Orthogonal act OrderedFlags)
open _root_.JointGeometry.RPInfinite.Specs
  (Sphere Projective sphereStage antipode projection stage)
open P202Specs.SpheresDisks (sphere)
open P202Specs.RealProjectiveHomology (quotientMap)
open P202Specs.RealProjectiveRing (standardSphereInclusion)

/-- The map on lines is covered by the one-column frame map. Both maps
respect the given inclusions, starting with S⁰ in one ambient coordinate. -/
def IsRankOneComparison (e : Projective ≃ₜ BO 1) : Prop :=
  ∃ (col : ∀ m : ℕ, sphere m → FiniteFrames 1 (m + 1)) (F : Sphere ≃ₜ Frames 1),
    (∀ (m : ℕ) (v : sphere m),
      let A := col m v
      let w := standardSphereInclusion m (m + 1) (Nat.le_succ m) v
      (∀ i, A.val i 0 = v.val i) ∧
      (∀ i j, (finiteSpan A).val i j = v.val i * v.val j) ∧
      col (m + 1) w = includeFrame 1 (m + 1) A ∧
      finiteSpan (col (m + 1) w) = coordinateInclusion 1 (m + 1) (finiteSpan A) ∧
      F (sphereStage m v) = ofStage (includeFrame 1) (m + 1) A ∧
      e (stage m (quotientMap m v)) =
        ofStage (coordinateInclusion 1) (m + 1) (finiteSpan A)) ∧
    (∀ x, F (antipode x) = act (F x) (-1 : Orthogonal 1)) ∧
    (∀ x y, span 1 (F x) = span 1 (F y) ↔ x = y ∨ x = antipode y) ∧
    ∀ x, e (projection x) = span 1 (F x)

/-- The homeomorphism and its compatibility with the two quotient maps
are conclusions on the fixed infinite spaces. -/
def rankOneProjectiveComparisonType : Prop :=
  ∃ e : Projective ≃ₜ BO 1, IsRankOneComparison e

/-- One comparison works for all ranks. In each coordinate the forward
map classifies the specified ordered line, including the empty flag at rank zero. -/
def projectiveFlagComparisonType : Prop :=
  ∃ e : Projective ≃ₜ BO 1, IsRankOneComparison e ∧
    ∀ n : ℕ, ∃ h : ContinuousMap.HomotopyEquiv (OrderedFlags n) (Fin n → Projective),
      ∀ L i, h.toFun L i = e.symm (L.val i)

end Specs.JointGeometry.GEO13_UniversalClassifying_Projective
