import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowFirstChernAction
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RepresentableProjectivePoints

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Specs.SchemeFoundations.ProjectiveLineDegreeAndTwists

open _root_.SchemeFoundations.LineBundleSpecs
open _root_.SchemeFoundations.DivisorSpecs
open _root_.SchemeFoundations.ChowCycleSpecs (cutCycle degree)
open RelativeProjectiveSpace (projectiveSpace StandardCharts)
open ChowFirstChernAction (RationalSection IsSectionDivisor IsDivisorCycle)
open DerivedSchemeSections (baseCohomologyValue)
open RepresentableProjectivePoints (Tuple HasChartCoordinates)

/-- The Picard degree on a projective line over an algebraically closed field,
computed from the zero-cycle of any nonzero rational section. -/
def projectiveLineDegreeType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}}
    [IsIntegral C] [IsNoetherian C] (p : C ⟶ Spec (.of k)),
    topologicalKrullDim C = 1 →
    Nonempty (Over.mk p ≅ projectiveSpace (Spec (.of k)) 1) →
    ∃ G : CommGroup (Pic C),
      letI : CommGroup (Pic C) := G
      (∀ (h : IsLineBundle (unit C)), (1 : Pic C) = picClass ⟨unit C, h⟩) ∧
      (∀ (L M : LineBundle C) (h : IsLineBundle (tensor L.val M.val)),
        picClass L * picClass M = picClass ⟨tensor L.val M.val, h⟩) ∧
      ∃ d : Additive (Pic C) →+ ℤ,
        (∀ (L : LineBundle C) (s : RationalSection L.val)
          (D : CartierDiv C) (W : WeilDiv C),
          IsSectionDivisor s D → IsDivisorCycle D W →
          d (Additive.ofMul (picClass L)) = degree p (cutCycle 0 W.val)) ∧
        (∀ L : LineBundle C, d (Additive.ofMul (picClass L)) = 0 →
          Nonempty (L.val ≅ unit C)) ∧
        (∀ L : LineBundle C, 0 ≤ d (Additive.ofMul (picClass L)) →
          IsZero ((baseCohomologyValue p ⊤ 1).obj L.val)) ∧
        (∀ (n : ℕ) (charts : StandardCharts (Spec (.of k)) n) (q : Tuple C n)
          (f : Over.mk p ⟶ projectiveSpace (Spec (.of k)) n),
          IsClosedImmersion f.left → HasChartCoordinates charts q f →
          0 < d (Additive.ofMul (picClass q.line)))

end Specs.SchemeFoundations.ProjectiveLineDegreeAndTwists
