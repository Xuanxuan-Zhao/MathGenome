import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Base
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.UniversalDeck
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.CoveringStructure

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.UniversalCover

open Set
open _root_.Geo0701.Specs.UniversalDeck (Total projection distinguished)
open _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.CoveringData
open _root_.SmoothManifolds.BoundaryData (intrinsicBoundary)
open _root_.Geo0702

universe u

/-- The universal cover with its original path-class topology and the canonical
maximal smooth atlas. Hausdorffness and second countability are fields of the
lifted manifold. -/
def SmoothCover : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (b : M),
    SimplyConnectedSpace (Total b) ∧
    Function.Surjective (projection b) ∧
    (∀ y : M, (projection b ⁻¹' {y}).Countable) ∧
    ∃ T : SmoothManifold n .euclidean (Total b),
      IsSmoothCovering T S (projection b) ∧
      T.smoothStructure.val =
        maximalExtension (⊤ : ℕ∞) (liftedAtlas S.smoothStructure.val (projection b)) ∧
      intrinsicBoundary T = ∅

/-- Every continuous lift of a piecewise smooth path has the required one-sided
smooth extensions on the same pieces. The interval can be a singleton. -/
def LiftRegularity : Prop :=
  ∀ {n : ℕ} {M E : Type u} [TopologicalSpace M] [TopologicalSpace E]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean E}
    {p : E → M}, IsSmoothCovering T S p →
    ∀ {a d : ℝ} (γ : PiecewiseSmoothPath S a d) (L : Icc a d → E),
      Continuous L → (∀ t, p (L t) = γ t) →
      _root_.SmoothManifolds.PathIntegrationData.PiecewiseSmoothOn T
        (IccExtend γ.ordered L) a d

/-- An arbitrary marked preimage determines a unique piecewise smooth lift. -/
def LiftPath : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {b : M} {T : SmoothManifold n .euclidean (Total b)},
    IsSmoothCovering T S (projection b) →
    ∀ {a d : ℝ} (γ : PiecewiseSmoothPath S a d) (e : Total b),
      projection b e = γ.start →
      ∃! L : PiecewiseSmoothPath T a d,
        (∀ t, projection b (L t) = γ t) ∧ L.start = e

/-- A lift from the constant-path class returns to that class exactly when the
base loop is null-homotopic relative to its base point. -/
def LoopCloses : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (b : M) {a d : ℝ}
    (γ : BasedLoop S a d b) (L : C(Icc a d, Total b)),
    (∀ t, projection b (L t) = γ.val t) →
    L ⟨a, left_mem_Icc.mpr γ.val.ordered⟩ = (distinguished b).val →
    (L ⟨d, right_mem_Icc.mpr γ.val.ordered⟩ = (distinguished b).val ↔ γ.NullHomotopic)

end Specs.Geo0702.Holonomy.UniversalCover
