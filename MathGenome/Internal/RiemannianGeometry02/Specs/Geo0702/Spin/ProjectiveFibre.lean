import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Projectivization
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.OrientationClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.RealProjectiveRing

noncomputable section

namespace Specs.Geo0702.Spin.ProjectiveFibre

open Bundle
open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.Lines (dual liftTransitions frameCore FramePrincipalType
  FramePrincipalFormula)
open Specs.Geo0702.Spin.OrientationClass (w1)
open P202Specs.CupProduct (CohomologyRing NaturalCohomologyRing Cochain H hPullback)
open P202Specs.RealProjectiveRing (cupPower)
open P202Specs.RealProjectiveHomology (projective)

universe u v w t

abbrev F₂ := ZMod 2

/-- The power in each degree at most the projective dimension is a basis of
that singular cohomology module, and every higher degree vanishes. -/
def HasPowerBasis {X : TopCat.{u}} (C : CohomologyRing F₂ X) (x : H F₂ X 1)
    (m : ℕ) : Prop :=
  (∀ j ≤ m, Function.Bijective (fun a : F₂ => a • cupPower C x j)) ∧
  (∀ j > m, ∀ a : H F₂ X j, a = 0)

/-- On the standard antipodal quotient a nonzero degree-one class, when the
dimension is positive, gives the basis of actual cup powers. -/
def StandardPowerBasis : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,0} F₂) (m : ℕ) (x : H F₂ (projective m) 1),
    (0 < m → x ≠ 0) → HasPowerBasis (μ.ring (projective m)) x m

variable {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]

abbrev Fibre (B : MetricBundle m ι E) (y : Y) := {l : B.Space // B.projection l = y}

def fibreInclusion (B : MetricBundle m ι E) (y : Y) :
    TopCat.of (Fibre B y) ⟶ TopCat.of B.Space :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The restriction of the orientation class of the tautological dual, using
its dual unit transitions in the actual unit frames. -/
def fibreClass (B : MetricBundle m ι E) {κ : Type (max u v w)}
    (T : B.TautologicalPresentation κ)
    (D : FramePrincipalType (liftTransitions (dual T.transitions))) (y : Y) :
    H F₂ (TopCat.of (Fibre B y)) 1 :=
  hPullback F₂ (fibreInclusion B y) 1 (w1 D)

/-- The fibre calculation in the original cohomology of each fibre. -/
def FibrePowerBasis : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m ι E) {κ : Type (max u v w)}
    (T : B.TautologicalPresentation κ)
    (D : FramePrincipalType (liftTransitions (dual T.transitions))),
    FramePrincipalFormula (liftTransitions (dual T.transitions)) D →
    ∀ (y : Y) (μ : NaturalCohomologyRing.{0,max u w} F₂),
      HasPowerBasis (μ.ring (TopCat.of (Fibre B y))) (fibreClass B T D y) m

end Specs.Geo0702.Spin.ProjectiveFibre
