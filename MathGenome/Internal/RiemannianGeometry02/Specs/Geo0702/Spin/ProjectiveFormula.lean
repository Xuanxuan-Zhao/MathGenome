import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ProjectiveFibre
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CoverComparison
import Mathlib.Topology.Connected.LocallyPathConnected

noncomputable section

open CategoryTheory Bundle TopologicalSpace
open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.Lines (dual liftTransitions FramePrincipalType FramePrincipalFormula)
open Specs.Geo0702.Spin.OrientationClass (w1)
open P202Specs.CupProduct (H hPullback NaturalCohomologyRing)
open P202Specs.RealProjectiveRing (cupPower)
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.Augmentation.Spec (GoodCover)

namespace Specs.Geo0702.Spin.ProjectiveFormula

universe u v z

abbrev F₂ := ZMod 2

variable {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type u}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]

/-- The projection of the antipodal quotient of the unit bundle. -/
def projection (B : MetricBundle m ι E) :
    TopCat.of B.Space ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨B.projection, by
    apply (isQuotientMap_quotient_mk' (s := B.antipodalSetoid)).continuous_iff.mpr
    have hp : Continuous (TotalSpace.proj (F := Euclidean (m + 1)) (E := E)) := by
      rw [continuous_iff_continuousAt]
      intro x
      obtain ⟨i, hi⟩ := B.covers x.proj
      exact (B.chart i).continuousAt_proj ((B.chart i).mem_source.mpr hi)
    exact hp.comp (show Continuous (fun v : B.UnitVectors => v.val) from continuous_subtype_val)⟩

/-- One coefficient in the finite sum, including vanishing negative degrees. -/
abbrev Coefficient (Y : TopCat.{u}) (k j : ℕ) :=
  Geo0702.Cohomology.Spec.Absolute F₂ Y ((k : ℤ) - j)

def term {X Y : TopCat.{u}} (f : X ⟶ Y) (μ : NaturalCohomologyRing.{0,u} F₂)
    (x : H F₂ X 1) (k j : ℕ) (a : Coefficient Y k j) : H F₂ X k :=
  if h : j ≤ k then
    let a' : H F₂ Y (k-j) :=
      cast (congrArg (fun d : ℤ => (Geo0702.Cohomology.Spec.Absolute F₂ Y d : Type u))
        (by omega)) a
    cast (congrArg (H F₂ X) (Nat.sub_add_cancel h))
      ((μ.ring X).product (k-j) j (hPullback F₂ f (k-j) a') (cupPower (μ.ring X) x j))
  else 0

/-- A finite product of cohomology modules represents their finite direct sum. -/
def formula {X Y : TopCat.{u}} (f : X ⟶ Y) (μ : NaturalCohomologyRing.{0,u} F₂)
    (x : H F₂ X 1) (r k : ℕ)
    (a : ∀ j : Fin r, Coefficient Y k j.val) : H F₂ X k :=
  ∑ j : Fin r, term f μ x k j.val (a j)

/-- Projective bundle formula with the orientation class of the actual tautological dual. -/
def ProjectiveBundleFormula : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    {ι : Type v} {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m ι E) {κ : Type (max u v)}
    (T : B.TautologicalPresentation κ)
    (D : FramePrincipalType (liftTransitions (dual T.transitions))),
    FramePrincipalFormula (liftTransitions (dual T.transitions)) D →
    ∀ {α : Type z} [LinearOrder α] (U : OpenCover (TopCat.of Y) α), GoodCover U →
    ∀ (μ : NaturalCohomologyRing.{0,u} F₂) (k : ℕ),
      Function.Bijective (formula (projection B) μ (w1 D) (m + 1) k)

/-- Faithfulness of projective pullback on each degree of ordinary cohomology. -/
def ProjectionInjective : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    {ι : Type v} {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m ι E),
    ∀ {α : Type z} [LinearOrder α] (U : OpenCover (TopCat.of Y) α), GoodCover U →
    ∀ k : ℕ, Function.Injective (hPullback F₂ (projection B) k)

end Specs.Geo0702.Spin.ProjectiveFormula
