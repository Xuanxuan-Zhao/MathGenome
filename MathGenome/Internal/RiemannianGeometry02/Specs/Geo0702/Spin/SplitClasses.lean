import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.StiefelWhitney

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Spin.SplitClasses

open CategoryTheory Bundle TopologicalSpace
open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.Lines (RealMetricLine liftTransitions FramePrincipalType FramePrincipalFormula)
open Specs.Geo0702.Spin.OrientationClass (w1)
open Specs.Geo0702.Spin.StiefelWhitney (w)
open Specs.Geo0702.Spin.ProjectiveFormula (F₂)
open P202Specs.CupProduct (NaturalCohomologyRing)
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.Augmentation.Spec (GoodCover)

universe u v s z

variable {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type u}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]

/-- An orthogonal decomposition, in local unit frames of its ordered line summands.
The sign transitions are those of the displayed frames in the original fibers. -/
structure LineSplitting (B : MetricBundle m ι E) (κ : Type s) where
  line : Fin (m + 1) → RealMetricLine Y κ
  frame : ∀ a i (y : (line a).baseSet i), E y.val
  unit : ∀ a i y, B.metric y.val (frame a i y) (frame a i y) = 1
  continuous_frame : ∀ a i, Continuous (fun y : (line a).baseSet i =>
    (TotalSpace.mk y.val (frame a i y) : TotalSpace (Euclidean (m + 1)) E))
  change_frame : ∀ a i j y (hi : y ∈ (line a).baseSet i) (hj : y ∈ (line a).baseSet j),
    frame a j ⟨y, hj⟩ = ((line a).g i j y : ℝ) • frame a i ⟨y, hi⟩
  orthogonal : ∀ a b, a ≠ b → ∀ i j y
    (hi : y ∈ (line a).baseSet i) (hj : y ∈ (line b).baseSet j),
    B.metric y (frame a i ⟨y, hi⟩) (frame b j ⟨y, hj⟩) = 0
  spans : ∀ y (i : Fin (m + 1) → κ) (hi : ∀ a, y ∈ (line a).baseSet (i a)),
    (Submodule.span ℝ (Set.range (fun a : Fin (m + 1) => frame a (i a) ⟨y, hi a⟩)) : Submodule ℝ (E y)) = ⊤

/-- The degree-two class of an orthogonally split bundle in ordinary singular
mod-two cohomology. -/
def SplitSecondClass : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    {ι : Type v} {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m ι E)
    {κ : Type s} (S : LineSplitting B κ)
    (D : ∀ a, FramePrincipalType (liftTransitions (S.line a))),
    (∀ a, FramePrincipalFormula (liftTransitions (S.line a)) (D a)) →
    ∀ {α : Type z} [LinearOrder α] (U : OpenCover (TopCat.of Y) α), GoodCover U →
    ∀ (μ : NaturalCohomologyRing.{0,u} F₂) (hr : 2 ≤ m+1),
      w B 2 (by decide) hr =
        ∑ a : Fin (m+1), ∑ b ∈ Finset.univ.filter (fun b => a < b),
          (μ.ring (TopCat.of Y)).product 1 1 (w1 (D a)) (w1 (D b))

end Specs.Geo0702.Spin.SplitClasses
