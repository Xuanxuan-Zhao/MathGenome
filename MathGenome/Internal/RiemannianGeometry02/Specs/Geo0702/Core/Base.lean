import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.Boundary
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch07.PathIntegration
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Order.ProjIcc

set_option autoImplicit false

namespace Geo0702

open Set
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData (SmoothManifold)
open scoped unitInterval

universe u

variable {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]

/-- Compactness and absence of intrinsic boundary, including on a half-space atlas. -/
def IsClosedManifold (S : SmoothManifold n kind M) : Prop :=
  IsCompact (univ : Set M) ∧ SmoothManifolds.BoundaryData.intrinsicBoundary S = ∅

/-- Subdivision is a property of the map. Its choice does not enter path equality. -/
structure IntervalPathData (S : SmoothManifold n kind M) (a b : ℝ) where
  ordered : a ≤ b
  toFun : Icc a b → M
  piecewiseSmooth : SmoothManifolds.PathIntegrationData.PiecewiseSmoothOn S
    (IccExtend ordered toFun) a b

abbrev PiecewiseSmoothPath := @IntervalPathData

namespace PiecewiseSmoothPath

variable {S : SmoothManifold n kind M} {a b : ℝ}

instance : CoeFun (PiecewiseSmoothPath S a b) (fun _ => Icc a b → M) := ⟨IntervalPathData.toFun⟩

@[ext] theorem ext {γ η : PiecewiseSmoothPath S a b} (h : ∀ t, γ t = η t) : γ = η := by
  cases γ
  cases η
  congr
  exact funext h

theorem continuous (γ : PiecewiseSmoothPath S a b) : Continuous γ.toFun := by
  have he : (Icc a b).domRestrict (IccExtend γ.ordered γ.toFun) = γ.toFun :=
    funext (IccExtend_val γ.ordered γ.toFun)
  rw [← he]
  exact γ.piecewiseSmooth.2.1.domRestrict

def start (γ : PiecewiseSmoothPath S a b) : M := γ ⟨a, left_mem_Icc.mpr γ.ordered⟩

def finish (γ : PiecewiseSmoothPath S a b) : M := γ ⟨b, right_mem_Icc.mpr γ.ordered⟩

end PiecewiseSmoothPath

/-- A path with prescribed endpoints. -/
def BasedPath (S : SmoothManifold n kind M) (a b : ℝ) (p q : M) :=
  {γ : PiecewiseSmoothPath S a b // γ.start = p ∧ γ.finish = q}

/-- Both endpoints of a based loop equal its marked point. -/
abbrev BasedLoop (S : SmoothManifold n kind M) (a b : ℝ) (p : M) := BasedPath S a b p p

namespace BasedPath

variable {S : SmoothManifold n kind M} {a b : ℝ} {p q : M}

/-- Affine normalization, which also sends the unit interval onto a point interval. -/
noncomputable def unitParameter (hab : a ≤ b) (t : I) : Icc a b :=
  ⟨a + (b - a) * (t : ℝ), by
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hab) t.property.1],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr t.property.2)]⟩⟩

theorem continuous_unitParameter (hab : a ≤ b) : Continuous (unitParameter hab) := by
  apply Continuous.subtype_mk
  exact continuous_const.add (continuous_const.mul continuous_subtype_val)

noncomputable def toPath (γ : BasedPath S a b p q) : Path p q where
  toFun t := γ.val (unitParameter γ.val.ordered t)
  continuous_toFun := γ.val.continuous.comp (continuous_unitParameter _)
  source' := by simpa [unitParameter, PiecewiseSmoothPath.start] using γ.property.1
  target' := by
    refine Eq.trans (congrArg γ.val.toFun (Subtype.ext ?_)) γ.property.2
    change a + (b - a) * (1 : ℝ) = b
    ring

/-- Fixed-endpoint continuous homotopy in the affine unit-interval parameter. -/
def Homotopic (γ η : BasedPath S a b p q) : Prop := Path.Homotopic γ.toPath η.toPath

/-- Based null-homotopy, with the base point fixed for the entire homotopy. -/
def NullHomotopic (γ : BasedLoop S a b p) : Prop := Path.Homotopic γ.toPath (Path.refl p)

end BasedPath

end Geo0702

namespace Specs.Geo0702.Core.Base

open Set
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData (SmoothManifold)
open _root_.SmoothManifolds.PathIntegrationData (PiecewiseSmoothOn)
open _root_.Geo0702
open scoped unitInterval

universe u

noncomputable section

def ClosedType := {n : ℕ} → {kind : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  SmoothManifold n kind M → Prop
def closedValue : ClosedType := @IsClosedManifold

def PathType := {n : ℕ} → {kind : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  SmoothManifold n kind M → ℝ → ℝ → Type u
def pathValue : PathType := @IntervalPathData

def BasedPathType := {n : ℕ} → {kind : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  SmoothManifold n kind M → ℝ → ℝ → M → M → Type u
def basedPathValue : BasedPathType := @BasedPath

def BasedLoopType := {n : ℕ} → {kind : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  SmoothManifold n kind M → ℝ → ℝ → M → Type u
def basedLoopValue : BasedLoopType := @BasedLoop

def ToPathType := {n : ℕ} → {kind : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n kind M} → {a b : ℝ} → {p q : M} → BasedPath S a b p q → Path p q
def toPathValue : ToPathType := @BasedPath.toPath

def HomotopicType := {n : ℕ} → {kind : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n kind M} → {a b : ℝ} → {p q : M} →
  BasedPath S a b p q → BasedPath S a b p q → Prop
def homotopicValue : HomotopicType := @BasedPath.Homotopic

def NullHomotopicType := {n : ℕ} → {kind : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n kind M} → {a b : ℝ} → {p : M} → BasedLoop S a b p → Prop
def nullHomotopicValue : NullHomotopicType := @BasedPath.NullHomotopic

def ConstantPiecewiseSmooth : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n kind M) (p : M) {a b : ℝ}, a ≤ b →
    PiecewiseSmoothOn S (fun _ => p) a b

/-- Traversing γ and then η uses affine rescaling on the two half intervals. -/
def ConcatPiecewiseSmooth : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {a b c d : ℝ} {p q r : M}
    (γ : BasedPath S a b p q) (η : BasedPath S c d q r),
    PiecewiseSmoothOn S (γ.toPath.trans η.toPath).extend 0 1

end

end Specs.Geo0702.Core.Base
