import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Base
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Bundles
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.TransportData
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0104

set_option autoImplicit false

namespace Geo0702

open Set
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData

universe u v w

variable {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- An equality of base points identifies their fibers. -/
def fiberCast {M : Type u} {E : M → Type w} {p q : M}
    (h : p = q) (x : E p) : E q :=
  h ▸ x

/-- Evaluate the parallel solution with the given vector at time `s`.
Both fibers are indexed by the original compact-interval path. -/
noncomputable def parallelTransportAt (C : BundleConnection B) {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) (s t : Icc a b) (x : E (γ s)) : E (γ t) :=
  fiberCast (γ.toPiecewiseC1Curve_apply t)
    (P202.ParallelData.transport C γ.toPiecewiseC1Curve s t
      (fiberCast (γ.toPiecewiseC1Curve_apply s).symm x))

/-- Transport from the initial to the final endpoint of a piecewise smooth path. -/
noncomputable def parallelTransport (C : BundleConnection B) {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) : E γ.start → E γ.finish :=
  parallelTransportAt C γ ⟨a, left_mem_Icc.mpr γ.ordered⟩ ⟨b, right_mem_Icc.mpr γ.ordered⟩

/-- Endpoint transport expressed in the fibers at the marked endpoints. -/
noncomputable def BasedPath.parallelTransport (C : BundleConnection B) {a b : ℝ}
    {p q : M} (γ : BasedPath S a b p q) (x : E p) : E q :=
  fiberCast γ.property.2 (Geo0702.parallelTransport C γ.val (fiberCast γ.property.1.symm x))

/-- The selected solution is parallel, and its restriction to the interval
is uniquely determined by its value at the initial parameter `s`. -/
theorem parallelTransportAt_realizesParallelField (C : BundleConnection B) {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) (s : Icc a b) (x : E (γ s)) :
    let c := γ.toPiecewiseC1Curve
    let ξ := fiberCast (γ.toPiecewiseC1Curve_apply s).symm x
    ∃ f : (t : ℝ) → E (c t), P202.ParallelData.ParallelField C c f ∧ f s = ξ ∧
      (∀ t : Icc a b, parallelTransportAt C γ s t x = fiberCast (γ.toPiecewiseC1Curve_apply t) (f t)) ∧
      ∀ g : (t : ℝ) → E (c t), P202.ParallelData.ParallelField C c g → g s = ξ →
        ∀ t ∈ Icc a b, g t = f t := by
  let c := γ.toPiecewiseC1Curve
  let ξ := fiberCast (γ.toPiecewiseC1Curve_apply s).symm x
  have hExist := Geo0701.C0104.parallel_exists_unique.{u, v, w} C c s ξ
  have hSelected := Geo0701.C0104.selectedField_parallel.{u, v, w} C c s ξ
  obtain ⟨f, hf, hfs, hu⟩ := hExist
  refine ⟨f, hf, hfs, ?_, hu⟩
  intro t
  change fiberCast (γ.toPiecewiseC1Curve_apply t)
    (P202.ParallelData.selectedField C c s ξ t) =
      fiberCast (γ.toPiecewiseC1Curve_apply t) (f t)
  rw [hu _ hSelected.1 hSelected.2 t t.property]

end Geo0702
