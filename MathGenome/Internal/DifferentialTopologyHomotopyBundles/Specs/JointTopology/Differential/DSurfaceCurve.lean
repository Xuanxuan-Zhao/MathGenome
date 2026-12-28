import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DGerms

namespace JointTopology.SurfaceGerm.SurfaceCurve
noncomputable section
open Filter Topology ContDiff

def area (A : Plane →L[ℝ] Plane) : ℝ :=
  (A (1,0)).1 * (A (0,1)).2 - (A (1,0)).2 * (A (0,1)).1

def jac (f : Plane → Plane) (x : Plane) := area (fderiv ℝ f x)

def Good (f : Plane → Plane) (x : Plane) : Prop :=
  Function.Injective (fderiv ℝ f x) ∨ IsFold f x ∨ IsCusp f x

/-- Simple zero on the curve, witnessed by a regular path and a smooth
nonvanishing kernel vector along it. -/
def Simple (f : Plane → Plane) (p : Plane) : Prop :=
  ∃ c K : ℝ → Plane, c 0 = p ∧ SmoothNear c 0 ∧ deriv c 0 ≠ 0 ∧
    SmoothNear K 0 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), RankOne f (c t) ∧ K t ≠ 0 ∧
      fderiv ℝ f (c t) (K t) = 0) ∧
    fderiv ℝ (jac f) p (K 0) = 0 ∧
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => fderiv ℝ (jac f) (c t) (K t)) d 0

def localType : Prop :=
  ∀ (f : Plane → Plane) (p : Plane), SmoothNear f p → Good f p →
    (∀ᶠ x in 𝓝 p, IsCusp f x → x = p) ∧
    ((IsFold f p ∨ IsCusp f p) ↔ RankOne f p) ∧
    (RankOne f p →
      SmoothNear (jac f) p ∧ fderiv ℝ (jac f) p ≠ 0 ∧
      (∀ᶠ x in 𝓝 p, RankOne f x ↔ jac f x = 0) ∧
      (∃ a : Plane → Plane, LocalChange a p 0 ∧ ∀ x, (a x).1 = jac f x) ∧
      (IsCusp f p ↔ Simple f p) ∧
      (∀ v : Plane, v ≠ 0 → fderiv ℝ f p v = 0 →
        (IsFold f p ↔ fderiv ℝ (jac f) p v ≠ 0)) ∧
      (IsFold f p → KernelDimensions f p = (1,0)) ∧
      (IsCusp f p → KernelDimensions f p = (1,1)))

/-- A cusp set represented locally in source coordinates. Only the forward
chart and local injectivity are needed for this topological conclusion. -/
def globalType : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] (C : Set X),
    (∀ x : X, ∃ (a : X → Plane) (f : Plane → Plane),
      ContinuousAt a x ∧ SmoothNear f (a x) ∧ Good f (a x) ∧
      ∀ᶠ y in 𝓝 x, (a y = a x → y = x) ∧ (y ∈ C ↔ IsCusp f (a y))) →
    IsClosed C ∧ (∀ x ∈ C, ∀ᶠ y in 𝓝 x, y ∈ C → y = x) ∧
      (CompactSpace X → C.Finite)
end
end JointTopology.SurfaceGerm.SurfaceCurve
