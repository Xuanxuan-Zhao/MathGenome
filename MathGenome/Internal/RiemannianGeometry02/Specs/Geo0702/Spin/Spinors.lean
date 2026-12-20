import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinStructure
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.UnitaryAction
import Mathlib.LinearAlgebra.TensorProduct.Basic

set_option autoImplicit false
noncomputable section

namespace Geo0702.Spin.SpinorBundleSpec

open Bundle Set
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
  SmoothManifolds.TangentData
open P202.MetricData
open Geo0702.CliffordSpec Geo0702.SpinStructureData Geo0702.BundleData Geo0702.FrameData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle

universe u

variable {n : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
  {S : SmoothManifold n .euclidean M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
  {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}

/-- The isometric frame marked by a point of the spin structure, with its
target transported along the projection identity. -/
def markedFrame (F : OrientedFrames D g o) (P : SpinStructure F Q) (p : Q)
    {x : M} (hp : letI := F.frames.topology; P.val.bundle.proj p = x) :
    V n ≃ₗ[ℝ] TangentSpace S x := by
  letI := F.frames.topology
  exact ((F.frames.projection (P.val.mark p)).symm.trans ((P.val.over_base p).trans hp)) ▸
    ((WithLp.linearEquiv 2 ℝ (Euclidean n)).trans (P.val.mark p).val.2.val)

abbrev SpinFiberModel (m : ℕ) := ULift.{u} (SpinModuleSpec.Spinors m)

/-- The associated complex bundle and its multiplication, in the quotient
realization with complex-adapted real charts. The equations are required for
every marked lift in each fiber. -/
def Construction : Prop :=
  ∀ {n m : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q), (n = 2 * m ∨ n = 2 * m + 1) →
    letI := F.frames.topology
    let B := P.val.bundle.toPrincipalBundle
    ∃ (algebraRep : Cl n →ₐ[ℝ] SpinModuleSpec.End m),
      (∀ v, algebraRep (ι n v) = SpinModuleSpec.action n m v) ∧
    ∃ (R : Representation ℂ (ULift.{u} (SpinGroup n)) (SpinFiberModel.{u} m)),
      (∀ s ψ, (R.linear s ψ).down = algebraRep (spinVal s.down) ψ.down) ∧
    ∃ (e : SpinFiberModel.{u} m ≃L[ℝ] Euclidean (2 ^ m + 2 ^ m)),
      (∀ ψ, e (Complex.I • ψ) = modelI (2 ^ m) (e ψ)) ∧
    ∃ A : SmoothRealization B R S e,
    letI := A.addCommGroup
    letI := A.module
    letI := A.topology
    ∃ (J : ComplexStructure A.bundle) (H : HermitianMetric J)
      (rep : ∀ (x : M) (p : Q), B.proj p = x → SpinFiberModel.{u} m ≃ₗ[ℝ] A.Fiber x)
      (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (A.Fiber x))
      (tensor : ∀ x, TensorProduct ℝ (TangentSpace S x) (A.Fiber x) →ₗ[ℝ] A.Fiber x),
      (∀ p s ψ, mk B R (B.action.act p s) ψ = mk B R p (R.linear s ψ)) ∧
      (∀ x p hp ψ, A.toQuotient ⟨x, rep x p hp ψ⟩ = mk B R p ψ) ∧
      (∀ x p hp ψ φ, H.form x (rep x p hp ψ) (rep x p hp φ) =
        hermitianPairing ψ.down φ.down) ∧
      (∀ x p hp ψ, J.mulI x (rep x p hp ψ) = rep x p hp (Complex.I • ψ)) ∧
      (∀ x p hp v ψ, cl x v (rep x p hp ψ) =
        rep x p hp ⟨SpinModuleSpec.action n m ((markedFrame F P p hp).symm v) ψ.down⟩) ∧
      (∀ x v ψ, cl x v (J.mulI x ψ) = J.mulI x (cl x v ψ)) ∧
      (∀ x v w ψ, cl x v (cl x w ψ) + cl x w (cl x v ψ) =
        (-2 * g.form x v w) • ψ) ∧
      (∀ x v ψ φ, H.form x (cl x v ψ) φ = -H.form x ψ (cl x v φ)) ∧
      (∀ x v ψ, tensor x (TensorProduct.tmul ℝ v ψ) = cl x v ψ) ∧
      (∀ i : ChartIndex B,
        ∃ b : LocalFrame (tangentRealization S).space.bundle i.val.baseSet i.val.isOpen_baseSet,
          ∀ (x : i.val.baseSet) v,
            markedFrame F P (i.val.section x) (i.val.section_proj x) v =
              (b.basis x).equivFun.symm (WithLp.linearEquiv 2 ℝ (Euclidean n) v))

end Geo0702.Spin.SpinorBundleSpec
