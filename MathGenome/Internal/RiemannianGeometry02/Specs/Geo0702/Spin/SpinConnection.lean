import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Spinors
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Infinitesimal
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.LiftConnection
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Induced

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Spin.SpinConnection

open Set
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.FrameData
  _root_.SmoothManifolds.SectionExtensionData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
open Geo0702.BundleData Geo0702.FrameData Geo0702.CliffordSpec Geo0702.SpinStructureData
open Geo0702.Spin.SpinorBundleSpec
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open Specs.Geo0702.Holonomy.Induced Specs.Geo0702.Holonomy.PrincipalDifferential
open Specs.Geo0702.Spin.LiftConnection Specs.Geo0702.Holonomy.Horizontal

universe u

/-- The tangent connection matrix in the frame marked by a local spin section.
The first index is the output index. -/
def tangentCoefficient {n : ℕ} {M Q : Type u}
    [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q)
    (nabla : Connection (tangentBundle S)) {U : Set M}
    (σ : U → Q) (hπ : letI := F.frames.topology; ∀ x : U, P.val.bundle.proj (σ x) = x.val)
    (x : U) (w : TangentSpace S x.val) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => g.form x.val (pointDerivative nabla
    (_root_.SmoothManifolds.SectionExtension.totalSection (fun y : U => markedFrame F P (σ y) (hπ y)
      (Geo0702.SpinCoverSpec.axis n j))) x.val w)
    (markedFrame F P (σ x) (hπ x) (Geo0702.SpinCoverSpec.axis n i))

/-- The metric spin connection on the associated bundle of the given spin structure.
The same representation specifies the quotient, the associated connection and
the derivative in the change-of-frame formula. -/
def MetricSpinConnection : Prop :=
  ∀ {n m : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q), (n = 2 * m ∨ n = 2 * m + 1) →
    ∀ (nabla : Connection (tangentBundle S)), IsLeviCivita g nabla →
    letI := F.frames.topology
    let B := P.val.bundle.toPrincipalBundle
    ∃ (algebraRep : Cl n →ₐ[ℝ] Geo0702.Spin.SpinModuleSpec.End m),
      (∀ v, algebraRep (ι n v) = Geo0702.Spin.SpinModuleSpec.action n m v) ∧
    ∃ (R : Representation ℂ (ULift.{u} (SpinGroup n)) (SpinFiberModel.{u} m)),
      (∀ s ψ, (R.linear s ψ).down = algebraRep (spinVal s.down) ψ.down) ∧
    ∃ (e : SpinFiberModel.{u} m ≃L[ℝ] Euclidean (2 ^ m + 2 ^ m))
      (A : SmoothRealization B R S e)
      (ρ : SmoothAlgebraRepresentation D.manifold (Module.End ℝ (SpinFiberModel.{u} m))),
      Represents R ρ ∧
    ∃ (α : FrameConnection F.frames nabla)
      (ω : PrincipalConnection P.val.bundle),
      ProjectsForm P.val ω.form α.connection.form ∧
    letI := A.addCommGroup
    letI := A.module
    letI := A.topology
    ∃ (J : ComplexStructure A.bundle) (H : HermitianMetric J)
      (rep : ∀ (x : M) (p : Q), B.proj p = x → SpinFiberModel.{u} m ≃ₗ[ℝ] A.Fiber x)
      (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (A.Fiber x))
      (nablaS : Connection A.bundle),
      (∀ x p hp ψ, A.toQuotient ⟨x, rep x p hp ψ⟩ = mk B R p ψ) ∧
      (∀ x p hp ψ, J.mulI x (rep x p hp ψ) = rep x p hp (Complex.I • ψ)) ∧
      (∀ x p hp ψ φ, H.form x (rep x p hp ψ) (rep x p hp φ) =
        hermitianPairing ψ.down φ.down) ∧
      (∀ x p hp v ψ, cl x v (rep x p hp ψ) =
        rep x p hp ⟨Geo0702.Spin.SpinModuleSpec.action n m ((markedFrame F P p hp).symm v) ψ.down⟩) ∧
      LocalExpression A ω ρ nablaS ∧ MovingFrameExpression A ω ρ nablaS ∧
      IsHermitianConnection J H nablaS ∧
      (∀ (U : Set M) (hU : IsOpen U) (σ : U → Q)
        (hσ : IsSmoothMap (openManifold S U hU) P.val.bundle.totalManifold σ)
        (hπ : ∀ x : U, B.proj (σ x) = x.val),
        let hι := (_root_.SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
        (∀ (s : U → ULift.{u} (SpinGroup n))
          (hs : IsSmoothMap (openManifold S U hU) D.manifold s)
          (x : U) (w : TangentSpace (openManifold S U hU) x),
          coefficient ω ρ (fun y => B.action.act (σ y) (s y))
            (smoothChangeOfSection P.val.bundle σ hσ s hs) x w =
            (ρ.hom (s x)⁻¹ : Module.End ℝ (SpinFiberModel.{u} m)) *
              coefficient ω ρ σ hσ x w * (ρ.hom (s x) : Module.End ℝ (SpinFiberModel.{u} m)) +
            (ρ.hom (s x)⁻¹ : Module.End ℝ (SpinFiberModel.{u} m)) *
              algebraDifferential (fun y => (ρ.hom (s y) : Module.End ℝ (SpinFiberModel.{u} m)))
                (smoothRepresentationComp ρ s hs) x w) ∧
        (∀ (x : U) (w : TangentSpace (openManifold S U hU) x) (ψ : SpinFiberModel.{u} m),
          (coefficient ω ρ σ hσ x w ψ).down =
            Geo0702.Spin.InfinitesimalSpec.bivector n m
              (tangentCoefficient F P nabla σ hπ x (differential _ S Subtype.val hι x w)) ψ.down) ∧
        (∀ (ψ : LocalSection A.bundle U hU) (x : U) (w : TangentSpace S x.val),
          let coord := fun y : U => e ((rep y.val (σ y) (hπ y)).symm (ψ.val y))
          e ((rep x.val (σ x) (hπ x)).symm (pointDerivative nablaS (_root_.SmoothManifolds.SectionExtension.totalSection ψ.val) x.val w)) =
            (fun i => scalarDerivative S (totalize (fun y : U => coord y i)) x.val w) +
            e ⟨Geo0702.Spin.InfinitesimalSpec.bivector n m
              (tangentCoefficient F P nabla σ hπ x w) ((rep x.val (σ x) (hπ x)).symm (ψ.val x)).down⟩)) ∧
      (∀ (U : Set M) (hU : IsOpen U)
        (v : LocalSection (tangentBundle S) U hU) (ψ : LocalSection A.bundle U hU),
        ∃ ζ : LocalSection A.bundle U hU,
          (∀ x : U, ζ.val x = cl x.val (v.val x) (ψ.val x)) ∧
          ∀ (x : U) (w : TangentSpace S x.val),
            pointDerivative nablaS (_root_.SmoothManifolds.SectionExtension.totalSection ζ.val) x.val w =
              cl x.val (pointDerivative nabla (_root_.SmoothManifolds.SectionExtension.totalSection v.val) x.val w) (ψ.val x) +
              cl x.val (v.val x) (pointDerivative nablaS (_root_.SmoothManifolds.SectionExtension.totalSection ψ.val) x.val w))

end Specs.Geo0702.Spin.SpinConnection
