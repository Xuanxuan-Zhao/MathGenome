import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Lichnerowicz
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.HermitianLaplacian
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Base

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.Geo0702.Spin.Vanishing

open Set Bundle
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.SectionExtension
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
open Geo0702.BundleData Geo0702.FrameData Geo0702.CliffordSpec Geo0702.SpinStructureData
open Geo0702.Spin.SpinorBundleSpec Geo0702.RoughData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open Specs.Geo0702.Holonomy.Induced Specs.Geo0702.Spin.LiftConnection
open Specs.Geo0702.Holonomy.PrincipalDifferential Specs.Geo0702.Holonomy.Horizontal
open Specs.Geo0702.Spin.DiracSquare
open P202.CurvatureData P202.RicciData

universe u v w

open MeasureTheory
open Specs.Geo0702.Spin.HermitianLaplacian (formPairingValue)

section Conclusions

variable {n k : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}

/-- Energy identity and vanishing for harmonic smooth spinors. -/
def Conclusions (g : RiemannianMetric S) (T : CurvatureTensor S) (H : HermitianMetric J)
    (C : Connection B) (D : Section B → Section B) : Prop :=
  letI : MeasurableSpace M := borel M
  (∀ s, D s = 0 →
    let f := fun x => (formPairingValue g H x ((sectionDerivative C s).val x)
      ((sectionDerivative C s).val x)).re +
      ((1 / 4 : ℝ) * scalarCurvature g T x) * (H.form x (s.val x) (s.val x)).re
    Integrable f (Core.Volume.measureValue g) ∧
      (∫ x, f x ∂Core.Volume.measureValue g) = 0) ∧
  ((∀ x, 0 ≤ scalarCurvature g T x) → ∀ s, D s = 0 →
    IsParallelSection C s ∧
    ∀ p, 0 < scalarCurvature g T p → ∀ x ∈ connectedComponent p, s.val x = 0) ∧
  ((∀ x, 0 < scalarCurvature g T x) → ∀ s, D s = 0 → s = 0)

end Conclusions

/-- On a closed oriented spin manifold, the vanishing conclusions apply to
the Dirac operator of the induced Levi–Civita spin connection. -/
def HarmonicSpinors : Prop :=
  ∀ {n : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {K : SpinCover n} {D : SmoothSpinCover.{u} K}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q),
    Geo0702.IsClosedManifold S → 2 ≤ n →
    ∀ (L : Connection (tangentBundle S)), IsLeviCivita g L →
    ∀ (T : CurvatureTensor S), RepresentsCurvature L T →
    let m := n / 2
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
    ∃ (α : FrameConnection F.frames L)
      (ω : PrincipalConnection P.val.bundle),
      ProjectsForm P.val ω.form α.connection.form ∧
    letI := A.addCommGroup
    letI := A.module
    letI := A.topology
    ∃ (J : ComplexStructure A.bundle) (H : HermitianMetric J)
      (rep : ∀ (x : M) (p : Q), B.proj p = x → SpinFiberModel.{u} m ≃ₗ[ℝ] A.Fiber x)
      (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (A.Fiber x))
      (C : Connection A.bundle),
      (∀ x p hp ψ, A.toQuotient ⟨x, rep x p hp ψ⟩ = mk B R p ψ) ∧
      (∀ x p hp ψ, J.mulI x (rep x p hp ψ) = rep x p hp (Complex.I • ψ)) ∧
      (∀ x p hp ψ φ, H.form x (rep x p hp ψ) (rep x p hp φ) =
        hermitianPairing ψ.down φ.down) ∧
      (∀ x p hp v ψ, cl x v (rep x p hp ψ) =
        rep x p hp ⟨Geo0702.Spin.SpinModuleSpec.action n m ((markedFrame F P p hp).symm v) ψ.down⟩) ∧
      LocalExpression A ω ρ C ∧ MovingFrameExpression A ω ρ C ∧
      IsHermitianConnection J H C ∧
      ∃ op : Section A.bundle → Section A.bundle,
        HasFrameFormula g C cl op ∧ Conclusions g T H C op

end Specs.Geo0702.Spin.Vanishing
