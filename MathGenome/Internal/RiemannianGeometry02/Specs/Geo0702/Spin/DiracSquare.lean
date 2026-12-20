import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Dirac
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.RoughOperator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Specs.Geo0702.Spin.DiracSquare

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
open Specs.Geo0702.Spin.Dirac

universe u v w

section Formula

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E}

/-- The negative square relation for the real presentation of Clifford multiplication. -/
def CliffordSquare (g : RiemannianMetric S)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x)) : Prop :=
  ∀ x v ψ, cl x v (cl x v ψ) = (-g.form x v v) • ψ

/-- The local Leibniz rule for the connection on spinors and Clifford multiplication. -/
def CliffordProductRule (L : Connection (tangentBundle S)) (C : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x)) : Prop :=
  ∀ (U : Set M) (hU : IsOpen U)
    (v : LocalSection (tangentBundle S) U hU) (s : LocalSection B U hU),
    ∃ t : LocalSection B U hU,
      (∀ x : U, t.val x = cl x.val (v.val x) (s.val x)) ∧
      ∀ (x : U) (w : TangentSpace S x.val),
        pointDerivative C (totalSection t.val) x.val w =
          cl x.val (pointDerivative L (totalSection v.val) x.val w) (s.val x) +
          cl x.val (v.val x) (pointDerivative C (totalSection s.val) x.val w)

/-- The defining action of the Dirac operator on smooth spinors. -/
def HasFrameFormula (g : RiemannianMetric S) (C : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (D : Section B → Section B) : Prop :=
  ∀ s x b, IsOrthonormal g b → (D s).val x = frameExpression C cl s.val x b

/-- The square identity, evaluated in an arbitrary orthonormal basis.
The fields extending the basis vectors can be chosen independently. -/
def SquareIdentity (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (C : Connection B) (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (D : Section B → Section B) : Prop :=
  ∀ (s : Section B) (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace S x)) (e : Fin n → Field S),
    IsOrthonormal g b → (∀ i, (e i).val x = b i) →
    (D (D s)).val x = roughLaplacian g L C s x +
      (1 / 2 : ℝ) • ∑ i, ∑ j, cl x (b i) (cl x (b j)
        ((Geo0702.BundleData.bundleCurvature C (e i) (e j) s).val x))

end Formula

/-- The square formula for the contraction of a Clifford-compatible connection. -/
def Formula : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E}
    (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (C : Connection B) (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (D : Section B → Section B),
    IsLeviCivita g L → CliffordSquare g cl → CliffordProductRule L C cl →
    HasFrameFormula g C cl D → SquareIdentity g L C cl D

/-- Specialization to the associated bundle of the given marked spin structure.
The spin connection and Dirac contraction here act on the same smooth spinors. -/
def ForSpinStructure : Prop :=
  ∀ {n m : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {K : SpinCover n} {D : SmoothSpinCover.{u} K}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q), 2 ≤ n → (n = 2 * m ∨ n = 2 * m + 1) →
    ∀ (L : Connection (tangentBundle S)), IsLeviCivita g L →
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
        HasFrameFormula g C cl op ∧ SquareIdentity g L C cl op

end Specs.Geo0702.Spin.DiracSquare
