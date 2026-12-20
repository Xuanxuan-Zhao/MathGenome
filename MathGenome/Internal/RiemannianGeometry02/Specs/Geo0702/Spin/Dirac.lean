import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinConnection
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ScalarCalculus

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Spin.Dirac

open Set Bundle
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.FrameData
  _root_.SmoothManifolds.SectionExtension
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.ScalarData
open Geo0702.BundleData Geo0702.FrameData Geo0702.CliffordSpec Geo0702.SpinStructureData
open Geo0702.Spin.SpinorBundleSpec
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open Specs.Geo0702.Holonomy.Induced Specs.Geo0702.Spin.LiftConnection
open Specs.Geo0702.Holonomy.PrincipalDifferential Specs.Geo0702.Holonomy.Horizontal

universe u v w

section Operator

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E}

def IsOrthonormal (g : RiemannianMetric S) {x : M}
    (b : Module.Basis (Fin n) ℝ (TangentSpace S x)) : Prop :=
  ∀ i j, g.form x (b i) (b j) = if i = j then 1 else 0

/-- The common first-order expression, using the derivative of the section germ. -/
def frameExpression (C : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (s : ∀ x, E x) (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace S x)) : E x :=
  ∑ i : Fin n, cl x (b i) (pointDerivative C s x (b i))

/-- Complex linearity on the real presentation is expressed by a real linear
map commuting with the specified multiplication by i. -/
structure DiracOperator (g : RiemannianMetric S) (J : ComplexStructure B)
    (C : Connection B) (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x)) where
  operator : Section B →ₗ[ℝ] Section B
  complex_linear : ∀ s, operator (J.mulISection s) = J.mulISection (operator s)
  in_frame : ∀ s x (b : Module.Basis (Fin n) ℝ (TangentSpace S x)),
    IsOrthonormal g b → (operator s).val x = frameExpression C cl s.val x b
  localOperator : ∀ (U : Set M) (hU : IsOpen U), LocalSection B U hU → LocalSection B U hU
  local_formula : ∀ (U : Set M) (hU : IsOpen U) (s : LocalSection B U hU) (x : U) (b : Module.Basis (Fin n) ℝ (TangentSpace S x.val)),
    IsOrthonormal g b → (localOperator U hU s).val x =
      frameExpression C cl (totalSection s.val) x.val b
  restriction : ∀ (U : Set M) (hU : IsOpen U) (s : Section B) (t : LocalSection B U hU),
    (∀ x : U, t.val x = s.val x.val) →
    ∀ x : U, (localOperator U hU t).val x = (operator s).val x.val
  symbol : ∀ x, Module.Dual ℝ (TangentSpace S x) →ₗ[ℝ] Module.End ℝ (E x)
  symbol_eq : ∀ x ξ, symbol x ξ = cl x ((musical g x).symm ξ)
  symbol_complex_linear : ∀ x ξ ψ, symbol x ξ (J.mulI x ψ) = J.mulI x (symbol x ξ ψ)
  commutator : ∀ (f : GlobalSmooth S) s x,
    (operator (mulSection f s)).val x - f.val x • (operator s).val x =
      symbol x (scalarDerivative S f.val x) (s.val x)
  symbol_square : ∀ x ξ, symbol x ξ * symbol x ξ =
    (-g.form x ((musical g x).symm ξ) ((musical g x).symm ξ)) • (1 : Module.End ℝ (E x))
  elliptic : ∀ x (ξ : Module.Dual ℝ (TangentSpace S x)), ξ ≠ 0 →
    IsUnit (symbol x ξ)

/-- Smoothness of the fiberwise Clifford multiplication on local sections. -/
def SmoothClifford (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x)) : Prop :=
  ∀ (U : Set M) (hU : IsOpen U)
    (X : LocalSection (tangentBundle S) U hU) (s : LocalSection B U hU),
    ∃ t : LocalSection B U hU, ∀ x : U, t.val x = cl x.val (X.val x) (s.val x)

end Operator

/-- The Dirac operator for the given marked spin bundle and its induced
Levi–Civita connection. The local formula applies on every open subset of the
base, including when the base is the intrinsic interior. -/
def Construction : Prop :=
  ∀ {n m : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {K : SpinCover n} {D : SmoothSpinCover.{u} K}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q), 2 ≤ n → (n = 2 * m ∨ n = 2 * m + 1) →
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
      Nonempty (DiracOperator g J nablaS cl)

/-- The local expression on the intrinsic interior, using the restricted
spinorial data of the ambient manifold. This construction works for any
metric and smooth Clifford multiplication with a bundle connection. -/
def InteriorFormula : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type u} {E : M → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E}
    (g : RiemannianMetric S) (C : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x)),
    SmoothClifford (B := B) cl →
    let U := _root_.SmoothManifolds.manifoldInterior S
    let hU := _root_.SmoothManifolds.isOpen_manifoldInterior S
    ∃ (op : LocalSection B U hU → LocalSection B U hU),
      ∀ s (x : U) (b : Module.Basis (Fin n) ℝ (TangentSpace S x.val)),
        IsOrthonormal g b →
        (op s).val x = frameExpression C cl (totalSection s.val) x.val b

end Specs.Geo0702.Spin.Dirac
