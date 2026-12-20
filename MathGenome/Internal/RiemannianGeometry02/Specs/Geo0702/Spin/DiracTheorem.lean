import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Current
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.TestSections
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Divergence

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Spin.DiracTheorem

open Set Bundle MeasureTheory
open _root_.SmoothManifolds (ModelKind manifoldInterior isOpen_manifoldInterior)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.FrameData
  _root_.SmoothManifolds.SectionExtension
open P202.MetricData (RiemannianMetric tangentRealization)
open P202.ConnectionData P202.LeviCivitaData P202.ScalarData
open Geo0702.BundleData Geo0702.FrameData Geo0702.CliffordSpec Geo0702.SpinStructureData
open Geo0702.Spin.SpinorBundleSpec
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open Specs.Geo0702.Core.Frames (FramePrincipal)
open Specs.Geo0702.Holonomy.Induced
open Specs.Geo0702.Holonomy.PrincipalDifferential Specs.Geo0702.Holonomy.Horizontal
open Specs.Geo0702.Spin.Dirac Specs.Geo0702.Spin.Current Specs.Geo0702.Spin.LiftConnection
open Specs.Geo0702.Spin.SpinStructure Specs.Geo0702.Spin.Lifts
open _root_.SmoothManifolds.MapData _root_.SmoothManifolds.DifferentialData

universe u v w

section
variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}

/-- The smooth restriction of an ambient section to an open set. -/
def restrictSection (U : Set M) (hU : IsOpen U) (s : Section B) : LocalSection B U hU :=
  ⟨fun p => s.val p.val,
    (_root_.SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _ _ U hU).mp
      (fun p _ => s.property p)⟩

/-- Pairing of two local sections, extended by zero off their common open domain. -/
def pairing (H : HermitianMetric J) {U : Set M} {hU : IsOpen U}
    (s t : LocalSection B U hU) (x : M) : ℂ :=
  open Classical in
  if hx : x ∈ U then H.form x (s.val ⟨x, hx⟩) (t.val ⟨x, hx⟩) else 0

/-- The formal adjoint relation on the interior, using all compact interior tests
and the ambient Riemannian measure on the zero-extended pairings. -/
def IsFormalAdjointAt (g : RiemannianMetric S) (H : HermitianMetric J)
    (CS : Connection B) (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (D : DiracOperator g J CS cl)
    (t z : LocalSection B (manifoldInterior S) (isOpen_manifoldInterior S)) : Prop :=
  letI : MeasurableSpace M := borel M
  let μ := Specs.Geo0702.Core.Volume.measureValue g
  ∀ s : Section B, IsCompact (sectionSupport s.val) →
    sectionSupport s.val ⊆ manifoldInterior S →
    let r := restrictSection (manifoldInterior S) (isOpen_manifoldInterior S) s
    Integrable (pairing H (D.localOperator _ _ r) t) μ ∧
    Integrable (pairing H r z) μ ∧
    (∫ x, pairing H (D.localOperator _ _ r) t x ∂μ) = ∫ x, pairing H r z x ∂μ

/-- Pointwise and integrated identities for the very same operator, connection,
Clifford multiplication and Hermitian metric. -/
structure Conclusions (g : RiemannianMetric S) (H : HermitianMetric J)
    (C : Connection (tangentBundle S)) (CS : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (D : DiracOperator g J CS cl) : Prop where
  local_commutator : ∀ (U : Set M) (hU : IsOpen U) (s t : LocalSection B U hU)
    (f : M → ℝ) (x : U), VectorSmoothAt S.smoothStructure.val f x.val →
    (∀ y : U, t.val y = f y.val • s.val y) →
    (D.localOperator U hU t).val x - f x.val • (D.localOperator U hU s).val x =
      D.symbol x.val (scalarDerivative S f x.val) (s.val x)
  current : ∀ (U : Set M) (hU : IsOpen U) (s t : LocalSection B U hU),
    ∃ R I : LocalSection (tangentBundle S) U hU,
      (∀ (x : U) (v : TangentSpace S x.val),
        (⟨g.form x.val (R.val x) v, g.form x.val (I.val x) v⟩ : ℂ) =
          H.form x.val (cl x.val v (s.val x)) (t.val x)) ∧
      sectionSupport R.val ∪ sectionSupport I.val ⊆
        sectionSupport s.val ∩ sectionSupport t.val ∧
      ∀ x : U, complexDivergence C R I x =
        H.form x.val ((D.localOperator U hU s).val x) (t.val x) -
        H.form x.val (s.val x) ((D.localOperator U hU t).val x)
  green : ∀ (U : Set M) (hU : IsOpen U) (s t : LocalSection B U hU),
    letI : MeasurableSpace M := borel M
    let μ := Specs.Geo0702.Core.Volume.measureValue g
    IsCompact (sectionSupport s.val ∩ sectionSupport t.val) →
    Subtype.val '' (sectionSupport s.val ∩ sectionSupport t.val) ⊆ manifoldInterior S →
    Integrable (pairing H (D.localOperator U hU s) t) μ ∧
    Integrable (pairing H s (D.localOperator U hU t)) μ ∧
    (∫ x, pairing H (D.localOperator U hU s) t x ∂μ) =
      ∫ x, pairing H s (D.localOperator U hU t) x ∂μ
  global_green : ∀ (s t : Section B),
    letI : MeasurableSpace M := borel M
    let μ := Specs.Geo0702.Core.Volume.measureValue g
    IsCompact (sectionSupport s.val ∩ sectionSupport t.val) →
    sectionSupport s.val ∩ sectionSupport t.val ⊆ manifoldInterior S →
    Integrable (fun x => H.form x ((D.operator s).val x) (t.val x)) μ ∧
    Integrable (fun x => H.form x (s.val x) ((D.operator t).val x)) μ ∧
    (∫ x, H.form x ((D.operator s).val x) (t.val x) ∂μ) =
      ∫ x, H.form x (s.val x) ((D.operator t).val x) ∂μ
  formal_adjoint : ∀ t z, IsFormalAdjointAt g H CS cl D t z ↔
    z = D.localOperator (manifoldInterior S) (isOpen_manifoldInterior S) t

end

/-- The theorem for the spinorial data on the domain of the differential
expression, including the open interior of a manifold with boundary. -/
def CompatibleDirac : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}
    (g : RiemannianMetric S) (H : HermitianMetric J)
    (C : Connection (tangentBundle S)) (CS : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x)),
    IsLeviCivita g C → IsHermitianConnection J H CS → CliffordCompatible C CS cl →
    (∀ x v ψ, cl x v (J.mulI x ψ) = J.mulI x (cl x v ψ)) →
    (∀ x v, cl x v * cl x v = (-g.form x v v) • (1 : Module.End ℝ (E x))) →
    (∀ x v s t, H.form x (cl x v s) t = -H.form x s (cl x v t)) →
    ∃ D : DiracOperator g J CS cl, Conclusions g H C CS cl D

/-- Dirac data and identities for a prescribed spin structure and tangent connection. -/
def MarkedDiracFor {n m : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {K : SpinCover n} {D : SmoothSpinCover.{u} K}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q)
    (C : Connection (tangentBundle S)) : Prop :=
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
    ∃ (α : FrameConnection F.frames C)
      (ω : PrincipalConnection P.val.bundle),
      ProjectsForm P.val ω.form α.connection.form ∧
    letI := A.addCommGroup
    letI := A.module
    letI := A.topology
    ∃ (J : ComplexStructure A.bundle) (H : HermitianMetric J)
      (rep : ∀ (x : M) (p : Q), B.proj p = x → SpinFiberModel.{u} m ≃ₗ[ℝ] A.Fiber x)
      (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (A.Fiber x))
      (CS : Connection A.bundle),
      (∀ x p hp ψ, A.toQuotient ⟨x, rep x p hp ψ⟩ = mk B R p ψ) ∧
      (∀ x p hp ψ, J.mulI x (rep x p hp ψ) = rep x p hp (Complex.I • ψ)) ∧
      (∀ x p hp ψ φ, H.form x (rep x p hp ψ) (rep x p hp φ) =
        hermitianPairing ψ.down φ.down) ∧
      (∀ x p hp v ψ, cl x v (rep x p hp ψ) =
        rep x p hp ⟨Geo0702.Spin.SpinModuleSpec.action n m ((markedFrame F P p hp).symm v) ψ.down⟩) ∧
      LocalExpression A ω ρ CS ∧ MovingFrameExpression A ω ρ CS ∧
      IsHermitianConnection J H CS ∧
      ∃ op : DiracOperator g J CS cl, Conclusions g H C CS cl op

/-- The theorem on the spinor bundle associated to the given marked spin lift. -/
def MarkedDirac : Prop :=
  ∀ {n m : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {K : SpinCover n} {D : SmoothSpinCover.{u} K}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q), 2 ≤ n → (n = 2 * m ∨ n = 2 * m + 1) →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C → MarkedDiracFor (m := m) F P C

/-- The interior theorem for the restriction of the given marked spin lift.
The frame isomorphism uses the differential of the inclusion and the metric
and orientation pulled back through it. -/
def MarkedInteriorDirac : Prop :=
  ∀ {n m : ℕ} {a : ModelKind} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n a M} {K : SpinCover n} {D : SmoothSpinCover.{u} K}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q), 2 ≤ n → (n = 2 * m ∨ n = 2 * m + 1) →
    let U := manifoldInterior S
    let f : U → M := Subtype.val
    letI := F.frames.topology
    ∃ (T : SmoothManifold n .euclidean U)
      (E : ∀ x : U, TangentSpace T x ≃ₗ[ℝ] TangentSpace S (f x))
      (g' : RiemannianMetric T) (o' : BundleOrientation (tangentBundle T)),
      (∀ x, IsDifferential T S f x (E x).toLinearMap) ∧
      (∀ x v w, g'.form x v w = g.form (f x) (E x v) (E x w)) ∧
      (∀ x, o'.fiber x = Orientation.map (Fin n) (E x).symm (o.fiber (f x))) ∧
    ∃ (p : SmoothPrincipalPullback F.frames.bundle T f continuous_subtype_val)
      (q : SmoothPrincipalPullback P.val.bundle T f continuous_subtype_val)
      (L : SmoothSpinLift D p.bundle (PullbackTotal P.val.bundle.toPrincipalBundle f))
      (frames : FramePrincipal (fun h : ULift.{u} (Geo0702.SpinCoverSpec.MatrixGroup.SO n) =>
        (h.down : Geo0702.SpinCoverSpec.MatrixGroup.Mat n)) g' (IsPositiveFrame o')
        F.manifold F.group),
      L.val.bundle = q.bundle ∧
      L.val.mark = (pullbackLift P.val.toMarkedLift f continuous_subtype_val).mark ∧
      let F' : OrientedFrames D g' o' := ⟨F.manifold, F.group, frames, F.down_smooth, F.up_smooth⟩
      letI := frames.topology
      ∃ (frameIso : SmoothPrincipalIso p.bundle frames.bundle)
        (P' : SpinStructure F' (PullbackTotal P.val.bundle.toPrincipalBundle f)),
        (∀ y z, HEq
          (E ((frameIso.toHomeomorph y).val.1) ((frameIso.toHomeomorph y).val.2.val z))
          (y.val.2.val.2.val z)) ∧
        P'.val = smoothChangeMarking L.val frameIso ∧
        ∃ C : Connection (tangentBundle T), IsLeviCivita g' C ∧ MarkedDiracFor (m := m) F' P' C

end Specs.Geo0702.Spin.DiracTheorem
