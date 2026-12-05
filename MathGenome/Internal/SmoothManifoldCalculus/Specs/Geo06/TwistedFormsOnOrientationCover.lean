import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DensityLine
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientationDoubleCover
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorDerivative
import Mathlib.Topology.Maps.Proper.Basic

/-! The orientation local system is represented by the sign representation on the
actual two-element torsor of determinant rays. Evaluating at a ray chooses its
local generator. Exterior-valued odd functions are the associated tensor fibers. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace Specs.Geo06.TwistedFormsOnOrientationCover

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.DifferentialData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.OrientationCoverData
  _root_.SmoothManifolds.CoveringData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
  _root_.SmoothManifolds.FormPullbackData _root_.SmoothManifolds.MetricVolumeData
open _root_.SmoothManifolds.TangentBundleData (FiberCoordinates)
open Set Module
open scoped TensorProduct

universe u v

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]

/-- The sign representation with coefficients in a real vector space. -/
def oddFiber (R : Type u) [Neg R] (F : Type v) [AddCommGroup F] [Module ℝ F] :
    Submodule ℝ (R → F) where
  carrier := {f | ∀ r, f (-r) = -f r}
  zero_mem' := by intro r; simp
  add_mem' := by
    intro f g hf hg r
    change f (-r) + g (-r) = -(f r + g r)
    rw [hf r, hg r, neg_add]
  smul_mem' := by
    intro t f hf r
    change t • f (-r) = -(t • f r)
    rw [hf r, smul_neg]

abbrev orientationLineValue (S : SmoothManifold n a M) (p : M) :=
  oddFiber (DeterminantRay S p) ℝ

abbrev orientationLineType := type_of% @orientationLineValue

abbrev twistedFiberValue (S : SmoothManifold n a M) (k : ℕ) (p : M) :=
  oddFiber (DeterminantRay S p) (Fiber (TangentSpace S p) k)

abbrev twistedFiberType := type_of% @twistedFiberValue

abbrev TwistedField (S : SmoothManifold n a M) (k : ℕ) :=
  ∀ p, twistedFiberValue S k p

/-- The coordinate frame supplies a local choice of generator. -/
def chartRay {S : SmoothManifold n a M} (K : FiberCoordinates S)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (p : c.source) :
    DeterminantRay S p.val :=
  rayOfNeZero ℝ (coordinateVector K c hc p) (by
    intro he
    have h : determinantCoefficient K c hc p (coordinateVector K c hc p) = 1 := by
      unfold determinantCoefficient coordinateVector
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      exact Module.Basis.det_self _
    rw [he, map_zero] at h
    exact zero_ne_one h)

/-- Evaluation on the chart generator, totalized by zero off the chart. -/
def inFrame {S : SmoothManifold n a M} {k : ℕ} (K : FiberCoordinates S)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val)
    (ω : TwistedField S k) : Field S k := by
  classical
  exact fun p => if hp : p ∈ c.source then (ω p).val (chartRay K c hc ⟨p, hp⟩) else 0

/-- Local extensions are taken on the base in the coordinate generator. -/
def IsTwistedRegular {S : SmoothManifold n a M} (C : CotangentBundle S)
    (r : ℕ∞) (k : ℕ) (ω : TwistedField S k) : Prop :=
  ∀ (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val),
    LocallyContDiffAlong r (fun p : c.source => (c p.val).val)
      (fun p => fun I : Index n k =>
        coefficients C k c hc (inFrame C.tangent.fiberCoordinates c hc ω) p I)

/-- The differential in a locally constant coordinate generator. -/
def IsTwistedDerivative {S : SmoothManifold n a M} (C : CotangentBundle S) {k : ℕ}
    (ω : TwistedField S k) (η : TwistedField S (k+1)) : Prop :=
  ∀ (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (p : c.source),
    (η p.val).val (chartRay C.tangent.fiberCoordinates c hc p) =
      coordinateDerivative C k c hc (inFrame C.tangent.fiberCoordinates c hc ω)
        p.val p.property

def twistedSupport {S : SmoothManifold n a M} {k : ℕ} (ω : TwistedField S k) : Set M :=
  closure {p | ω p ≠ 0}

/-- Data for the canonical cover, using the actual projection and its differential. -/
structure Cover (S : SmoothManifold n a M) where
  manifold : SmoothManifold n a (Space S)
  covering : IsSmoothCovering manifold S (projection S)
  tangent : ∀ z : Space S, TangentSpace manifold z ≃ₗ[ℝ] TangentSpace S z.1
  differential : ∀ z, IsDifferential manifold S (projection S) z (tangent z).toLinearMap

/-- Evaluation uses the ray in the point of the cover and then the actual dπ. -/
def liftValue {S : SmoothManifold n a M} (P : Cover S) {k : ℕ}
    (ω : TwistedField S k) : Field P.manifold k :=
  fun z => fiberPullback (V := TangentSpace P.manifold z) (W := TangentSpace S z.1) k (P.tangent z).toLinearMap ((ω z.1).val z.2)

abbrev liftType := type_of% @liftValue

def AntiInvariant {S : SmoothManifold n a M} (P : Cover S)
    (hτ : IsSmoothMap P.manifold P.manifold (deck S)) {k : ℕ}
    (α : Field P.manifold k) : Prop :=
  FormPullback.smoothPullbackValue P.manifold P.manifold (deck S) hτ α = -α

def exists_coverType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
  ∀ (S : SmoothManifold n a M), ∃ P : Cover S,
    ∃ o : Orientation P.manifold, IsTautologicalOrientation P.manifold o

def frame_transitionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
  ∀ (S : SmoothManifold n a M) (K : FiberCoordinates S) (c d : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val),
    let sign := fun p : ↥(c.source ∩ d.source) =>
      if 0 < transitionDeterminant K d c hd hc ⟨p.val, p.property.2, p.property.1⟩
      then (1 : ℝ) else -1
    IsLocallyConstant sign ∧
    ∀ (p : ↥(c.source ∩ d.source)) (t : orientationLineValue S p.val),
      t.val (chartRay K d hd ⟨p.val, p.property.2⟩) =
        sign p * t.val (chartRay K c hc ⟨p.val, p.property.1⟩)

def tensor_fiberType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
  ∀ (S : SmoothManifold n a M) (k : ℕ) (p : M),
    ∃ e : (Fiber (TangentSpace S p) k ⊗[ℝ] ↥(orientationLineValue S p))
        ≃ₗ[ℝ] ↥(twistedFiberValue S k p),
      ∀ (α : Fiber (TangentSpace S p) k) (t : orientationLineValue S p) r,
        (e (TensorProduct.tmul ℝ α t)).val r = t.val r • α

/-- Evaluation on each positive vector implements the canonical comparison. The
coefficient identity is the smooth bundle map in the two indicated atlases. -/
def density_identificationType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
  ∀ (S : SmoothManifold n a M),
    ∃ e : ∀ p, DensityLine S p ≃ₗ[ℝ] ↥(twistedFiberValue S n p),
      (∀ p (ρ : DensityLine S p) (r : DeterminantRay S p) (v : DeterminantLine S p),
        IsPositive r v → pairing p ((e p ρ).val r) v = ρ.val v) ∧
      ∀ (K : FiberCoordinates S) (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val)
        (p : c.source) (ρ : DensityLine S p.val),
        pairing p.val ((e p.val ρ).val (chartRay K c hc p)) (coordinateVector K c hc p) =
          densityCoefficient K c hc p ρ

def projection_properType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
  ∀ (S : SmoothManifold n a M), IsProperMap (projection S)

def cover_equivType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
  ∀ (S : SmoothManifold n a M) (P : Cover S)
    (hτ : IsSmoothMap P.manifold P.manifold (deck S)) (k : ℕ),
    Function.Injective (liftValue P (k := k)) ∧
      Set.range (liftValue P (k := k)) = {α | AntiInvariant P hτ α}

def regular_iffType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
  ∀ (S : SmoothManifold n a M) (C : CotangentBundle S) (P : Cover S)
    (A : CotangentBundle P.manifold) (r : ℕ∞) (k : ℕ) (ω : TwistedField S k),
    IsTwistedRegular C r k ω ↔ IsRegularField A r k (liftValue P ω)

/-- The same canonical identification applies to smooth and continuous density
fields and to the corresponding ordinary forms on the cover. -/
def density_top_formsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
  ∀ (S : SmoothManifold n a M) (e : ∀ p, DensityLine S p ≃ₗ[ℝ] ↥(twistedFiberValue S n p)),
    (∀ p (ρ : DensityLine S p) (r : DeterminantRay S p) (v : DeterminantLine S p),
      IsPositive r v → pairing p ((e p ρ).val r) v = ρ.val v) →
    ∀ (C : CotangentBundle S) (P : Cover S) (A : CotangentBundle P.manifold) (ρ : DensityField S),
      let α := liftValue P (fun p => e p (ρ p))
      (IsSmoothDensity ρ ↔ IsRegularField A ⊤ n α) ∧
      (_root_.SmoothManifolds.DensityIntegrationData.IsContinuousDensity ρ ↔
        IsContinuousField A n α)

def supportType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
  ∀ (S : SmoothManifold n a M) (P : Cover S) (k : ℕ) (ω : TwistedField S k),
    DifferentialForms.supportValue (liftValue P ω) = projection S ⁻¹' twistedSupport ω ∧
    (IsCompact (DifferentialForms.supportValue (liftValue P ω)) ↔ IsCompact (twistedSupport ω))

def exterior_derivativeType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
  ∀ (S : SmoothManifold n a M) (C : CotangentBundle S) (P : Cover S)
    (A : CotangentBundle P.manifold) (k : ℕ) (ω : TwistedField S k),
    IsTwistedRegular C ⊤ k ω →
      ∃! η : TwistedField S (k+1),
        IsTwistedDerivative C ω η ∧ IsTwistedRegular C ⊤ (k+1) η ∧
        liftValue P η = ExteriorDerivative.exteriorDerivativeValue A k (liftValue P ω)

end Specs.Geo06.TwistedFormsOnOrientationCover
