import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.Pfaffian
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PullbackConnections

/-! Frame invariance, the covariant Leibniz rule, and the global Euler form. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Specs.Geo0702.Euler.PfaffianAlgebra

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
  SmoothManifolds.ExteriorData
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
open _root_.Geo0702.FrameData (BundleOrientation)
open _root_.Geo0702.BundleData (IsMetricCompatible)
open P202.ConnectionData
open scoped BigOperators

universe u v

variable {n l : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold l b N}

/-- Evaluation in the whole exterior algebra forgets the proof of the degree. -/
def valueAt {k : ℕ} (p : M) (ω : smoothFormValue S k) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace S p)) := ω.val p

abbrev SquareForms (S : SmoothManifold n a M) (r k : ℕ) :=
  formMatrixValue S k (Fin r) (Fin r)

def matrixDValue {r k : ℕ} (F : SquareForms S r k) : SquareForms S r (k+1) :=
  Matrix.of fun i j => exteriorDerivativeValue S k (F i j)

/-- The covariant differential in the column convention. -/
def covariantDValue {r k : ℕ} (A : SquareForms S r 1) (F : SquareForms S r k) :
    SquareForms S r (k+1) :=
  matrixDValue F + (Nat.add_comm 1 k ▸ gradedCommutatorValue A F)

abbrev covariantDType := type_of% @covariantDValue

/-- Pointwise simultaneous conjugation, allowing the change of frame to vary
over the base. The displayed coefficients are those of Qᵀ F Q. -/
def invarianceType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {m : ℕ} (k : Fin m → ℕ)
    (F G : (i : Fin m) → SquareForms S (2*m) (k i)),
    (∀ i, isSkewValue (F i)) →
    (∀ p : M, ∃ Q : Matrix (Fin (2*m)) (Fin (2*m)) ℝ,
      Q.transpose * Q = 1 ∧ Q.det = 1 ∧
      ∀ s i j, valueAt p (G s i j) =
        ∑ x, ∑ y, (Q x i * Q y j) • valueAt p (F s x y)) →
    polarizedPfaffianValue k G = polarizedPfaffianValue k F

/-- Increase the degree in a single slot. -/
def raisedDegree {m : ℕ} (k : Fin m → ℕ) (j : Fin m) (i : Fin m) : ℕ :=
  if i = j then k i + 1 else k i

def raisedSlot {m : ℕ} (k : Fin m → ℕ) (A : SquareForms S (2*m) 1)
    (F : (i : Fin m) → SquareForms S (2*m) (k i)) (j i : Fin m) :
    SquareForms S (2*m) (raisedDegree k j i) :=
  if h : i = j then
    cast (congrArg (SquareForms S (2*m)) (by simp [raisedDegree, h]))
      (covariantDValue A (F i))
  else cast (congrArg (SquareForms S (2*m)) (by simp [raisedDegree, h])) (F i)

/-- The sign is the sum of the degrees in all preceding slots. -/
def covariantLeibnizType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {m : ℕ} (k : Fin m → ℕ)
    (A : SquareForms S (2*m) 1) (F : (i : Fin m) → SquareForms S (2*m) (k i)),
    isSkewValue A → (∀ i, isSkewValue (F i)) → ∀ p : M,
    valueAt p (exteriorDerivativeValue S (∑ i, k i) (polarizedPfaffianValue k F)) =
      ∑ j, (-1 : ℝ) ^ (∑ i ∈ Finset.univ.filter (· < j), k i) •
        valueAt p (polarizedPfaffianValue (raisedDegree k j) (raisedSlot k A F j))

/-- Polarized forms commute with restriction and with arbitrary smooth pullback. -/
def polarizedPullbackType : Prop :=
  ∀ {n l : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold l b N}
    (f : N → M) (hf : IsSmoothMap T S f) {m : ℕ} (k : Fin m → ℕ)
    (F : (i : Fin m) → SquareForms S (2*m) (k i)),
    pullbackValue f hf (∑ i, k i) (polarizedPfaffianValue k F) =
      polarizedPfaffianValue k (fun s => Matrix.of fun i j =>
        pullbackValue f hf (k s) (F s i j))

def bianchiType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {r : ℕ} (A : SquareForms S r 1),
    covariantDValue A (curvatureMatrixValue A) = 0

def localClosedType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {m : ℕ} (A : SquareForms S (2*m) 1),
    isSkewValue A → exteriorDerivativeValue S (2*m) (eulerFormValue (curvatureMatrixValue A)) = 0

section Bundle

variable {m : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
  {B : SmoothVectorBundle S (2*m) ι E}

/-- The normalized Euler form is characterized by all of its positive
orthonormal frame formulas. -/
def IsEulerForm (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (hC : IsMetricCompatible C g.form)
    (ω : smoothFormValue S (2*m)) : Prop :=
  ∀ (U : Set M) (hU : IsOpen U) (e : LocalFrame B U hU)
    (he : isPositiveOrthonormalValue g o e),
    pullbackValue Subtype.val (frameDomainValue S U hU).smooth_inclusion (2*m) ω =
      localEulerFormValue hm g o C hC e he

def globalEulerType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {m : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (hC : IsMetricCompatible C g.form),
    ∃! ω, IsEulerForm hm g o C hC ω ∧ exteriorDerivativeValue S (2*m) ω = 0

/-- Naturality for the actual smooth pullback bundle and connection. The metric
and orientation on its fibers are the pullbacks under the fiber identifications. -/
def naturalEulerType : Prop :=
  ∀ {n l : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold l b N}
    {m : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (hC : IsMetricCompatible C g.form)
    (f : N → M) (hf : IsSmoothMap T S f),
    let P := P202.PullbackData.bundle B T f hf
    letI := P.space.topology
    let D := P202.Geometry.PullbackConnections.pullback B f hf P C
    ∀ (g' : SmoothFiberMetric P.space.bundle) (o' : BundleOrientation P.space.bundle)
      (hD : IsMetricCompatible D g'.form),
      (∀ q, g'.form q = g.form (f q)) → (∀ q, o'.fiber q = o.fiber (f q)) →
      ∀ ω, IsEulerForm hm g o C hC ω →
        IsEulerForm hm g' o' D hD (pullbackValue f hf (2*m) ω)

end Bundle

end Specs.Geo0702.Euler.PfaffianAlgebra
