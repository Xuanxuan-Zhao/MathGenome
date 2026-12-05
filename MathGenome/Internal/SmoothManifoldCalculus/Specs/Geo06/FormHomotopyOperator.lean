import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DeRhamComplex
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.DeRham.HomotopyOperator

/-! The time-first form homotopy operator of GEO-06 C04.05. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Specs.Geo06.FormHomotopyOperator

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.DeRhamData
  _root_.SmoothManifolds.HomotopyData
open Specs.Geo06.DeRhamComplex

attribute [local irreducible] _root_.SmoothManifolds.TangentData.smoothGermAlgebra
  _root_.SmoothManifolds.TangentData.pointDerivations

universe u

section
variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}
  {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
  {A : CotangentBundle T} {E : ∀ k, FormBundle A k}
  {F : M × UnitInterval → N}

/-- Joint ambient extension at every point of the actual chart cylinder. -/
def JointSmooth (C : CotangentBundle S) (k : ℕ) (η : UnitInterval → Field S k) : Prop :=
  ∀ (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (I : Index n k),
    LocallyContDiffAlong (⊤ : ℕ∞)
      (fun z : c.source × UnitInterval => Fin.snoc (c z.1.val).val z.2.val)
      (fun z => coefficients C k c hc (η z.2) z.1 I)

/-- The two components of the intrinsic cylinder differential give the
differential of each joint ambient representative, also at the endpoints. -/
def IsCylinderDifferential (C : CotangentBundle S) (A : CotangentBundle T)
    (D : HomotopyDifferentials S T F) : Prop :=
  ∀ (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val)
    (d : ModelChart m b N) (hd : d ∈ T.smoothStructure.val)
    (U : Set (Euclidean (n+1))), IsOpen U →
    ∀ (G : Euclidean (n+1) → Euclidean m), ContDiffOn ℝ (⊤ : ℕ∞) G U →
    (∀ q : {q : M × UnitInterval | q.1 ∈ c.source ∧ F q ∈ d.source},
      Fin.snoc (c q.val.1).val q.val.2.val ∈ U →
        G (Fin.snoc (c q.val.1).val q.val.2.val) = (d (F q.val)).val) →
    ∀ (p : M) (hp : p ∈ c.source) (t : UnitInterval) (hq : F (p,t) ∈ d.source),
    Fin.snoc (c p).val t.val ∈ U →
    ∀ (v : TangentSpace S p) (r : ℝ),
    A.tangent.fiberCoordinates.equiv d hd (F (p,t)) hq (D.spatial t p v + r • D.velocity p t) =
      fderiv ℝ G (Fin.snoc (c p).val t.val)
        (Fin.snoc (C.tangent.fiberCoordinates.equiv c hc p hp v) r)

/-- Degree zero of the lowering operator takes values in the negative-degree
zero space of the ordinary de Rham complex. -/
def degreeZeroValue (J : Calculus A E) : J.forms 0 →ₗ[ℝ] (ULift.{u} (Fin 0) → ℝ) :=
  0

abbrev degreeZeroType := type_of% @degreeZeroValue

/-- Slice pullbacks and the real-linear operator integrating the unique
time-first component, on the canonical spaces of smooth forms. -/
structure Operator (K : Calculus C B) (J : Calculus A E)
    (F : M × UnitInterval → N) where
  slices : ∀ t : UnitInterval, IsSmoothMap S T (fun p => F (p,t))
  pullback : ∀ t : UnitInterval, Pullback K J (fun p => F (p,t)) (slices t)
  differential : HomotopyDifferentials S T F
  differential_correct : IsCylinderDifferential C A differential
  integrate : ∀ k, J.forms (k+1) →ₗ[ℝ] K.forms k
  alpha_eq_pullback : ∀ k (ω : J.forms k) t,
    alpha differential ω.val t = ((pullback t).forms k ω).val
  alpha_smooth : ∀ k (ω : J.forms k),
    JointSmooth C k (fun t => alpha differential ω.val t)
  alpha_integrable : ∀ k (ω : J.forms k)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (p : c.source) (I : Index n k),
    IntervalIntegrable
      (fun t => coefficients C k c hc (alpha differential ω.val (intervalTime t)) p I)
      MeasureTheory.volume 0 1
  beta_smooth : ∀ k (ω : J.forms (k+1)),
    JointSmooth C k (fun t => beta C differential ω.val t)
  decomposition : ∀ k (ω : J.forms (k+1)) (t : UnitInterval) (p : M),
    HasDtFirstDecomposition C differential ω.val t p (beta C differential ω.val t p) ∧
    ∀ β : Fiber (TangentSpace S p) k,
      HasDtFirstDecomposition C differential ω.val t p β → β = beta C differential ω.val t p
  coefficient_integral : IsCoefficientIntegral K J differential integrate
  derivative_integral : ∀ k (ω : J.forms (k+1))
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (p : c.source) (I : Index n (k+1)),
    IntervalIntegrable (fun t =>
      coefficients C (k+1) c hc (K.D k (beta C differential ω.val (intervalTime t))) p I)
        MeasureTheory.volume 0 1 ∧
    coefficients C (k+1) c hc (K.D k (integrate k ω).val) p I =
      ∫ t in (0 : ℝ)..1,
        coefficients C (k+1) c hc (K.D k (beta C differential ω.val (intervalTime t))) p I
  chain : IsChainHomotopy K J differential integrate

end

/-- Application to specified canonical realizations, for use with already
constructed form bundles and de Rham complexes. -/
def homotopy_operator_of_calculiType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    {A : CotangentBundle T} {E : ∀ k, FormBundle A k}
    (K : CanonicalCalculus C B) (J : CanonicalCalculus A E)
    (F : M × UnitInterval → N), IsSmoothHomotopy S T F → Nonempty (Operator K.val J.val F)

/-- The operator for a smooth homotopy between arbitrary ordinary manifolds.
The bundles and canonical calculi are constructed for the given manifolds. -/
def homotopy_operatorType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (F : M × UnitInterval → N), IsSmoothHomotopy S T F →
    ∃ (C : CotangentBundle S) (B : ∀ k, FormBundle C k)
      (A : CotangentBundle T) (E : ∀ k, FormBundle A k)
      (K : CanonicalCalculus C B) (J : CanonicalCalculus A E),
      Nonempty (Operator K.val J.val F)

end Specs.Geo06.FormHomotopyOperator
