import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.SegmentExtension
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexData

set_option autoImplicit false

namespace Specs.Geo0702.Index.ParallelReduction

open Set Filter
open scoped Topology ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.FrameData SmoothManifolds.BundleData
open P202.ConnectionData P202.CurveConnectionData P202.CurvatureData
  P202.GeodesicData P202.LeviCivitaData P202.MetricData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)} {a b : ℝ}

def dot (x y : Euclidean n) : ℝ := ∑ i, x i * y i

/-- An orthonormal parallel trivialization on an open interval. -/
structure Frame (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S) where
  atTime : (t : ℝ) → Euclidean n ≃ₗ[ℝ] TangentSpace S (q t).1
  parallel : ∀ x t, t ∈ I.carrier →
    HasCovariantDerivativeAt C (fun s => (q s).1) (fun s => atTime s x) t 0
  orthonormal : ∀ t ∈ I.carrier, ∀ x y,
    pairing g (q t).1 (atTime t x) (atTime t y) = dot x y

noncomputable def radial (R : CurvatureTensor S)
    (q : ℝ → Phase S) (P : (t : ℝ) → Euclidean n ≃ₗ[ℝ] TangentSpace S (q t).1)
    (t : ℝ) (x : Euclidean n) : Euclidean n :=
  (P t).symm (R.val (q t).1 (P t x) (q t).2 (q t).2)

/-- The linear identification with coordinate fields on the same closed interval. -/
def coordinates (γ : Segment C a b)
    (P : (t : Icc a b) → Euclidean n ≃ₗ[ℝ] TangentSpace S (γ.phase t).1) :
    γ.Field ≃ₗ[ℝ] (Icc a b → Euclidean n) where
  toFun V t := (P t).symm (V t)
  invFun x t := P t (x t)
  left_inv V := funext fun t => (P t).apply_symm_apply (V t)
  right_inv x := funext fun t => (P t).symm_apply_apply (x t)
  map_add' V W := funext fun t => (P t).symm.map_add (V t) (W t)
  map_smul' c V := funext fun t => (P t).symm.map_smul c (V t)

noncomputable def clampCoordinates (γ : Segment C a b) (x : Icc a b → Euclidean n) :
    ℝ → Euclidean n := fun t => x (projIcc a b γ.ordered.le t)

def HasCoordinateRegularity (m : ℕ∞) (x : ℝ → Euclidean n) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ∃ f, ContDiffAt ℝ m f t ∧ x =ᶠ[𝓝[J] t] f

/-- Initial value and one-sided covariant derivative give a linear parametrization. -/
def JacobiInitialData : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ {a b : ℝ} (γ : Segment C a b),
    ∃ e : jacobiFields γ R ≃ₗ[ℝ]
      (TangentSpace S (γ.phase γ.left).1 × TangentSpace S (γ.phase γ.left).1),
      ∀ (J : jacobiFields γ R) (V : γ.Field), γ.IsJacobiJet R J.val V →
        e J = (J.val γ.left, V γ.left)

/-- The terminal-value map on initial derivatives with initial position zero. -/
def terminalValue {R : CurvatureTensor S} (γ : Segment C a b)
    (e : jacobiFields γ R ≃ₗ[ℝ]
      (TangentSpace S (γ.phase γ.left).1 × TangentSpace S (γ.phase γ.left).1)) :
    TangentSpace S (γ.phase γ.left).1 →ₗ[ℝ] TangentSpace S (γ.phase γ.right).1 where
  toFun w := (e.symm (0, w)).val γ.right
  map_add' x y := by
    have h : ((0 : TangentSpace S (γ.phase γ.left).1), x + y) = (0, x) + (0, y) := by simp
    rw [h, map_add]
    rfl
  map_smul' c x := by
    have h : ((0 : TangentSpace S (γ.phase γ.left).1), c • x) = c • (0, x) := by simp
    rw [h, map_smul]
    rfl

def EndpointMultiplicity : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ {t : ℝ} (γ : Segment C 0 t),
    ∃ e : jacobiFields γ R ≃ₗ[ℝ]
      (TangentSpace S (γ.phase γ.left).1 × TangentSpace S (γ.phase γ.left).1),
      (∀ (J : jacobiFields γ R) (V : γ.Field), γ.IsJacobiJet R J.val V →
        e J = (J.val γ.left, V γ.left)) ∧
      Nonempty (fixedEndpoints γ (jacobiFields γ R) ≃ₗ[ℝ] (terminalValue γ e).ker) ∧
      multiplicity γ R = Module.rank ℝ (terminalValue γ e).ker ∧
      multiplicity γ R ≤ (n : Cardinal)

/-- On an open extension, a parallel orthonormal frame supplies the closed-interval
coordinate formulas. Smoothness is taken on the open extension. -/
def ParallelReductionStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
      (hq : IsGeodesicOn S C I.carrier q) {a b : ℝ} (hab : a < b)
      (hsub : Icc a b ⊆ I.carrier),
    let γ := restrictSegmentValue C I q hq hab hsub
    ∃ F : Frame g C I q,
    let P := F.atTime
    let A := radial R q P
    let B := coordinates γ (fun t => P t.val)
    let X := fun V : γ.Field => clampCoordinates γ (B V)
    (∀ x O hO (f : LocalFrame (tangentBundle S) O hO),
      ContDiffOn ℝ ∞ (coefficientsAlong f (fun t => (q t).1) (fun t => P t x))
        (I.carrier ∩ {t | (q t).1 ∈ O})) ∧
    (∀ i j : Fin n, ContDiffOn ℝ ∞ (fun t => A t (Pi.single j 1) i) I.carrier) ∧
    (∀ t ∈ I.carrier, ∀ x y, dot (A t x) y = dot x (A t y)) ∧
    (∀ m (V : γ.Field) (J : Set ℝ), J ⊆ Icc a b →
      (FieldRegularOn m γ V J ↔ HasCoordinateRegularity m (X V) J)) ∧
    (∀ (V : γ.Field) (J : Set ℝ), J ⊆ Icc a b →
      ∀ (t : Icc a b), t.val ∈ J → UniqueDiffWithinAt ℝ J t.val →
      ∀ w : Euclidean n, HasDerivWithinAt (X V) w J t.val ↔
        HasCovariantDerivativeWithinAt C (baseCurve γ) (extendField γ V) J t.val
          (P (projIcc a b hab.le t.val).val w)) ∧
    (∀ (V W : γ.Field) (m : ℕ∞), 1 ≤ m → IsPiecewiseRegular m γ V →
      IsPiecewiseRegular m γ W →
      indexIntegral g R γ V W =
        ∫ t in a..b, (dot (deriv (X V) t) (deriv (X W) t) -
          dot (A t (X V t)) (X W t))) ∧
    (∀ J V : γ.Field, γ.IsJacobiJet R J V ↔
      ∀ t ∈ Icc a b, HasDerivWithinAt (X J) (X V t) (Icc a b) t ∧
        HasDerivWithinAt (X V) (-(A t (X J t))) (Icc a b) t) ∧
    (∃ U : (Euclidean n × Euclidean n) → ℝ → Euclidean n,
      ContDiffOn ℝ ∞ (fun z : ℝ × (Euclidean n × Euclidean n) => U z.2 z.1)
        (I.carrier ×ˢ univ) ∧
      ∀ d, U d a = d.1 ∧ deriv (U d) a = d.2 ∧
        ∀ t ∈ I.carrier, HasDerivAt (deriv (U d)) (-(A t (U d t))) t) ∧
    (pairing g (q a).1 (q a).2 (q a).2 = 1 →
      ∃ i : Fin n, (∀ t ∈ I.carrier, P t (Pi.single i 1) = (q t).2) ∧
      ∀ t ∈ I.carrier, ∀ x,
        (pairing g (q t).1 (P t x) (q t).2 = 0 ↔ x i = 0) ∧ A t x i = 0)

end Specs.Geo0702.Index.ParallelReduction
