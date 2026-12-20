import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.AugmentedConnection
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Models

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.Geo0702.Immersion.QuadricDevelopment

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BundleData
  SmoothManifolds.TangentData SmoothManifolds.FrameData SmoothManifolds.MapData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open Specs.Geo0702.Immersion.ImmersionData (NormalData)
open Specs.Geo0702.Immersion.FundamentalData
open Specs.Geo0702.Immersion.AugmentedConnection (pairingValue)

universe u v w

/-- Ambient pseudo-Euclidean pairing. Coordinate zero is the time coordinate
in the negative-curvature model. -/
def ambientValue (d : ℕ) (c : ℝ) : LinearMap.BilinForm ℝ (Euclidean (d + 1)) :=
  ∑ i : Fin (d + 1), (if i = 0 ∧ c < 0 then -1 else 1 : ℝ) •
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

abbrev AmbientType := type_of% (@ambientValue)

/-- Coordinatewise derivative of an ambient-valued map on the open set.
Totalization here computes the same germ at every point of the domain. -/
def flatDerivativeValue {d n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {U : Set M}
    (F : U → Euclidean (d + 1)) (q : U) (x : TangentSpace S q.val) : Euclidean (d + 1) :=
  fun i => scalarDerivative S (totalize (fun z : U => F z i)) q.val x

abbrev FlatDerivativeType := type_of% (@flatDerivativeValue)

/-- The moving-frame identities in the ambient coordinates of an embedded quadric.
The projected flat derivative is the induced connection in these coordinates. -/
def Develops
    {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (N : NormalData B) (c : ℝ)
    {U : Set M}
    (T : ∀ q : U, ((TangentSpace S q.val × E q.val) × ℝ) ≃ₗ[ℝ] Euclidean (n + k + 1)) :
    Prop :=
      let G := ambientValue (n + k) c
      let f : U → Euclidean (n + k + 1) := fun q => T q (0, 1)
      let J := fun (q : U) (x : TangentSpace S q.val) => T q ((x, 0), 0)
      let Φ := fun (q : U) (ξ : E q.val) => T q ((0, ξ), 0)
      let project := fun (q : U) (z : Euclidean (n + k + 1)) => z - (c * G (f q) z) • f q
      let normal := fun (q : U) (z : Euclidean (n + k + 1)) => Φ q ((T q).symm z).1.2
      (∀ (q : U) s t, G (T q s) (T q t) = pairingValue (sumPairingValue g N q.val) c s t) ∧
      (∀ (Y : Field S) (ξ : Section B) (b : GlobalSmooth S) (i : Fin (n + k + 1)),
        SmoothOnBase S (totalize (fun q : U => T q ((Y.val q.val, ξ.val q.val), b.val q.val) i)) U) ∧
      (∀ q, G (f q) (f q) = 1 / c ∧ (c < 0 → 0 < f q 0)) ∧
      (∀ q x, flatDerivativeValue (S := S) f q x = J q x) ∧
      (∀ q, Set.range (fun s : TangentSpace S q.val × E q.val => T q (s, 0)) =
        {z | G (f q) z = 0}) ∧
      (∀ q x y, G (J q x) (J q y) = pairing g q.val x y) ∧
      (∀ q ξ η, G (Φ q ξ) (Φ q η) = N.metric.form q.val ξ η) ∧
      (∀ q, Set.range (Φ q) = {z | G (f q) z = 0 ∧ ∀ x, G (J q x) z = 0}) ∧
      ∀ (q : U) (X Y : Field S) (ξ : Section B),
        project q (flatDerivativeValue (S := S)
          (fun z : U => T z ((Y.val z.val, ξ.val z.val), 0)) q (X.val q.val)) =
          T q (((C.cov X Y).val q.val - shapeValue g N q.val (ξ.val q.val) (X.val q.val),
            (N.connection.cov X ξ).val q.val + N.form q.val (X.val q.val) (Y.val q.val)), 0) ∧
        normal q (project q (flatDerivativeValue (S := S)
          (fun z : U => J z (Y.val z.val)) q (X.val q.val))) =
          Φ q (N.form q.val (X.val q.val) (Y.val q.val)) ∧
        normal q (project q (flatDerivativeValue (S := S)
          (fun z : U => Φ z (ξ.val z.val)) q (X.val q.val))) =
          Φ q ((N.connection.cov X ξ).val q.val)

/-- A local quadric development in signed ambient coordinates. -/
def Development : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E},
  ∀ (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (N : NormalData B) (c : ℝ),
    c ≠ 0 → 2 ≤ n + k → equationsValue g C hC N c →
    ∀ p : M, ∃ (U : Set M) (_hU : IsOpen U) (_hp : p ∈ U)
      (T : ∀ q : U, ((TangentSpace S q.val × E q.val) × ℝ) ≃ₗ[ℝ] Euclidean (n + k + 1)),
      Develops g C N c T

open P202.SpaceFormData (Sphere)
open P202.HyperboloidData (Ambient upperSheet lorentz)
open Specs.Geo0702.Core.Models (radiusValue)

/-- The signed linear coordinates give the literal sphere and future
hyperboloid of the prescribed curvature, with their ambient pairings. -/
def LiteralModels : Prop :=
  (∀ (d : ℕ) (c : ℝ), 0 < c →
    ∃ L : Euclidean (d + 1) ≃ₗ[ℝ] P202.SpaceFormData.E (d + 1),
      (∀ x y, inner ℝ (L x) (L y) = ambientValue d c x y) ∧
      ∀ x, L x ∈ Metric.sphere 0 (radiusValue c) ↔ ambientValue d c x x = 1 / c) ∧
  (∀ (d : ℕ) (c : ℝ), c < 0 →
    ∃ L : Euclidean (d + 1) ≃ₗ[ℝ] Ambient d,
      (∀ x y, lorentz (L x) (L y) = ambientValue d c x y) ∧
      ∀ x, L x ∈ upperSheet d (radiusValue c) ↔
        ambientValue d c x x = 1 / c ∧ 0 < x 0)


open P202.SpaceFormData (EuclideanModel SphericalModel)
open P202.HyperboloidData (Hyperboloid)
open Specs.Geo0702.Core.Models
  (HyperboloidModel sphericalDifferentialValue hyperboloidDifferentialValue)
open Filter

/-- Across different universe levels, the differential is characterized by
pullback of germs on derivation tangent spaces. -/
def PullsBackGerms {n d : ℕ} {M : Type u} {Q : Type}
    [TopologicalSpace M] [TopologicalSpace Q]
    (S : SmoothManifold n .euclidean M) (R : SmoothManifold d .euclidean Q)
    (f : M → Q) (D : ∀ q, TangentSpace S q →ₗ[ℝ] TangentSpace R (f q)) : Prop :=
  ∀ q v (h : SmoothGerm R (f q)) (j : SmoothGerm S q) (r : Q → ℝ),
    Germ.ofFun r = h.val → Germ.ofFun (r ∘ f) = j.val → (D q v).val h = v.val j

/-- The same developed position in the actual smooth spherical and
hyperbolic models, with the actual differential in the model's tangent
coordinates. The open inclusion identifies the source tangent fibers. -/
def IntoQuadric : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (N : NormalData B) (c : ℝ),
    c ≠ 0 → 2 ≤ n + k → equationsValue g C hC N c →
    ∀ p : M, ∃ (U : Set M) (hU : IsOpen U) (_hp : p ∈ U)
      (R : SmoothManifold n .euclidean U) (hi : IsSmoothMap R S Subtype.val)
      (T : ∀ q : U, ((TangentSpace S q.val × E q.val) × ℝ) ≃ₗ[ℝ] Euclidean (n + k + 1)),
      R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (openSubsetAtlas S.smoothStructure.val U hU) ∧
      Develops g C N c T ∧
      let F := fun q : U => T q (0, 1)
      let I := SmoothManifolds.differential R S Subtype.val hi
      let dF := fun (q : U) (v : TangentSpace R q) => T q ((I q v, 0), 0)
      (∀ q, Function.Bijective (I q)) ∧
      (0 < c → ∀ {A : EuclideanModel (n + k + 1)}
        (Q : SphericalModel (n + k) (radiusValue c) A),
        ∃ (f : U → Sphere (n + k) (radiusValue c))
          (D : ∀ q, TangentSpace R q →ₗ[ℝ] TangentSpace Q.manifold (f q)),
          IsSmoothMap R Q.manifold f ∧ PullsBackGerms R Q.manifold f D ∧
          (∀ q, (f q).val = WithLp.toLp 2 (F q)) ∧
          (∀ q v, sphericalDifferentialValue Q (f q) (D q v) = WithLp.toLp 2 (dF q v)) ∧
          (∀ q, Function.Injective (D q)) ∧
          (∀ q v w, pairing Q.metric (f q) (D q v) (D q w) =
            pairing g q.val (I q v) (I q w)) ∧
          ∀ q, Set.range (sphericalDifferentialValue Q (f q)) =
            Set.range (fun s : TangentSpace S q.val × E q.val => WithLp.toLp 2 (T q (s, 0)))) ∧
      (c < 0 → ∀ (Q : HyperboloidModel (n + k) (radiusValue c)),
        ∃ (f : U → Hyperboloid (n + k) (radiusValue c))
          (D : ∀ q, TangentSpace R q →ₗ[ℝ] TangentSpace Q.manifold (f q)),
          IsSmoothMap R Q.manifold f ∧ PullsBackGerms R Q.manifold f D ∧
          (∀ q, (f q).val = ((fun i => F q i.succ), F q 0)) ∧
          (∀ q v, hyperboloidDifferentialValue Q.manifold (f q) (D q v) =
            ((fun i => dF q v i.succ), dF q v 0)) ∧
          (∀ q, Function.Injective (D q)) ∧
          (∀ q v w, pairing Q.metric (f q) (D q v) (D q w) =
            pairing g q.val (I q v) (I q w)) ∧
          ∀ q, Set.range (hyperboloidDifferentialValue Q.manifold (f q)) =
            Set.range (fun s : TangentSpace S q.val × E q.val =>
              ((fun i => T q (s, 0) i.succ), T q (s, 0) 0)))

end Specs.Geo0702.Immersion.QuadricDevelopment
