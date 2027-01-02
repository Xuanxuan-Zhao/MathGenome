import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.EvenFrame

noncomputable section
open scoped Manifold unitInterval
open Set
namespace IndexGeometry.TOP08.EvenNormalTransition
open GEO12 NormalMapSpec TOP05.BordismSpec NormalSpec MiddleSpec
open Columns P202Specs.SpheresDisks
set_option maxHeartbeats 1600000
variable {n : ℕ} {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
  (R : Representative (2*(n+1)) A) (S : Sphere (n+1)) (c : Core S.P R.M Z R.f)

def differential (x : S.P) : Tangent S.P x →ₗ[ℝ] V R.b.ambient :=
  (derivative R.M R.b.emb (c.u x)).comp
    (mfderiv S.P.model R.M.model c.u x).toLinearMap

abbrev Cone (n : ℕ) := Bool × I × sphere n

/-- true is north. The disk radius t runs from the pole to the equator. -/
structure Charts (S : Sphere (n+1)) where
  point : C(Cone n,S.P)
  coord : ∀ b t x, S.e (point (b,t,x)) =
    Fin.cons (if b then Real.sqrt (1-t.val^2) else -Real.sqrt (1-t.val^2))
      (fun i => t.val * x.val i)
  onto : Function.Surjective point
  fibers : ∀ b t x d u y, point (b,t,x) = point (d,u,y) ↔
    t = u ∧ (t = 0 ∨ x = y) ∧ (t = 1 ∨ b = d)

/-- The two projections of the radial thickening, with the tangent
projection followed by the immersed differential. -/
structure Splitting (hk : 3 ≤ n+1) where
  T : S.P → MiddleSpec.Columns R
  B : S.P → V (2*(n+1)) →ₗ[ℝ] E (n+1)
  contT : Continuous (fun p : S.P × V (2*(n+1)) => T p.1 p.2)
  contB : Continuous (fun p : S.P × V (2*(n+1)) => B p.1 p.2)
  tangent : ∀ x v w, T x (radial S hk x v w) = differential R S c x v
  normal : ∀ x v w, B x (radial S hk x v w) = WithLp.toLp 2 w

def normalSpace (x : S.P) : Set (V R.b.ambient) :=
  {z | z ∈ range (derivative R.M R.b.emb (c.u x)) ∧
    ∀ v, ∑ i, z i * differential R S c x v i = 0}

abbrev Frame (k m : ℕ) := EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)

structure Presentation (hk : 3 ≤ n+1) where
  charts : Charts S
  split : Splitting R S c hk
  N : Cone n → Frame (n+1) R.b.ambient
  cont : Continuous (fun p : Cone n × E (n+1) => N p.1 p.2)
  image : ∀ z, range (fun w => (N z w).ofLp) = normalSpace R S c (charts.point z)
  pole : ∀ b x y, N (b,0,x) = N (b,0,y)
  a : C(sphere n, GroupSpace (n+1) true)
  change : ∀ x w, N (true,1,x) (iso (a x).val w) = N (false,1,x) w

variable {R S c} {hk : 3 ≤ n+1}

def Presentation.sectionMap (P : Presentation R S c hk) (p : sphere n) :
    C(sphere n,sphere n) := by
  have h : Continuous (fun x => op (P.a x).val) :=
    (continuous_induced_rng (f := op) (g := fun x => (P.a x).val)).mp
      (continuous_subtype_val.comp P.a.continuous)
  exact ⟨fun x => ⟨iso (P.a x).val p.val, by
    simpa only [Metric.mem_sphere,dist_zero_right,LinearIsometryEquiv.norm_map] using p.property⟩,
    by exact (h.clm_apply (continuous_const (y := p.val))).subtype_mk _⟩

def Presentation.euler (P : Presentation R S c hk) (p : sphere n) : ℤ :=
  P202Specs.Degree.degree n (TopCat.ofHom (P.sectionMap p))

def identity (n : ℕ) : GroupSpace (n+1) true :=
  ⟨LinearIsometryEquiv.refl ℝ _, fun _ => by
    change 0 < LinearMap.det (LinearMap.id : Module.End ℝ (E (n+1)))
    simp⟩

namespace Spec
def presentation : Prop :=
  ∀ {n : ℕ} (hk : 4 ≤ n+1), Even (n+1) → ∀ {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    (R : Representative (2*(n+1)) A) (S : Sphere (n+1)) (c : Core S.P R.M Z R.f),
    Immersion S.P R.M c.u → (∀ x, c.u x ∈ R.M.model.interior R.M) →
    Nonempty (Presentation R S c (Nat.le_trans (by decide : 3 ≤ 4) hk))

def stableNull : Prop :=
  ∀ {n : ℕ} (hk : 4 ≤ n+1), Even (n+1) → ∀ {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    (R : Representative (2*(n+1)) A) (S : Sphere (n+1)) (c : Core S.P R.M Z R.f),
    Immersion S.P R.M c.u → (∀ x, c.u x ∈ R.M.model.interior R.M) →
    ∀ P : Presentation R S c (Nat.le_trans (by decide : 3 ≤ 4) hk), EvenFrameSpec.StablyNull P.a

def glue : Prop :=
  ∀ {n : ℕ} (hk : 4 ≤ n+1), Even (n+1) → ∀ {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    (R : Representative (2*(n+1)) A) (S : Sphere (n+1)) (c : Core S.P R.M Z R.f),
    Immersion S.P R.M c.u → (∀ x, c.u x ∈ R.M.model.interior R.M) →
    ∀ P : Presentation R S c (Nat.le_trans (by decide : 3 ≤ 4) hk),
    P.a.Homotopic (ContinuousMap.const _ (identity n)) →
    ∃ M, Actual R ⟨c.u,c.disk,c.rim⟩ M ∧
      ∀ x v, M x (radial S (Nat.le_trans (by decide : 3 ≤ 4) hk) x v 0) = differential R S c x v

end Spec
end IndexGeometry.TOP08.EvenNormalTransition
