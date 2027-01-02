import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.CoreSpec
open NormalSpec NormalMapSpec
abbrev E (j : ℕ) := EuclideanSpace ℝ (Fin j)
abbrev Disk (j : ℕ) := ↥(Metric.closedBall (0 : E j) 1)
abbrev Sphere (j : ℕ) := ↥(Metric.sphere (0 : E j) 1)
abbrev Face (q r : ℕ) := Sphere q × Disk r
variable {n q r k : ℕ} {X : TopCat.{0}} {A : Oriented X}
def rim (x : Sphere q) : Disk q := ⟨x.val, x.property.le⟩
def center (r : ℕ) : Disk r := ⟨0, Metric.mem_closedBall_self zero_le_one⟩

structure ClassData (R : Representative n A) (q : ℕ) where
  e : C(Sphere q,R.M)
  g : C(Disk q,X)
  matchesRim : ∀ x, g (rim x) = R.f (e x)

structure Triv {Y : Type} [TopologicalSpace Y] (B : PlaneBundle ℝ X)
    (g : Y → X) (k : ℕ) where
  coord : ∀ y, V k ≃ₗ[ℝ] B.Fiber (g y)
  cont : Continuous (fun p : Y × V k => B.point (g p.1) (coord p.1 p.2))

structure Tube (M : Manifold) (q r : ℕ) where
  ext : E q × E r → M
  regular : ∀ p : Face q r, ContMDiffAt 𝓘(ℝ,E q × E r) M.model ∞ ext (p.1.val,p.2.val)
  embedded : Topology.IsEmbedding (fun p : Face q r => ext (p.1.val,p.2.val))
  inside : ∀ p : Face q r, ext (p.1.val,p.2.val) ∈ M.model.interior M
  immersion : ∀ p : Face q r, ∀ u : E q, ∀ v : E r, inner ℝ p.1.val u = 0 →
    mfderiv 𝓘(ℝ,E q × E r) M.model ext (p.1.val,p.2.val) (u,v) = 0 → u = 0 ∧ v = 0

variable {R : Representative n A}
def attach {M : Manifold} (a : Tube M q r) (p : Face q r) := a.ext (p.1.val,p.2.val)
abbrev target (R : Representative n A) := stabilized A R.b.extra

/-- Handle coordinates consist of the disk times the normal disk, followed
by two product collars of its attaching face. On the first collar use fH
and the transported target frame, on the second keep fa and the frame
constant and vary the stable comparison. The constant isomorphism at time
zero is used on the disk and first collar in these coordinates. -/
structure Extension (c : ClassData R q) (D : Triv (target R) c.g k)
    (a : Tube R.M q r) where
  H : C(Time × Face q r,R.M)
  start : ∀ p, H (0,p) = c.e p.1
  finish : ∀ p, H (1,p) = attach a p
  transport : Triv (target R) (fun z => R.f (H z)) k
  initial : ∀ p w, (target R).point _ (transport.coord (0,p) w) =
    (target R).point _ (D.coord (rim p.1) w)
  last : Triv (target R) (fun p => R.f (attach a p)) k
  terminal : ∀ p w, (target R).point _ (transport.coord (1,p) w) =
    (target R).point _ (last.coord p w)
  L : Time → Face q r → ((E q × E r) × V k) ≃ₗ[ℝ] (ℝ × V R.b.ambient)
  continuous : Continuous (fun z : (Time × Face q r) × ((E q × E r) × V k) =>
    L z.1.1 z.1.2 z.2)
  constant : ∀ p p', L 0 p = L 0 p'
  /-- Inward radius enters the handle in positive trace time.
  The inverse normal columns are those of the given oriented b.
  Orient the handle by this splitting, tangent first. -/
  boundary : ∀ p u v w, let s := inner ℝ p.1.val u
    L 1 p ((u,v),w) = (-s,
      derivative R.M R.b.emb (attach a p)
        (mfderiv 𝓘(ℝ,E q × E r) R.M.model a.ext (p.1.val,p.2.val)
          (u - s • p.1.val,v)) +
      ((R.b.iso (attach a p)).symm (last.coord p w)).val)

/-- Work on total spaces, including rounded sources with fixed faces.
An open neighborhood of the entire old boundary is left untouched. -/
def realization : Prop :=
  ∀ {X : TopCat.{0}} {A : Oriented X} {n : ℕ} (R : Representative n A)
    (q : ℕ), 1 ≤ q → 2 * (q-1) < n →
    ∀ m (c : Fin m → ClassData R q),
    (∀ i, ∃ k, Nonempty (Triv (target R) (c i).g k)) ∧
    ∀ (k : Fin m → ℕ) (D : ∀ i, Triv (target R) (c i).g (k i)),
    ∃ (a : Fin m → Tube R.M q (n-(q-1))) (U : Set R.M),
      IsOpen U ∧ bd R.M ⊆ U ∧ (∀ i p, attach (a i) p ∉ U) ∧
      Function.Injective (fun z : Fin m × Face q (n-(q-1)) => attach (a z.1) z.2) ∧
      ∀ i, Nonempty (Extension (c i) (D i) (a i))
end IndexGeometry.TOP08.CoreSpec
