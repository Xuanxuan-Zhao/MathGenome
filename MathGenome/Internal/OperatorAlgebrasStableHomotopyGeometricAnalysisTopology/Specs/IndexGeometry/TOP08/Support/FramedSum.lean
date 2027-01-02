import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Intersections

noncomputable section
namespace IndexGeometry.TOP08.FramedSumSpec
open Quadratic Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] {n : ℕ}
abbrev Letter (G : Type) (n : ℕ) := Fin n × G × Bool
def coeff (x : Letter G n) : Lambda G :=
  MonoidAlgebra.single x.2.1 (if x.2.2 then -1 else 1)
def column (w : List (Letter G n)) (i : Fin n) : Lambda G :=
  (w.map fun x => if x.1 = i then coeff x else 0).sum
def crossTerms (L : Fin n → Fin n → Lambda G) (v w : List (Letter G n)) :=
  (v.map fun x => (w.map fun y => bar (coeff x) * L x.1 y.1 * coeff y).sum).sum
def doubles (L : Fin n → Fin n → Lambda G) (d : Fin n → Lambda G) :
    List (Letter G n) → Lambda G
  | [] => 0
  | x :: w => bar (coeff x) * d x.1 * coeff x + doubles L d w + crossTerms L [x] w

def expansion : Prop :=
  ∀ (G : Type) [Group G] (n k : ℕ),
    (∀ a : Fin n → Lambda G, ∃ w : List (Letter G n), column w = a) ∧
    ∀ (L : Fin n → Fin n → Lambda G) (d : Fin n → Lambda G),
    (∀ i, L i i = d i + epsilon G k * bar (d i)) →
    (∀ v w, doubles L d (v ++ w) = doubles L d v + doubles L d w + crossTerms L v w) ∧
    ∀ (i : Fin n) (w : List (Letter G n)), (∀ x ∈ w, x.1 = i) →
      project k (doubles L d w) = project k (bar (column w i) * d i * column w i)

abbrev Disk (k : ℕ) := ↥(Metric.closedBall (0 : E (k+1)) 1)
abbrev Time := unitInterval
/-- Use cube coordinates for cutting the disk. The radial identification
on its boundary is recorded separately in Euclidean coordinates. -/
structure Sphere (P : Space) where
  closed : ClosedSpace P
  u : GEO12.Orientation P
  pos : 3 ≤ P.dim
  radial : P → E (P.dim+1)
  smooth : ContMDiff P.model 𝓘(ℝ,E (P.dim+1)) ∞ radial
  regular : ∀ x, Function.Injective (NormalSpec.derivative P radial x)
  emb : Topology.IsEmbedding radial
  onto : Set.range radial = {v | ∑ i, (v i)^2 = 1}
  positive : ∀ x (a : Frame P x), u.sign x a =
    NormalSpec.polarity (Matrix.of fun i j : Fin (P.dim+1) =>
      (Fin.cons (α := fun _ : Fin (P.dim+1) => E (P.dim+1)) (radial x) (fun l => NormalSpec.derivative P radial x (a l)) j) i).det
  rim : C(P, Disk P.dim)
  boundary : Set.range rim = {v | ‖v.val‖ = 1}
  coord : ∀ x, (rim x).val = ‖radial x‖⁻¹ • radial x

variable {P : Space} {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} (S : Sphere P) (R : NormalMapSpec.Representative m A) (b : R.M)

structure Core where
  lift : C(P, Total b)
  fill : C(Disk P.dim, X)
  edge : ∀ x, fill (S.rim x) = R.f (baseMap lift x)

variable {S R b}
def Related (a c : Core S R b) : Prop :=
  ∃ H : a.lift.Homotopy c.lift, ∃ K : a.fill.Homotopy c.fill,
    ∀ t x, K (t,S.rim x) = R.f (down (H (t,x)))

/-- The radial line and tangent directions combine to the constant
(k+1)-plane. Extend the resulting stabilized ambient comparison itself. -/
def Extends (a : Core S R b) (N : Fin P.dim → P → E R.M.dim) : Prop :=
  ∃ j : ℕ, ∃ T : ∀ y : Disk P.dim,
    (E (P.dim+1) × E P.dim × (NormalSpec.stabilized A R.b.extra).Fiber (a.fill y) × E j)
      ≃ₗ[ℝ] (E R.b.ambient × ℝ × E j),
    (∀ (Y : Type) [TopologicalSpace Y] (p : C(Y, Disk P.dim))
      (v : ∀ y, (NormalSpec.stabilized A R.b.extra).Fiber (a.fill (p y))),
      Continuous (fun y => (NormalSpec.stabilized A R.b.extra).point (a.fill (p y)) (v y)) →
      ∀ (l : C(Y,E (P.dim+1))) (r : C(Y,E P.dim)) (z : C(Y,E j)),
        Continuous fun y => T (p y) (l y,r y,v y,z y)) ∧
    ∀ x (w : Tangent P x) (t : ℝ) (r : E P.dim)
      (v : NormalSpec.normal R.M R.b.emb (baseMap a.lift x)) (z : E j),
      ∀ u : (NormalSpec.stabilized A R.b.extra).Fiber (a.fill (S.rim x)),
      HEq u (R.b.iso (baseMap a.lift x) v) →
      T (S.rim x) (NormalSpec.derivative P S.radial x w + t • S.radial x,r,u,z) =
        (NormalSpec.derivative R.M R.b.emb (baseMap a.lift x)
          (IntersectionSpec.derivative a.lift x w + ∑ i, r i • N i x) + v.val,t,z)

structure Sheet (S : Sphere P) (R : NormalMapSpec.Representative m A) (b : R.M)
    (h : P.dim + P.dim = R.M.dim) extends Core S R b where
  inside : Set.range lift ⊆ interiorLift b
  immersed : Immersion P R.M (baseMap lift)
  N : Fin P.dim → P → E R.M.dim
  framed : Framing lift N
  oriented : ∀ x, chartSign S.u x * chartSign R.o (baseMap lift x) *
    sign (IntersectionSpec.block h (derivative lift x)
      (LinearMap.toContinuousLinearMap (LinearMap.pi fun i =>
        ∑ j, (N j x i) • LinearMap.proj j))).det = 1
  extension : Extends toCore N
  transverse : ∀ x y, x ≠ y → baseMap lift x = baseMap lift y →
    (IntersectionSpec.block h (derivative lift x) (derivative lift y)).det ≠ 0
  simple : ∀ x y z, baseMap lift x = baseMap lift y → baseMap lift x = baseMap lift z →
    x = y ∨ x = z ∨ y = z

variable {h : P.dim + P.dim = R.M.dim}
def DoubleCount (a : Sheet S R b h) (d : Lambda (Pi1 R.M b)) : Prop :=
  ∃ (s : Finset (P × P)) (g : P × P → Pi1 R.M b),
    (∀ p, p ∈ s ∨ p.swap ∈ s ↔ p.1 ≠ p.2 ∧ baseMap a.lift p.1 = baseMap a.lift p.2) ∧
    (∀ p ∈ s, p.swap ∉ s ∧ prepend (g p) (a.lift p.2) = a.lift p.1) ∧
    d = ∑ p ∈ s, MonoidAlgebra.single (g p) (orientedSign h R.o S.u a.lift a.lift p.1 p.2)

def Cross (a c : Sheet S R b h) (d : Lambda (Pi1 R.M b)) : Prop :=
  ∃ (s : Finset (P × P)) (g : P × P → Pi1 R.M b),
    (∀ p, p ∈ s ↔ baseMap a.lift p.1 = baseMap c.lift p.2) ∧
    (∀ p ∈ s, prepend (g p) (c.lift p.2) = a.lift p.1 ∧
      (IntersectionSpec.block h (derivative a.lift p.1) (derivative c.lift p.2)).det ≠ 0) ∧
    d = ∑ p ∈ s, MonoidAlgebra.single (g p) (orientedSign h R.o S.u a.lift c.lift p.1 p.2)

/-- Restriction of a core to a half cube, with the new face lifted
to M. On the common face the two lifts must be identical. -/
def Half (a c : Core S R b) (s : ℝ) (f : Disk P.dim → Disk P.dim) : Prop :=
  (∀ y i, (f y).val i = if i = 0 then (y.val i + s)/2 else y.val i) ∧
  (∀ y, c.fill y = a.fill (f y)) ∧
  ∀ x y, f (S.rim x) = S.rim y → c.lift x = a.lift y

def Join (a c e : Core S R b) : Prop :=
  ∃ (z l r : Core S R b) (f g : C(Disk P.dim, Disk P.dim)),
    Related e z ∧ Half z l (-1) f ∧ Half z r 1 g ∧
    (∀ x y, f (S.rim x) = g (S.rim y) → l.lift x = r.lift y) ∧
    Related l a ∧ Related r c

def Copy (a c : Core S R b) (g : Pi1 R.M b) (neg : Bool) : Prop :=
  ∃ (z : Core S R b) (f : C(Disk P.dim, Disk P.dim)) (r : C(P,P)),
    Related c z ∧
    (∀ y i, (f y).val i = if neg = true ∧ i = 0 then -y.val i else y.val i) ∧
    (∀ y, z.fill y = a.fill (f y)) ∧
    ∀ x, S.rim (r x) = f (S.rim x) ∧ z.lift x = prepend g⁻¹ (a.lift (r x))

inductive SumCore (a : Fin n → Core S R b) :
    List (Letter (Pi1 R.M b) n) → Core S R b → Prop
  | nil (c z : Core S R b) (p : Total b) (hc : Related c z)
      (hl : ∀ x, z.lift x = p) (hf : ∀ y, z.fill y = R.f (down p)) : SumCore a [] c
  | cons (x : Letter (Pi1 R.M b) n) (w) (c l r : Core S R b)
      (hl : Copy (a x.1) l x.2.1 x.2.2) (hr : SumCore a w r) (hc : Join l r c) :
      SumCore a (x :: w) c

/-- Framed deformation from a translated copy with the paired reflections.
Use the tangent bundle topology for the moving frame columns. -/
def Parallel (a c : Sheet S R b h) (g : Pi1 R.M b) (neg : Bool) : Prop :=
  Copy a.toCore c.toCore g neg ∧
  ∃ (r : C(P,P)) (H : C(Time × P, Total b))
    (N : Fin P.dim → Time × P → E R.M.dim),
    (∀ x i, S.radial (r x) i =
      if neg = true ∧ i = 0 then -S.radial x i else S.radial x i) ∧
    (∀ x, H (0,x) = prepend g⁻¹ (a.lift (r x)) ∧ H (1,x) = c.lift x) ∧
    (∀ i x, N i (0,x) = (if neg = true ∧ i.val = 0 then -a.N i (r x) else a.N i (r x)) ∧
      N i (1,x) = c.N i x) ∧
    (∀ i, Continuous fun p => (⟨down (H p),N i p⟩ : TangentBundle R.M.model R.M)) ∧
    ∀ t : Time, let f : C(P,Total b) := ⟨fun x => H (t,x), by fun_prop⟩
                Immersion P R.M (baseMap f) ∧ Framing f (fun i x => N i (t,x))

/-- Remove polar caps on the copies and place the remaining pieces in
successive latitude zones of the new sphere. The intervening annuli
carry the extended frame and are free of all hits. -/
def Bands (a : Fin n → Sheet S R b h) {q : ℕ}
    (w : Fin q → List (Letter (Pi1 R.M b) n)) (c : Fin q → Sheet S R b h) : Prop :=
  ∃ (p : ∀ i, Fin (w i).length → Sheet S R b h)
    (e : ∀ i, Fin (w i).length → P → P)
    (l u L U : ∀ i, Fin (w i).length → ℝ),
    let zone := fun s t : ℝ => {x : P | s ≤ S.radial x 0 ∧ S.radial x 0 ≤ t}
    let D := fun i j => zone (l i j) (u i j)
    (∀ i j, let x := (w i).get j
            Parallel (a x.1) (p i j) x.2.1 x.2.2 ∧
            -1 ≤ l i j ∧ l i j < u i j ∧ u i j ≤ 1 ∧
            -1 ≤ L i j ∧ L i j < U i j ∧ U i j ≤ 1 ∧
            (l i j = -1 ↔ j.val = 0) ∧ (L i j = -1 ↔ j.val = 0) ∧
            (u i j = 1 ↔ j.val + 1 = (w i).length) ∧
            (U i j = 1 ↔ j.val + 1 = (w i).length) ∧
            (∀ k, j < k → U i j < L i k) ∧
            Set.InjOn (e i j) (D i j) ∧ e i j '' D i j = zone (L i j) (U i j) ∧
            ContMDiffOn P.model P.model ∞ (e i j) (D i j) ∧
            ∀ x ∈ D i j, (c i).lift (e i j x) = (p i j).lift x ∧
              ∀ r, (c i).N r (e i j x) = (p i j).N r x) ∧
    (∀ i j x y, (i,x) ≠ (j,y) → baseMap (c i).lift x = baseMap (c j).lift y →
      ∃ t, x ∈ zone (L i t) (U i t)) ∧
    ∀ i t j s x y, (Sigma.mk (β := fun i => Fin (w i).length) i t,x) ≠ (Sigma.mk j s,y) →
      baseMap (p i t).lift x = baseMap (p j s).lift y → x ∈ D i t

def realization : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    (R : NormalMapSpec.Representative m A) [ConnectedSpace R.M] (b : R.M)
    (P : Space) (S : Sphere P) (h : P.dim + P.dim = R.M.dim)
    (n : ℕ) (a : Fin n → Sheet S R b h) (d : Fin n → Lambda (Pi1 R.M b)),
    (∀ i, DoubleCount (a i) (d i)) →
    ∃ L : Fin n → Fin n → Lambda (Pi1 R.M b),
      (∀ i, L i i = d i + epsilon _ P.dim * bar (d i)) ∧
      (∀ i j v, Cross (a i) (a j) v → L i j = v) ∧
      (∀ i j, ∃ c : Sheet S R b h, Related c.toCore (a j).toCore ∧ Cross (a i) c (L i j)) ∧
      ∀ (q : ℕ) (w : Fin q → List (Letter (Pi1 R.M b) n)),
      ∃ c : Fin q → Sheet S R b h,
        Bands a w c ∧
        (∀ i, SumCore (fun j => (a j).toCore) (w i) (c i).toCore) ∧
        (∀ i, ∃ v, DoubleCount (c i) v ∧ project P.dim v = project P.dim (doubles L d (w i))) ∧
        (∀ i j, i ≠ j → Cross (c i) (c j) (crossTerms L (w i) (w j))) ∧
        ∀ i j l x y z,
          baseMap (c i).lift x = baseMap (c j).lift y →
          baseMap (c i).lift x = baseMap (c l).lift z →
          (i,x) = (j,y) ∨ (i,x) = (l,z) ∨ (j,y) = (l,z)

end IndexGeometry.TOP08.FramedSumSpec
