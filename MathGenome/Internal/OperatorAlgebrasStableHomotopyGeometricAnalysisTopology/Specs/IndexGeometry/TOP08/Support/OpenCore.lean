import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RelativeCore

noncomputable section
open scoped Classical
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open scoped ContDiff
namespace IndexGeometry.TOP08.OpenCoreSpec
open CoreSpec NormalSpec NormalMapSpec
set_option maxHeartbeats 1200000
variable {k n m : ℕ} {X : TopCat.{0}} {A : Oriented X}
variable {R : Representative n A}

abbrev Block (k : ℕ) := Disk k × Disk (k+1)
abbrev Coord (k : ℕ) := E k × E (k+1)
abbrev Box (k : ℕ) := ℝ × E k × E k
def box (k : ℕ) : Set (Box k) :=
  {p | 0 ≤ p.1 ∧ p.1 < 2 ∧ ‖p.2.1‖ < 2 ∧ ‖p.2.2‖ < 2}
def region (k : ℕ) : Set (Coord k) :=
  Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1
def pos (p : Block k) : Coord k := (p.1.val,p.2.val)
def axis (x : Disk k) : Block k := (x,center _)
def polar (x : Sphere (k+1)) : E k := WithLp.toLp 2 (fun i => x.val i.succ)
def south (x : Sphere (k+1)) := x.val 0 = -1

/-- Round inward hemisphere with its radial and transverse normal disks. -/
def roundAt (p : Block k) : Box k :=
  let r := ‖p.1.val‖ ^ 2
  let a := 1 + p.2.val 0 / 4
  (a * (1-r)/(1+r), (2*a/(1+r)) • p.1.val,
    WithLp.toLp 2 (fun i => p.2.val i.succ / 4))

/-- Smoothness and rank tested in the given Euclidean embedding, including
one-sided derivatives at the rim and product corners. -/
def regular {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (R : Representative n A) (f : U → R.M) (S : Set U) : Prop :=
  ContDiffOn ℝ ∞ (R.b.emb ∘ f) S ∧ Topology.IsEmbedding (S.domRestrict f) ∧
  ∀ x ∈ S, Function.Injective (fderivWithin ℝ (R.b.emb ∘ f) S x)

structure Handle (R : Representative n A) (O : Set R.M) (k : ℕ) where
  chart : Box k → R.M
  coordinates : regular R chart (box k)
  boundary : ∀ p ∈ box k, (chart p ∈ bd R.M ↔ p.1 = 0) ∧ (p.1 = 0 → chart p ∈ O)
  disk : Coord k → R.M
  smooth : regular R disk (region k)
  neat : ∀ p : Block k, disk (pos p) ∈ bd R.M ↔ ‖p.1.val‖ = 1
  standard : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ p : Block k, r < ‖p.1.val‖ → disk (pos p) = chart (roundAt p)

variable {O : Set R.M}
def refDisk (h : Handle R O k) (p : Coord k) : R.M :=
  if hx : p.1 ∈ Metric.closedBall (0 : E k) 1 then
    if hy : p.2 ∈ Metric.closedBall (0 : E (k+1)) 1 then
      h.chart (roundAt (⟨_,hx⟩,⟨_,hy⟩))
    else h.disk p
  else h.disk p

def cap (h : Handle R O k) (x : E k) := h.chart (0,x,0)
def opened (h : Handle R O k) (x : Sphere (k+1)) :=
  if 0 ≤ x.val 0 then h.disk (polar x,0) else cap h (polar x)

structure Move (R : Representative n A) (O : Set R.M) (Z : Set X) where
  F : C(R.M × Time,X)
  init : ∀ w, F (w,0) = R.f w
  fixed : ∀ w ∈ bd R.M \ O, ∀ t, F (w,t) = R.f w
  outgoing : ∀ w ∈ O, ∀ t, F (w,t) ∈ Z
  carry : ∀ w : R.M, ∀ t : Time, (target R).Fiber (R.f w) ≃ₗ[ℝ] (target R).Fiber (F (w,t))
  initial : ∀ w v, (target R).point _ (carry w 0 v) = (target R).point _ v
  stationary : ∀ w ∈ bd R.M \ O, ∀ t v,
    (target R).point _ (carry w t v) = (target R).point _ v
  cont : Continuous (fun z : ((target R).pullback R.f).Total × Time =>
    let B := (target R).pullback R.f
    (target R).point _ (carry (B.proj z.1) z.2 (B.vector z.1)))

variable {Z : Set X}

/-- Compare ambient tangent-first splittings at time one. The normal
columns are identified by the transported bundle data at the common label. -/
def agrees (b : Move R O Z) (h : Handle R O k) (p : Block k)
    (L : V R.b.ambient ≃ₗ[ℝ] V R.b.ambient) : Prop :=
  let x := h.disk (pos p)
  let y := refDisk h (pos p)
  (∀ u, L (fderivWithin ℝ (R.b.emb ∘ h.disk) (region k) (pos p) u) =
    fderivWithin ℝ (R.b.emb ∘ refDisk h) (region k) (pos p) u) ∧
  ∀ v : normal R.M R.b.emb x, ∃ w : normal R.M R.b.emb y,
    L v.val = w.val ∧ (target R).point _ (b.carry x 1 (R.b.iso x v)) =
      (target R).point _ (b.carry y 1 (R.b.iso y w))

abbrev FrameChange (d : ℕ) := V d ≃ₗ[ℝ] V d
def relRound {d : ℕ} (L : Block k → FrameChange d) : Prop :=
  ∃ H : Time → Block k → FrameChange d,
    Continuous (fun z : (Time × Block k) × V d => H z.1.1 z.1.2 z.2) ∧
    (∀ p, H 0 p = L p) ∧ (∀ p, H 1 p = LinearEquiv.refl ℝ _) ∧
    ∀ t p, ‖p.1.val‖ = 1 → H t p = LinearEquiv.refl ℝ _

/-- A point of the original sphere is marked, with a prescribed path
to the outgoing face. The endpoint may move inside that face. -/
structure Request (R : Representative n A) (O : Set R.M) (k : ℕ) where
  c : ClassData R (k+1)
  pole : Sphere (k+1)
  mark : south pole
  dest : R.M
  inside : dest ∈ O
  route : Path (c.e pole) dest

structure Opening (u : Request R O k) (a : Tube R.M (k+1) (k+1))
    {j : ℕ} {D : Triv (target R) u.c.g j} (e : Extension u.c D a)
    (b : Move R O Z) where
  h : Handle R O k
  arc : ℝ → R.M
  smooth : regular R arc (Set.Icc 0 1)
  interior : ∀ t ∈ Set.Ioo (0:ℝ) 1, arc t ∉ bd R.M
  tube : C(Time × Sphere (k+1),R.M)
  start : ∀ x, tube (0,x) = attach a (x,center _)
  finish : ∀ x, tube (1,x) = opened h x
  track : ∀ t : Time, tube (t,u.pole) = arc t.val
  endpoint : arc 1 = cap h 0
  patch : Set R.M
  small : patch ⊆ O
  localPath : SimplyConnectedSpace patch
  prescribed : ∃ P : C(Time × Time,R.M),
    (∀ t, P (0,t) = u.route t) ∧ (∀ s, P (s,0) = u.c.e u.pole) ∧
    (∀ s, P (s,1) ∈ patch) ∧
    (∀ t : Time, P (1,⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩) =
      e.H (t,u.pole,center _)) ∧
    ∀ t : Time, P (1,⟨(1+t.val)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩) = arc t.val
  /-- Retain the northern hemisphere with all its normal coordinates.
  The remaining annulus of the disk joins it to the outgoing rim. -/
  retained : ∀ x : Sphere (k+1), 0 ≤ x.val 0 → ∀ v : Disk (k+1),
    h.disk (((2 * (1+x.val 0))⁻¹ : ℝ) • polar x,v.val) = attach a (x,v)
  transported : Triv (target R) (fun z => R.f (tube z)) j
  extendsFrame : ∀ x v, (target R).point _ (transported.coord (0,x) v) =
    (target R).point _ (e.last.coord (x,center _) v)
  label : X
  endPoint : label ∈ Z
  moved : ∀ p : Block k, b.F (h.disk (pos p),1) = label
  model : ∀ p ∈ box k, b.F (h.chart p,1) = label
  /-- Extend the prescribed cap successively over the sphere homotopy,
  opening, and change of map. The resulting whole core is constant. -/
  core : Fin 3 → C(Time × Disk (k+1),X)
  original : ∀ y, core 0 (0,y) = u.c.g y
  seam₁ : ∀ y, core 0 (1,y) = core 1 (0,y)
  seam₂ : ∀ y, core 1 (1,y) = core 2 (0,y)
  first : ∀ t x, core 0 (t,rim x) = R.f (e.H (t,x,center _))
  second : ∀ t x, core 1 (t,rim x) = R.f (tube (t,x))
  third : ∀ t x, core 2 (t,rim x) = b.F (opened h x,t)
  final : ∀ y, core 2 (1,y) = label
  difference : Block k → FrameChange R.b.ambient
  comparison : ∀ p, agrees b h p (difference p)
  framed : relRound difference

/-- Work on the rounded total source as in RelativeCore. O is the open
outgoing face away from corners, Z the target end. This local version
works for arbitrary finite lists of disk pairs and needs no generation,
degree, or connectivity test once paths are supplied. -/
def realization : Prop :=
  ∀ {X : TopCat.{0}} {A : Oriented X} (k : ℕ), 3 ≤ k →
    ∀ (R : Representative (2*k+1) A) (O : Set R.M) (Z : Set X),
    O ⊆ bd R.M → IsClosed (bd R.M \ O) → Set.MapsTo R.f O Z →
    ∀ m (u : Fin m → Request R O k) (j : Fin m → ℕ)
      (D : ∀ i, Triv (target R) (u i).c.g (j i)),
    ∃ (a : Fin m → Tube R.M (k+1) (k+1))
      (e : ∀ i, Extension (u i).c (D i) (a i)) (b : Move R O Z)
      (o : ∀ i, Opening (u i) (a i) (e i) b),
      Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2) ∧
      Function.Injective (fun z : Fin m × Time => (o z.1).arc z.2.val) ∧
      (∀ i l t x, t ∈ Set.Ioc (0:ℝ) 1 → (o i).arc t ≠ attach (a l) (x,center _)) ∧
      Function.Injective (fun z : Fin m × Block k => (o z.1).h.disk (pos z.2)) ∧
      ∀ i l, i ≠ l → Disjoint ((o i).h.chart '' box k ∪ (o i).h.disk '' region k)
        ((o l).h.chart '' box k ∪ (o l).h.disk '' region k)
end IndexGeometry.TOP08.OpenCoreSpec
