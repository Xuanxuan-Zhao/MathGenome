import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DoubleTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedSum

noncomputable section
namespace IndexGeometry.TOP08.OddNullTraceSpec
open GEO12 Geometry IntersectionSpec Quadratic P202Specs.Topology
open JointTopology.Homotopy.HCover.Spec FramedSumSpec
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- P is the parametrized disjoint union of the boundary spheres.
The lifts are in the ambient cover, independently chosen on each component. -/
structure Family where
  X : TopCat.{0}
  A : NormalSpec.Oriented X
  m : ℕ
  R : NormalMapSpec.Representative m A
  b : R.M
  B : Space
  l : BoundaryMarking B R.M
  sb : GEO12.Orientation B
  induced : BoundaryOrientation l R.o sb
  P : Space
  sp : GEO12.Orientation P
  dim : P.dim + P.dim = B.dim
  odd : Odd P.dim
  S : Space
  sphere : FramedSumSpec.Sphere S
  eqdim : S.dim = P.dim
  n : ℕ
  e : Fin n → S → P
  emb : ∀ i, GEO12.Embedding S P (e i)
  union : Function.Bijective (fun p : Fin n × S => e p.1 p.2)
  positive : ∀ i x (a : Frame S x), ∃ c : Frame P (e i x),
    (∀ j, c (Fin.cast eqdim j) = mfderiv S.model P.model (e i) x (a j)) ∧
    sp.sign (e i x) c = sphere.u.sign x a
  g : P → B
  immersed : GEO12.Immersion P B g
  core : Fin n → Core sphere R b
  lift : P → Total b
  component : ∀ i x, lift (e i x) = (core i).lift x
  covers : ∀ x, down (lift x) = l.incl (g x)
  transverse : ∀ x y, x ≠ y → g x = g y →
    (block dim (mfderiv P.model B.model g x) (mfderiv P.model B.model g y)).det ≠ 0
  N : Fin P.dim → P → E B.dim
  smooth : ∀ i, ContMDiff P.model (B.model.prod 𝓘(ℝ,E B.dim)) ∞
    (fun x => (⟨g x,N i x⟩ : TangentBundle B.model B))
  framed : ∀ x, Function.Bijective (fun z : E P.dim × E P.dim =>
    @id (E B.dim) (mfderiv P.model B.model g x z.1) + ∑ i, z.2 i • N i x)
  oriented : ∀ x, chartSign sp x * chartSign sb (g x) *
    sign (block dim (mfderiv P.model B.model g x)
      (LinearMap.toContinuousLinearMap (LinearMap.pi fun i =>
        ∑ j, (N j x i) • LinearMap.proj j))).det = 1

variable (F : Family)
abbrev W := F.R.M
abbrev ambientN (x : F.P) (r : E F.P.dim) : E (W F).dim :=
  mfderiv F.B.model (W F).model F.l.incl (F.g x) (∑ i, r i • F.N i x)

/-- In the ambient odd-dimensional comparison the radial line is
identified with the outward line of W. The remaining columns are the
prescribed boundary normals. -/
def Compatible (i : Fin F.n) : Prop :=
  let a := F.core i
  let R := F.R
  ∃ (out : F.S → E (W F).dim) (j : ℕ),
    (∀ x, Outward (W F) (baseMap a.lift x) (out x)) ∧
    ∃ T : ∀ y : Disk F.S.dim,
      (E (F.S.dim+1) × E F.P.dim × (NormalSpec.stabilized F.A R.b.extra).Fiber (a.fill y) × E j)
        ≃ₗ[ℝ] (E R.b.ambient × E j),
      (∀ (Y : Type) [TopologicalSpace Y] (p : C(Y, Disk F.S.dim))
        (v : ∀ y, (NormalSpec.stabilized F.A R.b.extra).Fiber (a.fill (p y))),
        Continuous (fun y => (NormalSpec.stabilized F.A R.b.extra).point (a.fill (p y)) (v y)) →
        ∀ (d : C(Y,E (F.S.dim+1))) (r : C(Y,E F.P.dim)) (z : C(Y,E j)),
          Continuous fun y => T (p y) (d y,r y,v y,z y)) ∧
      ∀ x (w : Tangent F.S x) (t : ℝ) (r : E F.P.dim)
        (v : NormalSpec.normal (W F) R.b.emb (baseMap a.lift x)) (z : E j),
        ∀ u : (NormalSpec.stabilized F.A R.b.extra).Fiber (a.fill (F.sphere.rim x)),
        HEq u (R.b.iso (baseMap a.lift x) v) →
        T (F.sphere.rim x)
          (NormalSpec.derivative F.S F.sphere.radial x w + t • F.sphere.radial x,r,u,z) =
          (NormalSpec.derivative (W F) R.b.emb (baseMap a.lift x)
            (derivative a.lift x w + t • out x + ambientN F (F.e i x) r) + v.val,z)

def Null : Prop :=
  ∃ c, SumCore F.core (List.ofFn fun i : Fin F.n => (i,1,false)) c ∧ SumCore F.core [] c

abbrev DG (x : F.P) : E F.P.dim →L[ℝ] E F.B.dim :=
  mfderiv F.P.model F.B.model F.g x
def hits : Set (F.P × F.P) := {p | p.1 ≠ p.2 ∧ F.g p.1 = F.g p.2}
def weight (p : F.P × F.P) : ℤ :=
  chartSign F.sp p.1 * chartSign F.sp p.2 * chartSign F.sb (F.g p.1) *
    sign (block F.dim (DG F p.1) (DG F p.2)).det
abbrev Labels := F.P × F.P → Pi1 (W F) F.b
def Represents (r : Finset (F.P × F.P)) (a : Labels F) : Prop :=
  (∀ p ∈ r, p ∈ hits F ∧ prepend (a p) (F.lift p.2) = F.lift p.1) ∧
  ∀ p ∈ hits F, p ∈ r ↔ p.swap ∉ r
def total (r : Finset (F.P × F.P)) (a : Labels F) : Q (Pi1 (W F) F.b) F.P.dim :=
  ∑ p ∈ r, project F.P.dim (MonoidAlgebra.single (a p) (weight F p))

structure Trace where
  T : Space
  j : BoundaryMarking F.P T
  full : Set.range j.incl = T.model.boundary T
  compact : CompactSpace T
  o : GEO12.Orientation T
  induced : BoundaryOrientation j o F.sp
  lift : C(T,Total F.b)
  rim : ∀ x, lift (j.incl x) = F.lift x
  smooth : GEO12.Smooth T (W F) (baseMap lift)
  inside : Set.MapsTo (baseMap lift) (T.model.interior T) ((W F).model.interior (W F))
  neat : ∀ x v, Outward T x v →
    Outward (W F) (baseMap lift x) (derivative lift x v)

variable {F} (t : Trace F)
def Trace.data : DoubleTraceSpec.Data where
  X := t.T
  M := W F
  P := F.P
  B := F.B
  j := t.j
  l := F.l
  full := t.full
  dim := F.dim
  large := F.eqdim ▸ F.sphere.pos
  odd := F.odd
  compact := t.compact
  sx := t.o
  sm := F.R.o
  sp := F.sp
  sb := F.sb
  sourceOri := t.induced
  targetOri := F.induced
  b := F.b
  lift := t.lift
  f := baseMap t.lift
  covers := fun _ => rfl
  smooth := t.smooth
  inside := t.inside
  g := F.g
  edge := fun x => (congrArg down (t.rim x)).trans (F.covers x)
  immersion := F.immersed
  neat := t.neat

/-- A round sphere with disjoint open caps deleted, including the
unpunctured sphere for the empty family. -/
def Punctured : Prop :=
  let V := E (F.P.dim+2)
  let unit := {v : V | ∑ i, (v i)^2 = 1}
  ∃ (u : t.T → V) (c : Fin F.n → V) (r : ℝ),
    0 < r ∧ r < 1 ∧ (∀ i, c i ∈ unit) ∧
    (∀ i j, i ≠ j → (2*r)^2 < ∑ l, (c i l - c j l)^2) ∧
    Topology.IsEmbedding u ∧ ContMDiff t.T.model 𝓘(ℝ,V) ∞ u ∧
    (∀ x, Function.Injective (NormalSpec.derivative t.T u x)) ∧
    Set.range u = {v ∈ unit | ∀ i, r^2 ≤ ∑ l, (v l - c i l)^2} ∧
    ∀ i, Set.range (u ∘ t.j.incl ∘ F.e i) =
      {v ∈ unit | ∑ l, (v l - c i l)^2 = r^2}

def ProductEnds : Prop :=
  ∃ (a : CollarChart t.j) (b : CollarChart F.l) (δ : ℝ),
    0 < δ ∧ δ ≤ a.width ∧ δ ≤ b.width ∧
    ∀ x s, s ∈ Set.Ico 0 δ →
      baseMap t.lift (a.enter (x,s)) = b.enter (F.g x,s)

/-- Simultaneous contraction on the trace and the filling disks,
agreeing on the attaching spheres throughout. -/
def Capped : Prop :=
  ∃ (p : F.X) (H : C(Time × t.T,F.X)) (K : Fin F.n → C(Time × Disk F.S.dim,F.X)),
    (∀ x, H (0,x) = F.R.f (baseMap t.lift x) ∧ H (1,x) = p) ∧
    (∀ i y, K i (0,y) = (F.core i).fill y ∧ K i (1,y) = p) ∧
    ∀ i s x, H (s,t.j.incl (F.e i x)) = K i (s,F.sphere.rim x)

/-- The actual rank comparison includes all the normal columns. -/
def Comparison : Prop :=
  ∃ (D : ∀ x : t.T, Tangent t.T x →L[ℝ] Tangent (W F) (baseMap t.lift x))
    (N : t.T → E F.P.dim →L[ℝ] E (W F).dim),
    (∀ x, Function.Bijective (fun z : E t.T.dim × E F.P.dim =>
      @id (E (W F).dim) (D x z.1) + N x z.2)) ∧
    Continuous (fun z : TangentBundle t.T.model t.T =>
      (⟨baseMap t.lift z.1, D z.1 z.2⟩ : TangentBundle (W F).model (W F))) ∧
    Continuous (fun z : t.T × E F.P.dim =>
      (⟨baseMap t.lift z.1, N z.1 z.2⟩ : TangentBundle (W F).model (W F))) ∧
    (∀ x ∈ t.T.model.boundary t.T, D x = derivative t.lift x) ∧
    ∀ x r, N (t.j.incl x) r = ambientN F x r

def conclusion : Prop :=
  ∀ F : Family, (∀ i, Compatible F i) → Null F →
    (∃ t : Trace F, Punctured t ∧ ProductEnds t ∧ Capped t ∧ Comparison t ∧
      DoubleTraceSpec.Generic t.data) ∧
    (∃ r a, Represents F r a) ∧
    ∀ r a, Represents F r a → total F r a = 0

end IndexGeometry.TOP08.OddNullTraceSpec
