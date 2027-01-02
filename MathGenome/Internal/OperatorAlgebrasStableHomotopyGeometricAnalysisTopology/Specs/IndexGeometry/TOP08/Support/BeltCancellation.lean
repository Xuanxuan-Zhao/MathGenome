import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.WhitneyDisk
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HCobordism

noncomputable section
open scoped Manifold ContDiff
open Set IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney

def IsoOnLoops {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :=
  ∀ x, Function.Bijective (FundamentalGroup.map f x)

def incl {X : Type} [TopologicalSpace X] (S : Set X) : C(S,X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

structure Sphere (L : Manifold) (q : ℕ) extends Stratum L where
  dim : domain.dim = q
  sphere : Nonempty (domain ≃ₜ ↥(Metric.sphere (0 : Block (q+1)) 1))
  inside : range incl ⊆ L.model.interior L
  orient : Orientation domain

variable {L : Manifold} {q r : ℕ}

def unionOf (B : Fin r → Sphere L q) := ⋃ i, range (B i).incl

/-- Regular trajectories across the first batch of handles. In the radial
presentation the punctured old and new faces have the same parameters
(direction in each disk, radius in (0,1]), matched at the rim. The
track runs from (1,r) to (r,1) in the two radii and along the collar
on the unchanged exterior. The ambient space may include further handles. -/
structure Passage (M L : Manifold) (W : Type) [TopologicalSpace W] (q r : ℕ) where
  level : M.dim = L.dim
  old : Fin r → Sphere M (q-1)
  belts : Fin r → Sphere L (L.dim-q)
  apart : Pairwise (fun i j => Disjoint (range (belts i).incl) (range (belts j).incl))
  incoming : C(M,W)
  upper : C(L,W)
  radial : ↥((unionOf belts)ᶜ) ≃ₜ ↥((unionOf old)ᶜ)
  track : ContinuousMap.Homotopy (upper.comp (incl (unionOf belts)ᶜ))
    (incoming.comp ((incl (unionOf old)ᶜ).comp ⟨radial,radial.continuous⟩))

def complement : Prop :=
  ∀ {M L : Manifold} [ConnectedSpace M] {W : Type} [TopologicalSpace W]
    {q r : ℕ} (P : Passage M L W q r), 5 ≤ L.dim → 2 ≤ q → q + 3 ≤ L.dim →
    IsoOnLoops P.incoming →
    ComplementSpec.Conclusion (unionOf P.belts)ᶜ ∧
    ∀ x : ↥((unionOf P.belts)ᶜ), Function.Bijective (FundamentalGroup.map P.upper x.val)

def Crossing (o : Orientation L) (A : Sphere L q) (B : Sphere L r)
    (z : L) (s : ℝ) : Prop :=
  ∃ (x : A.domain) (y : B.domain) (a : Frame A.domain x) (b : Frame B.domain y)
    (c : Frame L z) (e : Fin A.domain.dim ⊕ Fin B.domain.dim ≃ Fin L.dim),
    A.incl x = z ∧ B.incl y = z ∧
    (∀ i, (e (.inl i)).val = i.val) ∧ (∀ j, (e (.inr j)).val = A.domain.dim + j.val) ∧
    (∀ i, HEq (c (e (.inl i))) (mfderiv A.domain.model L.model A.incl x (a i))) ∧
    (∀ i, HEq (c (e (.inr i))) (mfderiv B.domain.model L.model B.incl y (b i))) ∧
    s = o.sign z c * A.orient.sign x a * B.orient.sign y b

/-- The same lifted branches meet over both points. Absorb the common
deck transformation into the choice of the second lift. -/
def SameLabel {W : Type} [TopologicalSpace W] (j : C(L,W))
    (A : Sphere L q) (B : Sphere L r) (x y : L) : Prop :=
  ∃ (D : Type) (_ : TopologicalSpace D) (_ : SimplyConnectedSpace D)
    (p : D → W), IsCoveringMap p ∧
    ∃ (a : C(A.domain,D)) (b : C(B.domain,D)),
      p ∘ a = j ∘ A.incl ∧ p ∘ b = j ∘ B.incl ∧
      ∀ z ∈ ({x,y} : Set L), ∃ u v, A.incl u = z ∧ B.incl v = z ∧ a u = b v

def Removal (A : Sphere L q) (B : Sphere L r) (avoid : Set L) (x y : L) : Prop :=
  ∃ (D : Plane → L) (a : Sheet L (q-1)) (b : Sheet L (r-1)) (U : Set L),
    Clean D a b U ∧ Disjoint U avoid ∧
    D (arc 0 (-1)) = x ∧ D (arc 0 1) = y ∧
    U ∩ range A.incl = U ∩ a.points ∧ U ∩ range B.incl = U ∩ b.points ∧
    ∃ e, Straight D a b U e ∧ Move a b U e

def cancellation : Prop :=
  ∀ {M L : Manifold} [ConnectedSpace M] {W : Type} [TopologicalSpace W]
    {q r : ℕ} (P : Passage M L W q r), 5 ≤ L.dim → 2 ≤ q → q + 3 ≤ L.dim →
    IsoOnLoops P.incoming → ∀ (o : Orientation L) (A : Sphere L q)
    {k : ℕ} (others : Fin k → Sphere L q),
    Disjoint (range A.incl) (unionOf others) →
    -- The upper attachments are in incidence position (2.9, paper.tex 14161).
    (∀ j i x, transverse (others j).domain L (others j).incl (P.belts i).toStratum x) →
    (∀ i, ∀ x, transverse A.domain L A.incl (P.belts i).toStratum x) →
    ∀ i x y s, x ≠ y → Crossing o A (P.belts i) x s → Crossing o A (P.belts i) y (-s) →
    SameLabel P.upper A (P.belts i) x y →
    Removal A (P.belts i) (unionOf others ∪ ⋃ j, ⋃ (_ : j ≠ i), range (P.belts j).incl) x y

/-- The two closed pieces of a level. B parametrizes their common boundary,
A the disjoint union of central spheres. -/
abbrev UnitDir (d : ℕ) := ↥(Metric.sphere (0 : Block d) 1)
abbrev BallD (d : ℕ) := ↥(Metric.closedBall (0 : Block d) 1)

def pointD {d : ℕ} (x : UnitDir d) : BallD d :=
  ⟨x.val, Metric.sphere_subset_closedBall x.property⟩

def originD (d : ℕ) : BallD d := ⟨0, by simp⟩

structure FaceData (X E A B : Type) [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace A] [TopologicalSpace B] (d : ℕ) (rim : B → E)
    (coord : B → A × UnitDir d) (S : Set X) where
  keep : C(E,X)
  face : C(A × BallD d,X)
  inj : Function.Injective keep
  embedded : Function.Injective face
  cover : ∀ x, x ∈ range keep ∨ x ∈ range face
  meet : ∀ e p, keep e = face p ↔
    ∃ b, e = rim b ∧ p = ((coord b).1,pointD (coord b).2)
  center : S = range (fun a => face (a,originD d))

abbrev Angles (r q h : ℕ) := Fin r × UnitDir q × UnitDir h

/-- Simultaneous attachment as in 2.3 and 14657–67. E is the compact
exterior including its rim. All body maps are already composed into W.
A constant final strip permits the cut immediately at the free faces. -/
structure Layer (M L : Manifold) (W E : Type) [TopologicalSpace W]
    [TopologicalSpace E] (q r h : ℕ) where
  level : M.dim = L.dim
  dim : q + h = L.dim + 1
  old : Fin r → Sphere M (q-1)
  belts : Fin r → Sphere L (L.dim-q)
  apart : Pairwise (fun i j => Disjoint (range (belts i).incl) (range (belts j).incl))
  rim : Angles r q h → E
  lower : FaceData M E (Fin r × UnitDir q) (Angles r q h) h rim
    (fun z => ((z.1,z.2.1),z.2.2)) (unionOf old)
  higher : FaceData L E (Fin r × UnitDir h) (Angles r q h) q rim
    (fun z => ((z.1,z.2.2),z.2.1)) (unionOf belts)
  incoming : C(M,W)
  upper : C(L,W)
  top : C(M,W)
  cut : C(L,W)
  cylinder : top.Homotopy incoming
  strip : upper.Homotopy cut
  block : C(Fin r × BallD q × BallD h,W)
  unchanged : ∀ e, cut (higher.keep e) = top (lower.keep e)
  attach : ∀ i u v, top (lower.face ((i,u),v)) = block (i,pointD u,v)
  free : ∀ i u v, cut (higher.face ((i,v),u)) = block (i,u,pointD v)

def layerPassage : Prop :=
  ∀ {M L : Manifold} {W E : Type} [TopologicalSpace W] [TopologicalSpace E]
    [CompactSpace E] {q r h : ℕ} (D : Layer M L W E q r h), 2 ≤ q → q + 3 ≤ L.dim →
    ∃ P : Passage M L W q r, P.old = D.old ∧ P.belts = D.belts ∧
      P.incoming = D.incoming ∧ P.upper = D.upper

end IndexGeometry.TOP08.Belt
