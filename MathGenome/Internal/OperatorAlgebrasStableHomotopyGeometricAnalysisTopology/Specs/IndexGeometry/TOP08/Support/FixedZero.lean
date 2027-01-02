import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSpace
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open P202.Cellular
open scoped ContDiff Classical
namespace IndexGeometry.TOP08.FixedZeroSpec
open NormalSpec NormalMapSpec

variable {X : TopCat.{0}} {A : Oriented X} {n : ℕ}

/-- On the empty base the full normal rank is counted in extra, as in
NormalMapSpec.Representative.emptyStage. The nominal rank and suspension
still index all stages, including arbitrary nominal ranks on the empty base. -/
def stageExtra (X : TopCat.{0}) (r j : ℕ) := if Nonempty X then j else r+j

structure Stage (n : ℕ) {X : TopCat.{0}} (A : Oriented X) where
  r : ℕ
  rank : ∀ x, A.bundle.rank x = r
  suspension : ℕ
  even : Even (r+suspension)
  g : (stabilized A (stageExtra X r suspension)).Metric

abbrev Stage.j (D : Stage n A) := stageExtra X D.r D.suspension

variable (D : Stage n A)
abbrev dim := n + (D.r + D.suspension)
abbrev B := stabilized A D.j
abbrev S := OnePoint (V (dim D))
abbrev Y := Thom.space (B D) D.g
abbrev Map := {f : C(S D,Y D) // f OnePoint.infty = (Y D).point}

def Hit (y : Y D) : Prop :=
  ∃ (x : X) (p : Thom.Disk (B D) D.g),
    p.val = (B D).point x 0 ∧ Thom.mk (B D) D.g p = y

def BasedPath (f g : Map D) (H : C(Time × S D,Y D)) : Prop :=
  (∀ x, H (0,x) = f.val x) ∧ (∀ x, H (1,x) = g.val x) ∧
  ∀ t, H (t,OnePoint.infty) = (Y D).point

/-- A continuous split presentation before making the projector and section smooth. -/
structure Presentation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Stage n A) (U : Set E) (m : ℕ) where
  base : C(U,X)
  P : E → V m →L[ℝ] V m
  contP : ContinuousOn P U
  idem : ∀ x ∈ U, P x * P x = P x
  decode : ∀ x : U, V m →ₗ[ℝ] (B D).Fiber (base x)
  continuous : Continuous fun z : U × V m =>
    (B D).point (base z.1) (decode z.1 z.2)
  onto : ∀ x, Function.Surjective (decode x)
  kernel : ∀ x v, decode x v = 0 ↔ P x.val v = 0
  s : E → V m
  cont : ContinuousOn s U
  fixed : ∀ x ∈ U, P x (s x) = s x

/-- On an open neighborhood the plane is a smooth retract in fixed coordinates.
The continuous map to the original fibers kills the complementary summand. -/
structure Model (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Set E
  op : IsOpen U
  m : ℕ
  P : E → V m →L[ℝ] V m
  smoothP : ContDiffOn ℝ ∞ P U
  idem : ∀ u ∈ U, ∀ v, P u (P u v) = P u v
  base : C(U,X)
  decode : ∀ u : U, V m →ₗ[ℝ] (B D).Fiber (base u)
  continuous : Continuous fun p : U × V m =>
    (B D).point (base p.1) (decode p.1 p.2)
  onto : ∀ u, Function.Surjective (decode u)
  kernel : ∀ u v, decode u v = 0 ↔ P u.val v = 0
  s : E → V m
  smooth : ContDiffOn ℝ ∞ s U
  section_mem : ∀ u ∈ U, P u (s u) = s u
  transverse : ∀ u ∈ U, s u = 0 →
    Set.range (fderiv ℝ s u) = Set.range (P u)

variable {D} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def Presents (L : Model D E) (u : E) (y : Y D) : Prop :=
  (Hit D y → u ∈ L.U) ∧ ∀ h : u ∈ L.U,
    ∃ p : Thom.Disk (B D) D.g, Thom.normSq (B D) D.g p.val < 1 ∧
      p.val = (B D).point (L.base ⟨u,h⟩) (L.decode ⟨u,h⟩ (L.s u)) ∧
      Thom.mk (B D) D.g p = y

/-- A regular map with its actual normal marking. -/
structure Regular (f : Map D) (R : FixedClosed n A) where
  spatial : R.val.b.ambient = dim D
  stage : R.val.b.extra = D.j
  L : Model D (V (dim D))
  presents : ∀ u : V (dim D), Presents L u (f.val u)
  locus : ∀ u : V (dim D), Hit D (f.val u) ↔
    ∃ x, resize spatial (R.val.b.emb x) = u
  marking : ∀ x, let u := resize spatial (R.val.b.emb x)
    ∃ h : u ∈ L.U, L.s u = 0 ∧ L.base ⟨u,h⟩ = R.val.f x ∧
      ∀ v : normal R.val.M R.val.b.emb x,
        HEq (L.decode ⟨u,h⟩ (fderiv ℝ L.s u (resize spatial v.val))) (R.val.b.iso x v)

/-- Compression into the radius a ball, equal to the identity near the origin. -/
def compress {d : ℕ} (a : ℝ) (v : V d) :=
  (a / (a + max 0 (‖v‖ - a/2))) • v

def Tube (R : FixedClosed n A) (a : ℝ) : Prop :=
  0 < a ∧ Topology.IsOpenEmbedding
    (fun p : {q : R.val.M × V R.val.b.ambient //
      q.2 ∈ normal R.val.M R.val.b.emb q.1 ∧ ‖q.2‖ < a} =>
      R.val.b.emb p.val.1 + p.val.2)

def Collapse (f : Map D) (R : FixedClosed n A) (a : ℝ) : Prop :=
  Tube R a ∧ ∃ h : R.val.b.ambient = dim D, R.val.b.extra = D.j ∧
  ∀ (u : V (dim D)) (y : Y D), y ≠ (Y D).point →
    (f.val u = y ↔ ∃ (x : R.val.M) (v : normal R.val.M R.val.b.emb x)
      (p : Thom.Disk (B D) D.g),
      resize h (R.val.b.emb x + compress a v.val) = u ∧
      HEq p.val ((stabilized A R.val.b.extra).point (R.val.f x) (R.val.b.iso x v)) ∧
      Thom.mk (B D) D.g p = y)

def ProductModel (L : Model D (Ambient (dim D))) (K : Model D (V (dim D)))
    (i : Time) (a : ℝ) : Prop :=
  ∃ (e : V K.m →ₗ[ℝ] V L.m) (p : V L.m →ₗ[ℝ] V K.m), Function.LeftInverse p e ∧
  ∀ t : Time, |t.val - i.val| < a → ∀ x : V (dim D), ∀ h : (t.val,x) ∈ L.U,
    ∃ k : x ∈ K.U, L.s (t.val,x) = e (K.s x) ∧
      L.base ⟨(t.val,x),h⟩ = K.base ⟨x,k⟩ ∧
      ∀ v, L.P (t.val,x) v = e (K.P x (p v)) ∧
        HEq (L.decode ⟨(t.val,x),h⟩ v) (K.decode ⟨x,k⟩ (p v))

def Realizes (L : Model D (Ambient (dim D))) (H : C(Time × S D,Y D))
    (T : Trace n A) : Prop :=
  T.j = D.j ∧ ∃ h : T.d = dim D,
  (∀ (t : Time) (x : V (dim D)), Presents L (t.val,x) (H (t,x)) ∧
    (Hit D (H (t,x)) ↔ ∃ w : T.W, w.val.1 = t.val ∧ resize h w.val.2 = x)) ∧
  ∀ w : T.W, let u := (w.val.1,resize h w.val.2)
    ∃ k : u ∈ L.U, L.s u = 0 ∧ L.base ⟨u,k⟩ = T.label w ∧
      (∀ v, v ∈ T.tangent w ↔ fderiv ℝ L.s u (v.1,resize h v.2) = 0) ∧
      ∀ z, let v := T.lift w z
           HEq (L.decode ⟨u,k⟩ (fderiv ℝ L.s u (v.1,resize h v.2))) z

def Ends (H : C(Time × S D,Y D)) (f g : Map D) (a : ℝ) : Prop :=
  ∀ (t : Time) x, (t.val < a → H (t,x) = f.val x) ∧
    (1 - t.val < a → H (t,x) = g.val x)

variable (D)
def recoveryType : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [Finite (Σ k, Cell X k)]
    {n : ℕ} {A : Oriented X} (D : Stage n A) (f : Map D),
    ∃ (g : Map D) (R : FixedClosed n A) (H : C(Time × S D,Y D)),
      BasedPath D f g H ∧ Nonempty (Regular g R)

def linearizationType : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [Finite (Σ k, Cell X k)]
    {n : ℕ} {A : Oriented X} (D : Stage n A) (f : Map D) (R : FixedClosed n A),
    Regular f R → ∃ (g : Map D) (a : ℝ) (H : C(Time × S D,Y D)),
      Collapse g R a ∧ BasedPath D f g H

def inverseType : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [Finite (Σ k, Cell X k)]
    {n : ℕ} {A : Oriented X} (D : Stage n A) (f : Map D) (R : FixedClosed n A)
    (a : ℝ), Collapse f R a → Nonempty (Regular f R)

def relativeType : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [Finite (Σ k, Cell X k)]
    {n : ℕ} {A : Oriented X} (D : Stage n A) (f g : Map D) (R Q : FixedClosed n A)
    (F : Regular f R) (G : Regular g Q) (H : C(Time × S D,Y D)),
    BasedPath D f g H → ∃ (w : FixedBordism R.val Q.val)
      (L : Model D (Ambient (dim D))) (a : ℝ) (K : C(Time × Time × S D,Y D)),
      w.T.side = ∅ ∧ 0 < a ∧ ProductModel L F.L 0 a ∧ ProductModel L G.L 1 a ∧
      (∀ z, K (0,z) = H z) ∧
      (∀ s, BasedPath D f g ⟨fun z => K (s,z), by fun_prop⟩) ∧
      (∀ b : ℝ, 0 < b → Ends H f g b →
        ∀ s, Ends ⟨fun z => K (s,z), by fun_prop⟩ f g (min a b)) ∧
      Ends ⟨fun z => K (1,z), by fun_prop⟩ f g a ∧
      Realizes L ⟨fun z => K (1,z), by fun_prop⟩ w.T

end IndexGeometry.TOP08.FixedZeroSpec
