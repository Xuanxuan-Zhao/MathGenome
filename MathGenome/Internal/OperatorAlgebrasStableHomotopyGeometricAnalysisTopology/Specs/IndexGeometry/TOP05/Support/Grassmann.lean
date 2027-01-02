import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_11
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BundleTransport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
open JointTopology JointTopology.Bundles JointTopology.Bundles.Grass
open Frames P202.Cellular P202Specs.Topology Set Topology
namespace IndexGeometry.TOP05.GrassSpec
universe u
variable {K : Type} [RCLike K] {X : Type u} [TopologicalSpace X]

def fixed : Prop := Models.modelsType.{0} ∧ Schubert.startType ∧
  Expected.compactPlanesType ∧ Expected.compactOrientedType

def Factors (A : ℕ → Type) [∀ n, TopologicalSpace (A n)] {B : Type} [TopologicalSpace B]
    (j : ∀ n, A n → B) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] (f : C(Y,B)),
    ∃ (n : ℕ) (g : C(Y,A n)), ∀ y, j n (g y) = f y

def reduction : Prop :=
  (∀ (L : Type) [RCLike L] (r : ℕ), Factors.{u} (fun n => Plane L r ↑n)
    (B := Plane L r ⊤) (fun _ => extendPlane le_top)) ∧
  ∀ r, Factors.{u} (fun n => Oriented r ↑n) (B := Oriented r ⊤)
    (fun _ => extendOriented le_top)

def realization : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y],
    (∀ (L : Type) [RCLike L] (W : VBundle L Y) (m : W.Metric),
      ∃ N ≥ W.rank, Models.Realizes W m
        (fun x a => ∀ v w, m.inner x (a v) (a w) = pairing v w)
        N spanMap Tautological.base (fun z => z.vector.val)) ∧
    ∀ (W : VBundle ℝ Y) (m : W.Metric) A, Models.Orientation W m A →
      ∃ N ≥ W.rank, Models.Realizes W m A N orientedSpan OrientedTautological.base
        (fun z => z.vector.val)

structure Injection (W : VBundle K X) (N : ℕ) where
  i : ∀ x, W.E x →ₗ[K] Std K N
  inj : ∀ x, Function.Injective (i x)
  cont : Continuous fun p : W.Total => i p.1 p.2

def pad {N : ℕ} (v : Std K N) (j : ℕ) : K := if h : j < N then v ⟨j,h⟩ else 0

def Image {W : VBundle K X} {N : ℕ} (i : Injection W N)
    (f : C(X,Plane K W.rank ↑N)) : Prop :=
  ∃ F : W.Total → Tautological K W.rank ↑N,
    IsEmbedding (fun z : W.Total => (z.1,F z)) ∧
    range (fun z : W.Total => (z.1,F z)) = {p : X × _ | p.2.base = f p.1} ∧
    ∀ x v, (F ⟨x,v⟩).vector.val = pad (i.i x v)

def OImage {W : VBundle ℝ X} {N : ℕ} (i : Injection W N)
    (o : PlaneBundle.FrameOrientation W) (f : C(X,Oriented W.rank ↑N)) : Prop :=
  ∃ F : W.Total → OrientedTautological W.rank ↑N,
    IsEmbedding (fun z : W.Total => (z.1,F z)) ∧
    range (fun z : W.Total => (z.1,F z)) = {p : X × _ | p.2.base = f p.1} ∧
    (∀ x v, (F ⟨x,v⟩).vector.val = pad (i.i x v)) ∧
    ∀ x, ∃ (a : W.F ≃ₗ[ℝ] W.E x) (b : Stiefel ℝ W.rank ↑N),
      Transport.Positive o x a ∧ orientedSpan b = f x ∧
      ∀ v, b.eval (W.standard v) = pad (i.i x (a v))

def images : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] {N : ℕ},
    (∀ (L : Type) [RCLike L] (W : VBundle L Y) (i : Injection W N),
      ∃ f, Image i f) ∧
    ∀ (W : VBundle ℝ Y), 0 < W.rank → ∀ (o : PlaneBundle.FrameOrientation W)
      (i : Injection W N), ∃ f, OImage i o f

def independence : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] {N : ℕ},
    (∀ (L : Type) [RCLike L] (W : VBundle L Y) (i j : Injection W N) f g,
      Image i f → Image j g → ∃ F G : C(Y,Plane L W.rank ↑(N+N)),
        (∀ x, F x = extendPlane (by simp) (f x)) ∧
        (∀ x, G x = extendPlane (by simp) (g x)) ∧ F.Homotopic G) ∧
    ∀ (W : VBundle ℝ Y) (o : PlaneBundle.FrameOrientation W) (i j : Injection W N) f g,
      OImage i o f → OImage j o g → ∃ F G : C(Y,Oriented W.rank ↑(N+N)),
        (∀ x, F x = extendOriented (by simp) (f x)) ∧
        (∀ x, G x = extendOriented (by simp) (g x)) ∧ F.Homotopic G

/-- Signed zero-planes carry the orientation of the determinant line. -/
def signedZero : Prop :=
  Nonempty (CWStructure Bool) ∧
  ∀ {Y : Type u} [TopologicalSpace Y] (W : VBundle ℝ Y), W.rank = 0 →
    ∀ o : PlaneBundle.FrameOrientation W, ∃ f : C(Y,Bool),
      ∀ a (x : (PlaneBundle.chart W a).baseSet), f x.val = o.sign a x

/-- Adding the first oriented real line sends each determinant sign to the corresponding frame. -/
def zeroLine : Prop :=
    ∃ j : Bool ≃ₜ Oriented 1 ↑(1 : ℕ), ∀ b, ∃ a : Stiefel ℝ 1 ↑(1 : ℕ),
      orientedSpan a = j b ∧ ∀ v, a.eval v 0 = if b then v 0 else -v 0

structure Union (A : ℕ → Type) [∀ r, TopologicalSpace (A r)] where
  space : Type
  [top : TopologicalSpace space]
  cw : CWStructure space
  inc : ∀ r, A r → space
  emb : ∀ r, IsEmbedding (inc r)
  cover : ∀ x, ∃ r, x ∈ range (inc r)
  finalTopology : ∀ S : Set space, IsClosed S ↔ ∀ r, IsClosed (inc r ⁻¹' S)
  cells : letI := cw
          ∀ r, ∃ D : Subcomplex space, D.carrier = range (inc r)
  step : ∀ r, A r → A (r+1)
  compat : ∀ r x, inc (r+1) (step r x) = inc r x

attribute [instance] Union.top

def ordinaryTower (L : Type) [RCLike L] (U : Union (fun r => Plane L r ⊤)) : Prop :=
  (∀ r w z, z ∈ (U.step r w).space ↔ (fun n => z (n+1)) ∈ w.space) ∧
  (∃ M : ∀ r, Schubert.Model L r, letI := U.cw
    ∀ r, letI := (M r).cw
         ∀ n (c : Cell (Plane L r ⊤) n), ∃ d : Cell U.space n,
          U.inc r '' openCell _ n c = openCell _ n d) ∧ Factors.{u} _ U.inc

def stable : Prop :=
  (∀ (L : Type) [RCLike L], ∃ U, ordinaryTower.{u} L U) ∧
  ∃ U : Union (fun r => Oriented (r+1) ⊤), Factors.{u} _ U.inc ∧
    ∀ r (a : Stiefel ℝ (r+1) ⊤), ∃ b : Stiefel ℝ (r+2) ⊤,
      U.step r (orientedSpan a) = orientedSpan b ∧
      ∀ v, b.eval v 0 = v 0 ∧ ∀ n, b.eval v (n+1) = a.eval (fun j => v j.succ) n

def connected : Prop :=
  (∀ r N : ℕ, r ≤ N → SimplyConnectedSpace (Plane ℂ r ↑N)) ∧
  (∀ r, SimplyConnectedSpace (Plane ℂ r ⊤)) ∧
  ∀ U, ordinaryTower.{u} ℂ U → SimplyConnectedSpace U.space

def determinant : Prop :=
  ∀ n : ℕ, 0 < n → ∃ f : PointedMap (isometryGroup ℂ n) ℂˣ 1 1,
    (∀ g, f.map g = LinearEquiv.det g.val) ∧ Function.Bijective (higherInduced 0 f)

end IndexGeometry.TOP05.GrassSpec
