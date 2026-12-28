import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEulerOb

noncomputable section
namespace JointTopology.Bundles.Stages.Connecting
open JointTopology.Homotopy C1_8.Spec C1_2.Spec HRel.Spec HMarkedDisk.Spec
open P202Specs.Topology P202.Cellular EulerCell EulerOb BOrientationSpec
open scoped unitInterval
set_option maxHeartbeats 1600000
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false

variable {N j i n : ℕ} {X : Type} [TopologicalSpace X]

abbrev Family (i N : ℕ) := Disk i → DiskSpec.E i →ₗ[ℝ] Ambient ℝ N

def Spans (a : V ℝ N j) (A : DiskSpec.E i →ₗ[ℝ] Ambient ℝ N) : Prop :=
  Function.Injective A ∧ ∀ w, w ∈ LinearMap.range A ↔ ∀ l, inner ℝ (a.val l) w = 0

def DiskFrame (f : C(X,V ℝ N j)) (χ : C(Disk i,X)) (A : Family i N) : Prop :=
  Continuous (fun z : Disk i × DiskSpec.E i => A z.1 z.2) ∧
    ∀ y, Spans (f (χ y)) (A y)

/-- The primary obstruction on the actual top cell, with its local coefficient
read in the chosen disk frame. -/
def Evaluation [CWStructure X] (E : VBundle ℝ X)
    (a : ∀ x, E.E x →ₗ[ℝ] Ambient ℝ N) (χ : C(Disk E.rank,X))
    (A : Family E.rank N) (d : ℤ) : Prop :=
  ∃ (c : Cell X E.rank) (e : Coordinates E (chi E c)),
    chi E c = χ ∧ (∀ y v, a _ (e.frame y v) = A y v) ∧
    Nonempty (Orientation E) ∧ ∀ O : Orientation E,
    ∃ (k : diskH E.rank) (b : ThomSpec.cycles ℤ (rel E) O.system E.rank) (l : layer E O),
      Positive k ∧ Transport E O k ∧
      (∃ hr : 0 < E.rank, ThomSpec.forgetLocal ℤ (rel E) O.system E.rank
        (Submodule.Quotient.mk b) = EulerSpec.integralEuler E O hr) ∧
      (∀ t, l.val.val t = b.val.val (Top03Specs.LocalSingular.postcompose (inc E).map t)) ∧
      ∀ y (T : contraction E y), Reads E O l c y T k (d • coeff E O k (e.frame y))

def EulerValue (f : C(X,V ℝ N j)) (p : X) (χ : C(Disk i,X))
    (A : Family i N) (d : ℤ) : Prop :=
  ∃ (_cw : CWStructure X) (E : VBundle ℝ X) (h : i = E.rank)
    (a : ∀ x, E.E x →ₗ[ℝ] Ambient ℝ N),
    skeletonLT X i = {p} ∧ Continuous (fun z : E.Total => a z.1 z.2) ∧
    (∀ x, Function.Injective (a x) ∧ ∀ w, w ∈ LinearMap.range (a x) ↔
      ∀ l, inner ℝ ((f x).val l) w = 0) ∧
    Nonempty ((E.sum (VBundle.trivial ℝ X j)).Iso (VBundle.trivial ℝ X N)) ∧
    Evaluation E a (h ▸ χ) (h ▸ A) d

def Ray (v w : Ambient ℝ N) : Prop := ∃ t : ℝ, 0 < t ∧ t • v = w

/-- The vertex section in the disk frame. -/
def Obstruction (x : V ℝ N (j+1)) (A : Family i N) (b : C(S i,S i)) : Prop :=
  ∀ z, Ray (A (boundaryInclusion i z) (b z).val) (x.val (Fin.last j))

/-- Read the whole lifted boundary in the fixed corner frame.
The free face has the opposite orientation for comparison to the vertex
section, since the latter uses the inverse clutching transformation. -/
def LiftDegree (x : V ℝ N (j+1)) (D : HMarkedDisk.Spec.Chart (n+1)) (A : Family (n+2) N)
    (u : relativeCube (n+1) (F drop x) (pt drop x)) (d : ℤ) : Prop :=
  ∃ g : C(S (n+2), S (n+2)), Degree g (-d) ∧
    ∀ z, Ray (A (D 0) (g z).val)
      ((HMarkedDisk.Spec.forget D u (boundaryInclusion _ z)).val (Fin.last j))

def statement : Prop :=
  ∀ (N j n : ℕ), N = j + (n+2) → ∀ (x : V ℝ N (j+1)) (L : Comparison drop x),
    lifts drop x L → ∀ (p : S (n+3)) (q : CubeMap (n+2) p), C2_6.Spec.presentation q →
    ∀ f : PointedMap _ _ p (drop x),
    let a := cubeMap f q
    let δ := delta drop x L n (cubeClass a)
    (∃ w, δ = w ^ (2 : ℕ)) ∧
    ∀ D : HMarkedDisk.Spec.Chart (n+1), good D →
    ∃ (χ : C(Disk (n+2), S (n+3))) (A : Family (n+2) N)
      (u : relativeCube (n+1) (F drop x) (pt drop x))
      (b : C(S (n+2), S (n+2))) (d : ℤ),
      (∀ z, χ (D z) = q.val (snoc z)) ∧ DiskFrame f.map χ A ∧
      (∀ z, drop (u.val z) = a.val (snoc z)) ∧ δ = cubeClass (topFace u) ∧
      Obstruction x A b ∧ Degree b d ∧ LiftDegree x D A u d ∧
      EulerValue f.map p χ A d ∧ Even d

end JointTopology.Bundles.Stages.Connecting
