import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BConnectionCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFormRules
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothFrames

noncomputable section
namespace JointTopology.Bundles.Induced
open SmoothManifolds ModelData FormData FormRules ConnectionCharts Frames
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
set_option maxHeartbeats 800000
universe u v
variable {n m d k l r : ℕ} {M N G P : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace G] [Group G] [TopologicalSpace P]
  {S : Manifold n .euclidean M} {T : Manifold m .euclidean N}
  {L : Manifold d .euclidean G} {H : LieStructure L}
  {I J : Type} [Fintype I] [Fintype J]

abbrev Mat (S : Manifold n .euclidean M) (I : Type) (k : ℕ) :=
  formMatrixValue S k I I

def act (A : Mat S I l) (s : I → smoothFormValue S k) (i : I) :=
  ∑ j, shift (Nat.add_comm l k) (wedgeValue (A i j) (s j))

def D (A : Mat S I 1) (s : I → smoothFormValue S k) (i : I) :=
  exteriorDerivativeValue S k (s i) + act A s i

def md (A : Mat S I k) : Mat S I (k+1) :=
  Matrix.of fun i j => exteriorDerivativeValue S k (A i j)

def F (A : Mat S I 1) := md A + matrixWedgeValue A A

def Gauge (A B : Mat S I 1) (Q : Mat S I 0) : Prop :=
  md Q + matrixWedgeValue A Q = matrixWedgeValue Q B

def pull (f : M → N) (hf : IsSmooth S T f) (A : Mat T I k) : Mat S I k :=
  Matrix.of fun i j => pullbackValue f hf k (A i j)

def squareType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] {S : Manifold n .euclidean M}
    {I : Type} [Fintype I] (A : Mat S I 1) (s : I → smoothFormValue S k),
    D A (D A s) = act (F A) s

def gaugeType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] {S : Manifold n .euclidean M}
    {I : Type} [Fintype I] (A B : Mat S I 1) (Q : Mat S I 0), Gauge A B Q →
    ∀ s : I → smoothFormValue S k, D A (act Q s) = act Q (D B s)

def block (A : Mat S I k) (B : Mat S J k) : Mat S (I ⊕ J) k :=
  Matrix.fromBlocks A 0 0 B

def sumType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] {S : Manifold n .euclidean M}
    {I J : Type} [Fintype I] [Fintype J] (A : Mat S I 1) (B : Mat S J 1)
    (s : I → smoothFormValue S k) (t : J → smoothFormValue S k),
    D (block A B) (Sum.elim s t) = Sum.elim (D A s) (D B t) ∧
    F (block A B) = block (F A) (F B) ∧
    ∀ (A' : Mat S I 1) (B' : Mat S J 1) (Q : Mat S I 0) (R : Mat S J 0),
      Gauge A A' Q → Gauge B B' R → Gauge (block A B) (block A' B') (block Q R)

/-- Real and imaginary columns in the realification of the complexified frame. -/
def complexType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] {S : Manifold n .euclidean M}
    {I : Type} [Fintype I] (A : Mat S I 1) (s t : I → smoothFormValue S k),
    D (block A A) (Sum.elim s t) = Sum.elim (D A s) (D A t) ∧
    F (block A A) = block (F A) (F A) ∧
    D (block A A) (Sum.elim (-t) s) = Sum.elim (-(D A t)) (D A s)

def val₀ (Q : Mat S I 0) (x : M) : Matrix I I ℝ :=
  Matrix.of fun i j => exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentData.TangentSpace S x))
    ((Q i j).val x)

def val₁ (A : Mat S I 1) (x : M) (v : TangentData.TangentSpace S x) : Matrix I I ℝ :=
  Matrix.of fun i j => ExteriorData.evaluate _ 1 ((A i j).val x) (fun _ => v)

structure Rep (L : Manifold d .euclidean G) (r : ℕ) where
  entries : Mat L (Fin r) 0
  one : val₀ entries 1 = 1
  mul : ∀ g h, val₀ entries (g*h) = val₀ entries g * val₀ entries h

def dr (R : Rep L r) (v : PrincipalLieAlgebra L) :=
  val₁ (md R.entries) 1 v

def induced (R : Rep L r) (A : LieForm S L k) :=
  matrixExpand (fun i => dr R (lieBasisVector L i)) A

def curvatureType : Prop :=
  ∀ {n d r : ℕ} {M G : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    (H : LieStructure L) (R : Rep L r) (A : LieForm S L 1),
    F (induced R A) = induced R (localCurvature H A)

variable {B : SmoothPrincipalBundle S L H P} {ι : Type v} (C : Cover B ι)

abbrev MatFamily (C : Cover B ι) (r : ℕ) := ∀ i, Mat (base C i) (Fin r) 1

def Glues (R : Rep L r) (A : MatFamily C r) : Prop :=
  ∀ (i j : ι) {k : ℕ} {X : Type u} [TopologicalSpace X] (U : Manifold k .euclidean X)
    (a : X → C.U i) (b : X → C.U j) (g : X → G)
    (ha : IsSmooth U (base C i) a) (hb : IsSmooth U (base C j) b) (hg : IsSmooth U L g),
    (∀ x, (C.s j).toFun (b x) = B.action.act ((C.s i).toFun (a x)) (g x)) →
    Gauge (pull a ha (A i)) (pull b hb (A j)) (pull g hg R.entries)

def glueType : Prop :=
  ∀ {n d r : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P) {ι : Type v} (C : Cover B ι)
    (R : Rep L r) (ω : PrincipalConnection B),
    Glues C R (fun i => induced R (localForm B ω (C.s i)))

def Skew {K : Type} [RCLike K] {q : ℕ} (e : Std K q ≃ₗ[ℝ] Std ℝ r)
    (A : Mat S (Fin r) 1) : Prop :=
  ∀ x v, ∃ T : Std K q →ₗ[K] Std K q,
    (∀ w, e (T w) = (val₁ A x v).mulVec (e w)) ∧
    ∀ w z, pairing (T w) z + pairing w (T z) = 0

def metricType : Prop :=
  ∀ (K : Type) [RCLike K] {q r : ℕ} (e : Std K q ≃ₗ[ℝ] Std ℝ r)
    (Z : SmoothFrames.MatrixModel (isometryGroup K q).subtype),
    ∃ R : Rep Z.L r, (∀ g w, (val₀ R.entries g).mulVec (e w) = e (g.val w)) ∧
    ∀ {n : ℕ} {M P : Type} [TopologicalSpace M] [TopologicalSpace P]
      {S : Manifold n .euclidean M} (B : SmoothFrames.Principal Z S P)
      {ι : Type} (C : Cover B ι),
      ∃ E : PrincipalConnection B ≃ {A : MatFamily C r // Glues C R A ∧ ∀ i, Skew e (A i)},
        ∀ ω i, (E ω).val i = induced R (localForm B ω (C.s i))

end JointTopology.Bundles.Induced
