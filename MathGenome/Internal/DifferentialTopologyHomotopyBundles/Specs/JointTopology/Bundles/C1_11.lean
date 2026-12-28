import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrassLimit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrassStable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPrincipalRange

noncomputable section
namespace JointTopology.Bundles.Grass.Models
open Frames Specs.Geo0702.Core.Principal P202.Cellular P202Specs.Topology P202Specs.CupProduct
universe u v

def Universal {G B T : Type} [Group G] [TopologicalSpace G] [TopologicalSpace B]
    [TopologicalSpace T] (P : PrincipalBundle G B T) : Prop :=
  (∀ (X : Type) [TopologicalSpace X] [CWStructure X],
    (∀ f g : C(X,B), f.Homotopic g ↔
      Nonempty (PrincipalIso (pullback P f f.continuous) (pullback P g g.continuous))) ∧
    ∀ {E : Type} [TopologicalSpace E] (Q : PrincipalBundle G X E),
      ∃ f : C(X,B), Nonempty (PrincipalIso Q (pullback P f f.continuous))) ∧
  ∀ (U : PrincipalBundle G (BG G) (EG G)),
    U.proj = EG.proj → U.action = EG.action G → NumerablePrincipal U →
    (∃ f : C(B,BG G), Nonempty (PrincipalIso P (pullback U f f.continuous))) ∧
    ∀ f : C(B,BG G), Nonempty (PrincipalIso P (pullback U f f.continuous)) →
      Homotopy.HPi.Spec.weakEquivalence f ∧
      ∀ (R : Type v) [CommRing R], ∃ A : NaturalCohomologyRing.{v,0} R,
        Function.Bijective (A.pullback (TopCat.ofHom f))

def modelsType : Prop :=
  Charts.principalType ∧ Charts.rotationsType ∧ Charts.associatedType ∧
  Charts.associatedOrientedType ∧ Schubert.ordinaryType ∧ Schubert.orientedType ∧
  (∀ (K : Type) [RCLike K] (r : ℕ), 1 ≤ r →
    ∃ P : PrincipalBundle (isometryGroup K r) (Plane K r ⊤) (Stiefel K r ⊤),
      P.proj = spanMap ∧ P.action.act = Grass.right ∧ NumerablePrincipal P ∧ Universal.{v} P) ∧
  ∀ r : ℕ, 1 ≤ r →
    ∃ P : PrincipalBundle (rotationGroup r) (Oriented r ⊤) (Stiefel ℝ r ⊤),
      P.proj = orientedSpan ∧ P.action.act = (fun a g => Grass.right a g.val) ∧
      NumerablePrincipal P ∧ Universal.{v} P

def Range {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y] (i : B → Y) (k : ℕ) : Prop :=
  ∃ h : Continuous i, let f : C(B,Y) := ⟨i,h⟩
                      Function.Bijective (componentMap f) ∧
                      ∀ b : B, let l : PointedMap B Y b (f b) := ⟨f,rfl⟩
                               (∀ n : ℕ, n < k → Function.Bijective (higherInduced n l)) ∧
                               Function.Surjective (higherInduced k l)

def stabilityType : Prop :=
  Stability.ordinaryType.{v} ∧ Stability.orientedType.{v} ∧
  ∀ r N k : ℕ, 1 ≤ r → r ≤ N → 1 ≤ k →
    (k + 2 = N + 1 - r →
      Range (extendPlane (𝕜 := ℝ) (r := r) (s := ↑N) le_top) k ∧
      Range (extendOriented (r := r) (s := ↑N) le_top) k) ∧
    (k + 2 = 2 * (N + 1 - r) →
      Range (extendPlane (𝕜 := ℂ) (r := r) (s := ↑N) le_top) k)

variable {K : Type} [RCLike K] {X : Type u} [TopologicalSpace X] (V : VBundle K X)
abbrev Basis (x : X) := Std K V.rank ≃ₗ[K] V.E x

/-- Local orthonormal frames in the specified class, with continuous coordinates. -/
def Atlas (m : V.Metric) (A : ∀ x, Basis V x → Prop) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ b : ∀ y : U, Basis V y.val,
    (∀ y, A y.val (b y)) ∧ (∀ y v w, m.inner y.val (b y v) (b y w) = pairing v w) ∧
    (∀ v, Continuous fun y => (⟨y.val,b y v⟩ : V.Total)) ∧
    Continuous fun p : {p : V.Total // p.1 ∈ U} => (b ⟨p.val.1,p.property⟩).symm p.val.2

/-- A choice of one SO orbit of orthonormal bases in each fiber, locally framed. -/
def Orientation (W : VBundle ℝ X) (m : W.Metric) (A : ∀ x, Basis W x → Prop) : Prop :=
  Atlas W m A ∧ ∀ x a, A x a → ∀ b, A x b ↔
    ∃ g : rotationGroup W.rank, g.val.val.trans a = b

/-- The graph is a homeomorphism onto the pullback subspace. The linear embedding
gives its vector component and sends every selected frame to a representative. -/
def Realizes (m : V.Metric) (A : ∀ x, Basis V x → Prop) (N : ℕ)
    {B T : Type} [TopologicalSpace B] [TopologicalSpace T]
    (q : Stiefel K V.rank ↑N → B) (base : T → B) (vec : T → ℕ → K) : Prop :=
  ∃ (f : C(X,B)) (F : V.Total → T) (i : ∀ x, V.E x →ₗ[K] Std K N),
    Topology.IsEmbedding (fun z : V.Total => (z.1,F z)) ∧
    Set.range (fun z : V.Total => (z.1,F z)) = {p : X × T | base p.2 = f p.1} ∧
    (∀ x v w, pairing (i x v) (i x w) = m.inner x v w) ∧
    (∀ x v j, vec (F ⟨x,v⟩) j = if h : j < N then i x v ⟨j,h⟩ else 0) ∧
    ∀ x a, A x a → ∃ s : Stiefel K V.rank ↑N, q s = f x ∧
      ∀ v, s.eval v = vec (F ⟨x,a v⟩)

def compactType : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y],
    (∀ (L : Type) [RCLike L] (W : VBundle L Y), 1 ≤ W.rank → ∀ m : W.Metric,
      ∃ N ≥ W.rank, Realizes W m (fun x a => ∀ v w, m.inner x (a v) (a w) = pairing v w)
        N spanMap Tautological.base (fun z => z.vector.val)) ∧
    ∀ (W : VBundle ℝ Y), 1 ≤ W.rank → ∀ (m : W.Metric) A, Orientation W m A →
      ∃ N ≥ W.rank, Realizes W m A N orientedSpan OrientedTautological.base
        (fun z => z.vector.val)
end JointTopology.Bundles.Grass.Models
