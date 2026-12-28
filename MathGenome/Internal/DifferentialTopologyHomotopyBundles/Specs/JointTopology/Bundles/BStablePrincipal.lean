import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFiniteSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPrincipalRange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_8
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.Pairs

noncomputable section
namespace JointTopology.Bundles.StablePrincipal
open Frames Grass FiniteSmooth P202Specs.Topology Specs.Geo0702.Core.Principal
open P202Specs.CohomologyPairs

def Simple (X : Type) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧ ∀ x : X, Subsingleton (HigherPi 1 X x)

def RangeResult {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (k : ℕ) (f : C(X,Y)) : Prop :=
  Simple X ∧ Simple Y ∧ Function.Bijective (componentMap f) ∧
  (∀ x : X, let l : PointedMap X Y x (f x) := ⟨f,rfl⟩
            (∀ i : ℕ, i < k → Function.Bijective (higherInduced i l)) ∧
            Function.Surjective (higherInduced k l)) ∧
  ∀ q : ℕ, q ≤ k → Function.Bijective
    ((ordinaryCohomologyFunctor ℝ ℝ (q : ℤ)).map (TopCat.ofHom f).op)

def Stable {X E G : Type} [TopologicalSpace X] [TopologicalSpace E]
    [Group G] [TopologicalSpace G] (k : ℕ) (P : PrincipalBundle G X E) : Prop :=
  NumerablePrincipal P ∧
  ∃ U : PrincipalBundle G (BG G) (EG G),
    U.proj = EG.proj ∧ U.action = EG.action G ∧ NumerablePrincipal U ∧
    (∃ f : C(X,BG G), Nonempty (PrincipalMap P U f)) ∧
    ∀ f : C(X,BG G), PrincipalMap P U f → RangeResult k f

def groupsType : Prop := ∀ m : ℕ, 0 < m →
  PathConnectedSpace (rotationGroup (2*m)) ∧ PathConnectedSpace (Torus m)

def stableType : Prop := ∀ {m N : ℕ}, 0 < m → 1 ≤ N - 2*m - 1 →
  ∀ {D : SmoothGrass.Geometry ℝ N (2*m)} (O : SmoothGrass.OrientedGeometry D),
    Stable (N - 2*m - 1) O.charts.bundle.toPrincipalBundle ∧
    ∀ {Q : Type} [TopologicalSpace Q] (T : OrientedBlocks O Q),
      Stable (N - 2*m - 1) T.principal.toPrincipalBundle
end JointTopology.Bundles.StablePrincipal
