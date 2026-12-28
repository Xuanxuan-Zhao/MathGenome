import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_8

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology Specs.Geo0702.Core.Principal
namespace JointTopology.Bundles.BFibration
open Homotopy Homotopy.HCG Homotopy.HRel.Spec Homotopy.C1_2.Spec

variable {B E G : Type u} [TopologicalSpace B] [TopologicalSpace E]
  [Group G] [TopologicalSpace G] (P : PrincipalBundle G B E) (e : E)

def Lift {n : ℕ} (a : CubeMap (n+1) (P.proj e)) (g : CubeMap n (1 : G)) : Prop :=
  ∃ f : C(UnitCube n × I,E), (∀ z ∈ J n, f z = e) ∧
    (∀ z, P.proj (f z) = a.val (snoc z)) ∧ ∀ z, f (z,1) = P.action.act e (g.val z)

attribute [local instance] HPi.Spec.componentGroup

structure Boundary where
  high : ∀ n : ℕ, HigherPi (n+2) B (P.proj e) →* HigherPi (n+1) G 1
  low : letI := P.group_topology
        HigherPi 1 B (P.proj e) →* PathComponents G
  existsLift : ∀ n (a : CubeMap (n+1) (P.proj e)), ∃ g, Lift P e a g
  face : ∀ n (a : CubeMap (n+2) (P.proj e)) g, Lift P e a g →
    high n (cubeClass a) = cubeClass g
  endpoint : ∀ (a : CubeMap 1 (P.proj e)) g, Lift P e a g →
    low (cubeClass a) = ZerothHomotopy.mk (g.val 0)⁻¹

def weak (X : Type u) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧ ∀ n : ℕ, ∀ x : X, Subsingleton (HigherPi (n+1) X x)

def sequenceType : Prop :=
  HCGMaps.Spec.diskType.{u} ∧ HCGMaps.Spec.simplicesType.{u} ∧ HCGMaps.Spec.weakType.{u} ∧
  C1_8.Spec.sequence.{u} ∧ C1_8.Spec.natural.{u,v} ∧
  ∀ {B E G : Type u} [TopologicalSpace B] [TopologicalSpace E] [Group G] [TopologicalSpace G]
    (P : PrincipalBundle G B E), NumerablePrincipal P →
    ∃ (_ : HCG.Spec.Generated (K E)) (_ : HCG.Spec.Generated (K B))
      (p : C(K E,K B)), (∀ z, forgetK (p z) = P.proj (forgetK z)) ∧
      C1_5.Spec.IsSerreFibration p

def boundaryType : Prop :=
  ∀ {B E G : Type u} [TopologicalSpace B] [TopologicalSpace E] [Group G] [TopologicalSpace G]
    (P : PrincipalBundle G B E), NumerablePrincipal P → ∀ e : E,
    ∃ D : Boundary P e, weak E → PathConnectedSpace B ∧
      (∀ n, Function.Bijective (D.high n)) ∧ Function.Bijective D.low

def naturalType : Prop :=
  ∀ {B E G : Type u} [TopologicalSpace B] [TopologicalSpace E] [Group G] [TopologicalSpace G]
    {Y T H : Type v} [TopologicalSpace Y] [TopologicalSpace T] [Group H] [TopologicalSpace H]
    (P : PrincipalBundle G B E) (Q : PrincipalBundle H Y T) (e : E) (t : T)
    (D : Boundary P e) (R : Boundary Q t)
    (k : PointedMap E T e t) (l : PointedMap B Y (P.proj e) (Q.proj t))
    (φ : G →* H) (hφ : Continuous φ),
    (∀ z, Q.proj (k.map z) = l.map (P.proj z)) →
    (∀ z g, k.map (P.action.act z g) = Q.action.act (k.map z) (φ g)) →
    (∀ n a, R.high n (higherInduced (n+1) l a) =
      higherInduced n (⟨⟨φ,hφ⟩,map_one φ⟩ : PointedMap G H 1 1) (D.high n a)) ∧
    ∀ a, R.low (higherInduced 0 l a) = componentMap ⟨φ,hφ⟩ (D.low a)
end JointTopology.Bundles.BFibration
