import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Complement
import Mathlib.Topology.UnitInterval

noncomputable section
open JointTopology unitInterval
namespace IndexGeometry.TOP05.Transport
open PlaneBundle
universe u
variable {K : Type} [RCLike K] {X : Type u} [TopologicalSpace X]

def start (X : Type u) [TopologicalSpace X] : C(X,X × I) :=
  ⟨fun x => (x,0), continuous_id.prodMk continuous_const⟩

def Extends (E : PlaneBundle K X) (V : PlaneBundle K (X × I))
    (a : E.Iso (V.pullback (start X)))
    (b : (E.pullback (ContinuousMap.fst : C(X × I,X))).Iso V) : Prop :=
  ∀ x v, b.hom.linear (x,0) v = a.hom.linear x v

def cylinderType : Prop :=
  ∀ {K : Type} [RCLike K] {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (E : PlaneBundle K X) (V : PlaneBundle K (X × I))
    (a : E.Iso (V.pullback (start X))),
    ∃ b : (E.pullback (ContinuousMap.fst : C(X × I,X))).Iso V, Extends E V a b

def atLevel (V : PlaneBundle K X) (n : ℕ) (x : Level V.rank n) :
    V.Fiber x.val ≃ₗ[K] (V.part n).E x := by
  obtain ⟨x,h⟩ := x
  subst n
  exact LinearEquiv.refl _ _

def vertical (V : PlaneBundle K (X × I)) (x : X) (t : I) :
    Level V.rank (V.rank (x,0)) :=
  ⟨(x,t), PreconnectedSpace.constant inferInstance
    (V.rank.continuous.comp (continuous_const.prodMk continuous_id))⟩

def Positive {D : VBundle ℝ X} (o : FrameOrientation D) (x : X)
    (e : D.F ≃ₗ[ℝ] D.E x) : Prop :=
  (o.sign x ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩ = true ↔
 
    0 < LinearMap.det (e.trans
      (VectorBundle.continuousLinearEquivAt ℝ D.F D.E x).toLinearEquiv).toLinearMap)

def fiberIso {A B : PlaneBundle K X} (b : A.Iso B) (x : X) : A.Fiber x ≃ₗ[K] B.Fiber x :=
  { b.hom.linear x with invFun := b.inv.linear x, left_inv := b.left x, right_inv := b.right x }

/-- Every frame in the initial model keeps its orientation under the extension.
This also compares the two possible signs in rank zero. -/
def orientedType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (E : PlaneBundle ℝ X) (V : PlaneBundle ℝ (X × I))
    (a : E.Iso (V.pullback (start X))) (o : V.Orientation),
    ∃ b : (E.pullback (ContinuousMap.fst : C(X × I,X))).Iso V, Extends E V a b ∧
      ∀ (x : X) (e : (V.part (V.rank (x,0))).F ≃ₗ[ℝ] E.Fiber x) (t : I),
        let frame := fun s : I => (e.trans
          (fiberIso b (x,s))).trans
              (atLevel V _ (vertical V x s))
        Positive (o _) (vertical V x t) (frame t) ↔
          Positive (o _) (vertical V x 0) (frame 0)

abbrev Block (K : Type) (N : ℕ) := (Fin N → K) × (Fin N → K)

def comparisonType : Prop :=
  ∀ {K : Type} [RCLike K] {X : Type u} [TopologicalSpace X]
    (E : PlaneBundle K X) (N : ℕ) (j k : ∀ x, E.Fiber x →ₗ[K] (Fin N → K)),
    Continuous (fun p : E.Total => j (E.proj p) (E.vector p)) →
    Continuous (fun p : E.Total => k (E.proj p) (E.vector p)) →
    (∀ x, Function.Injective (j x)) → (∀ x, Function.Injective (k x)) →
    ∃ H : I → ∀ x, E.Fiber x →ₗ[K] Block K N,
      Continuous (fun p : I × E.Total => H p.1 (E.proj p.2) (E.vector p.2)) ∧
      (∀ s x, Function.Injective (H s x)) ∧
      (∀ x v, H 0 x v = (j x v,0)) ∧ (∀ x v, H 1 x v = (k x v,0)) ∧
      ∃ s, ∀ x v, H s x v = (0,k x v)

end IndexGeometry.TOP05.Transport
