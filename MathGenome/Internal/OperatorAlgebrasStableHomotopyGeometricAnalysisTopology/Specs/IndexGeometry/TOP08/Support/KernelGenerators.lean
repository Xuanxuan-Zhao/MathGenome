import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Kernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Hurewicz
import Mathlib.Algebra.Module.Projective

noncomputable section
namespace IndexGeometry.TOP08.KernelGeneratorsSpec
open SimpleMaps KernelSpec DeckSpec P202.Cellular P202Specs.Topology
open P202.Topology.MappingCylinder JointTopology.Homotopy HRel.Spec C1_2.Spec
open scoped MonoidAlgebra unitInterval
universe u

variable {G : Type u} [Group G]
def reindex (K : Chains G) {i j : ℤ} (h : i = j) : K.V i →ₗ[ℤ[G]] K.V j := h ▸ (LinearMap.id : K.V i →ₗ[ℤ[G]] K.V i)
def out (K : Chains G) (i : ℤ) : K.V i →ₗ[ℤ[G]] K.V (i-1) :=
  (K.d (i-1)).comp (reindex K (by simp))
theorem out_zero (K : Chains G) (j : ℤ) (x : K.V (j+1)) : out K (j+1) x = 0 ↔ K.d j x = 0 := by
  have aux (k : ℤ) (h : j = k) : K.d k (reindex K (congrArg (· + 1) h) x) = 0 ↔ K.d j x = 0 := by
    subst k
    rfl
  exact aux _ (by simp)
abbrev cycles (K : Chains G) (i : ℤ) := LinearMap.ker (out K i)
def intoCycles (K : Chains G) (i : ℤ) : K.V (i+1) →ₗ[ℤ[G]] cycles K i :=
  (K.d i).codRestrict (cycles K i) (fun x => by
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
    exact (out_zero K j _).2 (K.dd j x))
abbrev homology (K : Chains G) (i : ℤ) := cycles K i ⧸ LinearMap.range (intoCycles K i)

def splitting : Prop :=
  ∀ {G : Type u} [Group G] (K : Chains G) (i : ℤ),
    (∀ j, j < i → Subsingleton (homology K j)) →
    Module.Projective ℤ[G] (cycles K i) ∧ Module.Finite ℤ[G] (cycles K i) ∧
    Module.Finite ℤ[G] (homology K i)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def finiteType (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (U : Type u) (_ : TopologicalSpace U) (_ : CWStructure U),
    Finite (Σ n, Cell U n) ∧ Nonempty (ContinuousMap.HomotopyEquiv X U)

abbrev base (f : C(X,Y)) (x : X) : Set.range (bottom f) :=
  ⟨bottom f x, Set.mem_range_self _⟩

/-- Moving the marked face along p takes a to b, so the left action
of the loop p on b gives a (deck transformations prepend paths). -/
def along {f : C(X,Y)} {x : X} {n : ℕ} (p : Path x x)
    (a b : relativeCube n _ (base f x)) : Prop :=
  ∃ H : a.val.Homotopy b.val, ∀ t : I,
    (∀ z ∈ J n, H (t,z) = bottom f (p t)) ∧
    ∀ z ∈ T n, H (t,z) ∈ Set.range (bottom f)

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- q = n+2. Use a cellular model of the arrow, with the target
basepoint transported by the chosen homotopy equivalence. -/
def generators : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace X] [ConnectedSpace Y] (f : C(X,Y)) (x : X) (n : ℕ),
    finiteType X → finiteType Y → Function.Bijective (inducedAt f x) →
    relativeConnected (n+1) (Set.range (bottom f)) →
    ∃ (U V : Type u) (_ : TopologicalSpace U) (_ : TopologicalSpace V)
      (_ : CWStructure U) (_ : CWStructure V)
      (_ : Finite (Σ i, Cell U i)) (_ : Finite (Σ i, Cell V i))
      (h : ContinuousMap.HomotopyEquiv X U) (k : ContinuousMap.HomotopyEquiv Y V)
      (g : C(U,V)), IsCellular g ∧ (g.comp h.toFun).Homotopic (k.toFun.comp f) ∧
      let y := k.toFun (f x)
      Function.Bijective (inducedAt k.toFun (f x)) ∧
      ∃ (C D K : Chains (Pi1 V y)) (a : Map C D), lifted g y a ∧ Nonempty (Fiber a K) ∧
        (∀ i : ℤ, i < (n : ℤ)+1 → Subsingleton (homology K i)) ∧
        Module.Finite ℤ[Pi1 V y] (homology K (n+1)) ∧
        ∃ (e : relativePi (n+1) _ (base f x) ≃ homology K (n+1))
          (L : Group (relativePi (n+1) _ (base f x))), letI := L
          laws L ∧ (∀ a b, e (a*b) = e a + e b) ∧
          ∀ (p : Path x x) (a b : relativeCube (n+1) _ (base f x)), along p a b →
            e (cls a) = MonoidAlgebra.single
              (inducedAt k.toFun (f x) (inducedAt f x (loopClass p))) (1 : ℤ) • e (cls b)

open HDiskClass.Spec P202Specs.RelativeFundamentalClass

def coverIso : Prop :=
  ∀ {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
    [CompactlyGeneratedSpace E] [PathConnectedSpace E] (p : C(E,X)),
    IsCoveringMap p → ∀ (A : Set X) [SimplyConnectedSpace (p ⁻¹' A : Set E)]
    (x : (p ⁻¹' A : Set E)) (n : ℕ), relativeConnected (n+1) A →
    ∀ h : Family.{u}, C2_8.Spec.relative h →
    let down := induced (n+1) p (Set.mapsTo_preimage p A) (x := x)
      (y := (⟨p x.val,x.property⟩ : A)) rfl
    Function.Bijective down ∧ Function.Bijective (h n E _ x) ∧
      ∀ i : ℕ, i < n+2 → Subsingleton ((R i).obj (boundaryPair E (p ⁻¹' A)))

end IndexGeometry.TOP08.KernelGeneratorsSpec
