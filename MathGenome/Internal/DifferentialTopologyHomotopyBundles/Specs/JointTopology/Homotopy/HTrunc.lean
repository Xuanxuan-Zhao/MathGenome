import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HKill
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCG

open P202.Cellular P202Specs.Topology Set
universe u
namespace JointTopology.Homotopy.HTrunc.Spec
open HCG.Spec

def Truncated {Y : Type u} [TopologicalSpace Y] (y : Y) (n : ℕ) : Prop :=
  ∀ r : ℕ, n < r+1 → Subsingleton (HigherPi (r+1) Y y)

def Universal {X P : Type u} [TopologicalSpace X] [TopologicalSpace P]
    (x : X) (i : C(X,P)) (n : ℕ) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [PathConnectedSpace Y] (y : Y), Truncated y n →
    ∃ F : basedClasses (i x) y → basedClasses x y,
      Function.Bijective F ∧ ∀ g : basedMap (i x) y,
        F (Quotient.mk (basedSetoid (i x) y) g) =
          Quotient.mk (basedSetoid x y) ⟨g.val.comp i, g.property⟩

def Cellular {X P : Type u} [TopologicalSpace X] [TopologicalSpace P]
    [CWStructure X] [CWStructure P] (i : C(X,P)) : Prop :=
  ∀ k : ℕ, MapsTo i (skeleton X k) (skeleton P k)

/-- The stage is based at i x. Stages through b are points. -/
structure Stage {X : Type u} [TopologicalSpace X] [CWStructure X] (x : X) (b n : ℕ) where
  space : Type u
  [top : TopologicalSpace space]
  [cw : CWStructure space]
  [paths : PathConnectedSpace space]
  i : C(X,space)
  vertex : i x ∈ skeleton space 0
  cellular : Cellular i
  point : n ≤ b → Subsingleton space
  inclusion : b < n → HCWGlueSpec.SubcomplexMap i
  components : Function.Bijective (componentMap i)
  low : ∀ r : ℕ, r+1 ≤ n → Function.Bijective
    (higherInduced r (PointedMap.mk i (show i x = i x from rfl)))
  high : Truncated (i x) n
  universal : Universal x i n

attribute [instance] Stage.top Stage.cw Stage.paths

def tower : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    (x : X), x ∈ skeleton X 0 → ∀ b : ℕ,
    (b = 0 ∨ (b = 1 ∧ Subsingleton (HigherPi 1 X x))) →
    ∃ (P : ∀ n, Stage x b n) (q : ∀ n, C((P (n+1)).space,(P n).space)),
      ∀ n, Cellular (q n) ∧ (q n).comp (P (n+1)).i = (P n).i

end JointTopology.Homotopy.HTrunc.Spec
