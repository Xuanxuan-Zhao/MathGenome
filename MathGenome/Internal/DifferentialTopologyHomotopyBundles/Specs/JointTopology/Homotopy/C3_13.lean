import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi

noncomputable section
universe u
open P202Specs.Topology Topology
namespace JointTopology.Homotopy.C3_13.Spec
open HCG

structure Tower where
  E : ℕ → Type u
  [top : ∀ j, TopologicalSpace (E j)]
  [cg : ∀ j, CompactlyGeneratedSpace (E j)]
  x : ∀ j, E j
  p : ∀ j, PointedMap (E (j+1)) (E j) (x (j+1)) (x j)
  fib : ∀ j, C1_5.Spec.IsHurewiczFibration.{u,u,0} (p j).map

attribute [instance] Tower.top Tower.cg

namespace Tower
variable (T : Tower.{u})

abbrev Threads := {a : ∀ j, T.E j // ∀ j, (T.p j).map (a (j+1)) = a j}
abbrev Limit := K T.Threads
def base : T.Limit := forgetK.symm ⟨T.x, fun j => (T.p j).point⟩

def proj (j : ℕ) : PointedMap T.Limit (T.E j) T.base (T.x j) where
  map := ⟨fun a => (forgetK a).val j, by
    have h : Continuous (forgetK (X := T.Threads)) :=
      continuous_from_compactlyGenerated.{u} (id : T.Threads → T.Threads) fun _ g => g.continuous
    exact (continuous_apply j).comp (continuous_subtype_val.comp h)⟩
  point := rfl

def stable (n : ℕ) : Prop :=
  ∃ r, ∀ j ≥ r, Function.Surjective (higherInduced n (T.p j))

def groups (n : ℕ) : Subgroup (∀ j, HigherPi (n+1) (T.E j) (T.x j)) where
  carrier := {a | ∀ j, higherInduced n (T.p j) (a (j+1)) = a j}
  one_mem' j := map_one _
  mul_mem' ha hb j := (map_mul _ _ _).trans (congrArg₂ (· * ·) (ha j) (hb j))
  inv_mem' ha j := (map_inv _ _).trans (congrArg Inv.inv (ha j))
end Tower

def iso : Prop :=
  ∀ (T : Tower.{u}) (n : ℕ), T.stable n → T.stable (n+1) →
    ∃ e : HigherPi (n+1) T.Limit T.base ≃* T.groups n,
      ∀ a j, (e a).val j = higherInduced n (T.proj j) a

def connected : Prop :=
  ∀ (T : Tower.{u}), (∀ j, PathConnectedSpace (T.E j)) → T.stable 0 →
    PathConnectedSpace T.Limit

end JointTopology.Homotopy.C3_13.Spec
