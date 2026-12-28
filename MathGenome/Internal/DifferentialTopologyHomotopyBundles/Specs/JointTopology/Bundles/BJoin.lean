import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPrincipal
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! TOP06 C03, Milnor's countable join. -/
noncomputable section
namespace JointTopology.Bundles
open Specs.Geo0702.Core.Principal TopologicalSpace
universe u v

structure EG (G : Type u) where
  weight : ℕ+ →₀ ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i ∈ weight.support, weight i = 1
  label : ∀ i, 0 < weight i → G

namespace EG
variable {G : Type u} {H : Type v}

/-- Relabel the occupied slots without changing their weights. -/
def relabel (f : G → H) (x : EG G) : EG H :=
  ⟨x.weight, x.nonneg, x.total, fun i h => f (x.label i h)⟩

def action (G : Type u) [Group G] : RightAction G (EG G) where
  act x g := x.relabel (· * g)
  act_one x := by simp [relabel]
  act_mul x g h := by simp [relabel, mul_assoc]

def orbit (G : Type u) [Group G] : Setoid (EG G) where
  r x y := ∃ g, (action G).act x g = y
  iseqv := by
    constructor
    · exact fun x => ⟨1, (action G).act_one x⟩
    · rintro x _ ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [(action G).act_mul, mul_inv_cancel, (action G).act_one]⟩
    · rintro x _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨g * h, ((action G).act_mul x g h).symm⟩

variable [TopologicalSpace G] [TopologicalSpace H]

/-- A label test includes the condition that the slot is active. -/
def subbasis (G : Type u) [TopologicalSpace G] : Set (Set (EG G)) :=
  {s | ∃ i : ℕ+, (∃ U : Set ℝ, IsOpen U ∧ s = {x | x.weight i ∈ U}) ∨
    (∃ V : Set G, IsOpen V ∧ s = {x | ∃ h : 0 < x.weight i, x.label i h ∈ V})}

instance topology : TopologicalSpace (EG G) := generateFrom (subbasis G)

variable [Group G] [Group H]

def map (φ : ContinuousMonoidHom G H) : C(EG G, EG H) where
  toFun := relabel φ
  continuous_toFun := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨i, (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩)⟩
    · exact isOpen_generateFrom_of_mem (g := subbasis G) ⟨i, .inl ⟨U, hU, rfl⟩⟩
    · exact isOpen_generateFrom_of_mem (g := subbasis G)
        ⟨i, .inr ⟨φ ⁻¹' V, hV.preimage φ.continuous, rfl⟩⟩

theorem map_act (φ : ContinuousMonoidHom G H) (x : EG G) (g : G) :
    map φ ((action G).act x g) = (action H).act (map φ x) (φ g) := by
  change relabel φ (relabel (· * g) x) = relabel (· * φ g) (relabel φ x)
  simp [relabel]

end EG

abbrev BG (G : Type u) [Group G] := Quotient (EG.orbit G)

variable {G : Type u} {H : Type v} [TopologicalSpace G] [TopologicalSpace H]
  [Group G] [Group H]

def EG.proj : C(EG G, BG G) :=
  ⟨@Quotient.mk' _ (EG.orbit G), continuous_quotient_mk'⟩

def BG.map (φ : ContinuousMonoidHom G H) : C(BG G, BG H) := by
  have respects : ∀ ⦃x y⦄, (EG.orbit G).r x y →
      (EG.orbit H).r (EG.map φ x) (EG.map φ y) := by
    rintro x _ ⟨g, rfl⟩
    exact ⟨φ g, (EG.map_act φ x g).symm⟩
  exact ⟨_, (EG.map φ).continuous.quotient_map' (s := EG.orbit G) (t := EG.orbit H) respects⟩

namespace Expected
abbrev EGType := type_of% @EG
abbrev EGValue : EGType := @EG
abbrev joinTopologyType := type_of% @EG.topology
abbrev joinTopologyValue : joinTopologyType := @EG.topology
abbrev joinActionType := type_of% @EG.action
abbrev joinActionValue : joinActionType := @EG.action
abbrev joinOrbitType := type_of% @EG.orbit
abbrev joinOrbitValue : joinOrbitType := @EG.orbit
abbrev BGType := type_of% @BG
abbrev BGValue : BGType := @BG
abbrev joinProjectionType := type_of% @EG.proj
abbrev joinProjectionValue : joinProjectionType := @EG.proj
abbrev mapEGType := type_of% @EG.map
abbrev mapEGValue : mapEGType := @EG.map
abbrev mapBGType := type_of% @BG.map
abbrev mapBGValue : mapBGType := @BG.map
end Expected
end JointTopology.Bundles
