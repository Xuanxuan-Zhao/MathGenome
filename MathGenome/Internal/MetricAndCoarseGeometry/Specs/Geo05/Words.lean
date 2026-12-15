import Mathlib.Geometry.Group.WordMetric

namespace Specs.Geo05

universe u

def WordLengthType : Type (u + 1) :=
  ∀ {G : Type u} [Group G] {S : Set G}, Subgroup.closure S = ⊤ → G → ℕ

noncomputable def wordLength : WordLengthType :=
  fun {_} [_] {_} hS g => (Group.Generators.ofSet hS).wordLength g

def WordNormedGroupType : Type (u + 1) :=
  ∀ {G : Type u} [Group G] {S : Set G}, Subgroup.closure S = ⊤ → NormedGroup G

noncomputable def wordNormedGroup : WordNormedGroupType :=
  fun {_} [_] {_} hS => (Group.Generators.ofSet hS).normedGroup

def WordDistType : Type (u + 1) :=
  ∀ {G : Type u} [Group G] {S : Set G}, Subgroup.closure S = ⊤ → G → G → ℝ

noncomputable def wordDist : WordDistType :=
  fun {_} [_] {_} hS g k => ((Group.Generators.ofSet hS).wordLength (g⁻¹ * k) : ℝ)

def DistWordNormedGroup : Prop :=
  ∀ {G : Type u} [Group G] {S : Set G} (hS : Subgroup.closure S = ⊤) (g k : G),
    letI : NormedGroup G := wordNormedGroup hS
    dist g k = wordDist hS g k

def WordDistEmpty : Prop :=
  ∀ {G : Type u} [Group G] [Subsingleton G],
    ∃ hS : Subgroup.closure (∅ : Set G) = ⊤, ∀ g k : G, wordDist hS g k = 0

end Specs.Geo05
