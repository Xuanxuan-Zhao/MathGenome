import Mathlib.Geometry.Group.WordMetric

namespace Geo05

variable {G : Type*} [Group G] {S : Set G}

/-- The length of a shortest word in generators from `S` and their inverses. -/
noncomputable def wordLength (hS : Subgroup.closure S = ⊤) (g : G) : ℕ :=
  (Group.Generators.ofSet hS).wordLength g

/-- The word metric and norm associated with `S`, for use as a local instance. -/
@[instance_reducible]
noncomputable def wordNormedGroup (hS : Subgroup.closure S = ⊤) : NormedGroup G :=
  (Group.Generators.ofSet hS).normedGroup

/-- The word distance with the generating set determined by `hS`.
Finiteness of `S` is unnecessary for defining the metric. -/
noncomputable def wordDist (hS : Subgroup.closure S = ⊤) (g k : G) : ℝ :=
  wordLength hS (g⁻¹ * k)

/-- The explicit word distance agrees with the distance from the local normed group. -/
theorem dist_wordNormedGroup (hS : Subgroup.closure S = ⊤) (g k : G) :
    letI : NormedGroup G := wordNormedGroup hS
    dist g k = wordDist hS g k := rfl

/-- The empty set generates the trivial group and gives its zero distance. -/
theorem wordDist_empty [Subsingleton G] :
    ∃ hS : Subgroup.closure (∅ : Set G) = ⊤, ∀ g k : G, wordDist hS g k = 0 := by
  have hS : Subgroup.closure (∅ : Set G) = ⊤ :=
    (Subgroup.eq_top_iff' _).2 fun g =>
      Subsingleton.elim (1 : G) g ▸ (Subgroup.closure (∅ : Set G)).one_mem
  refine ⟨hS, fun g k => ?_⟩
  simp [wordDist, wordLength, Subsingleton.elim k g]

end Geo05
