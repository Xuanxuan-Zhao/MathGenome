import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.DirectedJoins
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.IrreducibleQuotients
import Mathlib.Order.Zorn

universe s u

namespace UniversalAlgebra.Congruence

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

/-- A pair omitted by a congruence can be separated in a subdirectly
irreducible quotient by a maximal congruence extending it. -/
theorem exists_maximal_avoiding_pair [Nonempty A] (η : Congruence M) (a b : A)
    (hab : ¬ η a b) :
    ∃ θ : Congruence M,
      Maximal (fun φ : Congruence M => η ≤ φ ∧ ¬ φ a b) θ ∧
      IsLeast (Set.Ioi θ)
        (θ ⊔ generated M (fun x y => (x, y) ∈ ({(a, b)} : Set (A × A)))) ∧
      (letI : Nonempty (Quotient θ.toSetoid) := θ.quotient_nonempty inferInstance
       θ.quotientAlgebra.IsSubdirectlyIrreducible) ∧
      θ.quotientMap a ≠ θ.quotientMap b := by
  classical
  let D : Set (Congruence M) := {φ | η ≤ φ ∧ ¬ φ a b}
  obtain ⟨θ, hθ⟩ : ∃ θ, Maximal (· ∈ D) θ := by
    apply zorn_le₀
    intro C hCD hchain
    rcases C.eq_empty_or_nonempty with rfl | hC
    · exact ⟨η, ⟨le_rfl, hab⟩, fun _ hφ => hφ.elim⟩
    · obtain ⟨φ, hφ⟩ := hC
      refine ⟨sSup C, ⟨(hCD hφ).1.trans (le_sSup hφ), ?_⟩, fun _ => le_sSup⟩
      intro hrel
      obtain ⟨ψ, hψ, habψ⟩ := (sSup_rel_iff_of_directedOn ⟨φ, hφ⟩
        hchain.directedOn a b).1 hrel
      exact (hCD hψ).2 habψ
  let R : A → A → Prop := fun x y => (x, y) ∈ ({(a, b)} : Set (A × A))
  let θplus : Congruence M := θ ⊔ generated M R
  have hleast : IsLeast (Set.Ioi θ) θplus := by
    constructor
    · have hle : θ ≤ θplus := le_sup_left
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hgen : generated M R a b :=
        rel_le_generated M R (Set.mem_singleton (a, b))
      have hle' : generated M R ≤ θplus := le_sup_right
      have hrel : θplus a b := le_iff.mp hle' hgen
      exact hθ.1.2 (heq.symm ▸ hrel)
    · intro φ hφ
      have hlt : θ < φ := hφ
      have hrel : φ a b := by
        by_contra havoids
        exact (not_le_of_gt hlt) (hθ.2 ⟨hθ.1.1.trans hlt.le, havoids⟩ hlt.le)
      refine sup_le hlt.le ((generated_le_iff M R φ).2 ?_)
      intro x y hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hxy)
      exact hrel
  have hproper : θ < ⊤ := hleast.1.trans_le le_top
  have hirred : θ.IsCompletelyMeetIrreducible := by
    intro T hT
    by_contra hnot
    have hbound : θplus ≤ sInf T := by
      apply le_sInf
      intro φ hφ
      apply hleast.2
      have hθφ : θ ≤ φ := hT ▸ sInf_le hφ
      exact lt_of_le_of_ne hθφ (fun heq => hnot (heq.symm ▸ hφ))
    exact (not_le_of_gt hleast.1) (hT ▸ hbound)
  exact ⟨θ, hθ, hleast, (θ.quotient_isSubdirectlyIrreducible_iff hproper).2 hirred,
    fun heq => hθ.1.2 ((θ.quotientMap_eq_iff a b).1 heq)⟩

end UniversalAlgebra.Congruence
