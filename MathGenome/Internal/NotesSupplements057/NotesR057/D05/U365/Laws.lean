import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U365.Laws
import MathGenome.Internal.NotesSupplements057.NotesR057.D05.U365.Restriction
import Mathlib.Order.Preorder.Finite

/-! R057-D05-365. Shuffle laws on arbitrary alternating forms. -/
namespace NotesR057.D05.U365
open Specs.D05.M15.ExteriorPairing.AlternatingForms

theorem shuffle_assoc : Specs.NotesR057.D05.U365.shuffle_assoc := by
  intro K V _ _ _ p q r B C D
  apply ext_of_finite_restrictions
  intro S _
  rw [restrict_finCongr S, restrict_shuffle S, restrict_shuffle S,
    restrict_shuffle S, restrict_shuffle S]
  exact D05.M15.ExteriorPairing.AlternatingForms.associativity p q r _ _ _

theorem shuffle_comm : Specs.NotesR057.D05.U365.shuffle_comm := by
  intro K V _ _ _ p q B C
  apply ext_of_finite_restrictions
  intro S _
  rw [restrict_shuffle S, restrict_smul S, restrict_finCongr S, restrict_shuffle S]
  exact D05.M15.ExteriorPairing.AlternatingForms.graded_commutativity p q _ _

theorem shuffle_zero_right : Specs.NotesR057.D05.U365.shuffle_zero_right := by
  intro K V _ _ _ p B A
  classical
  let e : {σ : Equiv.Perm (Fin (p+0)) // IsShuffle p 0 σ} :=
    ⟨1, fun _ _ h => h, fun i => Fin.elim0 i⟩
  have he : ∀ σ : {σ : Equiv.Perm (Fin (p+0)) // IsShuffle p 0 σ}, σ = e := by
    intro σ
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact σ.property.1.apply_eq (x := i)
  apply AlternatingMap.ext
  intro x
  change shuffleProduct B A x = A Fin.elim0 * B x
  rw [D05.M15.ExteriorPairing.AlternatingForms.shuffle_formula p 0 B A x,
    Finset.sum_eq_single_of_mem e (Finset.mem_univ _) (fun σ _ h => (h (he σ)).elim)]
  have empty : (fun j : Fin 0 => x (e.val (Fin.natAdd p j))) = Fin.elim0 :=
    funext fun j => Fin.elim0 j
  rw [empty, mul_comm (A Fin.elim0), show e.val = 1 from rfl, map_one, one_smul]
  rfl

theorem shuffle_zero_left : Specs.NotesR057.D05.U365.shuffle_zero_left := by
  intro K V _ _ _ p A B
  rw [shuffle_comm 0 p A B, Nat.zero_mul, pow_zero, one_smul, ← shuffle_zero_right p B A]
  apply AlternatingMap.ext
  intro x
  rfl

end NotesR057.D05.U365
