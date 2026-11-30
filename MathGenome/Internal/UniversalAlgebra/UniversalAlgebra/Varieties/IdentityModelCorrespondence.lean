import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Birkhoff
import Mathlib.Order.Monotone.Defs

universe s w

namespace UniversalAlgebra.SetAlgClass

variable {S : Signature.{s}}

/-- A class models a set of identities exactly when every identity in the set
holds throughout the class. -/
theorem le_mod_iff_subset_id (K : SetAlgClass.{s, w} S) (E : Set (ContextualIdentity S)) :
    K ≤ Mod E ↔ E ⊆ Id K :=
  ⟨fun h e he A hA => h A hA e he, fun h A hA _e he => h he A hA⟩

theorem id_antitone : Antitone (Id.{s, w} (S := S)) :=
  fun _ _ h _e he A hA => he A (h A hA)

theorem mod_antitone : Antitone (Mod.{s, w} (S := S)) :=
  fun _ _ h _A hA e he => hA e (h he)

theorem le_mod_id (K : SetAlgClass.{s, w} S) : K ≤ Mod (Id K) :=
  (le_mod_iff_subset_id K (Id K)).mpr (fun _ h => h)

theorem subset_id_mod (E : Set (ContextualIdentity S)) : E ⊆ Id (Mod.{s, w} E) :=
  (le_mod_iff_subset_id (Mod E) E).mp le_rfl

theorem mod_id_monotone : Monotone (Mod.{s, w} (S := S) ∘ Id.{s, w}) :=
  fun _ _ h => mod_antitone (id_antitone h)

theorem id_mod_monotone : Monotone (Id.{s, w} (S := S) ∘ Mod.{s, w}) :=
  fun _ _ h => id_antitone (mod_antitone h)

theorem mod_id_idempotent (K : SetAlgClass.{s, w} S) :
    Mod.{s, w} (Id (Mod.{s, w} (Id K))) = Mod.{s, w} (Id K) :=
  le_antisymm (mod_antitone (subset_id_mod (Id K))) (le_mod_id (Mod.{s, w} (Id K)))

theorem id_mod_idempotent (E : Set (ContextualIdentity S)) :
    Id (Mod.{s, w} (Id (Mod.{s, w} E))) = Id (Mod.{s, w} E) :=
  Set.Subset.antisymm
    (id_antitone (le_mod_id (Mod.{s, w} E))) (subset_id_mod (Id (Mod.{s, w} E)))

/-- For a signature realized as a set in the ZFC model, the identity-model
closure is HSP and is the least variety containing the original class. -/
theorem mod_id_generated_variety [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S) :
    Mod (Id K) = HSP K ∧
      IsLeast {L : SetAlgClass.{s, w} S | K ≤ L ∧ L.IsVariety} (Mod (Id K)) := by
  have h := mod_id_eq_hsp K
  exact ⟨h, h.symm ▸ HSP_isLeast K⟩

/-- The identity closure of `E` consists of the identities true in every nonempty model of `E`. -/
theorem mem_id_mod_iff (E : Set (ContextualIdentity S)) (e : ContextualIdentity S) :
    e ∈ Id (Mod.{s, w} E) ↔
      ∀ A : SetAlg.{s, w} S, A.algebra.SatisfiesIdentities E →
        A.algebra.SatisfiesContextualIdentity e :=
  Iff.rfl

end UniversalAlgebra.SetAlgClass
