import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Extensions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Machines

open FirstOrder FirstOrder.Language
universe u v w
namespace JointFoundations.FND03
open Specs.JointFoundations.FND03

abbrev esoHolds := @esoHolds_value
abbrev orderedInput := @orderedInput_value
abbrev lfpSat := @lfpSat_value
abbrev lfpHolds := @lfpHolds_value
abbrev lfpUpdate := @lfpUpdate_value

variable {L : Language.{u,v}} {M : Type w} [L.Structure M]
  {r n k : ℕ} {a : Fin r → ℕ} {p : Fin r → Bool} {T U : Tables M a}

/-- The arity-indexed fresh symbols are enumerated by the prefix positions. -/
instance finitePrefixRelations (a : Fin r → ℕ) :
    Finite (Σ k, (prefixLanguage a).Relations k) := by
  let f : Fin r → (Σ k, (prefixLanguage a).Relations k) :=
    fun i => ⟨a i, ⟨i, rfl⟩⟩
  apply Finite.of_surjective f
  rintro ⟨k, i, hi⟩
  subst k
  exact ⟨i, rfl⟩

theorem SignedLE.push (h : SignedLE p T U) {S S' : Set (Fin k → M)} (hs : S ⊆ S') :
    SignedLE (Fin.cons true p) (pushTable S T) (pushTable S' U) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hs
  | succ i => exact h i

theorem SignedLE.flip (h : SignedLE p T U) : SignedLE (fun i => !(p i)) U T := by
  intro i
  specialize h i
  cases hi : p i <;> simp_all

/-- Under a fixed point, every pre-fixed table for the larger environment
is also pre-fixed for the smaller one. This handles arbitrary nesting. -/
theorem lfpSat_signed (φ : LfpFormula L a p n) (h : SignedLE p T U) (e : Fin n → M) :
    lfpSat_value φ T e → lfpSat_value φ U e := by
  induction φ with
  | bot | equal | input => exact id
  | read i hi t =>
    have hs := h i
    rw [ite_eq_left hi] at hs
    simp only [lfpSat_value]
    exact fun ht => hs ht
  | neg φ ih =>
    simp only [lfpSat_value]
    exact fun hn hu => hn (ih h.flip e hu)
  | conj φ ψ ih jh =>
    simp only [lfpSat_value]
    exact fun ht => ⟨ih h e ht.1, jh h e ht.2⟩
  | all φ ih =>
    simp only [lfpSat_value]
    exact fun ht x => ih h _ (ht x)
  | fix φ t ih =>
    simp only [lfpSat_value]
    intro ht
    refine Set.mem_of_subset_of_mem (sInf_le_sInf ?_) ht
    intro S hs x hx
    exact hs (ih (h.push (Set.Subset.refl S)) (Fin.append x e) hx)

theorem lfpUpdate_mono
    (φ : LfpFormula L (Fin.cons k a) (Fin.cons true p) (k+n))
    (T : Tables M a) (e : Fin n → M) : Monotone (lfpUpdate_value φ T e) := by
  have h : SignedLE p T T := by
    intro i
    split <;> exact Set.Subset.refl _
  intro S S' hs x hx
  exact lfpSat_signed φ (h.push hs) (Fin.append x e) hx

theorem lfpSat_fix
    (φ : LfpFormula L (Fin.cons k a) (Fin.cons true p) (k+n))
    (T : Tables M a) (e : Fin n → M) :
    ∃ S, IsLeast (Function.fixedPoints (lfpUpdate_value φ T e)) S ∧
      ∀ t : Fin k → Fin n, lfpSat_value (.fix φ t) T e ↔ e ∘ t ∈ S := by
  let F : Set (Fin k → M) →o Set (Fin k → M) :=
    ⟨lfpUpdate_value φ T e, lfpUpdate_mono φ T e⟩
  refine ⟨F.lfp, F.isLeast_lfp, fun t => ?_⟩
  rw [lfpSat_value]
  rfl

end JointFoundations.FND03
