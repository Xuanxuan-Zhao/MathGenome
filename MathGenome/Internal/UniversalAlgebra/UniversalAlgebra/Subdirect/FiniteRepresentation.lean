import Mathlib.Data.Sym.NatCard
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.AvoidingPairs
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.QuotientCoordinates

universe s u

namespace UniversalAlgebra.Algebra

open Congruence

/-- Birkhoff's finite subdirect representation uses at most one quotient
for each unordered pair of distinct elements. The one-element algebra is
isomorphic to the empty product. -/
theorem exists_finite_subdirect_representation {S : Signature.{s}} {A : Type u}
    [Nonempty A] [Finite A] (M : Algebra S A) :
    ∃ (I : Type u) (θ : I → Congruence M),
      Finite I ∧ Nat.card I ≤ (Nat.card A).choose 2 ∧
      (∀ i,
        letI : Nonempty (Quotient (θ i).toSetoid) := (θ i).quotient_nonempty inferInstance
        Finite (Quotient (θ i).toSetoid) ∧ (θ i).quotientAlgebra.IsSubdirectlyIrreducible) ∧
      let f := quotientProductMap θ
      f.IsSubdirectEmbedding ∧
      Subalgebra.IsSubdirectProduct f.rangeSubalgebra ∧
      (∃ e : AlgIso M f.rangeAlgebra, e.toHom = f.toRange) ∧
      (Nat.card A = 1 → IsEmpty I ∧
        ∃ e : AlgIso M (Algebra.pi (fun i => (θ i).quotientAlgebra)), e.toHom = f) := by
  classical
  let I := {p : Sym2 A // ¬ p.IsDiag}
  have existsQuotient (p : Sym2 A) : ¬ p.IsDiag → ∃ θ : Congruence M,
      (letI : Nonempty (Quotient θ.toSetoid) := θ.quotient_nonempty inferInstance
       θ.quotientAlgebra.IsSubdirectlyIrreducible) ∧
      ∀ a b, s(a, b) = p → θ.quotientMap a ≠ θ.quotientMap b := by
    refine p.inductionOn ?_
    intro a b hp
    have hab : a ≠ b := fun h => hp (Sym2.mk_isDiag_iff.mpr h)
    obtain ⟨θ, _, _, hIrred, hSep⟩ :=
      exists_maximal_avoiding_pair (⊥ : Congruence M) a b
        (fun h => hab ((bot_rel_iff a b).mp h))
    refine ⟨θ, hIrred, ?_⟩
    intro x y hxy
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hSep
    · exact hSep.symm
  let θ (i : I) := (existsQuotient i.val i.property).choose
  have hθ (i : I) := (existsQuotient i.val i.property).choose_spec
  have hMeet : (⨅ i, θ i) = ⊥ := by
    refine le_antisymm (Congruence.le_iff.mpr ?_) bot_le
    intro a b hab
    apply (bot_rel_iff a b).mpr
    by_contra hne
    let i : I := ⟨s(a, b), fun hd => hne (Sym2.mk_isDiag_iff.mp hd)⟩
    have habi : θ i a b := (iInf_rel_iff θ a b).mp hab i
    exact (hθ i).2 a b rfl (((θ i).quotientMap_eq_iff a b).mpr habi)
  let f := quotientProductMap θ
  have hf : f.IsSubdirectEmbedding := (quotientProductMap_isSubdirectEmbedding_iff θ).mpr hMeet
  obtain ⟨hRange, hIso⟩ := f.subdirectRange hf
  refine ⟨I, θ, inferInstance, (Sym2.natCard_subtype_not_diag A).le, ?_, hf, hRange, hIso, ?_⟩
  · intro i
    exact ⟨Finite.of_surjective (θ i).quotientMap (θ i).quotientMap_surjective, (hθ i).1⟩
  · intro hCard
    have hSingleton := (Nat.card_eq_one_iff_unique.mp hCard).1
    have hEmpty : IsEmpty I :=
      ⟨fun i => i.property (@Sym2.isDiag_of_subsingleton A hSingleton i.val)⟩
    have hSurj : Function.Surjective f := by
      obtain ⟨a⟩ := ‹Nonempty A›
      exact fun q => ⟨a, funext fun i => (hEmpty.false i).elim⟩
    exact ⟨hEmpty, f.toAlgIso ⟨hf.1, hSurj⟩, rfl⟩

end UniversalAlgebra.Algebra
