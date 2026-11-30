import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Classification
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.QuotientCoordinates
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Irreducible

universe s u v

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B}

open private ker_eq_bot_iff_injective from MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.QuotientCoordinates

/-- A surjective homomorphism with diagonal kernel is an isomorphism. -/
theorem Hom.exists_algIso_iff_ker_eq_bot (f : Hom M N) (hs : Function.Surjective f) :
    (∃ e : AlgIso M N, e.toHom = f) ↔ f.ker = ⊥ := by
  rw [ker_eq_bot_iff_injective]
  constructor
  · rintro ⟨e, rfl⟩
    exact e.toEquiv.injective
  · intro hinj
    exact ⟨f.toAlgIso ⟨hinj, hs⟩, rfl⟩

/-- Subdirect irreducibility is complete meet-irreducibility of the diagonal congruence. -/
theorem Algebra.isSubdirectlyIrreducible_iff_bot_isCompletelyMeetIrreducible [Nontrivial A] :
    M.IsSubdirectlyIrreducible ↔ (⊥ : Congruence M).IsCompletelyMeetIrreducible := by
  rw [Congruence.isCompletelyMeetIrreducible_iff_iInf]
  constructor
  · intro h I θ hmeet
    have hf := (Congruence.quotientProductMap_isSubdirectEmbedding_iff θ).2 hmeet
    obtain ⟨i, e, he⟩ := h.2 _ (Congruence.quotientProductMap θ) hf
    rw [Congruence.quotientProductMap, Hom.piProj_comp_piLift] at he
    have hk := ((θ i).quotientMap.exists_algIso_iff_ker_eq_bot
      (θ i).quotientMap_surjective).1 ⟨e, he⟩
    exact ⟨i, (Congruence.ker_quotientMap (θ i)).symm.trans hk⟩
  · intro h
    refine ⟨inferInstance, ?_⟩
    intro I B N f hf
    obtain ⟨i, hi⟩ := h _ (f.subdirect_quotient_reconstruction hf).1
    exact ⟨i, (((Hom.piProj N i).comp f).exists_algIso_iff_ker_eq_bot (hf.2 i)).2 hi⟩

namespace Congruence

/-- The diagonal is completely meet-irreducible exactly when the monolith exists. -/
theorem bot_isCompletelyMeetIrreducible_iff_exists_monolith :
    (⊥ : Congruence M).IsCompletelyMeetIrreducible ↔ ∃ θ : Congruence M, θ.IsMonolith := by
  constructor
  · intro h
    refine ⟨sInf {φ | φ ≠ ⊥}, (isMonolith_iff _).2 ⟨rfl, ?_⟩⟩
    intro heq
    exact h _ heq rfl
  · rintro ⟨θ, hθ⟩ T hT
    by_contra hbot
    have hle : θ ≤ sInf T := le_sInf fun φ hφ =>
      hθ.2 (fun heq => hbot (heq ▸ hφ))
    rw [hT] at hle
    exact hθ.1 (le_bot_iff.mp hle)

/-- On a finite carrier there are only finitely many binary relations,
and each congruence is determined by its relation. -/
theorem finite (M : Algebra S A) [Finite A] : Finite (Congruence M) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype Prop := Fintype.ofFinite Prop
  exact Finite.of_injective (fun θ : Congruence M => θ.toSetoid.r)
    (fun _ _ h => Congruence.ext fun a b => Iff.of_eq (congrFun (congrFun h a) b))

/-- On a finite carrier, binary meet-irreducibility of the diagonal suffices. -/
theorem bot_isCompletelyMeetIrreducible_iff_infIrred [Finite A] :
    (⊥ : Congruence M).IsCompletelyMeetIrreducible ↔ InfIrred (⊥ : Congruence M) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hmax
      have heq : (⊥ : Congruence M) = ⊤ := isMax_iff_eq_top.1 hmax
      exact h ∅ ((sInf_empty).trans heq.symm)
    · intro θ φ hInf
      have hmem := h {θ, φ} (sInf_pair.trans hInf)
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm (a := ⊥)] using hmem
  · intro h T hT
    let _ := finite M
    let hFinite : T.Finite := Set.toFinite T
    have hInf : hFinite.toFinset.inf id = ⊥ := by
      rwa [Finset.inf_id_eq_sInf, hFinite.coe_toFinset]
    obtain ⟨θ, hθ, rfl⟩ := h.finset_inf_eq hInf
    exact hFinite.mem_toFinset.1 hθ

end Congruence
end UniversalAlgebra
