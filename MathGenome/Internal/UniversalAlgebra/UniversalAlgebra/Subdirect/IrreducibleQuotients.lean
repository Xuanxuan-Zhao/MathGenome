import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.IrreducibleQuotients
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.CongruenceCorrespondence
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Monolith

universe s u v

namespace UniversalAlgebra

namespace Congruence

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

/-- A proper congruence has at least two distinct quotient classes. -/
theorem quotient_nontrivial [Nonempty A] (θ : Congruence M) (hθ : θ < ⊤) :
    Nontrivial (Quotient θ.toSetoid) := by
  classical
  refine ⟨?_⟩
  by_contra! h
  apply hθ.ne
  apply Congruence.ext
  intro a b
  exact ⟨fun _ => top_rel a b,
    fun _ => (θ.quotientMap_eq_iff a b).1 (h (θ.quotientMap a) (θ.quotientMap b))⟩

private theorem quotientOrderIso_bot (θ : Congruence M) :
    θ.quotientOrderIso ⊥ = ⟨θ, Set.mem_Ici.mpr le_rfl⟩ := by
  apply Subtype.ext
  apply Congruence.ext
  intro a b
  rw [quotientOrderIso_apply, comap_apply, bot_rel_iff, quotientMap_eq_iff]

/-- The meet in the upper interval is the ambient meet, also for an empty family. -/
theorem quotientOrderIso_sInf (θ : Congruence M)
    (T : Set (Congruence θ.quotientAlgebra)) :
    (θ.quotientOrderIso (sInf T)).val =
      sInf ((fun ψ => (θ.quotientOrderIso ψ).val) '' T) := by
  let e := θ.quotientOrderIso
  let U := (fun ψ => (e ψ).val) '' T
  change (e (sInf T)).val = sInf U
  have hU : θ ≤ sInf U := by
    apply le_sInf
    rintro _ ⟨ψ, _, rfl⟩
    exact (e ψ).property
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨ψ, hψ, rfl⟩
    exact e.monotone (sInf_le hψ)
  · let ρ : Set.Ici θ := ⟨sInf U, hU⟩
    have hρ : e.symm ρ ≤ sInf T := by
      apply le_sInf
      intro ψ hψ
      apply e.le_iff_le.mp
      rw [e.apply_symm_apply]
      change sInf U ≤ (e ψ).val
      exact sInf_le ⟨ψ, hψ, rfl⟩
    have h := e.monotone hρ
    rw [e.apply_symm_apply] at h
    exact h

private theorem quotient_bot_irreducible_iff (θ : Congruence M) :
    (⊥ : Congruence θ.quotientAlgebra).IsCompletelyMeetIrreducible ↔
      θ.IsCompletelyMeetIrreducible := by
  let e := θ.quotientOrderIso
  let f := fun ψ => (e ψ).val
  have hbot : f ⊥ = θ := congrArg Subtype.val (quotientOrderIso_bot θ)
  constructor
  · intro h T hT
    let U := f ⁻¹' T
    have hImage : f '' U = T := by
      ext φ
      constructor
      · rintro ⟨ψ, hψ, rfl⟩
        exact hψ
      · intro hφ
        have hle : θ ≤ φ := hT ▸ sInf_le hφ
        let ρ : Set.Ici θ := ⟨φ, hle⟩
        have hρ : f (e.symm ρ) = φ := congrArg Subtype.val (e.apply_symm_apply ρ)
        exact ⟨e.symm ρ, show f (e.symm ρ) ∈ T by rwa [hρ], hρ⟩
    have hInf : sInf U = ⊥ := by
      apply e.injective
      apply Subtype.ext
      exact ((quotientOrderIso_sInf θ U).trans (congrArg sInf hImage)).trans
        (hT.trans hbot.symm)
    have hb : f ⊥ ∈ T := h U hInf
    rwa [hbot] at hb
  · intro h U hU
    have hInf : sInf (f '' U) = θ := by
      rw [← quotientOrderIso_sInf θ U, hU]
      exact hbot
    obtain ⟨ψ, hψ, heq⟩ := h (f '' U) hInf
    have : ψ = ⊥ := e.injective (Subtype.ext (heq.trans hbot.symm))
    rwa [this] at hψ

/-- The subdirectly irreducible quotients by proper congruences correspond
to the completely meet-irreducible congruences of the original algebra. -/
theorem quotient_isSubdirectlyIrreducible_iff [Nonempty A]
    (θ : Congruence M) (hθ : θ < ⊤) :
    letI : Nonempty (Quotient θ.toSetoid) := θ.quotient_nonempty inferInstance
    θ.quotientAlgebra.IsSubdirectlyIrreducible ↔ θ.IsCompletelyMeetIrreducible := by
  let : Nontrivial (Quotient θ.toSetoid) := θ.quotient_nontrivial hθ
  exact Algebra.isSubdirectlyIrreducible_iff_bot_isCompletelyMeetIrreducible.trans
    (quotient_bot_irreducible_iff θ)

/-- The least congruence above a completely meet-irreducible congruence
descends to the monolith, with its relation induced on quotient classes. -/
theorem exists_quotient_monolith [Nonempty A] (θ : Congruence M) (_ : θ < ⊤)
    (h : θ.IsCompletelyMeetIrreducible) :
    ∃ φ : Congruence M, ∃ hφ : θ < φ,
      IsLeast (Set.Ioi θ) φ ∧ (θ.quotientCongruence φ hφ.le).IsMonolith ∧
        ∀ a b : A, θ.quotientCongruence φ hφ.le (θ.quotientMap a) (θ.quotientMap b) ↔ φ a b := by
  obtain ⟨μ, hμ⟩ := bot_isCompletelyMeetIrreducible_iff_exists_monolith.1
    ((quotient_bot_irreducible_iff θ).2 h)
  let e := θ.quotientOrderIso
  have hlt : θ < (e μ).val := by
    have h : (⊥ : Congruence θ.quotientAlgebra) < μ :=
      lt_of_le_of_ne bot_le (Ne.symm hμ.1)
    have he := e.strictMono h
    rw [quotientOrderIso_bot θ] at he
    exact he
  refine ⟨(e μ).val, hlt, ⟨hlt, ?_⟩, ?_, θ.quotientCongruence_apply _ _⟩
  · intro φ hφ
    let ρ : Set.Ici θ := ⟨φ, (show θ < φ from hφ).le⟩
    have hne : e.symm ρ ≠ ⊥ := by
      intro heq
      have hEq := congrArg e heq
      rw [e.apply_symm_apply, quotientOrderIso_bot θ] at hEq
      exact (show θ < φ from hφ).ne (congrArg Subtype.val hEq).symm
    have hle := e.monotone (hμ.2 hne)
    rw [e.apply_symm_apply] at hle
    exact hle
  · change (e.symm (e μ)).IsMonolith
    rwa [e.symm_apply_apply]

end Congruence

namespace AlgIso

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B} [Nonempty A] [Nonempty B]

private theorem isSubdirectlyIrreducible_of_iso (e : AlgIso M N)
    (h : M.IsSubdirectlyIrreducible) : N.IsSubdirectlyIrreducible := by
  let : Nontrivial A := h.1
  refine ⟨e.toEquiv.injective.nontrivial, ?_⟩
  intro I C P f hf
  have hg : (f.comp e.toHom).IsSubdirectEmbedding :=
    ⟨hf.1.comp e.toEquiv.injective, fun i => (hf.2 i).comp e.toEquiv.surjective⟩
  obtain ⟨i, d, hd⟩ := h.exists_coordinate_iso P (f.comp e.toHom) hg
  let g := (Hom.piProj P i).comp f
  have hinj : Function.Injective (g.comp e.toHom) := by
    change d.toHom = g.comp e.toHom at hd
    rw [← hd]
    exact d.toEquiv.injective
  refine ⟨i, g.toAlgIso ⟨?_, hf.2 i⟩, rfl⟩
  intro x y hxy
  obtain ⟨a, rfl⟩ := e.toEquiv.surjective x
  obtain ⟨b, rfl⟩ := e.toEquiv.surjective y
  exact congrArg e.toEquiv (hinj hxy)

/-- Subdirect irreducibility is preserved by algebra isomorphisms. -/
theorem isSubdirectlyIrreducible_iff (e : AlgIso M N) :
    M.IsSubdirectlyIrreducible ↔ N.IsSubdirectlyIrreducible :=
  ⟨isSubdirectlyIrreducible_of_iso e, isSubdirectlyIrreducible_of_iso e.symm⟩

end AlgIso

end UniversalAlgebra
