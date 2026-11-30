import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.CongruenceCorrespondence
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Monolith

universe s u

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u} [Nonempty A] {M : Algebra S A}

/-- In a simple algebra the total congruence is the least nonzero congruence. -/
theorem Algebra.IsSimple.isSubdirectlyIrreducible (h : M.IsSimple) :
    M.IsSubdirectlyIrreducible := by
  let := h.1
  apply Algebra.isSubdirectlyIrreducible_iff_bot_isCompletelyMeetIrreducible.mpr
  apply Congruence.bot_isCompletelyMeetIrreducible_iff_exists_monolith.mpr
  refine ⟨⊤, ?_, ?_⟩
  · intro heq
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    exact hab ((Congruence.bot_rel_iff a b).mp (heq ▸ Congruence.top_rel a b))
  · intro φ hφ
    rcases h.2 φ with heq | heq
    · exact (hφ heq).elim
    · rw [heq]

/-- A decomposition into two nontrivial factors has two nonzero projection
kernels with diagonal intersection. -/
theorem Algebra.IsSubdirectlyIrreducible.isDirectlyIndecomposable
    (h : M.IsSubdirectlyIrreducible) : M.IsDirectlyIndecomposable := by
  let := h.1
  obtain ⟨μ, hμ⟩ := Congruence.bot_isCompletelyMeetIrreducible_iff_exists_monolith.mp
    (Algebra.isSubdirectlyIrreducible_iff_bot_isCompletelyMeetIrreducible.mp h)
  refine ⟨h.1, ?_⟩
  intro B C _ _ N P
  rintro ⟨e⟩
  let f : Hom (N.binaryProduct P) N := ⟨Prod.fst, fun _ _ => rfl⟩
  let g : Hom (N.binaryProduct P) P := ⟨Prod.snd, fun _ _ => rfl⟩
  let α := (f.comp e.toHom).ker
  let β := (g.comp e.toHom).ker
  obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne B
  obtain ⟨c₁, c₂, hc⟩ := exists_pair_ne C
  have hα : α ≠ ⊥ := by
    intro heq
    obtain ⟨a₁, ha₁⟩ := e.toEquiv.surjective (b₁, c₁)
    obtain ⟨a₂, ha₂⟩ := e.toEquiv.surjective (b₁, c₂)
    have hrel : α a₁ a₂ := by
      change (e.toEquiv a₁).1 = (e.toEquiv a₂).1
      rw [ha₁, ha₂]
    have ha := (Congruence.bot_rel_iff a₁ a₂).mp (heq ▸ hrel)
    exact hc (congrArg Prod.snd (ha₁.symm.trans ((congrArg e.toEquiv ha).trans ha₂)))
  have hβ : β ≠ ⊥ := by
    intro heq
    obtain ⟨a₁, ha₁⟩ := e.toEquiv.surjective (b₁, c₁)
    obtain ⟨a₂, ha₂⟩ := e.toEquiv.surjective (b₂, c₁)
    have hrel : β a₁ a₂ := by
      change (e.toEquiv a₁).2 = (e.toEquiv a₂).2
      rw [ha₁, ha₂]
    have ha := (Congruence.bot_rel_iff a₁ a₂).mp (heq ▸ hrel)
    exact hb (congrArg Prod.fst (ha₁.symm.trans ((congrArg e.toEquiv ha).trans ha₂)))
  have hmeet : α ⊓ β ≤ ⊥ := by
    intro a b hab
    obtain ⟨hf, hg⟩ := (Congruence.inf_rel_iff α β a b).mp hab
    exact (Congruence.bot_rel_iff a b).mpr (e.toEquiv.injective (Prod.ext hf hg))
  exact hμ.1 (le_bot_iff.mp ((le_inf (hμ.2 hα) (hμ.2 hβ)).trans hmeet))

/-- A proper congruence is maximal among proper congruences exactly when
its quotient is simple. -/
theorem Congruence.quotient_isSimple_iff_maximal (θ : Congruence M) (hθ : θ < ⊤) :
    letI := θ.quotient_nonempty (inferInstance : Nonempty A)
    θ.quotientAlgebra.IsSimple ↔ ∀ φ : Congruence M, θ ≤ φ → φ < ⊤ → φ = θ := by
  have hnontrivial : Nontrivial (Quotient θ.toSetoid) := by
    by_contra h
    have : Subsingleton (Quotient θ.toSetoid) := not_nontrivial_iff_subsingleton.mp h
    apply hθ.ne
    apply top_unique
    intro a b _
    exact (θ.quotientMap_eq_iff a b).mp (Subsingleton.elim _ _)
  let e := θ.quotientOrderIso
  have hbot : e ⊥ = ⟨θ, Set.mem_Ici.mpr le_rfl⟩ := by
    apply Subtype.ext
    rw [Congruence.quotientOrderIso_apply]
    apply Congruence.ext
    intro a b
    rw [Congruence.comap_apply, Congruence.bot_rel_iff, θ.quotientMap_eq_iff]
  have htop : e ⊤ = ⟨⊤, Set.mem_Ici.mpr le_top⟩ := by
    apply Subtype.ext
    rw [Congruence.quotientOrderIso_apply]
    apply Congruence.ext
    intro a b
    exact ⟨fun _ => Congruence.top_rel a b,
      fun _ => Congruence.top_rel (θ.quotientMap a) (θ.quotientMap b)⟩
  constructor
  · intro h φ hle hlt
    let x : Set.Ici θ := ⟨φ, hle⟩
    rcases h.2 (e.symm x) with h | h
    · have hx : x = ⟨θ, Set.mem_Ici.mpr le_rfl⟩ := (e.apply_symm_apply x).symm.trans ((congrArg e h).trans hbot)
      exact congrArg Subtype.val hx
    · have hx : x = ⟨⊤, Set.mem_Ici.mpr le_top⟩ := (e.apply_symm_apply x).symm.trans ((congrArg e h).trans htop)
      exact (hlt.ne (congrArg Subtype.val hx)).elim
  · intro h
    refine ⟨hnontrivial, fun ψ => ?_⟩
    by_cases ht : (e ψ).val = ⊤
    · exact Or.inr (e.injective ((Subtype.ext ht).trans htop.symm))
    · have hb : (e ψ).val = θ := h _ (e ψ).property (lt_of_le_of_ne le_top ht)
      exact Or.inl (e.injective ((Subtype.ext hb).trans hbot.symm))

end UniversalAlgebra
