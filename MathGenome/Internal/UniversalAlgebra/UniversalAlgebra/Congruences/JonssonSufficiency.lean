import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompatibleRelations
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.TermConditions

universe s u w

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

private theorem eval_ternary (θ : Congruence M) (p : Term S (Fin 3))
    {a b c a' b' c' : A} (ha : θ a a') (hb : θ b b') (hc : θ c c') :
    θ (p.eval M ![a, b, c]) (p.eval M ![a', b', c']) := by
  apply θ.compatible.eval p
  simp [Fin.forall_fin_succ, ha, hb, hc]

/-- An algebra admitting a Jónsson sequence has a distributive congruence lattice. -/
theorem IsJonssonSequence.congruenceDistributive {n : ℕ}
    {t : Fin (n + 1) → Term S (Fin 3)} (ht : IsJonssonSequence M t) :
    M.CongruenceDistributive := by
  obtain ⟨hfirst, hlast, habsorb, heven, hodd⟩ := ht
  intro α β γ
  refine le_antisymm ?_ (sup_le (inf_le_inf_left α le_sup_left)
    (inf_le_inf_left α le_sup_right))
  intro a b hab
  obtain ⟨habα, habJoin⟩ := (Congruence.inf_rel_iff α (β ⊔ γ) a b).1 hab
  let δ := (α ⊓ β) ⊔ (α ⊓ γ)
  let value (i : Fin (n + 1)) (c : A) := (t i).eval M ![a, c, b]
  have within (i : Fin (n + 1)) (c : A) : α a (value i c) := by
    have hc := eval_ternary α (t i) (α.toSetoid.refl' a) (α.toSetoid.refl' c) habα
    rwa [habsorb i a c] at hc
  have row (i : Fin (n + 1)) : δ (value i a) (value i b) := by
    apply (Congruence.sup_rel_iff (α ⊓ β) (α ⊓ γ) _ _).2
    refine Relation.ReflTransGen.lift (value i) ?_ a b
      ((Congruence.sup_rel_iff β γ a b).1 habJoin)
    intro c d hcd
    have hα := α.toSetoid.trans' (α.toSetoid.symm' (within i c)) (within i d)
    rcases hcd with hβ | hγ
    · exact Or.inl ((Congruence.inf_rel_iff α β _ _).2
        ⟨hα, eval_ternary β (t i) (β.toSetoid.refl' a) hβ (β.toSetoid.refl' b)⟩)
    · exact Or.inr ((Congruence.inf_rel_iff α γ _ _).2
        ⟨hα, eval_ternary γ (t i) (γ.toSetoid.refl' a) hγ (γ.toSetoid.refl' b)⟩)
  have reach : ∀ i, δ a (value i a) := by
    apply Fin.induction
    · change δ a ((t 0).eval M ![a, a, b])
      simpa only [hfirst] using δ.toSetoid.refl' a
    · intro i hi
      rcases Nat.even_or_odd i.val with he | ho
      · have step : value i.castSucc a = value i.succ a := heven i he a b
        exact step ▸ hi
      · have step : value i.castSucc b = value i.succ b := hodd i ho a b
        have hright : δ a (value i.succ b) :=
          step ▸ δ.toSetoid.trans' hi (row i.castSucc)
        exact δ.toSetoid.trans' hright (δ.toSetoid.symm' (row i.succ))
  have hlastRow := reach (Fin.last n)
  change δ a ((t (Fin.last n)).eval M ![a, a, b]) at hlastRow
  rwa [hlast] at hlastRow

/-- A common Jónsson sequence gives congruence distributivity throughout the class. -/
theorem SetAlgClass.HasJonssonTerms.congruenceDistributive {K : SetAlgClass.{s, w} S}
    (h : K.HasJonssonTerms) : K.CongruenceDistributive := by
  obtain ⟨n, t, ht⟩ := h
  intro B hB
  exact (ht B hB).congruenceDistributive

end UniversalAlgebra
