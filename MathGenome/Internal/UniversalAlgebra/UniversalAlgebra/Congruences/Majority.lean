import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.Majority
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompatibleRelations
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.TermConditions

universe s u

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

private theorem eval_ternary_related (t : Term S (Fin 3)) {θ : Congruence M}
    {a b c a' b' c' : A} (ha : θ a a') (hb : θ b b') (hc : θ c c') :
    θ (t.eval M ![a, b, c]) (t.eval M ![a', b', c']) := by
  apply θ.compatible.eval t
  simpa only [Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, and_true] using And.intro ha (And.intro hb hc)

/-- A majority term sends a join chain into the first congruence class of its endpoints. -/
theorem Term.IsMajority.congruenceDistributive {t : Term S (Fin 3)}
    (ht : t.IsMajority M) : M.CongruenceDistributive := by
  intro α β γ
  apply le_antisymm
  · intro a b hab
    obtain ⟨hα, hβγ⟩ := (Congruence.inf_rel_iff α (β ⊔ γ) a b).1 hab
    let f (c : A) : A := t.eval M ![a, c, b]
    have inClass (c : A) : α (f c) a := by
      have h := eval_ternary_related t (α.toSetoid.refl' a) (α.toSetoid.refl' c)
        (α.toSetoid.symm' hα)
      rwa [ht.2.1 a c] at h
    have mapEdge (c d : A) (h : β c d ∨ γ c d) :
        (α ⊓ β) (f c) (f d) ∨ (α ⊓ γ) (f c) (f d) := by
      have hαcd := α.toSetoid.trans' (inClass c) (α.toSetoid.symm' (inClass d))
      rcases h with hβ | hγ
      · exact Or.inl ((Congruence.inf_rel_iff α β _ _).2
          ⟨hαcd, eval_ternary_related t (β.toSetoid.refl' a) hβ (β.toSetoid.refl' b)⟩)
      · exact Or.inr ((Congruence.inf_rel_iff α γ _ _).2
          ⟨hαcd, eval_ternary_related t (γ.toSetoid.refl' a) hγ (γ.toSetoid.refl' b)⟩)
    have chain : Relation.ReflTransGen (fun x y => (α ⊓ β) x y ∨ (α ⊓ γ) x y) (f a) (f b) :=
      Relation.ReflTransGen.lift f mapEdge a b ((Congruence.sup_rel_iff β γ a b).1 hβγ)
    have left : f a = a := ht.1 a b
    have right : f b = b := ht.2.2 b a
    rw [left, right] at chain
    exact (Congruence.sup_rel_iff _ _ a b).2 chain
  · exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)

/-- A common majority term makes every member of the class congruence distributive. -/
theorem AlgClass.HasMajorityTerm.congruenceDistributive {K : AlgClass.{s, u} S}
    (hK : K.HasMajorityTerm) : K.CongruenceDistributive := by
  obtain ⟨t, ht⟩ := hK
  intro B hB
  exact (ht B hB).congruenceDistributive

/-- A common majority term gives distributivity on every original set-algebra member. -/
theorem SetAlgClass.HasMajorityTerm.congruenceDistributive {K : SetAlgClass.{s, u} S}
    (hK : K.HasMajorityTerm) : K.CongruenceDistributive := by
  obtain ⟨t, ht⟩ := hK
  intro B hB
  exact (ht B hB).congruenceDistributive

/-- The signature with the two binary lattice operations. -/
def latticeSignature : Signature := MajoritySpec.latticeSignatureValue

/-- Interpret the lattice signature by join and meet. -/
def latticeAlgebra (L : Type u) [Lattice L] : Algebra latticeSignature L :=
  MajoritySpec.latticeAlgebraValue L

/-- The term `((x ⊔ y) ⊓ (x ⊔ z)) ⊓ (y ⊔ z)` in the lattice signature. -/
def latticeMajorityTerm : Term latticeSignature (Fin 3) :=
  MajoritySpec.latticeMajorityTermValue

theorem latticeMajorityTerm_eval {L : Type u} [Lattice L] (x y z : L) :
    latticeMajorityTerm.eval (latticeAlgebra L) ![x, y, z] =
      ((x ⊔ y) ⊓ (x ⊔ z)) ⊓ (y ⊔ z) := rfl

theorem latticeMajorityTerm_isMajority (L : Type u) [Lattice L] :
    latticeMajorityTerm.IsMajority (latticeAlgebra L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [latticeMajorityTerm_eval, sup_idem, inf_sup_self]
  · intro x y
    simp only [latticeMajorityTerm_eval, sup_idem, inf_comm (x ⊔ y) x, inf_sup_self, sup_comm y x]
  · intro x y
    simp only [latticeMajorityTerm_eval, sup_idem, inf_idem, sup_comm y x,
      inf_comm (x ⊔ y) x, inf_sup_self]

/-- Every lattice is congruence distributive. -/
theorem latticeAlgebra_congruenceDistributive (L : Type u) [Lattice L] :
    (latticeAlgebra L).CongruenceDistributive :=
  (latticeMajorityTerm_isMajority L).congruenceDistributive

end UniversalAlgebra
