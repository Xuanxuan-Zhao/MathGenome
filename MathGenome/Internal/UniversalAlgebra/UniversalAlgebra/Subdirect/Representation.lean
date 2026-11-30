import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.AvoidingPairs
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.QuotientCoordinates

universe s u

namespace UniversalAlgebra.Algebra

/-- Birkhoff's subdirect representation by quotients. A singleton is represented
by the empty family and the quotient product map is then an isomorphism. -/
theorem exists_subdirect_representation {S : Signature.{s}} {A : Type u}
    (M : Algebra S A) [Nonempty A] :
    ∃ (I : Type u) (θ : I → Congruence M),
      (∀ i,
        letI : Nonempty (Quotient (θ i).toSetoid) := (θ i).quotient_nonempty inferInstance
        (θ i).quotientAlgebra.IsSubdirectlyIrreducible) ∧
      let f := Congruence.quotientProductMap θ
      f.IsSubdirectEmbedding ∧
      f.rangeSubalgebra.IsSubdirectProduct ∧
      (∃ e : AlgIso M f.rangeAlgebra, e.toHom = f.toRange) ∧
      (Subsingleton A → IsEmpty I ∧
        ∃ e : AlgIso M (Algebra.pi (fun i => (θ i).quotientAlgebra)), e.toHom = f) := by
  classical
  let I := {p : A × A // p.1 ≠ p.2}
  have factor (i : I) : ∃ θ : Congruence M,
      (letI : Nonempty (Quotient θ.toSetoid) := θ.quotient_nonempty inferInstance
       θ.quotientAlgebra.IsSubdirectlyIrreducible) ∧
      θ.quotientMap i.val.1 ≠ θ.quotientMap i.val.2 := by
    obtain ⟨θ, _, _, hθ, hsep⟩ := Congruence.exists_maximal_avoiding_pair
      (⊥ : Congruence M) i.val.1 i.val.2
      (fun h => i.property ((Congruence.bot_rel_iff _ _).mp h))
    exact ⟨θ, hθ, hsep⟩
  choose θ hθ hsep using factor
  let f := Congruence.quotientProductMap θ
  have hf : f.IsSubdirectEmbedding := by
    apply (Congruence.quotientProductMap_isSubdirectEmbedding_iff θ).2
    refine le_antisymm (Congruence.le_iff.mpr ?_) bot_le
    intro a b hab
    apply (Congruence.bot_rel_iff a b).mpr
    by_contra hne
    let i : I := ⟨(a, b), hne⟩
    exact hsep i (((θ i).quotientMap_eq_iff a b).mpr
      ((Congruence.iInf_rel_iff θ a b).mp hab i))
  obtain ⟨hproduct, hiso⟩ := f.subdirectRange hf
  refine ⟨I, θ, hθ, hf, hproduct, hiso, ?_⟩
  intro hsingle
  let : IsEmpty I := ⟨fun i => i.property (hsingle.elim _ _)⟩
  have htarget := (Algebra.pi_empty_carrier (fun i => Quotient (θ i).toSetoid)).2
  have hsurj : Function.Surjective f := by
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact fun q => ⟨a, htarget.elim (f a) q⟩
  exact ⟨inferInstance, f.toAlgIso ⟨hf.1, hsurj⟩, rfl⟩

end UniversalAlgebra.Algebra
