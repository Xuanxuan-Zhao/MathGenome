import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Preservation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.HSPClosure
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.HSPRepresentation

universe s u w

namespace UniversalAlgebra.Varieties

variable {S : Signature.{s}}

/-- The models of a set of identities are closed under the variety operations. -/
theorem mod_isVariety (E : Set (ContextualIdentity S)) : AlgClass.IsVariety (Mod.{s, u} E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro A ⟨B, hB, ⟨e⟩⟩ i hi
    exact (Algebra.satisfiesIdentity_iff_of_iso e).mp (hB i hi)
  · rintro A ⟨B, hB, f, hf⟩ i hi
    exact Algebra.satisfiesIdentity_of_surjective f hf (hB i hi)
  · rintro A ⟨B, hB, ⟨e⟩⟩ i hi
    exact Algebra.satisfiesIdentity_of_embedding e (hB i hi)
  · rintro A ⟨J, B, hB, ⟨e⟩⟩ i hi
    apply (Algebra.satisfiesIdentity_iff_of_iso e).mp
    exact Algebra.satisfiesIdentity_pi (fun j => (B j).val.algebra) (fun j => hB j i hi)

end UniversalAlgebra.Varieties

namespace UniversalAlgebra.SetAlgClass

variable {S : Signature.{s}}

/-- Models of a set of identities are closed under the variety operations. -/
theorem mod_isVariety (E : Set (ContextualIdentity S)) : (Mod.{s, w} E).IsVariety := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro A ⟨B, hB, ⟨e⟩⟩ i hi
    exact (Algebra.satisfiesIdentity_iff_of_iso e).mp (hB i hi)
  · rintro A ⟨B, hB, f, hf⟩ i hi
    exact Algebra.satisfiesIdentity_of_surjective f hf (hB i hi)
  · rintro A ⟨B, hB, ⟨e⟩⟩ i hi
    exact Algebra.satisfiesIdentity_of_embedding e (hB i hi)
  · rintro A ⟨J, B, hB, ⟨e⟩⟩ i hi
    apply (Algebra.satisfiesIdentity_iff_of_iso e).mp
    exact Algebra.satisfiesIdentity_pi (fun j => (B j).algebra) (fun j => hB j i hi)

private theorem hsp_le_mod_id (K : SetAlgClass.{s, w} S) : HSP K ≤ Mod (Id K) :=
  HSP_le (fun A hA _i hi => hi A hA) (mod_isVariety (Id K))

/-- Birkhoff's theorem for an internal set of symbols and a class of set algebras. -/
theorem mod_id_eq_hsp [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S) :
    Mod (Id K) = HSP K :=
  le_antisymm (mod_id_subset_hsp K) (hsp_le_mod_id K)

/-- A class is a variety exactly when it is the class of models of a set of identities. -/
theorem isVariety_iff_exists_mod [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S) :
    K.IsVariety ↔ ∃ E : Set (ContextualIdentity S), Mod E = K := by
  constructor
  · intro hK
    exact ⟨Id K, (mod_id_eq_hsp K).trans (le_antisymm (HSP_le le_rfl hK) (le_HSP K))⟩
  · rintro ⟨E, rfl⟩
    exact mod_isVariety E

/-- The empty class validates the equation between two distinct variables. -/
theorem mem_mod_id_empty_iff_subsingleton (A : SetAlg.{s, w} S) :
    Mod (Id (fun _ : SetAlg.{s, w} S => False)) A ↔ Subsingleton A.Carrier := by
  constructor
  · intro hA
    let e : ContextualIdentity S := ⟨2, (Term.var 0, Term.var 1)⟩
    have he : e ∈ Id (fun _ : SetAlg.{s, w} S => False) := fun _ h => h.elim
    refine ⟨fun a b => ?_⟩
    let v : Fin 2 → A.Carrier := fun i => if i = 0 then a else b
    have h := hA e he v
    change v 0 = v 1 at h
    simpa [v] using h
  · intro hA
    exact fun _ _ _ => hA.elim _ _

/-- The HSP closure of the empty class consists of the isomorphic copies of the empty
product, namely the one-element algebras. -/
theorem mem_hsp_empty_iff_subsingleton (A : SetAlg.{s, w} S) :
    HSP (fun _ : SetAlg.{s, w} S => False) A ↔ Subsingleton A.Carrier := by
  constructor
  · intro hA
    exact (mem_mod_id_empty_iff_subsingleton A).mp (hsp_le_mod_id _ A hA)
  · intro hA
    let B : PEmpty.{w + 1} → SetAlg.{s, w} S := fun j => j.elim
    obtain ⟨hNonempty, hSubsingleton⟩ := Algebra.pi_empty_carrier (fun j => (B j).Carrier)
    let f : ((j : PEmpty.{w + 1}) → (B j).Carrier) → A.Carrier :=
      fun _ => Classical.choice A.nonempty
    have hBij : Function.Bijective f :=
      ⟨fun _ _ _ => hSubsingleton.elim _ _,
        fun a => ⟨Classical.choice hNonempty, hA.elim _ a⟩⟩
    have hP : P (fun _ : SetAlg.{s, w} S => False) A :=
      ⟨PEmpty, B, fun j => j.elim, ⟨⟨Equiv.ofBijective f hBij, fun _ _ => hA.elim _ _⟩⟩⟩
    exact le_H _ A (le_S _ A hP)

end UniversalAlgebra.SetAlgClass
