import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.ChangeOfDomain
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.FullCoverQuotients

/-! Kernel classes of polynomially complete quotients in ZF01. -/

namespace TopicsUA.CSP

open UniversalAlgebra Strong

universe s u v

private theorem noProperRestrictions_of_surjective
    {S : UniversalAlgebra.Signature.{s}} {A : Type u} {B : Type v} [Finite A] [Finite B]
    {M : UniversalAlgebra.Algebra S A} {N : UniversalAlgebra.Algebra S B} {w : S.Symbol}
    (f : Hom M N) (hf : Function.Surjective f) (hW : IsStrongAmbient M w)
    (hba : HasNoProperBinaryAbsorber M) (hc : HasNoProperCenter M w) :
    HasNoProperBinaryAbsorber N ∧ HasNoProperCenter N w := by
  constructor
  · rintro U ⟨hU, hne, t, ht⟩
    obtain ⟨hclosed, hne', ht'⟩ := binaryAbsorption_preimage_of_surjective f hf hU hne ht
    exact hf.preimage_injective (hba _ ⟨hclosed, hne', t, ht'⟩)
  · intro C hC hne
    have hpre := isCenter_preimage f (fun σ => (hW.1 σ).2) hW.2 hC (Or.inr hf)
    exact hf.preimage_injective (hc _ hpre (hne.preimage hf))

/-- Every class of a nontrivial polynomially complete quotient is a proper
strong PC step when the original domain has neither type of proper restriction. -/
theorem polynomialQuotientClass_isPCStep
    {A : Type u} [Finite A] {m : ℕ} {w : (Fin m → A) → A}
    (σ : Congruence (oneOperationAlgebra w)) (hw : IsSpecialWNU w)
    (hba : HasNoProperBinaryAbsorber (oneOperationAlgebra w))
    (hc : HasNoProperCenter (oneOperationAlgebra w) ())
    (hnt : Nontrivial (Quotient σ.toSetoid))
    (hpc : IsPolynomiallyComplete σ.quotientAlgebra) (q : Quotient σ.toSetoid) :
    IsStep () (.PC σ) (σ.quotientMap ⁻¹' {q}) Set.univ := by
  have hW : IsStrongAmbient (oneOperationAlgebra w) () := ⟨fun _ => hw.1.2.1, hw⟩
  have hsurj := σ.quotientMap_surjective
  obtain ⟨hbaQ, hcQ⟩ := noProperRestrictions_of_surjective σ.quotientMap hsurj hW hba hc
  obtain ⟨hcover, htype⟩ := fullCoverOfPCQuotient σ hw ⟨hnt, hpc, hbaQ, hcQ⟩

  have hA : IsSubuniverse (oneOperationAlgebra w) Set.univ := fun _ _ _ => Set.mem_univ _
  have hmem (r : Quotient σ.toSetoid) : r ∈ quotientImage σ Set.univ := by
    obtain ⟨a, rfl⟩ := hsurj r
    exact ⟨a, Set.mem_univ _, rfl⟩
  -- The dividing test uses the inherited algebra on the quotient image of the parent.
  let f : Hom σ.quotientAlgebra (quotientImageAlgebra σ hA) :=
    ⟨fun r => ⟨r, hmem r⟩, fun _ _ => rfl⟩
  have hf : Function.Surjective f := fun r => ⟨r.val, Subtype.ext rfl⟩
  let := hnt
  obtain ⟨r, s, hrs⟩ := exists_pair_ne (Quotient σ.toSetoid)
  have hntImage : Nontrivial (quotientImage σ Set.univ) :=
    ⟨⟨f r, f s, fun h => hrs (congrArg Subtype.val h)⟩⟩
  obtain ⟨hbaImage, hcImage⟩ := noProperRestrictions_of_surjective f hf
    (hW.of_surjective σ.quotientMap hsurj) hbaQ hcQ
  have hdiv : Divides () σ Set.univ := by
    refine ⟨hW, htype.1, ?_, hA, hntImage, hbaImage, hcImage⟩
    rw [hcover]
    exact Set.subset_univ _
  exact ⟨hdiv, htype, (Set.singleton_nonempty q).preimage hsurj, q, (Set.univ_inter _).symm⟩

end TopicsUA.CSP
