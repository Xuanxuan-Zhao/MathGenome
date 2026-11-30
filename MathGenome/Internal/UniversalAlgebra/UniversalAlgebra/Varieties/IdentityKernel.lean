import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Preservation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RelativeFreeKernel
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.IdentityModelOperators
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Operators

universe s w x u

namespace UniversalAlgebra

variable {sig : Signature.{s}}

namespace SetAlgClass

private theorem mem_hsp_of_mem {K : SetAlgClass.{s, w} sig}
    {A : SetAlg.{s, w} sig} (hA : K A) : K.HSP A := by
  let factors : PUnit.{w + 1} → SetAlg.{s, w} sig := fun _ => A
  let projection := Hom.piProj (fun i => (factors i).algebra) PUnit.unit
  have bijective : Function.Bijective projection := by
    refine ⟨?_, fun a => ⟨fun _ => a, rfl⟩⟩
    intro f g h
    funext i
    cases i
    exact h
  refine ⟨A, ?_, Hom.id _, fun a => ⟨a, rfl⟩⟩
  refine ⟨A, ?_, ⟨⟨Hom.id _, fun _ _ h => h⟩⟩⟩
  exact ⟨PUnit.{w + 1}, factors, fun _ => hA, ⟨projection.toAlgIso bijective⟩⟩

private theorem satisfiesIdentity_hsp_iff (K : SetAlgClass.{s, w} sig) {X : Type x}
    (p q : Term sig X) : K.HSP.SatisfiesIdentity p q ↔ K.SatisfiesIdentity p q := by
  constructor
  · exact fun h A hA => h A (mem_hsp_of_mem hA)
  · intro h A hA
    obtain ⟨B, hB, f, hf⟩ := hA
    obtain ⟨C, hC, ⟨e⟩⟩ := hB
    obtain ⟨J, factors, hFactors, ⟨productIso⟩⟩ := hC
    have productSatisfies :=
      Algebra.satisfiesIdentity_pi (fun i => (factors i).algebra)
        (fun i => h (factors i) (hFactors i))
    have hC' := (Algebra.satisfiesIdentity_iff_of_iso productIso).mp productSatisfies
    exact Algebra.satisfiesIdentity_of_surjective f hf
      (Algebra.satisfiesIdentity_of_embedding e hC')

end SetAlgClass

/-- Two terms give the same class exactly when their identity holds throughout `K`. -/
theorem SetRelativeFree.quotientMap_eq_iff_satisfiesIdentity
    (K : SetAlgClass.{s, w} sig) {X : Type x}
    (_hX : Nonempty (Term sig X)) (p q : Term sig X) :
    quotientMap K X p = quotientMap K X q ↔ K.SatisfiesIdentity p q :=
  quotientMap_eq_iff K p q

/-- The relative identity congruence is unchanged under HSP. -/
theorem setRelativeIdentityCongruence_hsp (K : SetAlgClass.{s, w} sig) (X : Type x)
    (_hX : Nonempty (Term sig X)) :
    setRelativeIdentityCongruence K.HSP X = setRelativeIdentityCongruence K X := by
  apply Congruence.ext
  intro p q
  exact SetAlgClass.satisfiesIdentity_hsp_iff K p q

private theorem quotient_iso_of_eq {A : Type u} {M : Algebra sig A}
    {θ φ : Congruence M} (h : θ = φ) :
    ∃ e : AlgIso θ.quotientAlgebra φ.quotientAlgebra,
      ∀ a : A, e (θ.quotientMap a) = φ.quotientMap a := by
  subst φ
  exact ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- Identifying the equal kernels sends each term class to the class of the same term. -/
theorem SetRelativeFree.hsp_iso (K : SetAlgClass.{s, w} sig) (X : Type x)
    (hX : Nonempty (Term sig X)) :
    ∃ e : AlgIso (algebra K X) (algebra K.HSP X),
      ∀ t : Term sig X, e (quotientMap K X t) = quotientMap K.HSP X t :=
  quotient_iso_of_eq (setRelativeIdentityCongruence_hsp K X hX).symm

end UniversalAlgebra
