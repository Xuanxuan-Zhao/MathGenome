import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismKernel
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Coordinates

universe s w u v

namespace UniversalAlgebra

variable {S : Signature.{s}} {I : Type w} {A : Type u} {B : I → Type v}
  {M : Algebra S A} {N : ∀ i, Algebra S (B i)}

private theorem ker_eq_bot_iff_injective {C : Type v} {P : Algebra S C} (f : Hom M P) :
    f.ker = ⊥ ↔ Function.Injective f := by
  constructor
  · intro h a b hab
    have hrel := (f.ker_iff a b).2 hab
    rw [h] at hrel
    exact (Congruence.bot_rel_iff a b).1 hrel
  · intro hf
    refine le_antisymm (fun a b hab => ?_) bot_le
    exact (Congruence.bot_rel_iff a b).2 (hf ((f.ker_iff a b).1 hab))

namespace Congruence

/-- The homomorphism sending each element to its family of congruence classes. -/
def quotientProductMap (θ : I → Congruence M) :
    Hom M (Algebra.pi (fun i => (θ i).quotientAlgebra)) :=
  Hom.piLift (fun i => (θ i).quotientMap)

/-- The quotient coordinates give a subdirect embedding exactly when the
congruences intersect in equality. -/
theorem quotientProductMap_isSubdirectEmbedding_iff [Nonempty A] (θ : I → Congruence M) :
    (quotientProductMap θ).IsSubdirectEmbedding ↔ (⨅ i, θ i) = ⊥ := by
  have hker : (quotientProductMap θ).ker = ⨅ i, θ i := by
    rw [quotientProductMap, Hom.ker_piLift]
    simp only [ker_quotientMap]
  rw [← hker, ker_eq_bot_iff_injective]
  refine ⟨fun h => h.1, fun hinj => ⟨hinj, ?_⟩⟩
  intro i
  simpa only [quotientProductMap, Hom.piProj_comp_piLift] using (θ i).quotientMap_surjective

/-- With no factors, the quotient map is subdirect precisely for a one-element algebra. -/
theorem quotientProductMap_empty_isSubdirectEmbedding_iff [Nonempty A] [IsEmpty I]
    (θ : I → Congruence M) :
    (quotientProductMap θ).IsSubdirectEmbedding ↔ Subsingleton A := by
  have hinj := Hom.piLift_injective_iff_subsingleton (fun i => (θ i).quotientMap)
  exact ⟨fun h => hinj.1 h.1, fun h => ⟨hinj.2 h, fun i => isEmptyElim i⟩⟩

end Congruence

/-- A family of factor isomorphisms acts coordinatewise on the product. -/
private def productIso {C : I → Type u} {P : ∀ i, Algebra S (C i)}
    (e : ∀ i, AlgIso (P i) (N i)) : AlgIso (Algebra.pi P) (Algebra.pi N) where
  toEquiv := Equiv.piCongrRight (fun i => (e i).toEquiv)
  map_op' σ a := funext fun i => (e i).map_op' σ (fun j => a j i)

/-- A subdirect embedding is the quotient product map for its coordinate
kernels, followed by the product of the first-isomorphism-theorem maps. -/
theorem Hom.subdirect_quotient_reconstruction [Nonempty A]
    (f : Hom M (Algebra.pi N)) (hf : f.IsSubdirectEmbedding) :
    let θ := fun i => ((piProj N i).comp f).ker
    (⨅ i, θ i) = ⊥ ∧
    ∃ e : ∀ i, AlgIso (θ i).quotientAlgebra (N i),
      (∀ i a, e i ((θ i).quotientMap a) = f a i) ∧
      ∃ E : AlgIso (Algebra.pi (fun i => (θ i).quotientAlgebra)) (Algebra.pi N),
        (∀ q i, E q i = e i (q i)) ∧ E.toHom.comp (Congruence.quotientProductMap θ) = f := by
  let g := fun i => (piProj N i).comp f
  let e := fun i => (g i).quotientKerIsoOfSurjective (hf.2 i)
  have he (i) (a : A) : e i ((g i).ker.quotientMap a) = f a i :=
    (g i).quotientKerIsoOfSurjective_apply (hf.2 i) a
  refine ⟨?_, e, he, productIso e, fun _ _ => rfl, ?_⟩
  · have hLift : f = piLift g := piLift_unique g f (fun _ => rfl)
    rw [← ker_piLift, ← hLift]
    exact (ker_eq_bot_iff_injective f).2 hf.1
  · exact Hom.ext fun a => funext fun i => he i a

end UniversalAlgebra
