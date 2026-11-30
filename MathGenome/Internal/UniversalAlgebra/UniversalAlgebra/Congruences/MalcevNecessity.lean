import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.FreeIdentifications
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.TermConditions

universe s w x

namespace UniversalAlgebra

open FreeIdentificationsSpec (NameQuotient nameMap generatorPairs)
open SetRelativeFree (algebra bundled bundledIso extension extension_generator generator
  quotientMap quotientMap_surjective)

private theorem eval_eq_of_identified_generators {S : Signature.{s}} [Small.{w} S.Symbol]
    {X : Type x} [Finite X] [Nonempty X] (K : SetAlgClass.{s, w} S) (hK : K.IsVariety)
    (R : X → X → Prop) (p q : Term S X)
    (hpq : Congruence.generated (algebra K X) (generatorPairs (generator K) R)
      (quotientMap K X p) (quotientMap K X q))
    (A : SetAlg.{s, w} S) (hA : K A) (v : X → A.Carrier)
    (hv : ∀ a b, R a b → v a = v b) :
    p.eval A.algebra v = q.eval A.algebra v := by
  obtain ⟨f, hf, hker, _⟩ := FreeIdentifications.identify K hK R
  have himages : f (quotientMap K X p) = f (quotientMap K X q) := by
    change f.ker (quotientMap K X p) (quotientMap K X q)
    rw [hker]
    exact hpq
  have respectsNames {a b : X} (hab : Relation.EqvGen R a b) : v a = v b := by
    induction hab with
    | rel a b hab => exact hv a b hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let v' : NameQuotient R → A.Carrier := Quotient.lift v (fun _ _ => respectsNames)
  let g := extension K A hA v'
  have hcomp : g.comp f = extension K A hA v :=
    (SetRelativeFree.isFreeOn K ⟨p⟩ A hA v).unique
      (fun a => show g (f (generator K a)) = v a by
        rw [hf a]
        exact extension_generator K A hA v' (nameMap R a))
      (extension_generator K A hA v)
  change extension K A hA v (quotientMap K X p) =
    extension K A hA v (quotientMap K X q)
  rw [← hcomp]
  exact congrArg (fun a => g a) himages

/-- Permuting the two principal congruences of the relatively free algebra on
three generators produces one Mal'cev term for the entire variety. -/
theorem SetAlgClass.hasMalcevTerm_of_congruencePermutable {S : Signature.{s}}
    [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S)
    (hK : K.IsVariety) (hPerm : K.CongruencePermutable) : K.HasMalcevTerm := by
  let _ : Small.{w} (Term S (Fin 3)) :=
    Term.small_of_small_symbols_and_variables S (Fin 3) inferInstance inferInstance
  have hX : Nonempty (Term S (Fin 3)) := ⟨Term.var 0⟩
  have hF : K (bundled K (Fin 3) hX) :=
    (SetRelativeFree.free_in_class K hX hK.1 hK.2.2.1 hK.2.2.2).1
  have hPermFree : (algebra K (Fin 3)).CongruencePermutable :=
    (bundledIso K (Fin 3) hX).congruencePermutable_iff.mpr (hPerm _ hF)
  let pair (i j : Fin 3) : Fin 3 → Fin 3 → Prop := fun a b => a = i ∧ b = j
  let β := Congruence.generated (algebra K (Fin 3)) (generatorPairs (generator K) (pair 0 1))
  let γ := Congruence.generated (algebra K (Fin 3)) (generatorPairs (generator K) (pair 1 2))
  have hxy : β (generator K 0) (generator K 1) :=
    Congruence.rel_le_generated _ _ ⟨0, 1, ⟨rfl, rfl⟩, rfl, rfl⟩
  have hyz : γ (generator K 1) (generator K 2) :=
    Congruence.rel_le_generated _ _ ⟨1, 2, ⟨rfl, rfl⟩, rfl, rfl⟩
  have hperm : Relation.Comp β γ = Relation.Comp γ β := hPermFree β γ
  have hw : Relation.Comp γ β (generator K 0) (generator K 2) := by
    rw [← hperm]
    exact ⟨generator K 1, hxy, hyz⟩
  obtain ⟨witness, hxw, hwz⟩ := hw
  obtain ⟨p, rfl⟩ := quotientMap_surjective K (Fin 3) witness
  refine ⟨p, fun A hA => ⟨?_, ?_⟩⟩
  · intro a b
    exact eval_eq_of_identified_generators K hK (pair 0 1) p (.var 2) hwz A hA
      ![a, a, b] (by rintro _ _ ⟨rfl, rfl⟩; rfl)
  · intro a b
    exact (eval_eq_of_identified_generators K hK (pair 1 2) (.var 0) p hxw A hA
      ![a, b, b] (by rintro _ _ ⟨rfl, rfl⟩; rfl)).symm

end UniversalAlgebra
