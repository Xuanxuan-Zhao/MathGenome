import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Regrings
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegDepth
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.EssentiallyFiniteTypeExcellence
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.ExcellentBasicRings
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.NormalReducedCompletions
import Batteries.Tactic.OpenPrivate

open CommutativeAlgebraNotes.Excellence AdvCommAlg.Normality IsLocalRing
universe u v w x
namespace GeoVolumeTwo.Regrings

open private serreConditions_of_regularMap completionRingEquiv completionMapOfRingEquiv
  eval_completionMapOfRingEquiv quotientPowerEquiv from
  MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.NormalReducedCompletions

theorem excellentFieldAlgebra (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A]
    [Algebra.EssFiniteType k A] : Excellent A :=
  excellent_of_essFiniteType k A (field_excellent k)

theorem excellentCompleteAlgebra (R : Type u) (A : Type v) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [CommRing A] [Algebra R A]
    [Algebra.EssFiniteType R A] : Excellent A :=
  excellent_of_essFiniteType R A (completeLocal_excellent R)

theorem excellentConsequences (A : Type u) [CommRing A] [IsNoetherianRing A] (h : Excellent A) :
    Catenary A ∧ IsOpen (regularLocus A) ∧ IsGRing A := by
  obtain ⟨_, g, j, c⟩ := h
  exact ⟨c A, j A, g⟩

theorem normalCompletion (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] :
    IsGRing A → IsNormal A →
    letI := P103.Ch07.CompletedNoetherian.completed_noetherian A (maximalIdeal A)
    IsNormal (AdicCompletion (maximalIdeal A) A) :=
  CommutativeAlgebraNotes.Excellence.normalCompletion A

theorem reducedCompletion (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] :
    IsGRing A → IsReduced A → IsReduced (AdicCompletion (maximalIdeal A) A) :=
  CommutativeAlgebraNotes.Excellence.reducedCompletion A

theorem regularBaseChange :
    CommutativeAlgebraNotes.Excellence.Specs.regularMap_baseChangeType.{u,v,w,x} :=
  RegularMap.baseChange

theorem regularLocalization :
    CommutativeAlgebraNotes.Excellence.Specs.regularMap_localizationType.{u,v,w,x} :=
  RegularMap.localization

theorem normalAscent (A B : Type u) [CommRing A] [CommRing B] [IsNoetherianRing A]
    [IsNoetherianRing B] [Algebra A B] (reg : RegularMap A B (algebraMap A B))
    (h : IsNormal A) : IsNormal B :=
  (RegDepth.normal_iff_serre B).mpr
    (serreConditions_of_regularMap A B reg 1 2 ((RegDepth.normal_iff_serre A).mp h))

theorem localFaithfullyFlat (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B] :
    Module.FaithfullyFlat A B :=
  Module.FaithfullyFlat.of_flat_of_isLocalHom

theorem regularDescent (A B : Type u) [CommRing A] [CommRing B] [IsNoetherianRing A]
    [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B] :
    IsRegularLocalRing B → IsRegularLocalRing A :=
  CommutativeAlgebraNotes.isRegularLocalRing_of_flatLocal_target A B

private theorem completion_commutes {R A : Type u} [CommRing R] [CommRing A]
    (e : R ≃+* A) {I : Ideal R} {J : Ideal A} (h : I.map e.toRingHom = J) (r : R) :
    completionRingEquiv e h (algebraMap R (AdicCompletion I R) r) =
      algebraMap A (AdicCompletion J A) (e r) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  change AdicCompletion.evalₐ J n (completionMapOfRingEquiv e h (AdicCompletion.of I R r)) =
    AdicCompletion.evalₐ J n (AdicCompletion.of J A (e r))
  rw [eval_completionMapOfRingEquiv, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  rfl

-- Transport along isomorphisms using localization at the trivial submonoids.
private theorem transportRegular {R B A C : Type u} [CommRing R] [CommRing B]
    [CommRing A] [CommRing C] [IsNoetherianRing R] [IsNoetherianRing B]
    [IsNoetherianRing A] [IsNoetherianRing C] [Algebra R B] [Algebra A C]
    (e : R ≃+* A) (f : B ≃+* C)
    (h : ∀ r, f (algebraMap R B r) = algebraMap A C (e r))
    (reg : RegularMap R B (algebraMap R B)) : RegularMap A C (algebraMap A C) := by
  let := e.toRingHom.toAlgebra
  let := f.toRingHom.toAlgebra
  let := ((algebraMap A C).comp e.toRingHom).toAlgebra
  let : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r => (h r).symm
  let : IsLocalization (⊥ : Submonoid R) A :=
    IsLocalization.of_le_isUnit_of_bijective (by rw [Algebra.algebraMapSubmonoid, Submonoid.map_bot]; exact bot_le) e.bijective
  let : IsLocalization (⊥ : Submonoid B) C :=
    IsLocalization.of_le_isUnit_of_bijective (by rw [Algebra.algebraMapSubmonoid, Submonoid.map_bot]; exact bot_le) f.bijective
  exact regularLocalization R B A C ⊥ ⊥ reg

theorem regularCompletion (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (h : IsGRing A) :
    letI := P103.Ch07.CompletedNoetherian.completed_noetherian A (maximalIdeal A)
    RegularMap A (AdicCompletion (maximalIdeal A) A) (algebraMap A _) := by
  let m := maximalIdeal A
  let R := Localization.AtPrime m
  let := P103.Ch07.CompletedNoetherian.completed_noetherian R (maximalIdeal R)
  let := P103.Ch07.CompletedNoetherian.completed_noetherian A m
  let e : R ≃+* A :=
    (IsLocalization.atUnits A m.primeCompl (S := R) fun _ hx =>
      notMem_maximalIdeal.mp hx).toRingEquiv.symm
  have he := map_ringEquiv_maximalIdeal e
  exact transportRegular e (completionRingEquiv e he) (completion_commutes e he) (h m)

end GeoVolumeTwo.Regrings
