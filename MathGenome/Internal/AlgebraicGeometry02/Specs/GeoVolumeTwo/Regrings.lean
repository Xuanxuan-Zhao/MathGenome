import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.ExcellenceDefinitions
import MathGenome.Internal.CommutativeAlgebraDeepening.Specs.CommutativeAlgebraNotes.RegularMapOperations
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.Definitions
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

open CommutativeAlgebraNotes.Excellence AdvCommAlg.Normality IsLocalRing
universe u v w x
namespace Specs.GeoVolumeTwo.Regrings

def excellentFieldAlgebra : Prop :=
  ∀ (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A]
    [Algebra.EssFiniteType k A], Excellent A

def excellentCompleteAlgebra : Prop :=
  ∀ (R : Type u) (A : Type v) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [CommRing A] [Algebra R A]
    [Algebra.EssFiniteType R A], Excellent A

def excellentConsequences : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A], Excellent A →
    Catenary A ∧ IsOpen (regularLocus A) ∧ IsGRing A

def regularCompletion : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A], IsGRing A →
    letI := P103.Ch07.CompletedNoetherian.completed_noetherian A (maximalIdeal A)
    RegularMap A (AdicCompletion (maximalIdeal A) A) (algebraMap A _)

def normalCompletion : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A], IsGRing A →
    IsNormal A →
    letI := P103.Ch07.CompletedNoetherian.completed_noetherian A (maximalIdeal A)
    IsNormal (AdicCompletion (maximalIdeal A) A)

def reducedCompletion : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A], IsGRing A →
    IsReduced A → IsReduced (AdicCompletion (maximalIdeal A) A)

def regularBaseChange : Prop :=
  CommutativeAlgebraNotes.Excellence.Specs.regularMap_baseChangeType.{u,v,w,x}

def regularLocalization : Prop :=
  CommutativeAlgebraNotes.Excellence.Specs.regularMap_localizationType.{u,v,w,x}

def normalAscent : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B], RegularMap A B (algebraMap A B) → IsNormal A → IsNormal B

def localFaithfullyFlat : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B],
    Module.FaithfullyFlat A B

def regularDescent : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Module.Flat A B], IsRegularLocalRing B → IsRegularLocalRing A

end Specs.GeoVolumeTwo.Regrings
