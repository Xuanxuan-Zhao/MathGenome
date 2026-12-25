import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SpaceCofibers_Foundations
import Mathlib.Topology.Homotopy.Contractible

noncomputable section

open Set CategoryTheory
open scoped unitInterval
open JointGeometry.Spectra.Specs
open P202Specs.GoodPairQuotient

universe u

namespace JointGeometry.SpaceCofibers.Specs.ConeGeometry

def cylinderPair (A : BasedSpace.{u}) : JointGeometry.Homology.Specs.Pair.{u} :=
  ⟨TopCat.of (I × A), {p | p.1 = 0 ∨ p.2 = A.point}⟩

def reducedCone (A : BasedSpace.{u}) : BasedSpace.{u} :=
  ⟨quotientSpace (cylinderPair A), quotientProjection (cylinderPair A) (0, A.point)⟩

def coneMk (A : BasedSpace.{u}) : C(I × A, reducedCone A) :=
  (quotientProjection (cylinderPair A)).hom

theorem coneMk_eq_point {A : BasedSpace.{u}} {t : I} {a : A}
    (h : t = 0 ∨ a = A.point) : coneMk A (t, a) = (reducedCone A).point :=
  Quotient.sound (Or.inr ⟨h, Or.inl rfl⟩)

def coneBase (A : BasedSpace.{u}) : BasedMap A (reducedCone A) :=
  ⟨(coneMk A).comp (ContinuousMap.prodMk (ContinuousMap.const A 1) (ContinuousMap.id A)),
    coneMk_eq_point (Or.inr rfl)⟩

def conePair (A : BasedSpace.{u}) : JointGeometry.Homology.Specs.Pair.{u} :=
  ⟨(reducedCone A).space, range (coneBase A)⟩

def toSuspension (A : BasedSpace.{u}) : BasedMap (reducedCone A) (suspension A) where
  hom := ⟨Quotient.lift (fun p : I × A => suspMk A p.1 p.2) (by
    intro p q h
    rcases h with rfl | ⟨hp,hq⟩
    · rfl
    · exact (suspMk_eq_point (hp.elim Or.inl (fun e => Or.inr (Or.inr e)))).trans
        (suspMk_eq_point (hq.elim Or.inl (fun e => Or.inr (Or.inr e)))).symm),
    continuous_quot_lift _ (continuous_suspMk A)⟩
  point_eq := suspMk_eq_point (Or.inl rfl)

def coneMap {A B : BasedSpace.{u}} (f : BasedMap A B) :
    BasedMap (reducedCone A) (reducedCone B) where
  hom := ⟨Quotient.lift (fun p : I × A => coneMk B (p.1, f p.2)) (by
    intro p q h
    rcases h with rfl | ⟨hp,hq⟩
    · rfl
    · have collapse (z : I × A) (hz : z.1 = 0 ∨ z.2 = A.point) :
          coneMk B (z.1, f z.2) = (reducedCone B).point :=
        coneMk_eq_point (hz.imp id (fun e => (congrArg f e).trans f.point_eq))
      exact (collapse p hp).trans (collapse q hq).symm),
    (continuous_quot_lift _ ((coneMk B).continuous.comp
      (continuous_fst.prodMk (f.hom.continuous.comp continuous_snd))))⟩
  point_eq := coneMk_eq_point (Or.inl rfl)

def conePairMap {A B : BasedSpace.{u}} (f : BasedMap A B) : conePair A ⟶ conePair B :=
  ⟨TopCat.ofHom (coneMap f).hom, by
    rintro _ ⟨a,rfl⟩
    exact ⟨f a, rfl⟩⟩

def quotientToSuspension (A : BasedSpace.{u}) :
    C(quotientSpace (conePair A), suspension A) :=
  ⟨Quotient.lift (toSuspension A) (by
    intro x y h
    rcases h with rfl | ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    · rfl
    · exact (suspMk_eq_point (Or.inr (Or.inl rfl)) : suspMk A 1 a = _).trans
        (suspMk_eq_point (Or.inr (Or.inl rfl)) : suspMk A 1 b = _).symm),
    continuous_quot_lift _ (toSuspension A).hom.continuous⟩

/-- The extension starts at the cone point and is prescribed on the entire subcomplex. -/
structure ConeComparison {X : BasedCW.{u}} (A : BasedPair X) where
  terminal : C(X.toBasedSpace, reducedCone (subspace A))
  extension : (ContinuousMap.const X.toBasedSpace (reducedCone (subspace A)).point).Homotopy terminal
  on_base : ∀ (t : I) (a : subspace A), extension (t, a.val) = coneMk (subspace A) (t, a)

def ConeComparison.pairMap {X : BasedCW.{u}} {A : BasedPair X} (E : ConeComparison A) :
    pair A ⟶ conePair (subspace A) :=
  ⟨TopCat.ofHom E.terminal, fun x hx =>
    ⟨⟨x,hx⟩, (E.on_base 1 ⟨x,hx⟩).symm.trans (E.extension.apply_one x)⟩⟩

def ConeComparison.arrow {X : BasedCW.{u}} {A : BasedPair X} (E : ConeComparison A) :
    BasedMap (quotient A) (suspension (subspace A)) :=
  ⟨(quotientToSuspension (subspace A)).comp (Foundations.quotientMapOfPair E.pairMap).hom, by
    change toSuspension (subspace A) (E.terminal X.point) = _
    have h : E.extension (1, X.point) = coneMk (subspace A) (1, (subspace A).point) :=
      E.on_base 1 (subspace A).point
    rw [← E.extension.apply_one X.point, h]
    exact suspMk_eq_point (Or.inr (Or.inl rfl))⟩

namespace Expected

def coneBase_type := ∀ A : BasedSpace.{u}, BasedMap A (reducedCone A)
def conePair_type := BasedSpace.{u} → JointGeometry.Homology.Specs.Pair.{u}
def conePairMap_type := ∀ {A B : BasedSpace.{u}}, BasedMap A B → (conePair A ⟶ conePair B)

def coneBase_closedEmbedding : Prop :=
  ∀ (A : BasedSpace.{u}) [T1Space A], Topology.IsClosedEmbedding (coneBase A)
def coneBaseHomeomorph_type := ∀ (A : BasedSpace.{u}) [T1Space A], A ≃ₜ (conePair A).subspace
def coneBaseHomeomorph_apply (e : coneBaseHomeomorph_type.{u}) : Prop :=
  ∀ (A : BasedSpace.{u}) [T1Space A] (a : A), (e A a).val = coneBase A a

def coneBaseHomeomorph_apply_exists : Prop := ∃ e, coneBaseHomeomorph_apply.{u} e

def coneGoodPair_type :=
  ∀ (A : BasedSpace.{u}) (C : P202.Cellular.CWStructure A)
    (_ : letI := C; A.point ∈ P202.Cellular.skeleton A 0),
    {D : Data.{u} // D.pair = conePair A}

def coneContractible : Prop :=
  ∀ A : BasedSpace.{u}, ContractibleSpace (reducedCone A)

def coneQuotientHomeomorph_type :=
  ∀ A : BasedSpace.{u}, quotientSpace (conePair A) ≃ₜ suspension A
def coneQuotientHomeomorph_apply (e : coneQuotientHomeomorph_type.{u}) : Prop :=
  ∀ (A : BasedSpace.{u}) (x : quotientSpace (conePair A)), e A x = quotientToSuspension A x
def coneQuotientHomeomorph_apply_exists : Prop := ∃ e, coneQuotientHomeomorph_apply.{u} e

def coneQuotient_natural : Prop :=
  ∀ {A B : BasedSpace.{u}} (f : BasedMap A B) (x : quotientSpace (conePair A)),
    quotientToSuspension B (Foundations.quotientMapOfPair (conePairMap f) x) =
      suspMap f (quotientToSuspension A x)

def comparisonToCone_type := ∀ {X : BasedCW.{u}} (A : BasedPair X), ConeComparison A

def boundaryHomotopy : Prop :=
  ∀ {X : BasedCW.{u}} (A : BasedPair X) (E : ConeComparison A),
    (E.arrow.comp (collapseCone A)).hom.HomotopicRel
      (coneBoundary (inclusion A)).hom {(mappingCone (inclusion A)).point}

end Expected
end JointGeometry.SpaceCofibers.Specs.ConeGeometry
