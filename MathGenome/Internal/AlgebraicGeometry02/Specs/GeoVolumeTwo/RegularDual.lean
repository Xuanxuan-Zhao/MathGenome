import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Localization.Ideal
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.RegularQuotientDuality
import MathGenome.Internal.AdvancedCommutativeAlgebra.Specs.AdvCommAlg.Koszul.SelfDuality

noncomputable section
namespace Specs.GeoVolumeTwo.RegularDual

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Specs.DerivedFormalization
open Cochains CochainModels KoszulCochainResolution KoszulRelativeDual
open RegularQuotientDuality CochainTensorTransport CochainRingTransport
open DerivedScalarExtension DerivedCoinduction ScalarExtensionTransport
open _root_.AdvCommAlg.Koszul
universe u v
attribute [local instance] HasDerivedCategory.standard

def generatorChangeType : Prop :=
  ∀ {A : Type u} [CommRing A] (J : Ideal A)
    (a b : List A) (ha : listIdeal a = J) (hb : listIdeal b = J),
    RingTheory.Sequence.IsRegular A a → RingTheory.Sequence.IsRegular A b →
    a.length = b.length ∧
    (∃ m : (Fin b.length → A) →ₗ[A] (Fin a.length → A), (listForm a).comp m = listForm b) ∧
    ∀ (m : (Fin b.length → A) →ₗ[A] (Fin a.length → A)),
      (listForm a).comp m = listForm b →
      ∃ k : cochainValue b ⟶ cochainValue a,
        k ≫ augmentationValue a ≫ (stalkValue A).map
          ((Submodule.quotEquivOfEq (listIdeal a) J ha).toModuleIso.hom) =
            augmentationValue b ≫ (stalkValue A).map
              ((Submodule.quotEquivOfEq (listIdeal b) J hb).toModuleIso.hom) ∧
        (∀ n : ℕ, (termIsoValue b n).inv ≫ k.f (-(n : ℤ)) ≫ (termIsoValue a n).hom =
            ModuleCat.ofHom (exteriorPower.map n m)) ∧
        ∀ n : ℕ, (reduceWedge J a ha n).comp (exteriorPower.map n m) = reduceWedge J b hb n

def modelComparisonType : Prop :=
  ∀ {A : Type u} [CommRing A] (J : Ideal A)
    (a : List A) (h : listIdeal a = J), RingTheory.Sequence.IsRegular A a →
    ∀ (I : compValue.{max u v} A) (i : scalarStalk.{u, v} (A := A) ⟶ I),
      QuasiIso i → isKInjectiveValue I → Nonempty (ModelComparison J a h i)

def coinducedCohomologyType : Prop :=
  ∀ {A : Type u} [CommRing A] (J : Ideal A)
    (a : List A) (_h : listIdeal a = J), RingTheory.Sequence.IsRegular A a →
    ∀ (I : compValue.{max u v} A) (i : scalarStalk.{u, v} (A := A) ⟶ I),
      QuasiIso i → isKInjectiveValue I →
      (∀ n : ℤ, n ≠ (a.length : ℤ) → IsZero ((coinduced J I).homology n)) ∧
      ∃! e : (coinduced J I).homology (a.length : ℤ) ≅
          ModuleCat.of (QuotientRing J) (ULift.{v} (determinantDual J a.length)),
        ∀ (b : List A) (hb : listIdeal b = J) (hlen : b.length = a.length),
          RingTheory.Sequence.IsRegular A b →
          ∀ C : ModelComparison J b hb i, TopIdentification J C (hlen ▸ e)

def relativeDualType : Prop :=
  ∀ {A : Type u} [CommRing A] (J : Ideal A)
    (G : DerivedCoinduction.Coinduction.{max u v} (Ideal.Quotient.mk J))
    (a : List A) (_h : listIdeal a = J), RingTheory.Sequence.IsRegular A a →
    (∀ n : ℤ, n ≠ (a.length : ℤ) →
      IsZero ((derivedCohomologyValue (QuotientRing J) n).obj (relativeDual J G))) ∧
    ∃! e : relativeDual J G ≅
        ((derivedStalkValue.{max u v} (QuotientRing J)).obj
          (determinantModule.{u, v} J a.length))⟦-(a.length : ℤ)⟧,
      ∀ (b : List A) (hb : listIdeal b = J) (hlen : b.length = a.length),
        RingTheory.Sequence.IsRegular A b →
      ∀ (I : compValue.{max u v} A) (i : scalarStalk.{u, v} (A := A) ⟶ I)
        (hi : QuasiIso i) (hI : isKInjectiveValue I)
        (C : ModelComparison J b hb i),
        let c : ℤ := a.length
        let M := determinantModule.{u, v} J a.length
        let H := derivedCohomologyValue (QuotientRing J) c
        let ei := @asIso _ _ _ _ ((qValue A).map i)
          ((DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{max u v} A) i).2 hi)
        let eI : relativeDual J G ≅ (qValue (QuotientRing J)).obj (coinduced J I) :=
          G.modelIso (Ideal.Quotient.mk J) I ei hI
        let eTop := ((cohomologyFactorsValue (QuotientRing J) c).app (coinduced J I)).symm ≪≫
          (H.mapIso eI).symm ≪≫ H.mapIso (e ≪≫ ((singleShift J a.length).app M).symm) ≪≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso
            (ModuleCat.{max u v} (QuotientRing J)) c).app M
        TopIdentification J C (hlen ▸ eTop)

def Duality : Prop :=
  ∀ {A : Type u} [CommRing A] (J : Ideal A)
    (a : List A), listIdeal a = J → RingTheory.Sequence.IsRegular A a →
  ∀ {A' B' : Type (max u v)} [CommRing A'] [CommRing B']
    {e : A ≃+* A'} {d : (A ⧸ J) ≃+* B'} (MA : AdequateModel e) {MB : AdequateModel d}
    (T : DerivedTensor.Model MB) (L : Extension d (Ideal.Quotient.mk J))
    (G : Coinduction.{max u v} (Ideal.Quotient.mk J))
    (S : ModelStability d (Ideal.Quotient.mk J)),
    QuotientFormula J e a MA T L G S

def Realization : Prop :=
  ∀ {A : Type u} [CommRing A] (J : Ideal A)
    (a : List A), listIdeal a = J → RingTheory.Sequence.IsRegular A a →
    let f := Ideal.Quotient.mk J
    let e := uliftRingEquivValue.{v,u} A
    let d := uliftRingEquivValue.{v,u} (A ⧸ J)
    ∃ (MA : AdequateModel e) (MB : AdequateModel d) (T : DerivedTensor.Model MB)
      (L : Extension d f) (G : Coinduction.{max u v} f) (S : ModelStability d f),
      QuotientFormula.{u,v} J e a MA T L G S


variable {A : Type u} [CommRing A]

/-- The coordinate of a dual Koszul cocycle in the ordered top basis. -/
def coefficient (a : List A) (z : (dualKoszul.{u,v} a).cycles (a.length : ℤ)) : A :=
  ((singleObjXSelf (.up ℤ) 0 (ModuleCat.of A (ULift.{v} A))).hom
    ((((dualKoszul.{u,v} a).iCycles _ z).v (-(a.length : ℤ)) 0
      (neg_add_cancel (a.length : ℤ))) (liftedWedge.{u,v} a a.length
        ((SelfDuality.orientation a).symm 1)))).down

def volume (J : Ideal A) (a : List A) (h : listIdeal a = J) :=
  reduceWedge J a h a.length ((SelfDuality.orientation a).symm 1)

def normalType : Prop :=
  ∀ {A : Type u} [CommRing A] (J : Ideal A) (a : List A) (h : listIdeal a = J),
    RingTheory.Sequence.IsRegular A a →
    Function.Bijective (conormalMap J a h) ∧
    Function.Bijective (exteriorPower.pairingDual (A ⧸ J) J.Cotangent a.length) ∧
    ∃ e : determinantDual J a.length ≃ₗ[A ⧸ J] (A ⧸ J),
      ∀ φ, e φ = φ (volume J a h)

/-- The normalized map, expressed directly on cohomology of the dual finite free
complex. The ordered basis gives the scalar extension map on top cochains.
The square below uses arbitrary multiples of extended cochains, so includes
fractions and localization at every multiplicative set. -/
def Chart (J : Ideal A) (a : List A) (h : listIdeal a = J)
    (E : (dualKoszul.{u,v} a).homology (a.length : ℤ) ≃ₗ[A] determinantDual J a.length) : Prop :=
  (∀ z, E ((dualKoszul.{u,v} a).homologyπ _ z) (volume J a h) =
    Ideal.Quotient.mk J (coefficient a z)) ∧
  ∀ (I : compValue.{max u v} A) (i : scalarStalk.{u,v} (A := A) ⟶ I)
    (C : ModelComparison J a h i)
    (e : (coinduced J I).homology (a.length : ℤ) ≅ determinantModule.{u,v} J a.length),
    TopIdentification J C e → ∀ x, E x =
      (e.hom ((modelHomologyIso J C (a.length : ℤ)).hom x)).down

def localizationType : Prop :=
  ∃ E : ∀ {A : Type u} [CommRing A] (J : Ideal A) (a : List A) (_ : listIdeal a = J)
      (_ : RingTheory.Sequence.IsRegular A a),
      (dualKoszul.{u,v} a).homology (a.length : ℤ) ≃ₗ[A] determinantDual J a.length,
    (∀ {A : Type u} [CommRing A] (J : Ideal A) (a : List A) (h : listIdeal a = J)
      (ha : RingTheory.Sequence.IsRegular A a), Chart J a h (E J a h ha)) ∧
    ∀ {A S : Type u} [CommRing A] [CommRing S] (f : A →+* S) (a : List A)
      (ha : RingTheory.Sequence.IsRegular A a),
      let b := a.map f
      ∀ (hb : RingTheory.Sequence.IsRegular S b),
      ∃ g : (A ⧸ listIdeal a) →+* (S ⧸ listIdeal b),
        (∀ x, g (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x)) ∧
        ∀ (z : (dualKoszul.{u,v} a).cycles (a.length : ℤ))
          (w : (dualKoszul.{u,v} b).cycles (b.length : ℤ)) (s : S),
          Ideal.Quotient.mk (listIdeal b) (coefficient b w) = Ideal.Quotient.mk (listIdeal b) (s * f (coefficient a z)) ↔
          E _ b rfl hb ((dualKoszul.{u,v} b).homologyπ _ w) (volume _ b rfl) =
            Ideal.Quotient.mk (listIdeal b) s * g (E _ a rfl ha ((dualKoszul.{u,v} a).homologyπ _ z)
              (volume _ a rfl))

abbrev TopH (a : List A) := (dualKoszul.{u,v} a).homology (a.length : ℤ)
abbrev Line (a : List A) := determinantDual (listIdeal a) a.length

/-- Localization at any multiplicative set. When the quotient survives,
the top cohomology and determinant line localize in a commuting square.
The two vertical arrows are specified independently on ordered coordinates. -/
def squareType : Prop :=
  ∀ {A S : Type u} [CommRing A] [CommRing S] [Algebra A S] (T : Submonoid A)
    [IsLocalization T S] (a : List A), RingTheory.Sequence.IsRegular A a →
    let b := a.map (algebraMap A S)
    listIdeal b = ⊤ ∨
    (RingTheory.Sequence.IsRegular S b ∧
    letI := Module.restrictScalars A S (TopH.{u,v} b)
    letI := Module.restrictScalars A S (Line b)
    ∃ (E : TopH.{u,v} a ≃ₗ[A] Line a) (F : TopH.{u,v} b ≃ₗ[S] Line b)
      (H : TopH.{u,v} a →ₗ[A] TopH.{u,v} b) (D : Line a →ₗ[A] Line b),
      Chart _ a rfl E ∧ Chart _ b rfl F ∧
      IsLocalizedModule T H ∧ IsLocalizedModule T D ∧
      (∀ x, F (H x) = D (E x)) ∧
      (∀ (φ : Line a) (x : A), φ (volume _ a rfl) = Ideal.Quotient.mk _ x →
        D φ (volume _ b rfl) = Ideal.Quotient.mk _ (algebraMap A S x)) ∧
      ∀ z w, H ((dualKoszul.{u,v} a).homologyπ _ z) = (dualKoszul.{u,v} b).homologyπ _ w ↔
        Ideal.Quotient.mk (listIdeal b) (algebraMap A S (coefficient a z)) =
          Ideal.Quotient.mk (listIdeal b) (coefficient b w))

end Specs.GeoVolumeTwo.RegularDual
