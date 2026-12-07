import MathGenome.Internal.AdvancedCommutativeAlgebra.Specs.AdvCommAlg.Koszul.SelfDuality
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Tor

/-! The algebraic Koszul interfaces used in COH07-GRADED, COH07, and §11.
All complexes here are the exterior Koszul complexes of RK-03. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

namespace Specs.SchemeFoundations.RegularKoszulResolution

open _root_.AdvCommAlg.Koszul _root_.AdvCommAlg.Koszul.SelfDuality

/-- The ideal of the ordered list, and the successive nonzerodivisor
criterion on its prefix quotients with a proper final ideal. -/
def generatedIdealType : Prop :=
  ∀ {R : Type u} [CommRing R] (x : List R), listIdeal x = Ideal.ofList x

def ringRegularType : Prop :=
  ∀ {R : Type u} [CommRing R] (x : List R),
    RingTheory.Sequence.IsRegular R x ↔
      (∀ i : Fin x.length, Function.Injective
        (fun z : R ⧸ Ideal.ofList (x.take i.val) => (x[i.val] : R) • z)) ∧
      listIdeal x ≠ ⊤

/-- A resolution by the actual Koszul complex with its quotient augmentation.
The top term is free on one generator, even for the empty list. -/
def finiteFreeResolutionType : Prop :=
  ∀ {R : Type u} [CommRing R] (x : List R),
    RingTheory.Sequence.IsRegular R x →
    ∃ π : listComplex x ⟶ (ChainComplex.single₀ (ModuleCat R)).obj
        (ModuleCat.of R (R ⧸ listIdeal x)),
      π.f 0 = augmentationZero x ∧ QuasiIso π ∧
      (∀ q, Module.Free R ((listComplex x).X q) ∧ Module.Finite R ((listComplex x).X q)) ∧
      (∀ q, x.length < q → IsZero ((listComplex x).X q)) ∧
      Nonempty ((listComplex x).X x.length ≃ₗ[R] R)

/-- The empty complex is the single copy of the ring in degree zero.
The coefficient description also applies over the zero ring. -/
def emptyComplexType : Prop :=
  ∀ {R : Type u} [CommRing R],
    Nonempty (listComplex ([] : List R) ≅
      (ChainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R R))

def emptyCoefficientType : Prop :=
  ∀ {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M],
    Nonempty ((coefficientComplex M ([] : List R)).X 0 ≃ₗ[R] M) ∧
      (∀ q, 0 < q → IsZero ((coefficientComplex M ([] : List R)).X q))

/-- Tor is derived in the quotient argument of the tensor product. -/
def homologyTorType : Prop :=
  ∀ {R : Type u} [CommRing R] (x : List R),
    RingTheory.Sequence.IsRegular R x → ∀ q : ℕ,
      Nonempty (koszulHomologyFunctor.{u,v} x q ≅ quotientTorFunctor (listIdeal x) q)

def homologyTorAtType : Prop :=
  ∀ {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (x : List R), RingTheory.Sequence.IsRegular R x → ∀ q : ℕ,
      Nonempty (homology M x q ≅ (quotientTorFunctor (listIdeal x) q).obj (ModuleCat.of R M))

/-- Comparison with Mathlib's right-tensor version of Tor. -/
def ordinaryTorType : Prop :=
  ∀ {R : Type u} [CommRing R] (I : Ideal R) (M : ModuleCat.{u} R) (q : ℕ),
    Nonempty ((quotientTorFunctor I q).obj M ≅
      ((Tor' (ModuleCat.{u} R) q).obj (ModuleCat.of R (R ⧸ I))).obj M)

def torAboveLengthType : Prop :=
  ∀ {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (x : List R), RingTheory.Sequence.IsRegular R x → ∀ q : ℕ, x.length < q →
      IsZero ((quotientTorFunctor (listIdeal x) q).obj (ModuleCat.of R M))

def coefficientAcyclicityType : Prop :=
  ∀ {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (x : List R), RingTheory.Sequence.IsWeaklyRegular M x → ∀ q : ℕ, 0 < q →
      IsZero (homology M x q)

def regularTorVanishType : Prop :=
  ∀ {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (x : List R), RingTheory.Sequence.IsRegular R x →
    RingTheory.Sequence.IsWeaklyRegular M x → ∀ q : ℕ, 0 < q →
      IsZero ((quotientTorFunctor (listIdeal x) q).obj (ModuleCat.of R M))

/-- The signed wedge pairing with the dual determinant line. This
degreewise isomorphism includes the differential and the exterior formula.
It works for every coefficient module, including a free module of rank one. -/
def signedDualityType : Prop :=
  ∀ {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (x : List R), Nonempty (SignedDualityData M x) ∧
    (∀ q (f : (⋀[R]^q (Fin x.length → R)) →ₗ[R] M),
      ((cochainComplex M x).d q (q+1)).hom f = f.comp (differential (listForm x) q)) ∧
    (∀ q, x.length < q → IsZero ((cochainComplex M x).X q))

/-- The cohomology of the Hom complex computes Ext for all coefficients. -/
def cohomologyExtType : Prop :=
  ∀ {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (x : List R), RingTheory.Sequence.IsRegular R x → ∀ q : ℕ,
      Nonempty (cohomology M x q ≅ quotientExt M (listIdeal x) q)

/-- In the weakly regular coefficient case the cohomology is concentrated
at the length, where the quotient retains the dual determinant factor. -/
def dualCohomologyType : Prop :=
  ∀ {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (x : List R), RingTheory.Sequence.IsWeaklyRegular M x →
    (∀ q : ℕ, q ≠ x.length → IsZero (cohomology M x q)) ∧
    Nonempty (cohomology M x x.length ≃ₗ[R]
      (M ⊗[R] Module.Dual R (determinantLine x)) ⧸
        listSubmodule (M ⊗[R] Module.Dual R (determinantLine x)) x)

/-- Two lists generating the same ideal admit a compatible generator map.
The generators need not form bases over the ambient ring. -/
def generatorLiftType : Prop :=
  ∀ {R : Type u} [CommRing R] (x y : List R), listIdeal x = listIdeal y →
    ∃ φ : (Fin x.length → R) →ₗ[R] (Fin y.length → R),
      (listForm y).comp φ = listForm x

/-- For two lists of the same ideal a compatible generator map acts by
exterior powers, preserves the quotient augmentation, and acts on the dual
by precomposition. At the top degree of equal-length lists that component
is precomposition with the corresponding map of determinant lines. -/
def generatorChangeType : Prop :=
  ∀ {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (x y : List R) (e : listIdeal x = listIdeal y)
    (φ : (Fin x.length → R) →ₗ[R] (Fin y.length → R)),
    (listForm y).comp φ = listForm x →
    ∃ (f : listComplex x ⟶ listComplex y) (g : cochainComplex M y ⟶ cochainComplex M x),
      (∀ q, (f.f q).hom = exteriorPower.map q φ) ∧
      f.f 0 ≫ augmentationZero y =
        augmentationZero x ≫ (Submodule.quotEquivOfEq _ _ e).toModuleIso.hom ∧
      (∀ q (h : (⋀[R]^q (Fin y.length → R)) →ₗ[R] M),
        (g.f q).hom h = h.comp (exteriorPower.map q φ))

end Specs.SchemeFoundations.RegularKoszulResolution
