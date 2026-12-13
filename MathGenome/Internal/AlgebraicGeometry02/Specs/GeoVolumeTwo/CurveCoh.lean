import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MODA02
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModPerfect
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Curves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo Specs.GeoVolumeTwo.MODA02
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.CoherentBaseChange
open SchemeFoundations.PerfectComplex hiding baseChange
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.CurveCoh

variable {A : CommRingCat.{u}} {Y : Scheme.{u}} (p : Y ⟶ Spec A) (F : Y.Modules)

abbrev bc {R S : Type u} [CommRing R] [CommRing S] := SchemeFoundations.PerfectComplex.baseChange (A := R) (B := S)

def Computes (K : Cochain (↑A)) : Prop :=
  ∀ {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ) (q : ℕ),
    Nonempty ((bc φ.hom K).homology (q : ℤ) ≅
      (baseCohomology T.structureMap ⊤ q).obj (T.coefficient F))

def dim (s : PrimeSpectrum A) (q : ℕ) :=
  Module.finrank s.asIdeal.ResidueField (fiberCohomology p F q s)

def good (r : ℕ) (s : PrimeSpectrum A) :=
  dim p F s 0 = r ∧ ∀ q : ℕ, q ≠ 0 → dim p F s q = 0

/-- Affine description of the pushforward on a principal neighbourhood.
H⁰ over each further affine is identified by Computes. The comparison
is tensor on the complex, whose functorial Čech realization is in Model. -/
def Sections (K : Cochain (↑A)) : Prop :=
  ∀ r s, good p F r s → ∃ c : A, c ∉ s.asIdeal ∧
    let B := Localization.Away c
    let L := bc (algebraMap A B) K
    Module.Finite B (L.homology 0) ∧ Module.Projective B (L.homology 0) ∧
    (∀ t : PrimeSpectrum B, Module.rankAtStalk (L.homology 0) t = r) ∧
    (∀ {D : Type u} [CommRing D] (g : B →+* D), IsIso (comparison g (L.sc 0))) ∧
    let φ := CommRingCat.ofHom (algebraMap A B)
    ∀ T : BaseExtension p φ,
      let N := (baseCohomology T.structureMap ⊤ 0).obj (T.coefficient F)
      IsLocallyFreeOfRank ((Scheme.Modules.pushforward T.structureMap).obj (T.coefficient F)) r ∧
      Module.Finite B N ∧ Module.Projective B N ∧
      (∀ t : PrimeSpectrum B, Module.rankAtStalk N t = r) ∧
      ∀ {D : CommRingCat.{u}} (g : CommRingCat.of B ⟶ D) (S : BaseExtension p (φ ≫ g)),
        Nonempty ((extension g).obj N ≅
          (baseCohomology S.structureMap ⊤ 0).obj (S.coefficient F))

def Dimensions : Prop :=
  ∀ (E D : Type u) [Field E] [Field D] (φ : A ⟶ CommRingCat.of E)
    (ψ : E →+* D) (T : BaseExtension p φ)
    (S : BaseExtension p (φ ≫ CommRingCat.ofHom ψ)) (q : ℕ),
    cohomologyDimension T.structureMap (T.coefficient F) q =
    cohomologyDimension S.structureMap (S.coefficient F) q

def Consequences (K : Cochain (↑A)) : Prop :=
  (∀ (s : PrimeSpectrum A) q, Module.Finite s.asIdeal.ResidueField (fiberCohomology p F q s)) ∧
  (∀ r s, good p F r s ↔ ModPerfect.concentrated K r s) ∧
  (∀ r, IsOpen {s | good p F r s}) ∧ Sections p F K ∧
  IsLocallyConstant (fun s => ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * (dim p F s q : ℤ)) ∧
  Dimensions p F

/-- On the good locus every pushforward is canonically obtained by pullback
from the same Noetherian stage, including on nonaffine test schemes. -/
def Universal {B : CommRingCat.{u}} (φ : A ⟶ B) (K : Cochain (↑B)) : Prop :=
  ∀ (r : ℕ) {Z T : Scheme.{u}} (g : T ⟶ Spec B)
    {a : Z ⟶ Y} {b : Z ⟶ T} (h : IsPullback a b p (g ≫ Spec.map φ)),
    (∀ t : T, ModPerfect.concentrated K r (g t)) →
    ∀ q : ℕ, IsIso (Specs.SchemeFoundations.HigherImageBaseChangeMap.comparisonValueOnSquare h q F)

/-- A single Čech roof at a finite stage with natural tensor comparisons
for all towers, together with its realization on the test algebra. -/
def Model {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (X : SchemeOverRing k) (L : LineBundle (family X R)) (K : Cochain R) : Prop :=
  ∃ A : Subalgebra k R, A.FG ∧ IsNoetherianRing A ∧
    ∃ M : LineBundle (family X A),
      Nonempty ((modulePullback (change X A)).obj M.val ≅ L.val) ∧
      ∃ P : Cochain (↑A), BoundedFiniteProjective P ∧
        HasPerfectModel (pullback.snd X.hom (baseMap A)) M.val P ∧
        K = bc A.val.toRingHom P ∧
        Universal (pullback.snd X.hom (baseMap A)) M.val (CommRingCat.ofHom A.val.toRingHom) K

/-- Local on arbitrary test schemes, quantified over all affine tests. -/
def Result {k : Type u} [CommRing k] (X : SchemeOverRing k) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] (L : LineBundle (family X R)),
    let f := pullback.snd X.hom (baseMap R)
    ∃ K : Cochain R, BoundedFiniteProjective K ∧ Model X L K ∧
      Computes f L.val K ∧ Consequences f L.val K

def curve : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : SchemeOverRing k),
    IsSmoothProjectiveCurve X.hom → GeometricallyIntegral X.hom → Result X

def line : Prop :=
  Result (projectiveSpace (Spec (CommRingCat.of (ULift.{u} ℤ))) 1)
end Specs.GeoVolumeTwo.CurveCoh
