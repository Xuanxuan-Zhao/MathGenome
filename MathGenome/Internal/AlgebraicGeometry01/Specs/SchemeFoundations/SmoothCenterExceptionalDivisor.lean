import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupCharts
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ExceptionalConormalSymmetricModel

/-! The exceptional projective bundle and its tautological line in SUR04. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.BlowupOfIdeal (ReesModel blowup)
open Specs.SchemeFoundations.ConormalDifferentialSequence (conormal conormalSection pullSection)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (IsLocallyFreeOfRank)
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra relativeProj Gluing SectionMap)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
  (B π exceptionalIdeal E e Z i p idealModule SmoothCenter affineIdealEquation)
open Specs.SchemeFoundations.ProjTwistingLine
  (GeneratedInDegreeOne twisting TwistingData pullbackOpen)
open SchemeFoundations.LineBundleSpecs
  (IsLineBundle dual HomOn AdditiveHomOn homToSheaf unit)

namespace Specs.SchemeFoundations.SmoothCenterExceptionalDivisor

universe u

variable {X : Scheme.{u}}

/-- The pullback of the relative Rees Proj to the center is the full exceptional scheme. -/
def ExceptionalRelativeProjStatement : Prop :=
  ∀ {X : Scheme.{u}} (I : X.IdealSheafData),
    ∃ (M : ReesModel I) (A : QCGradedAlgebra (Z I)) (a : SectionMap (i I) M.algebra A),
      blowup X I = relativeProj X M.algebra ∧ a.IsDegreewisePullback ∧ a.IsAffineTensor ∧
      ∃ F : E I ≅ (relativeProj (Z I) A).left, F.hom ≫ (relativeProj (Z I) A).hom = p I

/-- The degree-one comparison carries each conormal section to the image of the
corresponding degree-one Rees generator. -/
def ReesPullbackDegreeOneStatement : Prop :=
  ∀ {X : Scheme.{u}} (I : X.IdealSheafData) {M : ReesModel I}
    {A : QCGradedAlgebra (Z I)} {a : SectionMap (i I) M.algebra A},
    a.IsDegreewisePullback →
    ∃ b : conormal (i I) ≅ A.degree 1,
      ∀ (U : X.affineOpens) (r : I.ideal U),
        let V := i I ⁻¹ᵁ U.1
        (A.degreeSections V 1 (b.hom.app V (conormalSection (i I) U.1
          (affineIdealEquation I U r))) : A.ring V) = a.app U.1 (M.generator U r)

def ReesGeneratedInDegreeOneStatement : Prop :=
  ∀ {X : Scheme.{u}} {I : X.IdealSheafData} (M : ReesModel I),
    GeneratedInDegreeOne M.algebra

/-- The conormal presents the graded algebra by its degree-one inclusion. -/
abbrev IsSymmetricModel (I : X.IdealSheafData) (A : QCGradedAlgebra (Z I))
    (b : conormal (i I) ≅ A.degree 1) : Prop :=
  ExceptionalConormalSymmetricModel.IsSymmetricModel I A b

variable {Y : Scheme.{u}}

/-- The dual of a tautological quotient, characterized by precomposition
on local linear maps. -/
def IsDualMap {M L : Y.Modules} (q : M ⟶ L) (j : dual L ⟶ dual M) : Prop :=
  ∀ (U : Y.Opens) (a : HomOn L (unit Y) U) (b : HomOn M (unit Y) U),
    (∀ (V : Over U) (m : Γ(M, V.left)),
      AdditiveHomOn.apply b.val V m = AdditiveHomOn.apply a.val V (q.app V.left m)) →
    j.app U ((homToSheaf L (unit Y)).app (op U) a) = (homToSheaf M (unit Y)).app (op U) b

/-- The pullback of a section, transported across a commuting square of
preimages. -/
def comparisonSection {I : X.IdealSheafData} {A : QCGradedAlgebra (Z I)}
    (f : E I ⟶ (relativeProj (Z I) A).left)
    (w : f ≫ (relativeProj (Z I) A).hom = p I)
    (U : (Z I).affineOpens) (t : Γ(twisting (Z I) A, pullbackOpen A U)) :
    Γ((Scheme.Modules.pullback f).obj (twisting (Z I) A), p I ⁻¹ᵁ U.1) := by
  have H : p I ⁻¹ᵁ U.1 = f ⁻¹ᵁ pullbackOpen A U := by
    rw [← w, Scheme.Hom.comp_preimage]
  exact (Scheme.Modules.presheaf _).map (homOfLE H.le).op
    (pullSection f (twisting (Z I) A) (pullbackOpen A U) t)

/-- A pulled-back equation for the center, viewed in the kernel on the blowup. -/
def pulledEquation (I : X.IdealSheafData) (U : X.Opens) (a : RingHom.ker ((i I).app U).hom) :
    RingHom.ker ((e I).app (π I ⁻¹ᵁ U)).hom :=
  ⟨(π I).app U a.1, by
    have hw : p I ≫ i I = e I ≫ π I :=
      (exceptionalIdeal I).subschemeMap_subschemeι I (π I) (I.le_map_comap (π I))
    have h0 : (p I ≫ i I).app U a.1 = 0 := by
      change (p I).app _ ((i I).app U a.1) = 0
      rw [show (i I).app U a.1 = 0 from a.2, map_zero]
    have h := Scheme.Hom.congr_app hw.symm U
    change (e I ≫ π I).app U a.1 = 0
    rw [h, ConcreteCategory.comp_apply, h0, map_zero]⟩

/-- The canonical identification of the full exceptional subscheme with
Proj of the conormal symmetric algebra, including its tautological lines. -/
def ExceptionalProjectiveBundleStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (d c : ℕ),
    SmoothCenter s I d c →
    IsLocallyFreeOfRank (conormal (i I)) c ∧
    ∃ (A : QCGradedAlgebra (Z I)) (b : conormal (i I) ≅ A.degree 1),
      IsSymmetricModel I A b ∧ GeneratedInDegreeOne A ∧
      ∃ (G : Gluing A (relativeProj (Z I) A))
        (T : TwistingData G (twisting (Z I) A))
        (F : E I ≅ (relativeProj (Z I) A).left)
        (w : F.hom ≫ (relativeProj (Z I) A).hom = p I)
        (ρ : (Scheme.Modules.pullback F.hom).obj (twisting (Z I) A) ≅ conormal (e I)),
        (∀ (U : X.affineOpens) (a : RingHom.ker ((i I).app U.1).hom),
          let V : (Z I).affineOpens := ⟨i I ⁻¹ᵁ U.1, U.2.preimage (i I)⟩
          let t := A.degreeSections V.1 1 (b.hom.app V.1 (conormalSection (i I) U.1 a))
          ∃ H : p I ⁻¹ᵁ V.1 = e I ⁻¹ᵁ (π I ⁻¹ᵁ U.1),
            ρ.hom.app (p I ⁻¹ᵁ V.1)
                (comparisonSection F.hom w V (T.sections V t)) =
              (conormal (e I)).presheaf.map (homOfLE H.le).op
                (conormalSection (e I) (π I ⁻¹ᵁ U.1) (pulledEquation I U.1 a))) ∧
        Nonempty ((Scheme.Modules.pullback (e I)).obj (idealModule (exceptionalIdeal I)) ≅
          (Scheme.Modules.pullback F.hom).obj (twisting (Z I) A)) ∧
        Nonempty ((Scheme.Modules.pullback (e I)).obj (dual (idealModule (exceptionalIdeal I))) ≅
          (Scheme.Modules.pullback F.hom).obj (dual (twisting (Z I) A))) ∧
        let t := (relativeProj (Z I) A).hom
        let L := twisting (Z I) A
        let M := (Scheme.Modules.pullback t).obj (conormal (i I))
        IsLineBundle L ∧
        ∃ (q : M ⟶ L) (j : dual L ⟶ dual M),
          Epi q ∧ Mono j ∧ IsDualMap q j ∧
          Nonempty (dual M ≅ (Scheme.Modules.pullback t).obj (dual (conormal (i I)))) ∧
          ∀ (U : (Z I).affineOpens) (m : Γ(conormal (i I), U.1)),
            q.app (t ⁻¹ᵁ U.1) (pullSection t (conormal (i I)) U.1 m) =
              T.sections U (A.degreeSections U.1 1 (b.hom.app U.1 m))

end Specs.SchemeFoundations.SmoothCenterExceptionalDivisor
