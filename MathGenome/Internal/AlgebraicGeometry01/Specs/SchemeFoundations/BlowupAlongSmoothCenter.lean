import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupCanonicalAssembly
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterExceptionalDivisor

/-! The smooth-center part of SUR04 on the full Rees blowup. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.BlowupOfIdeal (ReesModel blowup)
open Specs.SchemeFoundations.ConormalDifferentialSequence (conormal conormalSection pullSection)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (IsLocallyFreeOfRank)
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra SectionMap Gluing IsComparison relativeProj)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
  (B π exceptionalIdeal E e Z i p idealModule idealSection affineIdealEquation)
open Specs.SchemeFoundations.SmoothCenterBlowupStrata
  (openRestrictionType stratumCoversType stratumCenterType smoothStrataType emptyCenterType
    blowupOpen centerOpen exceptionalOpen)
open Specs.SchemeFoundations.SmoothDimensionStrata (ConstantCodimension dimensionRank dimensionStratum)
open Specs.SchemeFoundations.SmoothCenterBlowupCanonicalAssembly
  (CanonicalComparison canonicalDivisorType componentDeterminant)
open Specs.SchemeFoundations.SmoothCenterExceptionalDivisor
  (IsSymmetricModel IsDualMap comparisonSection pulledEquation)
open Specs.SchemeFoundations.ProjTwistingLine (GeneratedInDegreeOne twisting TwistingData)
open SchemeFoundations.DivisorSpecs (IsEffectiveCartier)
open SchemeFoundations.LineBundleSpecs (IsLineBundle dual)

namespace Specs.SchemeFoundations.BlowupAlongSmoothCenter

universe u

variable {X : Scheme.{u}}

noncomputable section

/-- Adapted étale coordinates on an affine open of the original ambient scheme. -/
def AdaptedCoordinatesAt {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
    (I : X.IdealSheafData) (d c : ℕ) (z : Z I) : Prop :=
  ∃ (hc : c ≤ d) (U : X.affineOpens) (_ : i I z ∈ U.1) (x : Fin d → Γ(X, U.1)),
    letI : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U.1 le_top).hom.toAlgebra
    (MvPolynomial.aeval (R := k) x).toRingHom.Etale ∧
      I.ideal U = Ideal.span (Set.range (fun j : Fin c ↦ x (Fin.castLE hc j)))

def AdaptedCoordinatesStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    [Smooth s] [IsSeparated s] [QuasiCompact s] [Smooth (i I ≫ s)] (c : ℕ),
    0 < c → ConstantCodimension (i I) c →
      ∀ z : Z I, AdaptedCoordinatesAt s I (dimensionRank s (i I z)) c z

def SmoothBlowupStatement : Prop := smoothStrataType.{u}

def ExceptionalPullbackStatement : Prop :=
  Specs.SchemeFoundations.SmoothCenterBlowupCharts.ExceptionalPullbackStatement.{u}

/-- The actual blowup, center and exceptional divisor restrict to the open models.
The dimension strata cover all three schemes, and each center-meeting stratum
has the fixed-dimension smooth-center hypotheses. -/
def StratumRestrictionsStatement : Prop :=
  openRestrictionType.{u} ∧ stratumCoversType.{u} ∧ stratumCenterType.{u} ∧
    ∀ {X S : Scheme.{u}} (s : X ⟶ S) [Smooth s] (I : X.IdealSheafData) (d : ℕ),
      let U := dimensionStratum s d
      IsClopen (U : Set X) ∧ IsClopen (↑(blowupOpen I U) : Set (B I)) ∧
        IsClopen (↑(centerOpen I U) : Set (Z I)) ∧ IsClopen (↑(exceptionalOpen I U) : Set (E I))

def EmptyCenterStatement : Prop := emptyCenterType.{u}

/-- In codimension one the actual extended Cartier ideal defines the pullback
of the Cartier center under the Rees blowup isomorphism. -/
def DivisorCenterStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    [Smooth s] [IsSeparated s] [QuasiCompact s] [Smooth (i I ≫ s)],
    ConstantCodimension (i I) 1 →
      IsEffectiveCartier I ∧ IsIso (π I) ∧ IsIso (p I)

/-- The full exceptional scheme is the relative Proj of the actual Rees algebra
pulled back to the center, presented as the symmetric algebra of its conormal.
The positive twist carries the original generators with their chart ratios,
and the negative twist is the tautological subline of the pulled-back normal. -/
def ExceptionalProjectiveBundleStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    [Smooth s] [IsSeparated s] [QuasiCompact s] [Smooth (i I ≫ s)] (c : ℕ),
    0 < c → ConstantCodimension (i I) c →
    IsLocallyFreeOfRank (conormal (i I)) c ∧
    ∃ (M : ReesModel I) (A : QCGradedAlgebra (Z I)) (a : SectionMap (i I) M.algebra A)
      (b : conormal (i I) ≅ A.degree 1),
      blowup X I = relativeProj X M.algebra ∧ a.IsDegreewisePullback ∧ a.IsAffineTensor ∧
      (∀ (U : X.affineOpens) (r : I.ideal U),
        let V := i I ⁻¹ᵁ U.1
        (A.degreeSections V 1 (b.hom.app V (conormalSection (i I) U.1
          (affineIdealEquation I U r))) : A.ring V) = a.app U.1 (M.generator U r)) ∧
      IsSymmetricModel I A b ∧ GeneratedInDegreeOne A ∧
      ∃ (G : Gluing A (relativeProj (Z I) A))
        (T : TwistingData G (twisting (Z I) A))
        (F : E I ≅ (relativeProj (Z I) A).left)
        (w : F.hom ≫ (relativeProj (Z I) A).hom = p I)
        (δ : (Scheme.Modules.pullback F.hom).obj (twisting (Z I) A) ≅
          (Scheme.Modules.pullback (e I)).obj (idealModule (exceptionalIdeal I)))
        (η : (Scheme.Modules.pullback (e I)).obj (idealModule (exceptionalIdeal I)) ≅
          conormal (e I)),
        (∀ (V : (B I).Opens) (r : RingHom.ker ((e I).app V).hom),
          η.hom.app (e I ⁻¹ᵁ V)
              (pullSection (e I) (idealModule (exceptionalIdeal I)) V
                (idealSection (exceptionalIdeal I) V r)) =
            conormalSection (e I) V r) ∧
        (∀ (U : X.affineOpens) (r : RingHom.ker ((i I).app U.1).hom),
          let V : (Z I).affineOpens := ⟨i I ⁻¹ᵁ U.1, U.2.preimage (i I)⟩
          let t := A.degreeSections V.1 1 (b.hom.app V.1 (conormalSection (i I) U.1 r))
          ∃ H : p I ⁻¹ᵁ V.1 = e I ⁻¹ᵁ (π I ⁻¹ᵁ U.1),
            (δ ≪≫ η).hom.app (p I ⁻¹ᵁ V.1)
                (comparisonSection F.hom w V (T.sections V t)) =
              (conormal (e I)).presheaf.map (homOfLE H.le).op
                (conormalSection (e I) (π I ⁻¹ᵁ U.1) (pulledEquation I U.1 r))) ∧
        Nonempty ((Scheme.Modules.pullback (e I)).obj (dual (idealModule (exceptionalIdeal I))) ≅
          (Scheme.Modules.pullback F.hom).obj (dual (twisting (Z I) A))) ∧
        let t := (relativeProj (Z I) A).hom
        let L := twisting (Z I) A
        let N := (Scheme.Modules.pullback t).obj (conormal (i I))
        IsLineBundle L ∧
        ∃ (q : N ⟶ L) (j : dual L ⟶ dual N)
          (_ : dual N ≅ (Scheme.Modules.pullback t).obj (dual (conormal (i I)))),
          Epi q ∧ Mono j ∧ IsDualMap q j ∧
          ∀ (U : (Z I).affineOpens) (m : Γ(conormal (i I), U.1)),
            q.app (t ⁻¹ᵁ U.1) (pullSection t (conormal (i I)) U.1 m) =
              T.sections U (A.degreeSections U.1 1 (b.hom.app U.1 m))

/-- Restricting the actual exceptional comparison transports the degree-one
conormal map and gives the Proj map of the composed Rees pullback. -/
def ExceptionalRestrictionStatement : Prop :=
  ∀ {X : Scheme.{u}} (I : X.IdealSheafData) {M : ReesModel I} {A : QCGradedAlgebra (Z I)}
    (r : SectionMap (i I) M.algebra A) (_ : r.IsDegreewisePullback)
    (b : conormal (i I) ≅ A.degree 1) (G : Gluing A (relativeProj (Z I) A))
    (F : E I ≅ (relativeProj (Z I) A).left)
    (_ : F.hom ≫ (relativeProj (Z I) A).hom = p I) (U : X.Opens),
    let W := centerOpen I U
    let V := p I ⁻¹ᵁ W
    V = exceptionalOpen I U ∧
    ∃ (D : QCGradedAlgebra W.toScheme) (a : SectionMap W.ι A D)
      (b' : (Scheme.Modules.pullback W.ι).obj (conormal (i I)) ≅ D.degree 1),
      a.IsDegreewisePullback ∧ a.IsAffineTensor ∧
      (∃ a' : SectionMap (W.ι ≫ i I) M.algebra D, a'.IsDegreewisePullback ∧ a'.IsAffineTensor ∧
        ∀ O (x : M.algebra.ring O), a'.app O x = a.app (i I ⁻¹ᵁ O) (r.app O x)) ∧
      (∀ (O : (Z I).Opens) (m : Γ(conormal (i I), O)),
        (D.degreeSections (W.ι ⁻¹ᵁ O) 1 (b'.hom.app (W.ι ⁻¹ᵁ O)
          (pullSection W.ι (conormal (i I)) O m)) : D.ring (W.ι ⁻¹ᵁ O)) =
          a.app O (A.degreeSections O 1 (b.hom.app O m))) ∧
      ∃ (H : Gluing D (relativeProj W.toScheme D))
        (j : (relativeProj W.toScheme D).left ⟶ (relativeProj (Z I) A).left)
        (F' : V.toScheme ≅ (relativeProj W.toScheme D).left),
        IsComparison a G H j ∧
        IsPullback j (relativeProj W.toScheme D).hom (relativeProj (Z I) A).hom W.ι ∧
        F'.hom ≫ j = V.ι ≫ F.hom ∧
        F'.hom ≫ (relativeProj W.toScheme D).hom = p I ∣_ W

/-- The determinant comparison on the original schemes gives the canonical
line twist and the compatible Cartier divisor identity on integral components. -/
def CanonicalBundleStatement : Prop := canonicalDivisorType.{u}

/-- On an open disjoint from the center the actual determinant map is an
isomorphism, including in local dimension zero. -/
def CenterFreeDeterminantStatement : Prop :=
  ∀ {X S : Scheme.{u}} {s : X ⟶ S} {I : X.IdealSheafData} {c : ℕ}
    (C : CanonicalComparison I s c) (U : X.Opens),
    U ≤ I.support.compl → IsIso (componentDeterminant C U)

end

end Specs.SchemeFoundations.BlowupAlongSmoothCenter
