import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.ExceptionalPointConormal

open ClosedSubschemes (idealSections)
open _root_.SchemeFoundations.DivisorSpecs (IsEffectiveCartier)
open RelativeProjectiveSpace (StandardCharts projectiveSpace lineIndex)
open ProjTwistingLine (standardOpen chartRatio restrictRing restrictModule)
open _root_.SchemeFoundations.LineBundleSpecs (sectionMap)

noncomputable section

private theorem idealSections_restrict {Z : Scheme.{u}} (J : Z.IdealSheafData)
    {U V : Z.Opens} (h : V ≤ U) (r : Γ(Z, U)) (hr : r ∈ idealSections J U) :
    Z.presheaf.map (homOfLE h).op r ∈ idealSections J V := by
  simp only [idealSections, Ideal.mem_iInf, Ideal.mem_comap] at hr ⊢
  intro W hW
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  exact hr W (hW.trans h)

def idealPresheaf {Z : Scheme.{u}} (J : Z.IdealSheafData) :
    (PresheafOfModules.unit Z.ringCatSheaf.obj).Submodule where
  obj V := idealSections J V.unop
  map i := fun r hr => idealSections_restrict J i.unop.le r hr

def IdealSheafCondition {Z : Scheme.{u}} (J : Z.IdealSheafData) : Prop :=
  Presheaf.IsSheaf (Opens.grothendieckTopology Z) (idealPresheaf J).toPresheafOfModules.presheaf

abbrev idealModule {Z : Scheme.{u}} (J : Z.IdealSheafData) (h : IdealSheafCondition J) :
    Z.Modules :=
  ⟨(idealPresheaf J).toPresheafOfModules, h⟩

/-- The restriction of the ideal to its closed subscheme, namely the conormal module. -/
def conormal {Z : Scheme.{u}} (J : Z.IdealSheafData) (h : IdealSheafCondition J) :
    J.subscheme.Modules :=
  (Scheme.Modules.pullback J.subschemeι).obj (idealModule J h)

def pullSection {Y T : Scheme.{u}} {f : T ⟶ Y} {M : Y.Modules} {N : T.Modules}
    (m : (Scheme.Modules.pullback f).obj M ⟶ N)
    {U : Y.Opens} (s : Γ(M, U)) : Γ(N, f ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ m).app U s

abbrev base (k : Type u) [Field k] := Spec (CommRingCat.of k)

abbrev topAffine (k : Type u) [Field k] : (base k).affineOpens := ⟨⊤, isAffineOpen_top _⟩

abbrev coordinate {k : Type u} [Field k] (C : StandardCharts (base k) 1) (i : Fin 2) :
    ProjTwistingLine.LocalDegreeOne (Classical.choice C.pieces).algebra (topAffine k) :=
  ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X _ _⟩

/-- The standard charts use the normalized coordinates of the gluing that defines the twist. -/
structure CompatibleCharts (k : Type u) [Field k] where
  charts : StandardCharts (base k) 1
  eqProj : (projectiveSpace (base k) 1).left =
    ProjTwistingLine.X (Classical.choice charts.pieces).algebra
  gluing : RelativeProj.Gluing (Classical.choice charts.pieces).algebra
    (RelativeProj.relativeProj (base k) (Classical.choice charts.pieces).algebra)
  chosen : ProjTwistingLine.gluingModel (Classical.choice charts.pieces).algebra = some gluing
  sameOpen (i : Fin 2) :
    charts.opens i = (eqToHom eqProj) ⁻¹ᵁ standardOpen gluing (topAffine k) (coordinate charts i)
  sameCoordinate (i j : Fin 2) :
    (eqToHom eqProj).appLE _ (charts.opens i) (sameOpen i).le
      (chartRatio gluing (topAffine k) (coordinate charts i) (coordinate charts j)) =
        charts.coord i j

def CompatibleProjectiveLineCharts : Prop :=
  ∀ (k : Type u) [Field k], Nonempty (CompatibleCharts k)

def IdealPresheafIsSheaf : Prop :=
  ∀ {Z : Scheme.{u}} (J : Z.IdealSheafData), IdealSheafCondition J

abbrev CompatibleCharts.B {k : Type u} [Field k] (C : CompatibleCharts k) :=
  (Classical.choice C.charts.pieces).algebra

abbrev CompatibleCharts.openFor {k : Type u} [Field k] (C : CompatibleCharts k) (b : Bool) :=
  standardOpen C.gluing (topAffine k) (coordinate C.charts (lineIndex b))

abbrev CompatibleCharts.ratio {k : Type u} [Field k] (C : CompatibleCharts k) :=
  chartRatio C.gluing (topAffine k) (coordinate C.charts (lineIndex false))
    (coordinate C.charts (lineIndex true))

/-- A frame comparison for the actual ideal and the specified projective-line isomorphism. -/
def ConormalFrameComparison : Prop :=
  ∀ (k : Type u) [Field k] (C : CompatibleCharts k) (Z : Scheme.{u})
    (J : Z.IdealSheafData), IsEffectiveCartier J →
    ∀ (e : J.subscheme ≅ (projectiveSpace (base k) 1).left)
      (U : Bool → Z.affineOpens) (h : IdealSheafCondition J)
      (s : ∀ b, Γ(idealModule J h, (U b).1)),
    (∀ b, J.ideal (U b) = Ideal.span ({(s b).1} : Set Γ(Z, (U b).1))) →
    let i := e.hom ≫ eqToHom C.eqProj
    ∀ (hU : ∀ b, i ⁻¹ᵁ C.openFor b = J.subschemeι ⁻¹ᵁ (U b).1)
      (t : Γ(Z, (U false).1 ⊓ (U true).1)),
    restrictModule (V := (U false).1 ⊓ (U true).1) inf_le_right (s true) =
      t • restrictModule (V := (U false).1 ⊓ (U true).1) inf_le_left (s false) →
    (J.subschemeι).app ((U false).1 ⊓ (U true).1) t =
      i.appLE (C.openFor false) _ (by rw [Scheme.Hom.preimage_inf, ← hU false]; exact inf_le_left)
        C.ratio →
    ∃ (F : ProjTwistingLine.TwistingData C.gluing (ProjTwistingLine.twisting (base k) C.B))
      (φ : (Scheme.Modules.pullback i).obj (ProjTwistingLine.twisting (base k) C.B) ≅ conormal J h),
      ∀ b : Bool,
        let f := coordinate C.charts (lineIndex b)
        let frame := restrictModule (hU b).le (pullSection (𝟙 (conormal J h)) (s b))
        IsIso (sectionMap frame) ∧
          pullSection φ.hom (restrictModule (ProjTwistingLine.standardOpen_le C.gluing (topAffine k) f)
            (F.sections (topAffine k) f)) = frame

def idealPresheafType := {Z : Scheme.{u}} → Z.IdealSheafData →
  (PresheafOfModules.unit Z.ringCatSheaf.obj).Submodule

def conormalType := {Z : Scheme.{u}} → (J : Z.IdealSheafData) →
  IdealSheafCondition J → J.subscheme.Modules

end

end Specs.SchemeFoundations.ExceptionalPointConormal
