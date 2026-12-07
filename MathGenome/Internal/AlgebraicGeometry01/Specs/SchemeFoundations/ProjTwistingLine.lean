import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProj
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AssociatedAffineSheaves

/-! The twisting line and its local degree-one sections, GEO-01 P07. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u v

namespace Specs.SchemeFoundations.ProjTwistingLine

open RelativeProj
open _root_.SchemeFoundations.LineBundleSpecs (IsLineBundle sectionMap unit)
open HomogeneousLocalization

noncomputable section

section Localization

variable {R : Type u} [CommRing R] {σ : Type v} [SetLike σ R] [AddSubgroupClass σ R]
variable (A : ℕ → σ) [GradedRing A]

/-- The homogeneous fraction `g/f` in the degree-zero chart ring. -/
def ratio {f g : R} (hf : f ∈ A 1) (hg : g ∈ A 1) : Away A f :=
  HomogeneousLocalization.Away.mk A hf 1 g (by simpa using hg)

/-- Multiplication by the image of the inverted degree-one element. -/
def mulFrame (f : R) : Away A f →ₗ[Away A f] Localization.Away f :=
  (Algebra.linearMap (Away A f) (Localization.Away f)).smulRight
    (algebraMap R (Localization.Away f) f)

/-- The degree-one piece, realized as a submodule of the ordinary localization.
Its elements are exactly the homogeneous fractions of degree one (see
`DegreeOneFractions`). -/
def degreeOnePiece (f : R) : Submodule (Away A f) (Localization.Away f) :=
  LinearMap.range (mulFrame A f)

def numeratorFraction (f b : R) (n : ℕ) : Localization.Away f :=
  Localization.mk b ⟨f ^ n, n, rfl⟩

def DegreeOneFractions : Prop :=
  ∀ (f : R), f ∈ A 1 → ∀ z : Localization.Away f,
    z ∈ degreeOnePiece A f ↔
      ∃ (n : ℕ) (b : R), b ∈ A (n + 1) ∧ z = numeratorFraction f b n

def DegreeOneFractionsStatement : Prop :=
  ∀ {R : Type u} [CommRing R] {σ : Type v} [SetLike σ R] [AddSubgroupClass σ R]
    (A : ℕ → σ) [GradedRing A], DegreeOneFractions A

/-- The frame identifies the actual degree-one module with the chart ring, and
sends the coefficient `g/f` to the image of `g` in the ordinary localization. -/
def DegreeOneFrameStatement : Prop :=
  ∀ {R : Type u} [CommRing R] {σ : Type v} [SetLike σ R] [AddSubgroupClass σ R]
    (A : ℕ → σ) [GradedRing A] {f : R} (hf : f ∈ A 1),
    ∃ e : Away A f ≃ₗ[Away A f] degreeOnePiece A f,
      (∀ a, (e a : Localization.Away f) = mulFrame A f a) ∧
      ∀ {g : R} (hg : g ∈ A 1),
        (e (ratio A hf hg) : Localization.Away f) = algebraMap R (Localization.Away f) g

/-- The affine sheaf associated to the actual degree-one localized module. -/
def degreeOneSheaf (f : R) : (Spec (CommRingCat.of (Away A f))).Modules :=
  tilde (ModuleCat.of (Away A f) (degreeOnePiece A f))

end Localization

variable {S T : Scheme.{u}}

/-- Degree-one generation on the affine basis. In degree zero the structural map
of the graded algebra gives the coefficient ring. -/
def GeneratedInDegreeOne (B : QCGradedAlgebra S) : Prop :=
  ∀ (U : S.affineOpens),
    Algebra.adjoin (B.grading U.1 0)
      (Set.range (fun x : B.grading U.1 1 => (x : B.ring U.1))) = ⊤

abbrev X (B : QCGradedAlgebra S) : Scheme.{u} := (relativeProj S B).left

abbrev LocalDegreeOne (B : QCGradedAlgebra S) (U : S.affineOpens) :=
  B.grading U.1 1

abbrev pullbackOpen (B : QCGradedAlgebra S) (U : S.affineOpens) : (X B).Opens :=
  (relativeProj S B).hom ⁻¹ᵁ U.1

/-- Choose a single chart identification for the fixed relative Proj. -/
def gluingModel (B : QCGradedAlgebra S) : Option (Gluing B (relativeProj S B)) := by
  classical
  exact if h : Nonempty (Gluing B (relativeProj S B)) then some (Classical.choice h) else none

instance chartOpenImmersion {B : QCGradedAlgebra S} (G : Gluing B (relativeProj S B))
    (U : S.affineOpens) : IsOpenImmersion (G.ι.app U) :=
  MorphismProperty.of_isPullback (G.isPullback U) inferInstance

def standardOpen {B : QCGradedAlgebra S} (G : Gluing B (relativeProj S B))
    (U : S.affineOpens) (f : LocalDegreeOne B U) : (X B).Opens :=
  G.ι.app U ''ᵁ Proj.basicOpen (B.grading U.1) (f : B.ring U.1)

theorem standardOpen_le {B : QCGradedAlgebra S} (G : Gluing B (relativeProj S B))
    (U : S.affineOpens) (f : LocalDegreeOne B U) :
    standardOpen G U f ≤ pullbackOpen B U := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := hx
  change (relativeProj S B).hom (G.ι.app U y) ∈ U.1
  have e := congrArg (fun j : B.chart U ⟶ S => j y) (G.isPullback U).w
  change U.1.ι (B.chartBase U y) = (relativeProj S B).hom (G.ι.app U y) at e
  exact e ▸ (B.chartBase U y).2

def restrictRing {Y : Scheme.{u}} {V W : Y.Opens} (h : V ≤ W) (r : Γ(Y, W)) :
    Γ(Y, V) := Y.presheaf.map (homOfLE h).op r

def restrictModule {Y : Scheme.{u}} {M : Y.Modules} {V W : Y.Opens}
    (h : V ≤ W) (s : Γ(M, W)) : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op s

def resDegreeOne (B : QCGradedAlgebra S) {U V : S.affineOpens} (h : V ≤ U)
    (f : LocalDegreeOne B U) : LocalDegreeOne B V :=
  ⟨B.res h f, (B.res h).map_mem f.property⟩

def chartRatio {B : QCGradedAlgebra S} (G : Gluing B (relativeProj S B))
    (U : S.affineOpens) (f g : LocalDegreeOne B U) : Γ(X B, standardOpen G U f) :=
  ((G.ι.app U).appIso _).inv
    (Proj.awayToSection (B.grading U.1) (f : B.ring U.1)
      (ratio (B.grading U.1) f.property g.property))

/-- The actual sections over each affine base open and their local characterizing
equations. The frame map is the map from the shared structure-sheaf module. -/
structure TwistingData {B : QCGradedAlgebra S} (G : Gluing B (relativeProj S B))
    (M : (X B).Modules) where
  sections (U : S.affineOpens) : LocalDegreeOne B U → Γ(M, pullbackOpen B U)
  restrict_sections {U V : S.affineOpens} (h : V ≤ U) (g : LocalDegreeOne B U) :
    restrictModule ((relativeProj S B).hom.preimage_mono h) (sections U g) =
      sections V (resDegreeOne B h g)
  isFrame (U : S.affineOpens) (f : LocalDegreeOne B U) :
    IsIso (sectionMap (restrictModule (standardOpen_le G U f) (sections U f)))
  value (U : S.affineOpens) (f g : LocalDegreeOne B U) :
    restrictModule (standardOpen_le G U f) (sections U g) =
      chartRatio G U f g • restrictModule (standardOpen_le G U f) (sections U f)

def TwistingType := ∀ (S : Scheme.{u}) (B : QCGradedAlgebra S), (X B).Modules

/-- The module characterized by its framed sections on the chosen Proj gluing. -/
def twisting : TwistingType.{u} := fun S B =>
  @Classical.epsilon ((X B).Modules) ⟨unit (X B)⟩
    (fun M => ∃ G : Gluing B (relativeProj S B),
      gluingModel B = some G ∧ Nonempty (TwistingData G M))

def CoverStatement : Prop :=
  ∀ (S : Scheme.{u}) (B : QCGradedAlgebra S), GeneratedInDegreeOne B →
    ∀ G : Gluing B (relativeProj S B),
      (⨆ (U : S.affineOpens) (f : LocalDegreeOne B U), standardOpen G U f) = ⊤

def ConstructionStatement : Prop :=
  ∀ (S : Scheme.{u}) (B : QCGradedAlgebra S), GeneratedInDegreeOne B →
    IsLineBundle (twisting S B) ∧
      ∃ (G : Gluing B (relativeProj S B)), gluingModel B = some G ∧
        Nonempty (TwistingData G (twisting S B))

/-- Transition coefficients on the common open are the restrictions of `g/f`. -/
def TransitionStatement : Prop :=
  ∀ (S : Scheme.{u}) (B : QCGradedAlgebra S) (G : Gluing B (relativeProj S B))
    (U : S.affineOpens) (f g h : LocalDegreeOne B U),
    IsUnit (restrictRing (W := standardOpen G U f) (V := standardOpen G U f ⊓ standardOpen G U g)
      inf_le_left (chartRatio G U f g)) ∧
    ∀ (W : (X B).Opens) (hf : W ≤ standardOpen G U f)
      (hg : W ≤ standardOpen G U g) (_hh : W ≤ standardOpen G U h),
      restrictRing hg (chartRatio G U g h) * restrictRing hf (chartRatio G U f g) =
        restrictRing hf (chartRatio G U f h)

def standardChartIso {B : QCGradedAlgebra S} (G : Gluing B (relativeProj S B))
    (U : S.affineOpens) (f : LocalDegreeOne B U) :
    (standardOpen G U f).toScheme ≅
      Spec (CommRingCat.of (Away (B.grading U.1) (f : B.ring U.1))) :=
  ((G.ι.app U).isoImage (Proj.basicOpen (B.grading U.1) (f : B.ring U.1))).symm ≪≫
    Proj.basicOpenIsoSpec (B.grading U.1) _ f.property (by decide)

/-- Comparison on the actual affine chart, valid also for a polynomial algebra
over a field. The sheaf on the right is the quasicoherent sheaf of `(B_f)₁`. -/
def ChartSheafStatement : Prop :=
  ∀ (S : Scheme.{u}) (B : QCGradedAlgebra S) (G : Gluing B (relativeProj S B))
    (M : (X B).Modules), TwistingData G M →
    ∀ (U : S.affineOpens) (f : LocalDegreeOne B U),
      Nonempty (M.restrict (standardOpen G U f).ι ≅
        (Scheme.Modules.pullback (standardChartIso G U f).hom).obj
          (degreeOneSheaf (B.grading U.1) (f : B.ring U.1)))

private theorem pullbackOpen_le {f : T ⟶ S} {B : QCGradedAlgebra S}
    {C : QCGradedAlgebra T} {p : X C ⟶ X B}
    (hp : p ≫ (relativeProj S B).hom = (relativeProj T C).hom ≫ f)
    {U : S.affineOpens} {V : T.affineOpens} (h : V.1 ≤ f ⁻¹ᵁ U.1) :
    pullbackOpen C V ≤ p ⁻¹ᵁ pullbackOpen B U := by
  have hpre := congrArg (fun j : X C ⟶ S => j ⁻¹ᵁ U.1) hp
  simp only [Scheme.Hom.comp_preimage] at hpre
  exact ((relativeProj T C).hom.preimage_mono h).trans (le_of_eq hpre.symm)

/-- The comparison is characterized on every compatible affine pair by the
induced map on the original homogeneous elements. -/
def RespectsBaseChangeSections {f : T ⟶ S} {B : QCGradedAlgebra S} {C : QCGradedAlgebra T}
    (a : SectionMap f B C) {G : Gluing B (relativeProj S B)} {H : Gluing C (relativeProj T C)}
    {M : (X B).Modules} {N : (X C).Modules}
    (d : TwistingData G M) (e : TwistingData H N)
    {p : X C ⟶ X B}
    (hp : p ≫ (relativeProj S B).hom = (relativeProj T C).hom ≫ f)
    (φ : (Scheme.Modules.pullback p).obj M ⟶ N) : Prop :=
  ∀ (U : S.affineOpens) (V : T.affineOpens) (h : V.1 ≤ f ⁻¹ᵁ U.1) (g : LocalDegreeOne B U),
    restrictModule (pullbackOpen_le hp h) (((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _ φ).app
      (pullbackOpen B U) (d.sections U g)) =
      e.sections V ⟨a.onPair h g, (a.onPair h).map_mem g.property⟩

/-- Isomorphisms of models preserve every induced degree-one section. -/
def UniquenessStatement : Prop :=
  ∀ (S : Scheme.{u}) (B : QCGradedAlgebra S), GeneratedInDegreeOne B →
    ∀ (G : Gluing B (relativeProj S B)) (M N : (X B).Modules)
      (d : TwistingData G M) (e : TwistingData G N),
      ∃! i : M ≅ N, ∀ (U : S.affineOpens) (g : LocalDegreeOne B U),
        i.hom.app (pullbackOpen B U) (d.sections U g) = e.sections U g

def GradedPullbackStatement : Prop :=
  ∀ {S T : Scheme.{u}} (f : T ⟶ S) (B : QCGradedAlgebra S), GeneratedInDegreeOne B →
    ∃ (C : QCGradedAlgebra T) (a : SectionMap f B C),
      a.IsDegreewisePullback ∧ a.IsAffineTensor ∧ GeneratedInDegreeOne C

def BaseChangeStatement : Prop :=
  ∀ {S T : Scheme.{u}} (f : T ⟶ S) (B : QCGradedAlgebra S) (C : QCGradedAlgebra T)
    (a : SectionMap f B C), a.IsDegreewisePullback → a.IsAffineTensor →
    GeneratedInDegreeOne B →
    GeneratedInDegreeOne C ∧
    ∃ (G : Gluing B (relativeProj S B)) (H : Gluing C (relativeProj T C)),
      gluingModel B = some G ∧ gluingModel C = some H ∧
      ∃ (p : X C ⟶ X B)
        (hp : IsPullback p (relativeProj T C).hom (relativeProj S B).hom f),
        RelativeProj.IsComparison a G H p ∧
        ∀ (d : TwistingData G (twisting S B)) (e : TwistingData H (twisting T C)),
          ∃! i : (Scheme.Modules.pullback p).obj (twisting S B) ≅ twisting T C,
            RespectsBaseChangeSections a d e hp.w i.hom

end

end Specs.SchemeFoundations.ProjTwistingLine
