import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CohBase

open CategoryTheory CategoryTheory.Limits SchemeFoundations.PerfectComplex
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.ModPerfect

def upper : Prop :=
  ∀ {A : Type u} [CommRing A] (K : Cochain A), BoundedFiniteProjective K →
    ∀ i, UpperSemicontinuous (fiberDimension K i)

def euler : Prop :=
  ∀ {A : Type u} [CommRing A] (K : Cochain A), BoundedFiniteProjective K →
    IsLocallyConstant (fun p => ∑ᶠ i : ℤ, (-1 : ℤ) ^ i.natAbs * (fiberDimension K i p : ℤ))

/-- Splitting on D(c), including the map to the specified residue field. -/
def minimal : Prop :=
  ∀ {A : Type u} [CommRing A] (K : Cochain A), BoundedFiniteProjective K →
    ∀ p : PrimeSpectrum A, ∃ c : A, c ∉ p.asIdeal ∧
      let B := Localization.Away c
      let φ := algebraMap A B
      ∃ (ψ : B →+* p.asIdeal.ResidueField) (L : Cochain B),
        ψ.comp φ = algebraMap A p.asIdeal.ResidueField ∧ BoundedFiniteProjective L ∧
        (∀ i j, (baseChange ψ L).d i j = 0) ∧
        ∃ (i : L ⟶ baseChange φ K) (r : baseChange φ K ⟶ L),
          i ≫ r = 𝟙 L ∧ Nonempty (Homotopy (r ≫ i) (𝟙 _))

/-- A simultaneous further shrinking for all terms, applicable in particular
to the reduced complex at the kernel of ψ. -/
def freeTerms : Prop :=
  ∀ {A : Type u} [CommRing A] (K : Cochain A), BoundedFiniteProjective K →
    ∀ p : PrimeSpectrum A, ∃ d : A, d ∉ p.asIdeal ∧
      ∀ i, Module.Free (Localization.Away d) (LocalizedModule.Away d (K.X i))

def concentrated {A : Type u} [CommRing A] (K : Cochain A) (r : ℕ) (p : PrimeSpectrum A) :=
  fiberDimension K 0 p = r ∧ ∀ i : ℤ, i ≠ 0 → fiberDimension K i p = 0

def locus : Prop :=
  ∀ {A : Type u} [CommRing A] (K : Cochain A), BoundedFiniteProjective K →
    ∀ r, IsOpen {p | concentrated K r p}

/-- Finite projectivity of constant rank on a basic neighbourhood and
the canonical comparison for every further algebra. -/
def sections : Prop :=
  ∀ {A : Type u} [CommRing A] (K : Cochain A), BoundedFiniteProjective K →
    ∀ r p, concentrated K r p → ∃ c : A, c ∉ p.asIdeal ∧
      let B := Localization.Away c
      let L := baseChange (algebraMap A B) K
      Module.Finite B (L.homology 0) ∧ Module.Projective B (L.homology 0) ∧
      (∀ q : PrimeSpectrum B, Module.rankAtStalk (L.homology 0) q = r) ∧
      ∀ {D : Type u} [CommRing D] (g : B →+* D), IsIso (comparison g (L.sc 0))

open AlgebraicGeometry HomologicalComplex

/-- A common affine cover on the source and its inverse image on the face.
The map on cochains is ordinary restriction of sections on each intersection. -/
def faceMap {A : CommRingCat.{u}} {X Y : Scheme.{u}} (p : X ⟶ Spec A)
    (q : Y ⟶ Spec A) (g : Y ⟶ X) (w : g ≫ p = q)
    {k : ℕ} (U : ULift.{u} (Fin k) → X.Opens) (F : X.Modules) :
    (groundCech p U F).obj ⟶
      (groundCech q (pullCover g U) ((Scheme.Modules.pullback g).obj F)).obj :=
  extendMap (cechRestriction (𝟙 A) p q g (by simp [w]) U
    (F := F) (G := (Scheme.Modules.pullback g).obj F)
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F) ≫
    ((ModuleCat.restrictScalarsId A).hom.mapHomologicalComplex (.up ℕ)).app _)
    LinearAlgebraicGroups.Specs.OrderedCechComparison.intEmbedding

def Model {A : CommRingCat.{u}} (C K : Cochain (↑A)) (f : K ⟶ C) :=
  BoundedFiniteProjective K ∧ QuasiIso f ∧
    ∀ {B : CommRingCat.{u}} (φ : A ⟶ B), QuasiIso ((extendComplex φ).map f)

/-- Any affine face inclusion, any common affine cover. The square commutes
up to cochain homotopy after arbitrary tensor, hence on cohomology. -/
def faces : Prop :=
  ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] {X Y : Scheme.{u}}
    (p : X ⟶ Spec A) [IsProper p] (q : Y ⟶ Spec A) [IsProper q]
    (g : Y ⟶ X) [IsAffineHom g] (w : g ≫ p = q)
    {k : ℕ} (U : ULift.{u} (Fin k) → X.Opens), (⨆ j, U j) = ⊤ →
    (∀ j, IsAffineOpen (U j)) → ∀ F : X.Modules,
    let G := (Scheme.Modules.pullback g).obj F
    SchemeFoundations.CoherentModules.IsCoherent F → RelativelyFlat p F →
    SchemeFoundations.CoherentModules.IsCoherent G → RelativelyFlat q G →
    let C := (groundCech p U F).obj
    let D := (groundCech q (pullCover g U) G).obj
    (∃ (K : Cochain (↑A)) (f : K ⟶ C), Model C K f) ∧
    (∃ (L : Cochain (↑A)) (h : L ⟶ D), Model D L h) ∧
    ∀ (K L : Cochain (↑A)) (f : K ⟶ C) (h : L ⟶ D), Model C K f → Model D L h →
      ∃ t : K ⟶ L, Nonempty (Homotopy (t ≫ h) (f ≫ faceMap p q g w U F)) ∧
        ∀ {B : CommRingCat.{u}} (φ : A ⟶ B),
          Nonempty (Homotopy ((extendComplex φ).map t ≫ (extendComplex φ).map h)
            ((extendComplex φ).map f ≫ (extendComplex φ).map (faceMap p q g w U F)))

/-- Under the affine Čech tensor identification on the face, the extended
map is adjoint to pullback of sections along Y_B → Y → X. This identifies
it on all pulled-back generators, including for nonflat B. -/
def faceSections : Prop :=
  ∀ {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (p : X ⟶ Spec A) (q : Y ⟶ Spec A) [IsProper q]
    (g : Y ⟶ X) [IsAffineHom g] (w : g ≫ p = q)
    {k : ℕ} (U : ULift.{u} (Fin k) → X.Opens), (∀ j, IsAffineOpen (U j)) →
    ∀ F : X.Modules,
    let G := (Scheme.Modules.pullback g).obj F
    SchemeFoundations.CoherentModules.IsCoherent G →
    ∀ (φ : A ⟶ B) (T : BaseExtension q φ),
    let b := T.projection
    let H := T.coefficient G
    let α := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F
    let β := (Scheme.Modules.pullbackPushforwardAdjunction b).unit.app G
    let γ := α ≫ (Scheme.Modules.pushforward g).map β ≫
      (Scheme.Modules.pushforwardComp b g).hom.app H
    ∃ e : (extendComplex φ).obj (groundCech q (pullCover g U) G).obj ≅
        (groundCech T.structureMap (T.cover (pullCover g U)) H).obj,
      IsCechTensorComparison φ q T.structureMap b T.cartesian.w (pullCover g U)
        (F := G) (G := H) β e.hom ∧
      IsCechTensorComparison φ p T.structureMap (b ≫ g)
        (by rw [Category.assoc,w]; exact T.cartesian.w) U (F := F) (G := H) γ
        ((extendComplex φ).map (faceMap p q g w U F) ≫ e.hom)

end Specs.GeoVolumeTwo.ModPerfect
