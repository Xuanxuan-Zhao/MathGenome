import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeFlatLocus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperGeometricConnectedness
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModPerfect
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveRiemannRoch
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EllipticSpread
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Limits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA04

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo GeoVolumeTwo.Approximation GeoVolumeTwo.Elliptic
open Specs.SchemeFoundations.RelativeProjectiveSpace
universe u
noncomputable section
namespace GeoVolumeTwo.EllipticSpread
set_option backward.isDefEq.respectTransparency false

lemma properOfDomination {S : Scheme.{u}} {X Z P : Over S}
    (p : Z ⟶ X) (i : Z ⟶ P) [Surjective p.left] [IsClosedImmersion i.left]
    [IsProper P.hom] [IsSeparated X.hom] [LocallyOfFiniteType X.hom] :
    IsProper X.hom := by
  have : IsProper (p.left ≫ X.hom) := by
    rw [Over.w p, ← Over.w i]
    infer_instance
  have := UniversallyClosed.of_comp_surjective p.left X.hom
  exact IsProper.mk

lemma closedAfterPull {S T : Scheme.{u}} {X Z P : Over S}
    (p : Z ⟶ X) (i : Z ⟶ P) [IsProper p.left] [IsImmersion i.left]
    [IsProper P.hom] (g : T ⟶ S) (h : IsProper (structureMap X g)) :
    IsClosedImmersion ((baseChange g).map i).left := by
  have hp : IsProper ((baseChange g).map p).left :=
    MorphismProperty.of_isPullback (P := @IsProper) (Limits.mapSquare g p).flip inferInstance
  have hi : IsImmersion ((baseChange g).map i).left :=
    MorphismProperty.of_isPullback (P := @IsImmersion) (Limits.mapSquare g i).flip inferInstance
  have hP : IsProper ((baseChange g).obj P).hom :=
    inferInstanceAs (IsProper (pullback.snd P.hom g))
  have hc : IsProper (((baseChange g).map i).left ≫ ((baseChange g).obj P).hom) := by
    rw [Over.w, ← Over.w ((baseChange g).map p)]
    exact inferInstanceAs (IsProper (((baseChange g).map p).left ≫ structureMap X g))
  have : IsProper ((baseChange g).map i).left := IsProper.of_comp _ ((baseChange g).obj P).hom
  exact IsClosedImmersion.of_isPreimmersion _ (Scheme.Hom.isClosedMap _).isClosed_range

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
  (c : Cone D) (hc : IsLimit c)
include hc

theorem eventualProper {j : I} [IsLocallyNoetherian (D.obj j)]
    {X Z P : Over (D.obj j)} (p : Z ⟶ X) (i : Z ⟶ P)
    [IsProper p.left] [Surjective p.left] [IsImmersion i.left]
    [IsProper P.hom] [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (h : IsProper (structureMap X (c.π.app j))) :
    ∃ (k : I) (a : k ⟶ j), IsProper (structureMap X (D.map a)) := by
  have : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  have hZ : QuasiCompact Z.hom := by rw [← Over.w p]; infer_instance
  have hi : QuasiCompact i.left := by
    have : QuasiCompact (i.left ≫ P.hom) := by rw [Over.w]; exact hZ
    exact QuasiCompact.of_comp i.left P.hom
  obtain ⟨k,a,ha⟩ := Limits.eventualProperty @IsClosedImmersion Limits.closedSpread D c hc i
    ⟨inferInstance, inferInstance, inferInstance⟩ ⟨hi, inferInstance, inferInstance⟩
    (closedAfterPull p i _ h)
  have : Surjective ((baseChange (D.map a)).map p).left :=
    MorphismProperty.of_isPullback (P := @Surjective) (Limits.mapSquare _ p).flip inferInstance
  have : IsProper ((baseChange (D.map a)).obj P).hom :=
    inferInstanceAs (IsProper (pullback.snd P.hom _))
  have : IsSeparated ((baseChange (D.map a)).obj X).hom :=
    inferInstanceAs (IsSeparated (pullback.snd X.hom _))
  have : LocallyOfFiniteType ((baseChange (D.map a)).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom _))
  exact ⟨k,a,properOfDomination ((baseChange (D.map a)).map p) ((baseChange (D.map a)).map i)⟩

theorem properStage {j : I} [IsLocallyNoetherian (D.obj j)] [IsAffine (D.obj j)]
    (X : Over (D.obj j)) [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (h : IsProper (structureMap X (c.π.app j))) :
    ∃ (k : I) (a : k ⟶ j), IsProper (structureMap X (D.map a)) := by
  let e := (D.obj j).isoSpec
  obtain ⟨Z,p,n,i,hp,hs,hi,w,_⟩ := ETAA04.domination _ (X.hom ≫ e.hom)
    inferInstance inferInstance inferInstance
  let Q := projectiveSpace (Spec Γ(D.obj j, ⊤)) n
  have : IsProper Q.hom := SchemeFoundations.ProperProjectiveSpace.isProper _ n
  let P := Over.mk (Q.hom ≫ e.inv)
  have : IsProper P.hom := inferInstanceAs (IsProper (Q.hom ≫ e.inv))
  let Y := Over.mk (p ≫ X.hom)
  let q : Y ⟶ X := Over.homMk p rfl
  let l : Y ⟶ P := Over.homMk i (by
    change i ≫ Q.hom ≫ e.inv = p ≫ X.hom
    rw [← Category.assoc, show i ≫ Q.hom = _ from w]
    simp)
  have : IsProper q.left := hp
  have : Surjective q.left := hs
  have : IsImmersion l.left := hi
  exact eventualProper D c hc q l h

omit hc in
lemma sepIff {S T : Scheme.{u}} (X : Over S) (g : T ⟶ S) :
    let Y := Over.mk (pullback.fst X.hom X.hom ≫ X.hom)
    let d : X ⟶ Y := Over.homMk (pullback.diagonal X.hom) (by simp [Y])
    IsSeparated (structureMap X g) ↔ IsClosedImmersion ((baseChange g).map d).left := by
  intro Y d
  let a : Y ⟶ X := Over.homMk (pullback.fst X.hom X.hom) rfl
  let b : Y ⟶ X := Over.homMk (pullback.snd X.hom X.hom) pullback.condition.symm
  let f : X ⟶ Over.mk (𝟙 S) := Over.homMk X.hom (Category.comp_id _)
  let F := baseChange g
  have sq := Limits.mapPullback g (f := a) (g := b) (a := f) (b := f)
    (IsPullback.of_hasPullback X.hom X.hom)
  have : IsIso (F.obj (Over.mk (𝟙 S))).hom :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 S) g))
  have sq' : IsPullback (F.map a).left (F.map b).left (structureMap X g) (structureMap X g) := by
    have t := sq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (asIso (F.obj (Over.mk (𝟙 S))).hom) (fst' := (F.map a).left) (snd' := (F.map b).left)
      (f' := (F.obj X).hom) (g' := (F.obj X).hom) (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl) (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
      (by rw [Iso.refl_hom, Category.id_comp]; exact Over.w (F.map f))
      (by rw [Iso.refl_hom, Category.id_comp]; exact Over.w (F.map f))
    exact t
  have da : d ≫ a = 𝟙 X := Over.OverMorphism.ext (pullback.diagonal_fst _)
  have db : d ≫ b = 𝟙 X := Over.OverMorphism.ext (pullback.diagonal_snd _)
  have e : (F.map d).left ≫ sq'.isoPullback.hom = pullback.diagonal (structureMap X g) := by
    apply pullback.hom_ext
    · rw [Category.assoc, sq'.isoPullback_hom_fst, pullback.diagonal_fst]
      exact congrArg Over.Hom.left (by rw [← F.map_comp, da, F.map_id] :
        F.map d ≫ F.map a = 𝟙 _)
    · rw [Category.assoc, sq'.isoPullback_hom_snd, pullback.diagonal_snd]
      exact congrArg Over.Hom.left (by rw [← F.map_comp, db, F.map_id] :
        F.map d ≫ F.map b = 𝟙 _)
  rw [isSeparated_iff, ← e, MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion]

theorem separatedStage {j : I} [IsLocallyNoetherian (D.obj j)]
    (X : Over (D.obj j)) (hx : FP X.hom) (h : IsSeparated (structureMap X (c.π.app j))) :
    ∃ (k : I) (a : k ⟶ j), IsSeparated (structureMap X (D.map a)) := by
  obtain ⟨_,_,_⟩ := hx
  let Y := Over.mk (pullback.fst X.hom X.hom ≫ X.hom)
  let d : X ⟶ Y := Over.homMk (pullback.diagonal X.hom) (by simp [Y])
  have hy : FP Y.hom := by
    change FP (pullback.fst X.hom X.hom ≫ X.hom)
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hd : FP d.left := by
    change FP (pullback.diagonal X.hom)
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨k,a,ha⟩ := Limits.eventualProperty @IsClosedImmersion Limits.closedSpread D c hc d
    hy hd ((sepIff X _).mp h)
  exact ⟨k,a,(sepIff X _).mpr ha⟩

variable [∀ j, IsAffine (D.obj j)]

omit [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)] [∀ j, CompactSpace (D.obj j)]
  [∀ j, QuasiSeparatedSpace (D.obj j)] in
theorem smoothStage {j : I} (X : Over (D.obj j)) (hx : FP X.hom)
    (h : Smooth (structureMap X (c.π.app j))) :
    ∃ (k : I) (a : k ⟶ j), Smooth (structureMap X (D.map a)) := by
  let E := Over.forget j ⋙ D
  let d := c.whisker (Over.forget j)
  have hd : IsLimit d := (Functor.Initial.isLimitWhiskerEquiv (Over.forget j) c).symm hc
  have (i : Over j) : IsAffine (E.obj i) := inferInstanceAs (IsAffine (D.obj i.left))
  let t : E ⟶ (Functor.const _).obj (D.obj j) :=
    { app := fun i ↦ D.map i.hom
      naturality := by intro i k f; simp [E, ← D.map_comp] }
  obtain ⟨i,hi⟩ := Limits.propertyOverDiagram @Smooth E d hd X hx t (c.π.app j)
    (fun i ↦ c.w i.hom) (Limits.spreadOfSource _ Limits.smoothAffineSpread) h
  exact ⟨i.left,i.hom,hi⟩

omit [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)] [∀ j, CompactSpace (D.obj j)]
  [∀ j, QuasiSeparatedSpace (D.obj j)] in
theorem sectionStage {j : I} (X : Over (D.obj j)) [LocallyOfFinitePresentation X.hom]
    (s : c.pt ⟶ X.left) (hs : s ≫ X.hom = c.π.app j) :
    ∃ (k : I) (a : k ⟶ j) (r : D.obj k ⟶ X.left),
      r ≫ X.hom = D.map a ∧ c.π.app k ≫ r = s := by
  let E := Over.forget j ⋙ D
  let d := c.whisker (Over.forget j)
  have hd : IsLimit d := (Functor.Initial.isLimitWhiskerEquiv (Over.forget j) c).symm hc
  have (i : Over j) : IsAffine (E.obj i) := inferInstanceAs (IsAffine (D.obj i.left))
  let t : E ⟶ (Functor.const _).obj (D.obj j) :=
    { app := fun i ↦ D.map i.hom
      naturality := by intro i k f; simp [E, ← D.map_comp] }
  obtain ⟨i,r,hr,w⟩ := Limits.maps E d hd t X.hom s (by
    ext i
    exact (c.w i.hom).trans hs.symm)
  exact ⟨i.left,i.hom,r,w,hr⟩

variable [∀ j, IsLocallyNoetherian (D.obj j)]

open Specs.SchemeFoundations.SmoothDimensionStrata
open SchemeFoundations.SmoothDimensionStrata (strata rankOpenImmersion rankOfRelativeDimension)
open private smoothOfConstantRank from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata

omit hc in
lemma rankPull {S T X Y : Scheme.{u}} {f : X ⟶ S} {q : Y ⟶ T} {g : T ⟶ S} {p : Y ⟶ X}
    (sq : IsPullback p q f g) [Smooth f] [Smooth q] (y : Y) :
    dimensionRank q y = dimensionRank f (p y) := by
  let n := dimensionRank f (p y)
  let U := dimensionStratum f n
  have hy : p y ∈ U := by
    change p y ∈ (dimensionStratum f n : Set X)
    rw [(strata f n).1]
    exact rfl
  have h : y ∈ Set.range (pullback.snd U.ι p) := by
    rw [IsOpenImmersion.range_pullbackSnd, Scheme.Opens.opensRange_ι]
    exact hy
  obtain ⟨z,hz⟩ := h
  have ht := (IsPullback.of_hasPullback U.ι p).paste_vert sq
  have : SmoothOfRelativeDimension n (pullback.snd U.ι p ≫ q) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) ht (strata f n).2.2
  refine (congrArg (dimensionRank q) hz.symm).trans ?_
  exact (rankOpenImmersion (pullback.snd U.ι p) q z).symm.trans
    (rankOfRelativeDimension _ n z)

omit [∀ j, QuasiSeparatedSpace (D.obj j)] [∀ j, IsAffine (D.obj j)]
  [∀ j, IsLocallyNoetherian (D.obj j)] in
theorem dimensionStage {j : I} (X : Over (D.obj j)) [Smooth X.hom] [QuasiCompact X.hom]
    (h : IsSmoothRelativeCurve (structureMap X (c.π.app j))) :
    ∃ (k : I) (a : k ⟶ j), IsSmoothRelativeCurve (structureMap X (D.map a)) := by
  let U := dimensionStratum X.hom 1
  have range : projection X (c.π.app j) ⁻¹ᵁ U = ⊤ := by
    apply top_le_iff.mp
    intro y _
    change pullback.fst X.hom (c.π.app j) y ∈ (dimensionStratum X.hom 1 : Set X.left)
    rw [(strata X.hom 1).1]
    have : SmoothOfRelativeDimension 1 (pullback.snd X.hom (c.π.app j)) := h
    exact (rankPull (IsPullback.of_hasPullback X.hom (c.π.app j)) y).symm.trans
      (rankOfRelativeDimension _ 1 y)
  let l : Over j := Over.mk (𝟙 j)
  obtain ⟨k,a,ha⟩ := exists_map_eq_top (Limits.stages D X) (Limits.stageCone D c X)
    (Limits.stageLimit D c X hc) (i := l) (pullback.fst X.hom (D.map l.hom) ⁻¹ᵁ U) (by
      rw [← Scheme.Hom.comp_preimage, Limits.stageCone_π_app, pullback.lift_fst]
      exact range)
  rw [← Scheme.Hom.comp_preimage, Limits.stages_map, pullback.lift_fst] at ha
  refine ⟨k.left,k.hom,?_⟩
  change SmoothOfRelativeDimension 1 (pullback.snd X.hom (D.map k.hom))
  apply smoothOfConstantRank
  intro y
  refine (rankPull (IsPullback.of_hasPullback X.hom (D.map k.hom)) y).trans ?_
  have hy : y ∈ pullback.fst X.hom (D.map k.hom) ⁻¹ᵁ U := by rw [ha]; trivial
  change pullback.fst X.hom (D.map k.hom) y ∈ (dimensionStratum X.hom 1 : Set X.left) at hy
  rw [(strata X.hom 1).1] at hy
  exact hy

theorem smoothProperModel (F : Family c.pt) :
    ∃ (j : I) (Y : Over (D.obj j)), IsSmoothRelativeCurve Y.hom ∧ IsProper Y.hom ∧
      Nonempty ((baseChange (c.π.app j)).obj Y ≅ Over.mk F.π) := by
  have sm : Smooth F.π := by
    have : SmoothOfRelativeDimension 1 F.π := F.smooth
    exact SmoothOfRelativeDimension.smooth 1 F.π
  have pr := F.proper
  obtain ⟨i,X,hx,⟨e⟩⟩ := Limits.objects D c hc (Over.mk F.π)
    ⟨inferInstanceAs (QuasiCompact F.π), inferInstanceAs (QuasiSeparated F.π),
      inferInstanceAs (LocallyOfFinitePresentation F.π)⟩
  obtain ⟨j,a,hj⟩ := separatedStage D c hc X hx
    (Limits.propertyIso @IsSeparated e (inferInstanceAs (IsSeparated F.π)))
  let Y := (baseChange (D.map a)).obj X
  have hy : FP Y.hom := Limits.fp_baseChange hx _
  have : IsSeparated Y.hom := hj
  have := hy.1
  have := hy.2.2
  let ej := Limits.refineModel D c a X ≪≫ e
  obtain ⟨k,b,hk⟩ := properStage D c hc Y (Limits.propertyIso @IsProper ej pr)
  let Z := (baseChange (D.map b)).obj Y
  have hz : FP Z.hom := Limits.fp_baseChange hy _
  let ek := Limits.refineModel D c b Y ≪≫ ej
  obtain ⟨l,d,hl⟩ := smoothStage D c hc Z hz (Limits.propertyIso @Smooth ek sm)
  let W := (baseChange (D.map d)).obj Z
  have : Smooth W.hom := hl
  have hw : IsProper W.hom := Limits.propertyBase @IsProper (X := Z) (D.map d) hk
  let el := Limits.refineModel D c d Z ≪≫ ek
  obtain ⟨m,u,hu⟩ := dimensionStage D c hc W
    (Limits.propertyIso (@SmoothOfRelativeDimension 1) el F.smooth)
  exact ⟨m, _, hu, Limits.propertyBase @IsProper (X := W) (D.map u) hw,
    ⟨Limits.refineModel D c u W ≪≫ el⟩⟩

theorem pointedModel (F : Family c.pt) :
    ∃ (j : I) (Y : Over (D.obj j)) (r : D.obj j ⟶ Y.left) (p : F.E ⟶ Y.left),
      IsSmoothRelativeCurve Y.hom ∧ IsProper Y.hom ∧ r ≫ Y.hom = 𝟙 _ ∧
      IsPullback p F.π Y.hom (c.π.app j) ∧ F.origin ≫ p = c.π.app j ≫ r := by
  obtain ⟨j,X,sm,pr,⟨e⟩⟩ := smoothProperModel D c hc F
  have : Smooth X.hom := @SmoothOfRelativeDimension.smooth 1 _ _ X.hom sm
  let q := e.inv.left ≫ projection X (c.π.app j)
  have sq : IsPullback q F.π X.hom (c.π.app j) := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ ((Over.forget _).mapIso e.symm) rfl (Over.w e.inv)
    unfold q projection
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun m => m ≫ c.π.app j) (Over.w e.inv)
  obtain ⟨k,a,r,w,hr⟩ := sectionStage D c hc X (F.origin ≫ q)
    (by rw [Category.assoc,sq.w,← Category.assoc,F.section_eq,Category.id_comp])
  let t := IsPullback.of_hasPullback X.hom (D.map a)
  have outer : IsPullback q F.π X.hom (c.π.app k ≫ D.map a) := by rw [c.w]; exact sq
  let u := pullback.lift r (𝟙 _) (w.trans (Category.id_comp _).symm)
  refine ⟨k,(baseChange (D.map a)).obj X,u,_,Limits.propertyBase (@SmoothOfRelativeDimension 1) _ sm,
    Limits.propertyBase @IsProper _ pr,pullback.lift_snd _ _ _,outer.of_right' t,?_⟩
  apply pullback.hom_ext
  · simp only [Category.assoc, IsPullback.lift_fst, u, pullback.lift_fst, hr]
  · rw [Category.assoc, t.lift_snd, Category.assoc, show u ≫ pullback.snd _ _ = 𝟙 _ from pullback.lift_snd _ _ _,
      ← Category.assoc, F.section_eq, Category.id_comp, Category.comp_id]

omit hc
open scoped Classical
variable (R : Type u) [CommRing R] [Algebra BaseRing.{u} R]

abbrev stageRing (s : Finset R) := Algebra.adjoin BaseRing.{u} (s : Set R)

def ringDiagram : Finset R ⥤ CommRingCat.{u} where
  obj s := CommRingCat.of (stageRing R s)
  map {s t} f := CommRingCat.ofHom (Subalgebra.inclusion
    (show stageRing R s ≤ stageRing R t from Algebra.adjoin_mono (Finset.coe_subset.mpr
      (leOfHom f)))).toRingHom
  map_id _ := rfl
  map_comp _ _ := rfl

def ringCone : Cocone (ringDiagram R) where
  pt := CommRingCat.of R
  ι.app s := CommRingCat.ofHom (stageRing R s).val.toRingHom
  ι.naturality _ _ _ := rfl

def ringColimit : IsColimit (ringCone R) := by
  have := reflectsColimit_of_reflectsIsomorphisms (ringDiagram R) (forget CommRingCat)
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    refine ⟨{x}, (⟨x, Algebra.subset_adjoin (by simp)⟩ : stageRing R {x}), rfl⟩
  · intro s x y h
    have e : x = y := Subtype.ext h
    exact ⟨s, 𝟙 _, by rw [e]⟩

lemma stageNoeth (s : Finset R) : IsNoetherianRing (stageRing R s) := by
  have h : IsNoetherianRing (ULift.{u} ℤ) :=
    isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsNoetherianRing BaseRing.{u} :=
    IsLocalization.isNoetherianRing (Submonoid.powers (6 : ULift.{u} ℤ)) BaseRing h
  exact isNoetherianRing_of_fg ⟨s,rfl⟩

theorem noetherianPointedModel (B : Scheme.{u}) [IsAffine B] (b : B ⟶ base) (F : Family B) :
    ∃ (A : CommRingCat.{u}) (_ : IsNoetherianRing A)
      (s : Spec A ⟶ base) (g : B ⟶ Spec A) (Y : Over (Spec A)) (r : Spec A ⟶ Y.left) (p : F.E ⟶ Y.left),
      g ≫ s = b ∧ IsSmoothRelativeCurve Y.hom ∧ IsProper Y.hom ∧ r ≫ Y.hom = 𝟙 _ ∧
      IsPullback p F.π Y.hom g ∧ F.origin ≫ p = g ≫ r := by
  let A := Γ(B, ⊤)
  let : Algebra BaseRing.{u} A := (functions B (CommRingCat.of BaseRing) b).hom.toAlgebra
  let E := (ringDiagram A).op ⋙ Scheme.Spec
  let d : Cone E := Scheme.Spec.mapCone (ringCone A).op
  obtain ⟨hd⟩ := Limits.ringLimit (ringDiagram A) (ringCone A) (ringColimit A)
  let t : Cone E := { pt := B, π :=
    { app := fun i => B.isoSpec.hom ≫ d.π.app i
      naturality := by intros; simp } }
  have ht : IsLimit t := IsLimit.ofIsoLimit (r := d) hd
    (Cone.ext B.isoSpec.symm (by intro i; change _ = B.isoSpec.inv ≫ B.isoSpec.hom ≫ _; simp))
  have (j : (Finset A)ᵒᵖ) : IsAffine (E.obj j) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (stageRing A j.unop))))
  have hn (j : (Finset A)ᵒᵖ) : AlgebraicGeometry.IsNoetherian (E.obj j) := by
    have := stageNoeth A j.unop
    exact inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of (stageRing A j.unop))))
  have (j : (Finset A)ᵒᵖ) : IsLocallyNoetherian (E.obj j) := (hn j).toIsLocallyNoetherian
  obtain ⟨j,Y,r,p,hsm,hpr,w,sq,e⟩ := pointedModel E t ht F
  let s : E.obj j ⟶ base := Spec.map (CommRingCat.ofHom (algebraMap BaseRing (stageRing A j.unop)))
  exact ⟨CommRingCat.of (stageRing A j.unop),stageNoeth A j.unop,s,t.π.app j,Y,r,p,base_unique _ _,hsm,hpr,w,sq,e⟩


open SchemeFoundations.PerfectComplex (Cochain BoundedFiniteProjective fiberDimension)
open private GeoVolumeTwo.ModPerfect.dim_out from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModPerfect
open Filter
open scoped Topology

def good {A : Type u} [CommRing A] (K : Cochain A) (x : PrimeSpectrum A) : Prop :=
  fiberDimension K 0 x ≤ 1 ∧ fiberDimension K 0 x = fiberDimension K 1 x ∧
  ∀ i : ℤ, i ≠ 0 → i ≠ 1 → fiberDimension K i x = 0

lemma twoTerms {A : Type u} [CommRing A] (K : Cochain A) (p : PrimeSpectrum A)
    (h : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → fiberDimension K i p = 0) :
    (∑ᶠ i : ℤ, (-1 : ℤ)^i.natAbs * (fiberDimension K i p : ℤ)) =
    (fiberDimension K 0 p : ℤ) - fiberDimension K 1 p := by
  rw [finsum_eq_sum_of_support_subset _ (s := ({0,1} : Finset ℤ)) (by
    intro i hi
    by_contra hn
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact hi (by simp [h i hn.1 hn.2]))]
  simp [sub_eq_add_neg]

lemma goodOpen {A : Type u} [CommRing A] (K : Cochain A) (hK : BoundedFiniteProjective K) :
    IsOpen {x | good K x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change good K x at hx
  obtain ⟨a,b,hb⟩ := hK.1
  have ev : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.Icc a b, i ≠ 0 → i ≠ 1 → fiberDimension K i y = 0 := by
    rw [eventually_all_finset]
    intro i _
    by_cases h : i = 0 ∨ i = 1
    · exact Eventually.of_forall fun _ h₀ h₁ => (h.elim h₀ h₁).elim
    obtain ⟨h₀,h₁⟩ := not_or.mp h
    filter_upwards [ModPerfect.upper K hK i x 1 (by dsimp only; rw [hx.2.2 i h₀ h₁]; decide)] with y hy
    exact fun _ _ => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy)
  filter_upwards [ev,(ModPerfect.euler K hK).eventually_eq x,ModPerfect.upper K hK 0 x 2
    (Nat.lt_succ_of_le hx.1)] with y hy he hu
  have ht (i : ℤ) (h₀ : i ≠ 0) (h₁ : i ≠ 1) : fiberDimension K i y = 0 := by
    by_cases hi : i ∈ Finset.Icc a b
    · exact hy i hi h₀ h₁
    simp only [Finset.mem_Icc] at hi
    exact GeoVolumeTwo.ModPerfect.dim_out K i (hb i (by omega)) y
  have eq := (twoTerms K y ht).symm.trans (he.trans (twoTerms K x hx.2.2))
  rw [hx.2.1,sub_self] at eq
  exact ⟨Nat.le_of_lt_succ hu, Int.ofNat_inj.mp (sub_eq_zero.mp eq), ht⟩


open SchemeFoundations.LineBundleSpecs (unit)
open Specs.SchemeFoundations.SmoothProjectiveDuality (HSheaf)
open Specs.SchemeFoundations.TraceDualityForLineBundles (globalSectionsIso)
open private SchemeFoundations.CurveRiemannRoch.normalCurve
  SchemeFoundations.CurveRiemannRoch.higherCohomologyZero
  SchemeFoundations.CurveRiemannRoch.scalarGlobalSections
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveRiemannRoch
open private SchemeFoundations.ProperGeometricConnectedness.indicator
  SchemeFoundations.ProperGeometricConnectedness.indicator_idempotent
  SchemeFoundations.ProperGeometricConnectedness.indicator_eq_empty_or_univ
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperGeometricConnectedness
open private SchemeFoundations.RelativeFlatLocus.unit_flatAt_iff
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeFlatLocus
open private SchemeFoundations.CoherentBaseChange.cohomologyIsoOfTensor
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentBaseChange
open private SchemeFoundations.PerfectComplex.comparison_of_flat
  SchemeFoundations.PerfectComplex.finrank_extend_algebraMap
  SchemeFoundations.PerfectComplex.finite_homology
  SchemeFoundations.PerfectComplex.boundedFiniteProjective_baseChange
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PerfectComplexFiberDimensions

section
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k))

lemma integralDim [ConnectedSpace X] [IsProper p] [SmoothOfRelativeDimension 1 p] :
    IsIntegral X ∧ topologicalKrullDim X = 1 := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  let x := Classical.arbitrary X
  obtain ⟨U,hU,cl,hi,hd⟩ := (SchemeFoundations.SmoothDimensionStrata.integralComponents p).2 _
    (irreducibleComponent_mem_irreducibleComponents x)
  have e : U = ⊤ := TopologicalSpace.Opens.ext
    (hU.trans (cl.eq_univ ⟨x,mem_irreducibleComponent⟩))
  have hd' := hd x mem_irreducibleComponent
  rw [rankOfRelativeDimension p 1 x] at hd'
  subst U
  exact ⟨IsIntegral.of_isIso X.topIso.hom,
    (IsHomeomorph.topologicalKrullDim_eq _ X.topIso.hom.homeomorph.isHomeomorph).symm.trans hd'⟩
end

section
open SchemeFoundations.ProperGeometricConnectedness
variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))

lemma gammaNontrivial (Y : Scheme.{u}) [Nonempty Y] : Nontrivial Γ(Y, ⊤) :=
  (Y.presheaf.Γgerm (Classical.arbitrary Y)).hom.domain_nontrivial

lemma connectedOfOne [Nonempty X] (h : Module.finrank k (HSheaf p (unit X) 0) = 1) :
    ConnectedSpace X := by
  have := gammaNontrivial X
  let E := globalSectionsIso p
  let M := (SchemeFoundations.DerivedSchemeSections.baseScalars p ⊤).obj
    ((SchemeFoundations.DerivedSchemeSections.sections (⊤ : X.Opens)).obj (unit X))
  have hm : Module.finrank k M = 1 := E.toLinearEquiv.finrank_eq.symm.trans h
  let a : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ ⊤ le_top).hom
  have ha : Function.Surjective a := by
    intro v
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) (V := M)
      (1 : Γ(X, ⊤)) (one_ne_zero (α := Γ(X, ⊤)))).mp hm v
    change a c * 1 = v at hc
    exact ⟨c,(mul_one _).symm.trans hc⟩
  have : PreconnectedSpace X := by
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    apply SchemeFoundations.ProperGeometricConnectedness.indicator_eq_empty_or_univ X hs
    obtain ⟨c,hc⟩ := ha (SchemeFoundations.ProperGeometricConnectedness.indicator X hs)
    have h' : IsIdempotentElem c := a.injective (by
      rw [map_mul,hc]; exact SchemeFoundations.ProperGeometricConnectedness.indicator_idempotent X hs)
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp h' with e|e
    · left; rw [← hc,e,map_zero]
    · right; rw [← hc,e,map_one]
  exact ⟨inferInstance⟩

lemma hzeroPositive [Nonempty X] [Module.Finite k (HSheaf p (unit X) 0)] :
    0 < Module.finrank k (HSheaf p (unit X) 0) := by
  have := gammaNontrivial X
  have : Nontrivial (HSheaf p (unit X) 0) :=
    (globalSectionsIso p).toLinearEquiv.symm.injective.nontrivial
      (α := Γ(X, ⊤))
  exact Module.finrank_pos
end

open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open SchemeFoundations.PerfectComplex (extend comparison)
local notation "bc" => SchemeFoundations.PerfectComplex.baseChange
lemma fieldRank {k L : Type u} [Field k] [Field L] (f : k →+* L) (K : Cochain k)
    (i : ℤ) :
    Module.finrank L ((bc f K).homology i) = Module.finrank k (K.homology i) := by
  let := f.toAlgebra
  have hf : f.Flat := by exact (inferInstance : Module.Flat k L)
  have := SchemeFoundations.PerfectComplex.comparison_of_flat f hf (K.sc i)
  exact (asIso (comparison f (K.sc i))).toLinearEquiv.finrank_eq.symm.trans
    ((SchemeFoundations.PerfectComplex.finrank_extend_algebraMap (A := k) (B := L)
      (K.homology i)).trans Module.finrank_baseChange)

section
variable {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)

lemma residueFactor {k : Type u} [Field k] (g : Spec (CommRingCat.of k) ⟶ Spec A) :
    let x : PrimeSpectrum A := g (⊥ : PrimeSpectrum k)
    let r := CommRingCat.ofHom (algebraMap A x.asIdeal.ResidueField)
    ∃ f : CommRingCat.of x.asIdeal.ResidueField ⟶ CommRingCat.of k,
      Spec.map (r ≫ f) = g := by
  intro x r
  let a := Spec.preimage g
  have he : x.asIdeal = RingHom.ker a.hom := by
    have : x = Spec.map a (⊥ : PrimeSpectrum k) := by rw [Spec.map_preimage]
    rw [this]
    rfl
  have h : x.asIdeal.primeCompl ≤ Submonoid.comap a.hom (IsUnit.submonoid k) := by
    intro z hz
    change IsUnit (a.hom z)
    exact isUnit_iff_ne_zero.mpr (fun e => hz (he.symm ▸ (show z ∈ RingHom.ker a.hom from e)))
  let f := Ideal.ResidueField.lift x.asIdeal a.hom he.le h
  refine ⟨CommRingCat.ofHom f, ?_⟩
  have eq : r ≫ CommRingCat.ofHom f = a :=
    CommRingCat.hom_ext (RingHom.ext fun z => Ideal.ResidueField.lift_algebraMap x.asIdeal a.hom he.le h z)
  rw [eq]; exact Spec.map_preimage g

def Computes (K : Cochain (↑A)) : Prop :=
  ∀ {k : Type u} [Field k] {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)}
    {g : Spec (CommRingCat.of k) ⟶ Spec A} {a : Y ⟶ X}, IsPullback a q p g →
    ∀ n : ℕ, Module.Finite k (HSheaf q (unit Y) n) ∧
      fiberDimension K n (g (⊥ : PrimeSpectrum k)) = Module.finrank k (HSheaf q (unit Y) n)

theorem structureModel [IsNoetherianRing A] [IsProper p] [Flat p] :
    ∃ K : Cochain (↑A), BoundedFiniteProjective K ∧
      (∀ i : ℤ, i < 0 → IsZero (K.X i)) ∧ Computes p K := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have hf : RelativelyFlat p (unit X) := fun x =>
    (SchemeFoundations.RelativeFlatLocus.unit_flatAt_iff p x).mpr (Flat.stalkMap p x)
  obtain ⟨m,U,_,_,K,l,hb,hp,_,hl,_,s,c,_⟩ :=
    SchemeFoundations.ProperPerfectCohomologyModel.perfectCohomologyModel p (unit X)
      (SchemeFoundations.CoherentModules.coherent_structure_sheaf X) hf
  have hK : BoundedFiniteProjective K := ⟨⟨0,m,hb⟩,hp⟩
  refine ⟨K,hK,fun i hi => hb i (.inl hi),?_⟩
  intro k _ Y q g a sq n
  let x : PrimeSpectrum A := g (⊥ : PrimeSpectrum k)
  let r := CommRingCat.ofHom (algebraMap A x.asIdeal.ResidueField)
  obtain ⟨f,he⟩ := residueFactor g
  let T : BaseExtension p (r ≫ f) := ⟨Y,a,q,by rw [he]; exact sq⟩
  let e := SchemeFoundations.CoherentBaseChange.cohomologyIsoOfTensor p (unit X)
    (U := U) (K := K) (f := l) T (s T) (c T) (hl _) n
  let d := e ≪≫ (Specs.SchemeFoundations.DerivedSchemeSections.baseCohomologyValue q ⊤ n).mapIso
    (SchemeFoundations.LineBundles.pullbackUnitIso a)
  constructor
  · let L := bc (r ≫ f).hom K
    have hL := SchemeFoundations.PerfectComplex.boundedFiniteProjective_baseChange (r ≫ f).hom K hK
    have : Module.Finite k (L.sc (n : ℤ)).X₂ := (hL.2 n).1
    have : Module.Finite k (L.homology (n : ℤ)) :=
      SchemeFoundations.PerfectComplex.finite_homology (L.sc (n : ℤ))
    exact Module.Finite.equiv d.toLinearEquiv
  · let e' := (HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso
      ((extendComplexComp r f).symm.app K) ≪≫ d
    exact (fieldRank f.hom (bc r.hom K) n).symm.trans e'.toLinearEquiv.finrank_eq
end

open private SchemeFoundations.CoherentModules.coherent_isQuasicoherent
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

section
variable {A : CommRingCat.{u}} {X : Scheme.{u}} {p : X ⟶ Spec A}
    {K : Cochain (↑A)} {k : Type u} [Field k] {Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} {g : Spec (CommRingCat.of k) ⟶ Spec A} {a : Y ⟶ X}

lemma geometricOfGood (hc : Computes p K) (sq : IsPullback a q p g)
    (hg : good K (g (⊥ : PrimeSpectrum k))) [Nonempty Y] :
    ConnectedSpace Y ∧ genus q = 1 := by
  obtain ⟨h₀,e₀⟩ := hc sq 0
  have h : Module.finrank k (HSheaf q (unit Y) 0) = 1 :=
    Nat.le_antisymm (e₀ ▸ hg.1) (hzeroPositive q)
  refine ⟨connectedOfOne q h,?_⟩
  exact (hc sq 1).2.symm.trans (hg.2.1.symm.trans (e₀.trans h))

lemma goodOfGeometric [IsAlgClosed k] [IsProper q] [SmoothOfRelativeDimension 1 q]
    (hc : Computes p K) (hn : ∀ i : ℤ, i < 0 → IsZero (K.X i))
    (sq : IsPullback a q p g) [ConnectedSpace Y] (hg : genus q = 1) :
    good K (g (⊥ : PrimeSpectrum k)) := by
  obtain ⟨hy,hd⟩ := integralDim q
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨e,_⟩ := SchemeFoundations.CurveRiemannRoch.scalarGlobalSections q
  have h₀ : fiberDimension K 0 (g (⊥ : PrimeSpectrum k)) = 1 :=
    (hc sq 0).2.trans (e.finrank_eq.symm.trans (CommSemiring.finrank_self k))
  refine ⟨h₀.le,h₀.trans ((hc sq 1).2.trans hg).symm,?_⟩
  intro i hi hi'
  by_cases h : i < 0
  · exact GeoVolumeTwo.ModPerfect.dim_out K i (hn i h) _
  lift i to ℕ using le_of_not_gt h
  rw [(hc sq i).2]
  have hq := SchemeFoundations.CoherentModules.coherent_isQuasicoherent
    (SchemeFoundations.CoherentModules.coherent_structure_sheaf Y)
  have hz : IsZero (HSheaf q (unit Y) i) :=
    SchemeFoundations.CurveRiemannRoch.higherCohomologyZero
      (SchemeFoundations.CurveRiemannRoch.normalCurve q hd) (unit Y) hq i (by omega)
  have : Subsingleton (HSheaf q (unit Y) i) := ModuleCat.isZero_iff_subsingleton.mp hz
  exact Module.finrank_zero_of_subsingleton

lemma imageGood {B : Scheme.{u}} (F : Family B) {b : B ⟶ Spec A} {m : F.E ⟶ X}
    (sq : IsPullback m F.π p b) (hc : Computes p K) (hn : ∀ i : ℤ, i < 0 → IsZero (K.X i))
    (x : B) : good K (b x) := by
  let L := AlgebraicClosure (B.residueField x)
  let t : Spec (CommRingCat.of L) ⟶ B :=
    Spec.map (CommRingCat.ofHom (algebraMap (B.residueField x) L)) ≫ B.fromSpecResidueField x
  obtain ⟨h,hg⟩ := F.geometric L t
  have : IsProper F.π := F.proper
  have : SmoothOfRelativeDimension 1 F.π := F.smooth
  have : ConnectedSpace ↥(pullback (C := Scheme) F.π t) := h
  have he := goodOfGeometric (q := pullback.snd F.π t) hc hn ((IsPullback.of_hasPullback F.π t).paste_horiz sq) hg
  have eq : (t ≫ b) (⊥ : PrimeSpectrum L) = b x := by
    apply congrArg (fun y : B => b y)
    exact B.fromSpecResidueField_apply x _
  rw [eq] at he
  exact he
end


set_option maxHeartbeats 600000 in
/-- Restrict to the cohomological open and pull the section back along its inclusion. -/
theorem spread : Specs.GeoVolumeTwo.EllipticSpread.spread.{u} := by
  intro B _ b F
  obtain ⟨A,hA,s,g,Y,r,p,_,sm,pr,w,sq,e⟩ := noetherianPointedModel B b F
  have : SmoothOfRelativeDimension 1 Y.hom := sm
  have : Smooth Y.hom := SmoothOfRelativeDimension.smooth 1 Y.hom
  obtain ⟨K,hK,hn,hc⟩ := structureModel Y.hom
  let V : (Spec A).Opens := ⟨{x | good K x},goodOpen K hK⟩
  have hv : Set.range g ⊆ Set.range V.ι := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨g x,imageGood F sq hc hn x⟩,rfl⟩
  let a := IsOpenImmersion.lift V.ι g hv
  have ha : a ≫ V.ι = g := IsOpenImmersion.lift_fac _ _ _
  let t := IsPullback.of_hasPullback Y.hom V.ι
  let q := pullback.snd Y.hom V.ι
  let z : V.toScheme ⟶ pullback Y.hom V.ι := pullback.lift (V.ι ≫ r) (𝟙 V.toScheme) (by simp [w])
  have hz : z ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have geo : ∀ (L : Type u) [Field L] [IsAlgClosed L] (d : Spec (CommRingCat.of L) ⟶ V.toScheme),
      ConnectedSpace ((baseChange d).obj (Over.mk q)).left ∧
      genus (structureMap (Over.mk q) d) = 1 := by
    intro L _ _ d
    have : Nonempty ↥(pullback (C := Scheme) q d) :=
      ⟨(pullback.lift (d ≫ z) (𝟙 _) (by simp [hz]) : Spec (CommRingCat.of L) ⟶ pullback q d)
        (⊥ : PrimeSpectrum L)⟩
    exact geometricOfGood (q := pullback.snd q d) hc ((IsPullback.of_hasPullback q d).paste_horiz t)
      (d (⊥ : PrimeSpectrum L)).property
  let G : Family V.toScheme :=
    ⟨_,q,inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd Y.hom V.ι)),
      inferInstanceAs (IsProper (pullback.snd Y.hom V.ι)),geo,z,hz⟩
  have outer : IsPullback p F.π Y.hom (a ≫ V.ι) := by rw [ha]; exact sq
  have hV : AlgebraicGeometry.IsNoetherian V.toScheme := by
    have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp
      (TopologicalSpace.NoetherianSpace.isCompact (V : Set (Spec A)))
    exact AlgebraicGeometry.IsNoetherian.mk
  refine ⟨V.toScheme,hV,V.ι ≫ s,a,G,_,base_unique _ _,outer.of_right' t,?_⟩
  change F.origin ≫ t.lift p (F.π ≫ a) _ = a ≫ z
  apply pullback.hom_ext
  · rw [Category.assoc,t.lift_fst,Category.assoc,
      show z ≫ pullback.fst _ _ = V.ι ≫ r from pullback.lift_fst _ _ _,
      ← Category.assoc,ha,e]
  · rw [Category.assoc,t.lift_snd,Category.assoc,
      show z ≫ pullback.snd _ _ = 𝟙 _ from hz,
      ← Category.assoc,F.section_eq,Category.id_comp,Category.comp_id]

end GeoVolumeTwo.EllipticSpread
