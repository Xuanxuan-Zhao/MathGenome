import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CubeLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CubeGlue
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProperConstants
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Cube
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits (pullback)
open SchemeFoundations.LineBundleSpecs (unit)
open GeoVolumeTwo.StructureKunneth
universe u
noncomputable section
namespace GeoVolumeTwo.Cube
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]

lemma point_factor {T : Scheme.{u}} (p : T ⟶ Spec (CommRingCat.of k))
    (t : Spec (CommRingCat.of k) ⟶ T) (ht : t ≫ p = 𝟙 _) :
    let b := t (IsLocalRing.closedPoint k)
    T.fromSpecResidueField b ≫ p ≫ t = T.fromSpecResidueField b := by
  intro b
  let d : T.residueField b ⟶ CommRingCat.of k :=
    T.descResidueField (Scheme.stalkClosedPointTo t)
  have hd : Spec.map d ≫ T.fromSpecResidueField b = t :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k T t
  suffices h : (T.fromSpecResidueField b ≫ p) ≫ Spec.map d = 𝟙 _ by
    rw [← hd, ← Category.assoc, ← Category.assoc, h, Category.id_comp]
  obtain ⟨r, hr⟩ := Spec.map_surjective (T.fromSpecResidueField b ≫ p)
  have hrd : r ≫ d = 𝟙 _ := by
    rw [← Spec.map_inj, Spec.map_comp, hr, ← Category.assoc, hd, ht, Spec.map_id]
  have hdr : d ≫ r = 𝟙 _ := by
    ext a
    apply d.hom.injective
    change d.hom (r.hom (d.hom a)) = d.hom a
    exact congrArg (fun z => (CommRingCat.Hom.hom z) (d.hom a)) hrd
  rw [← hr, ← Spec.map_comp, hdr, Spec.map_id]

lemma initial_fiber (Z T : SchemeOverRing k) (t : point k ⟶ T)
    (L : (pair Z T).left.Modules) (ht : TrivialAlong (faceL Z T t).left L) :
    ∃ b : T.left, TrivialAlong ((pullback.snd Z.hom T.hom).fiberι b) L := by
  let b := t.left (IsLocalRing.closedPoint k)
  have hb := point_factor T.hom t.left (Over.w t)
  let p := pullback.snd Z.hom T.hom
  refine ⟨b, ?_⟩
  have he : p.fiberι b ≫ pullback.fst Z.hom T.hom ≫ (faceL Z T t).left = p.fiberι b := by
    apply pullback.hom_ext
    · simp [faceL]
    · simp only [faceL, Over.homMk_left, Category.assoc, pullback.lift_snd]
      rw [pullback.condition_assoc]
      change p.fiberι b ≫ p ≫ T.hom ≫ t.left = p.fiberι b ≫ p
      rw [Scheme.Hom.fiber_fac_assoc, Scheme.Hom.fiber_fac]
      exact congrArg (p.fiberToSpecResidueField b ≫ ·) hb
  simpa only [TrivialAlong, Category.assoc, he] using
    CubeLocal.trivialComp ht (p.fiberι b ≫ pullback.fst Z.hom T.hom)

lemma everywhere {Z T : Scheme.{u}} [ConnectedSpace T] (p : Z ⟶ T) (L : Z.Modules)
    (hc : IsClosed {b : T | TrivialAlong (p.fiberι b) L})
    (hn : ∃ b : T, TrivialAlong (p.fiberι b) L)
    (hl : ∀ b : T, TrivialAlong (p.fiberι b) L →
      ∃ U : T.Opens, b ∈ U ∧ TrivialAlong (p ⁻¹ᵁ U).ι L) :
    ∀ b : T, ∃ U : T.Opens, b ∈ U ∧ TrivialAlong (p ⁻¹ᵁ U).ι L := by
  let S := {b : T | TrivialAlong (p.fiberι b) L}
  have ho : IsOpen S := by
    apply isOpen_iff_forall_mem_open.mpr
    intro b hb
    obtain ⟨U, hu, hU⟩ := hl b hb
    refine ⟨U, ?_, U.isOpen, hu⟩
    intro a ha
    have h : Set.range (p.fiberι a) ⊆ Set.range (p ⁻¹ᵁ U).ι := by
      rw [p.range_fiberι, Scheme.Opens.range_ι]
      intro z hz
      change p z = a at hz
      change p z ∈ U
      rwa [hz]
    have ht := CubeLocal.trivialComp hU (IsOpenImmersion.lift _ _ h)
    rw [IsOpenImmersion.lift_fac] at ht
    exact ht
  have hall := IsClopen.eq_univ (s := S) ⟨hc, ho⟩ hn
  exact fun b => hl b (show b ∈ S by rw [hall]; trivial)

lemma integral_pair (X Y : SchemeOverRing k) [IsProper X.hom] [GeometricallyIntegral X.hom]
    [IsProper Y.hom] [GeometricallyIntegral Y.hom] :
    GeometricallyIntegral (pair X Y).hom := by
  change GeometricallyIntegral (pullback.fst X.hom Y.hom ≫ X.hom)
  constructor
  intro K _ g W a b h
  have sq := h.of_bot' (IsPullback.of_hasPullback X.hom g)
  have : IsIntegral (pullback X.hom g) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd X.hom g)
  suffices ∀ q : W ⟶ pullback X.hom g,
      IsPullback a q (pullback.fst X.hom Y.hom) (pullback.fst X.hom g) → IsIntegral W from this _ sq
  intro q hq
  have : GeometricallyIntegral q :=
    MorphismProperty.of_isPullback hq (P := @GeometricallyIntegral) inferInstance
  have : Flat q := MorphismProperty.of_isPullback hq (P := @Flat) inferInstance
  have : UniversallyOpen q :=
    MorphismProperty.of_isPullback hq (P := @UniversallyOpen) inferInstance
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian q

lemma double_section (X Y T : SchemeOverRing k) (x : point k ⟶ X) (y : point k ⟶ Y)
    (L : (pair (pair X Y) T).left.Modules)
    (hx : TrivialAlong ((baseChange T.hom).map (faceR X Y x)).left L) :
    ∃ s : T.left ⟶ (pair (pair X Y) T).left,
      s ≫ pullback.snd (pair X Y).hom T.hom = 𝟙 _ ∧ TrivialAlong s L := by
  let j := (faceR Y T y).left
  refine ⟨_, ?_, CubeLocal.trivialComp hx j⟩
  rw [Category.assoc]
  exact (congrArg (j ≫ ·) (Over.w ((baseChange T.hom).map (faceR X Y x)))).trans (pullback.lift_snd _ _ _)


open SchemeFoundations.LineBundles (dualLineBundle pullbackLineBundle pullbackPic tensorUnitLeft)
open private sheafifyAdj presheafCurryEquiv homPresheafIso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

/-- The tensor-Hom adjunction for the structure module identifies maps to the
structure module with global sections of the dual. -/
def dualSections {Z : Scheme.{u}} (M : Z.Modules) :
    (M ⟶ unit Z) ≃ (unit Z ⟶ dual M) :=
  (Iso.homCongr (tensorUnitLeft M).symm (Iso.refl (unit Z))).trans
    (((sheafifyAdj Z).homEquiv _ (unit Z)).trans
      ((presheafCurryEquiv (unit Z).val M (unit Z)).trans
        ((Iso.homCongr (Iso.refl _) (homPresheafIso M (unit Z))).trans
          ((SheafOfModules.fullyFaithfulForget Z.ringCatSheaf).homEquiv
            (X := unit Z) (Y := dual M)).symm)))

lemma pullbackDual {Z W : Scheme.{u}} (f : W ⟶ Z) (L : LineBundle Z) :
    Nonempty ((modulePullback f).obj (dual L.val) ≅ dual ((modulePullback f).obj L.val)) := by
  have e : picClass (pullbackLineBundle f (dualLineBundle L)) =
      picClass (dualLineBundle (pullbackLineBundle f L)) :=
    map_inv (pullbackPic f) (picClass L)
  exact Quotient.exact e

def hasSection {Z T : Scheme.{u}} (p : Z ⟶ T) (L : LineBundle Z) (b : T) : Prop :=
  Nontrivial (unit (p.fiber b) ⟶ (modulePullback (p.fiberι b)).obj L.val)

lemma twoSections {Z T : Scheme.{u}} (p : Z ⟶ T) [IsProper p] [GeometricallyIntegral p]
    (L : LineBundle Z) (b : T) :
    TrivialAlong (p.fiberι b) L.val ↔ hasSection p L b ∧ hasSection p (dualLineBundle L) b := by
  have : IsProper (p.fiberToSpecResidueField b) :=
    inferInstanceAs (IsProper (pullback.snd p (T.fromSpecResidueField b)))
  let M := (modulePullback (p.fiberι b)).obj L.val
  have hm := SchemeFoundations.LineBundles.pullbackIsLineBundle (p.fiberι b) _ L.property
  refine (ProperConstants.triviality (k := ↑(T.residueField b))
    (p.fiberToSpecResidueField b) M hm).trans (and_congr_right fun _ => ?_)
  obtain ⟨e⟩ := pullbackDual (p.fiberι b) L
  exact ((dualSections M).trans (Iso.homCongr (Iso.refl _) e.symm)).nontrivial_congr

lemma closedOfSections {Z T : Scheme.{u}} (p : Z ⟶ T) [IsProper p] [GeometricallyIntegral p]
    (h : ∀ L : LineBundle Z, IsClosed {b : T | hasSection p L b}) (L : LineBundle Z) :
    IsClosed {b : T | TrivialAlong (p.fiberι b) L.val} := by
  simp only [twoSections p L]
  exact (h L).inter (h (dualLineBundle L))

lemma fiberTrivial_iff {X T V W : Scheme.{u}} {a : W ⟶ X} {q : W ⟶ V}
    {p : X ⟶ T} {g : V ⟶ T} [IsOpenImmersion g] (h : IsPullback a q p g)
    (L : X.Modules) (v : V) :
    TrivialAlong (p.fiberι (g v)) L ↔ TrivialAlong (q.fiberι v) ((modulePullback a).obj L) := by
  let j : q.fiber v ⟶ p.fiber (g v) :=
    pullback.map _ _ _ _ a (Spec.map (g.residueFieldMap v)) g h.w.symm (by simp)
  have : IsIso j := (isPullback_fiberToSpecResidueField_of_isPullback h v).isIso_fst_of_isIso
  have hj : j ≫ p.fiberι (g v) = q.fiberι v ≫ a := by
    simp [j, Scheme.Hom.fiberι]
  constructor
  · exact fun ht => CubeLocal.trivialFactor ht j hj.symm
  · rintro ⟨e⟩
    have ht : TrivialAlong (q.fiberι v ≫ a) L :=
      ⟨(Scheme.Modules.pullbackComp _ _).symm.app L ≪≫ e⟩
    rw [← hj] at ht
    simpa only [TrivialAlong, IsIso.inv_hom_id_assoc] using CubeLocal.trivialComp ht (inv j)

section Affine
open Specs.SchemeFoundations.CoherentBaseChange (fiberCohomology residueExtension)
open private globalSectionEquiv from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private finite_homology boundedFiniteProjective_baseChange from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PerfectComplexFiberDimensions

variable {A : CommRingCat.{u}} {W : Scheme.{u}}

lemma sectionCohomology (q : W ⟶ Spec A) (L : LineBundle W) (b : PrimeSpectrum A) :
    hasSection q L b ↔ Nontrivial (fiberCohomology q L.val 0 b) := by
  let M := (modulePullback (q.fiberι b)).obj L.val
  obtain ⟨e, _⟩ := SchemeFoundations.DerivedSchemeSections.degreeZero.1
    (⊤ : (q.fiber b).Opens)
  let d := (SheafOfModules.unitHomEquiv (show SheafOfModules (q.fiber b).ringCatSheaf from M)).trans
    (globalSectionEquiv M)
  exact (d.trans (e.app M).symm.toLinearEquiv.toEquiv).nontrivial_congr

lemma closedSections [IsNoetherianRing A] (q : W ⟶ Spec A) [IsProper q] [Flat q]
    (L : LineBundle W) : IsClosed {b : Spec A | hasSection q L b} := by
  have := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨K,hK,_,hcmp,hu,_⟩ := SchemeFoundations.CoherentBaseChange.properBaseChange q L.val
    (SchemeFoundations.FiniteTwistPresentations.lineBundle_coherent _ L.property) (CubeLocal.lineFlat q L)
  let S : Set (Spec A) :=
    {b : PrimeSpectrum A | 1 ≤ Module.finrank b.asIdeal.ResidueField (fiberCohomology q L.val 0 b)}
  have hs : IsClosed S := (hu 0).isClosed_preimage 1
  suffices {b : Spec A | hasSection q L b} = S from this.symm ▸ hs
  apply Set.ext
  intro b
  let k := b.asIdeal.ResidueField
  let C := SchemeFoundations.PerfectComplex.baseChange (algebraMap A k) K
  have hc := boundedFiniteProjective_baseChange (algebraMap A k) K hK
  have : Module.Finite k (C.sc 0).X₂ := (hc.2 0).1
  have : Module.Finite k (C.homology 0) := finite_homology (C.sc 0)
  obtain ⟨e⟩ := hcmp (residueExtension q b) 0
  have : Module.Finite k (fiberCohomology q L.val 0 b) :=
    Module.Finite.equiv e.toLinearEquiv
  change hasSection q L b ↔ 0 < Module.finrank k (fiberCohomology q L.val 0 b)
  exact (sectionCohomology q L b).trans Module.finrank_pos_iff.symm

end Affine

lemma closedByAffineBase
    {Z T : Scheme.{u}} [IsLocallyNoetherian T] (p : Z ⟶ T)
    [IsProper p] [Flat p] [GeometricallyIntegral p] (L : LineBundle Z) :
    IsClosed {b : T | TrivialAlong (p.fiberι b) L.val} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro b hb
  obtain ⟨i, y, rfl⟩ := T.affineCover.exists_eq b
  let A := T.affineOpenCover.X i
  let g : Spec A ⟶ T := T.affineOpenCover.f i
  have : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (T.affineOpenCover.f i))
  have : IsNoetherianRing A := isLocallyNoetherian_Spec.mp
    (LocallyOfFiniteType.isLocallyNoetherian g)
  let a := pullback.fst p g
  let q := pullback.snd p g
  let M := pullbackLineBundle a L
  let S := {v : Spec A | TrivialAlong (q.fiberι v) M.val}
  have hc : IsClosed S := closedOfSections q (closedSections q) M
  have he (v : Spec A) : TrivialAlong (p.fiberι (g v)) L.val ↔ v ∈ S :=
    fiberTrivial_iff (.of_hasPullback p g) L.val v
  refine ⟨g '' Sᶜ, ?_, g.isOpenEmbedding.isOpenMap _ hc.isOpen_compl,
    y, mt (he y).mpr hb, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  exact mt (he v).mp hv

/-- MOD02, first assertion. The third face gives one trivial fibre. The two
relative faces give neighbourhoods of all trivial fibres, so connectedness
and closedness give a cover. The double section fixes the frames for gluing. -/
theorem theoremOfCube : Specs.GeoVolumeTwo.Cube.theoremOfCube.{u} := by
  intro k _ X Y T _ _ _ _ _ _ _ x y t L hx hy ht
  let p := pullback.snd (pair X Y).hom T.hom
  have : IsProper (pair X Y).hom :=
    inferInstanceAs (IsProper (pullback.fst X.hom Y.hom ≫ X.hom))
  have := integral_pair X Y
  have : IsIso p.c := ProperConstants.universal (pair X Y).hom T.hom
  obtain ⟨s, hs, hL⟩ := double_section X Y T x y L.val hx
  have := LocallyOfFiniteType.isLocallyNoetherian T.hom
  exact CubeGlue.glue p s hs L hL (everywhere p L.val
    (closedByAffineBase p L)
    (initial_fiber (pair X Y) T t L.val ht) (CubeLocal.liftLocal X Y T x y L hx hy))

end GeoVolumeTwo.Cube
