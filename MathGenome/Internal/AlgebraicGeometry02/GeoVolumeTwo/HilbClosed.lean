import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbClosed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbFunctor
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.Flat.EquationalCriterion
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open GeoVolumeTwo.Hilb
universe u
noncomputable section
namespace GeoVolumeTwo.HilbClosed

set_option backward.isDefEq.respectTransparency false in
lemma cancelFT {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : LocallyOfFinitePresentation (f ≫ g)) (hg : LocallyOfFiniteType g) :
    LocallyOfFinitePresentation f := by
  wlog hZ : IsAffine Z generalizing X Y Z
  · rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) _
      (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top Z))]
    intro U
    have H := IsZariskiLocalAtTarget.restrict (P := @LocallyOfFinitePresentation) h U.1
    rw [morphismRestrict_comp] at H
    exact this _ _ H (inferInstanceAs (LocallyOfFiniteType (g ∣_ U.1))) inferInstance
  wlog hY : IsAffine Y generalizing X Y
  · rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) _
        (iSup_affineOpens_eq_top Y)]
    intro U
    have H : LocallyOfFinitePresentation ((f ⁻¹ᵁ U.1).ι ≫ f ≫ g) := by infer_instance
    rw [← morphismRestrict_ι_assoc] at H
    exact this _ _ H (by infer_instance) inferInstance
  wlog hX : IsAffine X generalizing X
  · rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) _
        (iSup_affineOpens_eq_top X)]
    intro U
    exact this (U.1.ι ≫ f) (by rw [Category.assoc]; infer_instance) (by infer_instance)
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)]
  have H := (f ≫ g).finitePresentation_appTop
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at H
  exact RingHom.FinitePresentation.of_comp_finiteType _ H
    ((HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp hg)

theorem presentation : Specs.GeoVolumeTwo.HilbClosed.presentation.{u} := by
  intro k hk X T h E i hi hfin hflat hp
  have hX : LocallyOfFiniteType X.hom := by
    obtain ⟨n, j, hj, e⟩ := h
    have := SchemeFoundations.ProperProjectiveSpace.isProper (Spec (.of k)) n
    rw [← e]
    infer_instance
  exact ⟨cancelFT i (proj X T) hp (by unfold proj; infer_instance), inferInstance, inferInstance⟩

variable {T F U V Y E : Scheme.{u}}

lemma factors (i : E ⟶ Y) [IsClosedImmersion i] (a : F ⟶ Y) :
    (∃ b : F ⟶ E, b ≫ i = a) ↔ i.ker ≤ a.ker := by
  constructor
  · rintro ⟨b,rfl⟩
    exact Scheme.Hom.le_ker_comp _ _
  · intro h
    exact ⟨IsClosedImmersion.lift i a h, by simp⟩

lemma cuts (J : T.IdealSheafData) (g : U ⟶ T) :
    (∃ b : U ⟶ J.subscheme, b ≫ J.subschemeι = g) ↔ J ≤ g.ker := by
  rw [factors, J.ker_subschemeι]

section Algebra
variable {R A S D : CommRingCat.{u}}

/-- All linear coordinates of elements of the restricted ideal. On a free chart
these generate the same ideal as the coordinates in any basis. -/
def coeff (f : R ⟶ A) (I : Ideal A) : Ideal R :=
  letI := f.hom.toAlgebra
  Ideal.span {r | ∃ x ∈ I, ∃ l : A →ₗ[R] R, l x = r}

set_option maxHeartbeats 800000 in
lemma coeff_iff {f : R ⟶ A} {g : R ⟶ S} {j : A ⟶ D} {q : S ⟶ D}
    (sq : IsPushout f g j q) (hf : f.hom.Finite) (hp : f.hom.FinitePresentation)
    (ht : f.hom.Flat) (I : Ideal A) :
    coeff f I ≤ RingHom.ker g.hom ↔ I ≤ RingHom.ker j.hom := by
  algebraize [f.hom, g.hom, j.hom, q.hom, j.hom.comp f.hom]
  have : IsScalarTower R S D := .of_algebraMap_eq' <| congr($(sq.1.1).hom)
  have po : Algebra.IsPushout R S A D := (CommRingCat.isPushout_iff_isPushout.mp sq).symm
  have bc := (Algebra.isPushout_iff R S A D).mp po
  have : Module.Finite R A := hf
  have : Module.FinitePresentation R A :=
    (Module.FinitePresentation.iff_finitePresentation_of_finite R A).mpr hp
  have : Module.Flat R A := ht
  have hproj : Module.Projective R A := Module.Flat.projective_of_finitePresentation
  unfold coeff
  rw [Ideal.span_le]
  constructor
  · intro h x hx
    -- Write each element as a finite linear combination using a projective splitting.
    obtain ⟨s, hs⟩ := hproj.out
    change j.hom x = 0
    rw [← hs x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    apply Finset.sum_eq_zero
    intro y _
    have hz : g.hom (s x y) = 0 := h ⟨x, hx, (Finsupp.lapply y).comp s, rfl⟩
    have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom sq.w) (s x y)
    change j.hom (f.hom (s x y)) = q.hom (g.hom (s x y)) at he
    rw [Algebra.smul_def, map_mul]
    change j.hom (f.hom (s x y)) * _ = _
    rw [he, hz, map_zero, zero_mul]
  · intro h
    rintro _ ⟨x,hx,l,rfl⟩
    -- Each functional extends to the base change, including nonflat base changes.
    have he := bc.lift_eq ((Algebra.linearMap R S).comp l) x
    change bc.lift _ (j.hom x) = g.hom (l x) at he
    rw [show j.hom x = 0 from h hx, map_zero] at he
    exact he.symm
end Algebra

lemma restrictKer (I : T.IdealSheafData) (f : U ⟶ T) (g : V ⟶ U) :
    I.comap f ≤ g.ker ↔ I ≤ (g ≫ f).ker := by
  rw [← le_map_iff_comap_le, map_ker]

lemma localKer (I : T.IdealSheafData) (f : U ⟶ T) (C : U.OpenCover) :
    I ≤ f.ker ↔ ∀ i, I ≤ (C.f i ≫ f).ker := by
  have H := Scheme.Hom.iInf_ker_openCover_map_comp (𝟙 U) C
  simp only [Category.comp_id, Scheme.Hom.ker_eq_bot_of_isIso] at H
  have h (i : C.I₀) := restrictKer I f (C.f i)
  simp only [← h]
  rw [← show I.comap f ≤ ⊥ ↔ I ≤ f.ker by rw [← le_map_iff_comap_le, map_bot],
    ← H, le_iInf_iff]

def Good (p : F ⟶ T) (I : F.IdealSheafData) (g : U ⟶ T) :=
  I ≤ (pullback.fst p g).ker

lemma goodSquare {p : F ⟶ T} (I : F.IdealSheafData) {g : U ⟶ T}
    {a : V ⟶ F} {b : V ⟶ U} (sq : IsPullback a b p g) :
    Good p I g ↔ I ≤ a.ker := by
  unfold Good
  rw [← sq.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]

lemma goodComp (p : F ⟶ T) (I : F.IdealSheafData) (f : U ⟶ T) (g : V ⟶ U) :
    Good (pullback.snd p f) (I.comap (pullback.fst p f)) g ↔ Good p I (g ≫ f) := by
  rw [goodSquare I ((IsPullback.of_hasPullback (pullback.snd p f) g).paste_horiz
    (.of_hasPullback p f))]
  exact restrictKer _ _ _

lemma goodLocal (p : F ⟶ T) (I : F.IdealSheafData) (f : U ⟶ T) (C : U.OpenCover) :
    Good p I f ↔ ∀ i, Good p I (C.f i ≫ f) := by
  simp only [← goodComp p I f]
  simp only [Good, restrictKer]
  exact localKer I _ (C.pullback₁ (pullback.snd p f))

lemma affineKer [IsAffine T] (J : T.IdealSheafData) (g : U ⟶ T) :
    J ≤ g.ker ↔ equivOfIsAffine J ≤ RingHom.ker g.appTop.hom := by
  rw [Scheme.ker_of_isAffine]
  constructor
  · intro h
    simpa using h ⟨⊤, isAffineOpen_top T⟩
  · intro h
    apply le_of_isAffine
    simpa using h

set_option backward.isDefEq.respectTransparency false in
lemma affineLocus [IsAffine T] (p : F ⟶ T) [IsFinite p] [Flat p]
    [LocallyOfFinitePresentation p] (I : F.IdealSheafData) :
    ∃ J : T.IdealSheafData, ∀ {U : Scheme.{u}} (g : U ⟶ T), J ≤ g.ker ↔ Good p I g := by
  have : IsAffine F := isAffine_of_isAffineHom p
  let J := equivOfIsAffine.symm (coeff p.appTop (equivOfIsAffine I))
  refine ⟨J, ?_⟩
  intro U g
  wlog hU : IsAffine U generalizing U
  · rw [localKer J g U.affineCover, goodLocal p I g U.affineCover]
    exact forall_congr' fun i => this _ (by infer_instance)
  rw [affineKer, Good, affineKer]
  unfold J
  rw [OrderRingIso.apply_symm_apply]
  exact coeff_iff (isPushout_appTop_of_isPullback (.of_hasPullback p g))
    p.finite_appTop p.finitePresentation_appTop p.flat_appTop _

lemma mapInj {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Injective (Ideal.map e.hom.hom) := by
  intro I J h
  have he := congrArg (Ideal.map e.inv.hom) h
  simpa only [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id,
    CommRingCat.hom_id, Ideal.map_id] using he


set_option backward.isDefEq.respectTransparency false in
lemma openTop [IsAffine T] [IsAffine U] (I : T.IdealSheafData) (f : U ⟶ T)
    [IsOpenImmersion f] :
    equivOfIsAffine (I.comap f) = (equivOfIsAffine I).map f.appTop.hom := by
  rw [equivOfIsAffine_apply, ideal_comap_of_isOpenImmersion]
  apply mapInj (f.appIso ⊤).symm
  erw [Ideal.map_comap_of_surjective (f.appIso ⊤).inv.hom (ConcreteCategory.bijective_of_isIso
    (f.appIso ⊤).inv).2, Ideal.map_map, ← CommRingCat.hom_comp]
  change _ = (equivOfIsAffine I).map (f.app ⊤ ≫ (f.appIso (f ⁻¹ᵁ ⊤)).inv).hom
  rw [Scheme.Hom.app_appIso_inv]
  exact (I.map_ideal' (V := ⟨⊤, isAffineOpen_top T⟩) _).symm

lemma restrictTop (I : T.IdealSheafData) (U : T.affineOpens) :
    (equivOfIsAffine (I.comap U.1.ι)).map U.1.topIso.hom.hom = I.ideal U := by
  rw [equivOfIsAffine_apply, ideal_comap_of_isOpenImmersion, Scheme.Opens.ι_appIso]
  let W : T.affineOpens := ⟨U.1.ι ''ᵁ ⊤, (isAffineOpen_top U.1.toScheme).image_of_isOpenImmersion U.1.ι⟩
  change (I.ideal W).map U.1.topIso.hom.hom = I.ideal U
  rw [Scheme.Opens.topIso_hom]
  exact I.map_ideal' (V := W) (U := U) _

set_option backward.isDefEq.respectTransparency false in
/-- Compatible ideals on the affine opens determine a global ideal. -/
lemma glue (J : ∀ U : T.affineOpens, U.1.toScheme.IdealSheafData)
    (h : ∀ (U V : T.affineOpens) (e : U ≤ V), (J V).comap (T.homOfLE e) = J U) :
    ∃ I : T.IdealSheafData, ∀ U : T.affineOpens, I.comap U.1.ι = J U := by
  let K := fun U : T.affineOpens => (equivOfIsAffine (J U)).map U.1.topIso.hom.hom
  have H (U V : T.affineOpens) (e : U ≤ V) :
      (K V).map (T.presheaf.map (homOfLE e).op).hom = K U := by
    unfold K
    rw [← h U V e, openTop, Ideal.map_map, Ideal.map_map,
      ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Scheme.homOfLE_appTop,
      Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom, ← Functor.map_comp, ← Functor.map_comp]
    congr 3
  let I : T.IdealSheafData := { ideal := K, map_ideal_basicOpen := fun U f => H (T.affineBasicOpen f) U (T.basicOpen_le f) }
  refine ⟨I, fun U => ext_of_isAffine ?_⟩
  apply mapInj U.1.topIso
  exact restrictTop I U

lemma kerExt (I J : T.IdealSheafData)
    (h : ∀ {U : Scheme.{u}} (g : U ⟶ T), I ≤ g.ker ↔ J ≤ g.ker) : I = J := by
  apply le_antisymm
  · simpa using (h J.subschemeι).mpr (by simp)
  · simpa using (h I.subschemeι).mp (by simp)

/-- Equality on all test maps forces compatibility of the affine coefficient ideals. -/
lemma locus (p : F ⟶ T) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    (I : F.IdealSheafData) :
    ∃ J : T.IdealSheafData, ∀ {U : Scheme.{u}} (g : U ⟶ T), J ≤ g.ker ↔ Good p I g := by
  have H (V : T.affineOpens) : ∃ J : V.1.toScheme.IdealSheafData,
      ∀ {U : Scheme.{u}} (g : U ⟶ V.1.toScheme), J ≤ g.ker ↔ Good p I (g ≫ V.1.ι) := by
    obtain ⟨J,h⟩ := affineLocus (pullback.snd p V.1.ι) (I.comap (pullback.fst p V.1.ι))
    exact ⟨J, fun g => (h g).trans (goodComp _ _ _ _)⟩
  choose J h using H
  have compat (U V : T.affineOpens) (e : U ≤ V) : (J V).comap (T.homOfLE e) = J U := by
    apply kerExt
    intro W g
    rw [restrictKer, h, h, Category.assoc, Scheme.homOfLE_ι]
  obtain ⟨L,hL⟩ := glue J compat
  refine ⟨L, ?_⟩
  intro U g
  let C := T.openCoverOfIsOpenCover _ (iSup_affineOpens_eq_top T)
  rw [localKer L g (C.pullback₁ g), goodLocal p I g (C.pullback₁ g)]
  apply forall_congr'
  intro i
  rw [← C.pullbackHom_map g i, ← restrictKer]
  change L.comap (i : T.affineOpens).1.ι ≤ _ ↔ _
  rw [hL i]
  exact h i (C.pullbackHom g i)

theorem factorization : Specs.GeoVolumeTwo.HilbClosed.factorization.{u} := by
  intro T F Y E p _ _ _ a i _
  obtain ⟨J,h⟩ := locus p (i.ker.comap a)
  refine ⟨J, ?_⟩
  intro U g
  rw [cuts, h, Good, restrictKer, factors]

section
variable {B : Scheme.{u}} (X : Over B) {S R : Over B}

lemma inverseComap (f : R ⟶ S) (I : (space X S).IdealSheafData) :
    inverseIdeal X f I = I.comap (change X f) := by
  exact HilbFunctor.squareKer (IsPullback.of_hasPullback (change X f) I.subschemeι).flip

lemma containment (I J : (space X S).IdealSheafData) (f : R ⟶ S) :
    Good (J.subschemeι ≫ proj X S) (I.comap J.subschemeι) f.left ↔
      inverseIdeal X f I ≤ inverseIdeal X f J := by
  have sq := IsPullback.of_hasPullback J.subschemeι (change X f)
  rw [goodSquare _ (sq.paste_vert (HilbFunctor.changeSquare X f)), restrictKer,
    sq.w, inverseComap, ← restrictKer I]
  rfl

theorem equality : Specs.GeoVolumeTwo.HilbClosed.equality.{u} := by
  intro B X T I J _ _ _ _ _ _
  obtain ⟨L,hL⟩ := locus (J.subschemeι ≫ proj X T) (I.comap J.subschemeι)
  obtain ⟨M,hM⟩ := locus (I.subschemeι ≫ proj X T) (J.comap I.subschemeι)
  refine ⟨L ⊔ M, ?_⟩
  intro U f
  rw [cuts, sup_le_iff, hL, hM, containment, containment, le_antisymm_iff]
end
end GeoVolumeTwo.HilbClosed
