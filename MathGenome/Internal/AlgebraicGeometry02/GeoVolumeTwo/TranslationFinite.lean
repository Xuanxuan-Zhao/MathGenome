import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TranslationKernel
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TranslationFinite
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Ample
import Mathlib.AlgebraicGeometry.QuasiAffine
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj GrpObj AlgebraicGeometry
open SchemeFoundations.LineBundleSpecs
open AmpleLemmas
open private nonvanishing_iso positiveSectionPower positiveSectionPower_nonvanishing
  nonvanishing_criterion isIso_sectionMap_iff
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

universe u
noncomputable section
namespace GeoVolumeTwo.TranslationFinite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X : Scheme.{u}}

lemma unitOpen (a : Γ(X, ⊤)) :
    nonvanishing (M := unit X) (U := ⊤) a = X.basicOpen a := by
  have ht : IsIso (sectionMap (M := unit X) (U := ⊤) (1 : Γ(X, ⊤))) := by
    apply (isIso_sectionMap_iff _).mpr
    intro W hW
    change Function.Bijective (fun r : Γ(X, W) ↦ r * X.presheaf.map (homOfLE hW).op 1)
    simp only [map_one, mul_one]
    exact Function.bijective_id
  ext x
  apply nonvanishing_criterion (SchemeFoundations.LineBundles.unitIsLineBundle X)
    _ _ ht le_rfl le_rfl a _ x (by trivial)
  rw [SchemeFoundations.LineBundles.restrictSection_self,
    SchemeFoundations.LineBundles.restrictSection_self]
  exact (mul_one a).symm

lemma properFinite {Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y) [IsProper f]
    [X.IsQuasiAffine] : IsFinite f := by
  have : UniversallyClosed (X.toSpecΓ ≫ Spec.map f.appTop) := by
    rw [← Scheme.toSpecΓ_naturality,
      MorphismProperty.cancel_right_of_respectsIso (P := @UniversallyClosed)]
    infer_instance
  have : UniversallyClosed X.toSpecΓ := .of_comp_of_isSeparated _ (Spec.map f.appTop)
  have : IsClosedImmersion X.toSpecΓ :=
    .of_isPreimmersion _ X.toSpecΓ.isClosedMap.isClosed_range
  have : IsAffine X := isAffine_of_isAffineHom X.toSpecΓ
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩

open SchemeFoundations.LineBundles (tensorLineBundle trivialLineBundle nonvanishing_tensor)

lemma quasiAffine [CompactSpace X] [X.IsSeparated] (L M : LineBundle X)
    (hl : IsAmple L) (hm : IsAmple M) (h : picClass L * picClass M = 1) :
    X.IsQuasiAffine := by
  apply Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen
  intro x
  obtain ⟨⟨U,hu,n,hn,s,hs⟩,hx⟩ := hl.isOpenCover.exists_mem x
  obtain ⟨⟨V,hv,m,hp,t,ht⟩,hy⟩ := hm.isOpenCover.exists_mem x
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let P := linePower L ((c+1)*(b+1))
  let Q := linePower M ((b+1)*(c+1))
  let R := tensorLineBundle P Q
  have he : picClass R = picClass (trivialLineBundle X) := by
    change picClass P * picClass Q = 1
    unfold P Q
    refine (congrArg₂ (· * ·) (classPower L ((c+1)*(b+1))) (classPower M ((b+1)*(c+1)))).trans ?_
    change picClass L ^ ((c+1)*(b+1)) * picClass M ^ ((b+1)*(c+1)) = 1
    rw [Nat.mul_comm (b+1), ← mul_pow, h, one_pow]
  obtain ⟨e⟩ := Quotient.exact (s := lineBundleIso X) (a := R) (b := trivialLineBundle X) he
  let u := positiveSectionPower _ s c
  let v := positiveSectionPower _ t b
  let w := tensorSection P.val Q.val ⊤ u v
  let a : Γ(X, ⊤) := e.hom.app ⊤ w
  have eq : X.basicOpen a = U ⊓ V := by
    rw [← unitOpen]
    exact (nonvanishing_iso R.property (trivialLineBundle X).property e w).trans
      ((nonvanishing_tensor P.property Q.property u v).trans (congrArg₂ (· ⊓ ·)
        ((positiveSectionPower_nonvanishing L.property _ s c).trans hs)
        ((positiveSectionPower_nonvanishing M.property _ t b).trans ht)))
  exact ⟨a, eq ▸ hu.inf hv, by rw [eq]; exact ⟨hx,hy⟩⟩

open SchemeFoundations.LineBundles (pullbackLineBundle pullbackPic)

lemma amplePull [CompactSpace X] {Y : Scheme.{u}} [CompactSpace Y] (f : X ⟶ Y)
    [IsFinite f] (L : LineBundle Y) (hl : IsAmple L) :
    IsAmple (pullbackLineBundle f L) := by
  obtain ⟨D,hD,h,_⟩ := Ample.finite.1 f L hl
  exact (ampleIso (M := D) (L := pullbackLineBundle f L) (eqToIso hD)).mp h

variable {k : Type u} [Field k] {A K : SchemeOverRing k} [GrpObj A]

lemma finiteOfRelation [IsProper A.hom] [CompactSpace A.left] (L : LineBundle A.left)
    (hl : IsAmple L) (i : K ⟶ A) [IsClosedImmersion i.left]
    (hp : pullbackPic (i⁻¹).left (picClass L) * pullbackPic i.left (picClass L) = 1) :
    IsFinite K.hom := by
  have : IsProper K.hom := by rw [← Over.w i]; infer_instance
  have : CompactSpace K.left := QuasiCompact.compactSpace_of_compactSpace K.hom
  have : K.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from K.hom]
    infer_instance
  have : IsIso (groupInv A).left := inferInstanceAs
    (IsIso ((Over.forget _).map (groupInv A)))
  have : IsFinite (i⁻¹).left := by
    change IsFinite (i.left ≫ (groupInv A).left)
    infer_instance
  have : K.left.IsQuasiAffine := quasiAffine _ _ (amplePull (i⁻¹).left L hl)
    (amplePull i.left L hl) hp
  exact properFinite K.hom

lemma positiveRank (K : SchemeOverRing k) [GrpObj K] [IsFinite K.hom] :
    Flat K.hom ∧ LocallyOfFinitePresentation K.hom ∧
      ∃ d : ℕ, 0 < d ∧ ∀ s, K.hom.finrank s = d := by
  have hf : Flat K.hom := by infer_instance
  have hp : LocallyOfFinitePresentation K.hom := by infer_instance
  have hs : Surjective K.hom := by
    constructor
    intro s
    exact ⟨(groupUnit K).left s, Subsingleton.elim _ _⟩
  let s : Spec (CommRingCat.of k) := Classical.arbitrary _
  exact ⟨hf,hp,_, (K.hom.one_le_finrank_iff_surjective.mpr hs) s,
    fun t => congrArg K.hom.finrank (Subsingleton.elim t s)⟩

open TranslationKernel
open SchemeFoundations.LineBundles (pullbackPicClass_comp)

/-- Evaluate the normalized family on the graph of the inverse.
This works on K itself, with no reduction or field extension. -/
lemma inverseRelation (L : LineBundle A.left) (i : K ⟶ A)
    (hi : phi A L i = neutral A K) :
    pullbackPic (i⁻¹).left (picClass L) * pullbackPic i.left (picClass L) = 1 := by
  have hzero : pullbackPic (1 : K ⟶ A).left (picClass L) = 1 :=
    MOD02.identityPoint L
  have ht := normalizedFormula L i hzero
  rw [hi] at ht
  let a := fst A K
  let b := snd A K ≫ i
  have he : pullbackPic (a * b).left (picClass L) =
      pullbackPic a.left (picClass L) * pullbackPic b.left (picClass L) :=
    div_eq_one.mp ht.symm
  let g := lift i⁻¹ (𝟙 K)
  have comp (f : A ⊗ K ⟶ A) :
      pullbackPic g.left (pullbackPic f.left (picClass L)) =
        pullbackPic (g ≫ f).left (picClass L) :=
    (pullbackPicClass_comp g.left f.left (picClass L)).symm
  have ha : g ≫ a = i⁻¹ := lift_fst _ _
  have hb : g ≫ b = i := by simp [g,b,← Category.assoc]
  have e := congrArg (pullbackPic g.left) he
  erw [map_mul, comp (a * b), comp a, comp b, MonObj.comp_mul, ha, hb,
    inv_mul_cancel, hzero] at e
  exact e.symm

theorem finiteKernel : Specs.GeoVolumeTwo.TranslationFinite.finiteKernel.{u} := by
  intro k _ A _ hA
  let := hA.1
  let := QuasiCompact.compactSpace_of_compactSpace A.hom
  intro L hl K _ i hc hi
  have hf := finiteOfRelation L hl i (inverseRelation L i hi)
  exact ⟨hf, positiveRank K⟩

end GeoVolumeTwo.TranslationFinite
