import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TranslationKernel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicTrivial
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD02
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj GrpObj
open SchemeFoundations.LineBundles
open GeoVolumeTwo.Rigid
universe u
noncomputable section
namespace GeoVolumeTwo.TranslationKernel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {A K : Over S} [GrpObj A]

/-- Equip a representing subobject with the group law of its functor of points. -/
lemma subgroupStructure (i : K ⟶ A) [Mono i] (H : ∀ T : Over S, Subgroup (T ⟶ A))
    (hi : ∀ T (x : T ⟶ A), (∃ y : T ⟶ K, y ≫ i = x) ↔ x ∈ H T) :
    ∃ _ : GrpObj K, IsMonHom i := by
  have stable {T U : Over S} (f : U ⟶ T) (x : H T) : f ≫ x.val ∈ H U := by
    obtain ⟨y,hy⟩ := (hi T _).mpr x.property
    exact (hi U _).mp ⟨f ≫ y, by rw [Category.assoc, hy]⟩
  let F : (Over S)ᵒᵖ ⥤ GrpCat.{u} :=
    { obj := fun T => GrpCat.of (H T.unop)
      map := fun f => GrpCat.ofHom
        (((yonedaGrpObj A).map f).hom.comp (H _).subtype |>.codRestrict (H _) (stable f.unop))
      map_id := by
        intro T
        apply GrpCat.hom_ext
        apply MonoidHom.ext
        intro x
        exact Subtype.ext (Category.id_comp x.val)
      map_comp := by
        intro T U V f g
        apply GrpCat.hom_ext
        apply MonoidHom.ext
        intro x
        exact Subtype.ext (Category.assoc g.unop f.unop x.val) }
  let e (T : Over S) : (T ⟶ K) ≃ H T :=
    Equiv.ofBijective (fun y => ⟨y ≫ i, (hi T _).mp ⟨y,rfl⟩⟩)
      ⟨fun _ _ h => (cancel_mono i).mp (congrArg Subtype.val h), by
        intro x
        obtain ⟨y,hy⟩ := (hi T _).mpr x.property
        exact ⟨y, Subtype.ext hy⟩⟩
  let r : (F ⋙ forget _).RepresentableBy K :=
    { homEquiv := e _
      homEquiv_comp := fun f g => Subtype.ext (Category.assoc f g i) }
  let := GrpObj.ofRepresentableBy K F r
  let j : F ⟶ yonedaGrpObj A :=
    { app := fun T => GrpCat.ofHom (H T.unop).subtype
      naturality := by intros; rfl }
  let a := (yonedaGrpObjIsoOfRepresentableBy K F r).hom ≫ j
  let b := yonedaGrpFullyFaithful.preimage (X := Grp.mk K) (Y := Grp.mk A) a
  have he : b.hom.hom = i := Category.id_comp i
  exact ⟨inferInstance, he ▸ b.hom.isMonHom_hom⟩

section
variable {k : Type u} [Field k] {B : SchemeOverRing k} [GrpObj B] {T : SchemeOverRing k}
open PicFunctor (forgetFrame forget_injective forget_product forget_lineClass)

/-- The correction at the mark removes precisely the class pulled back from the test. -/
lemma normalizedFormula (L : LineBundle B.left) (x : T ⟶ B)
    (hzero : pullbackPic (1 : T ⟶ B).left (picClass L) = 1) :
    forgetFrame (phi B L x) =
      pullbackPic (fst B T * (snd B T ≫ x)).left (picClass L) /
        (pullbackPic (fst B T).left (picClass L) *
          pullbackPic (snd B T ≫ x).left (picClass L)) := by
  let e := groupUnit B
  let N := tensorLineBundle (pullbackLineBundle (groupMul B).left L)
    (dualLineBundle (pullbackLineBundle (fst B B).left L))
  let D := pullbackLineBundle (testMap B x) N
  let a := fst B T
  let b := snd B T ≫ x
  let s := lift (1 : T ⟶ B) (𝟙 T)
  have hs : mark e T = s.left := rfl
  have ht : testMap B x = (lift a b).left := rfl
  have hd : picClass D = pullbackPic (a * b).left (picClass L) /
      pullbackPic a.left (picClass L) := by
    change pullbackPic (testMap B x) (pullbackPic (groupMul B).left (picClass L) *
      (pullbackPic (fst B B).left (picClass L))⁻¹) = _
    rw [ht, map_mul, map_inv, div_eq_mul_inv]
    have comp (f : B ⊗ B ⟶ B) :
        pullbackPic (lift a b).left (pullbackPic f.left (picClass L)) =
          pullbackPic (lift a b ≫ f).left (picClass L) :=
      (pullbackPicClass_comp (lift a b).left f.left (picClass L)).symm
    erw [comp (groupMul B), comp (fst B B), lift_fst]
    rfl
  have hm : pullbackPic (mark e T) (picClass D) = pullbackPic x.left (picClass L) := by
    have comp (f : B ⊗ T ⟶ B) :
        pullbackPic s.left (pullbackPic f.left (picClass L)) =
          pullbackPic (s ≫ f).left (picClass L) :=
      (pullbackPicClass_comp s.left f.left (picClass L)).symm
    have ha : s ≫ a = 1 := lift_fst _ _
    have hb : s ≫ b = x := by simp [s,b,← Category.assoc]
    erw [hd, hs, map_div, comp (a * b), comp a, MonObj.comp_mul, ha, hb, one_mul, hzero, div_one]
  change forgetFrame (pull x (lineClass e B N)) = _
  rw [PicFunctor.pull_lineClass, forget_lineClass]
  change picClass D * pullbackPic (proj B T) (pullbackPic (mark e T) (picClass D))⁻¹ = _
  rw [hm, hd, map_inv, ← div_eq_mul_inv, div_div]
  exact congrArg (fun z => pullbackPic (a * b).left (picClass L) /
    (pullbackPic a.left (picClass L) * z)) (pullbackPicClass_comp (proj B T) x.left (picClass L)).symm

private lemma combine {G : Type*} [CommGroup G] (a b c ab ac bc abc : G)
    (h : abc * a * b * c / (ab * ac * bc) = 1) :
    abc / (a * bc) = ab / (a * b) * (ac / (a * c)) := by
  rw [div_eq_one] at h
  rw [div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  calc
    _ = abc * a * b * c * a := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

lemma realizes
    (hB : IsAbelianVariety B) (L : LineBundle B.left) :
    ∃ (K : SchemeOverRing k) (i : K ⟶ B), IsClosedImmersion i.left ∧
      ∀ (U : SchemeOverRing k) (x : U ⟶ B),
        (∃ y : U ⟶ K, y ≫ i = x) ↔ phi B L x = neutral B U := by
  obtain ⟨Z,j,hj,hZ⟩ := PicTrivial.representable B hB B (family B L)
  let K : SchemeOverRing k := Over.mk (j ≫ B.hom)
  let i : K ⟶ B := Over.homMk j rfl
  refine ⟨K,i,hj,fun U x => ?_⟩
  have lift_iff : (∃ y : U ⟶ K, y ≫ i = x) ↔ (∃ z : U.left ⟶ Z, z ≫ j = x.left) := by
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.left,rfl⟩
    · rintro ⟨z,hz⟩
      have hw : z ≫ (j ≫ B.hom) = U.hom := by rw [← Category.assoc, hz, Over.w]
      exact ⟨Over.homMk z hw, Over.OverMorphism.ext hz⟩
  rw [lift_iff, hZ, phi, (PicFunctor.onPairs x (family B L) (family B L)).1]
  let E : Pair (groupUnit B) U := ⟨trivialLineBundle _, pullbackUnitIso _⟩
  change EquivPair (pullPair x (family B L)) E ↔ classOfPair (pullPair x (family B L)) = classOfPair E
  constructor
  · intro h; exact Quotient.sound (s := relation (groupUnit B) U) (a := pullPair x (family B L)) (b := E) h
  · intro h; exact Quotient.exact (s := relation (groupUnit B) U) h

/-- Apply the cube directly to three maps from the product with the test scheme. -/
theorem homomorphism : Specs.GeoVolumeTwo.TranslationKernel.homomorphism.{u} := by
  intro k _ B _ hB L T
  have hzero (U : SchemeOverRing k) : pullbackPic (1 : U ⟶ B).left (picClass L) = 1 :=
    MOD02.identityPoint L
  refine ⟨?_, ?_, fun U f x => (PicFunctor.functorial x f (classOfPair (family B L))).2⟩
  · apply forget_injective
    erw [normalizedFormula L _ (hzero T), MonObj.comp_one, mul_one, hzero (B ⊗ T),
      mul_one, div_self']
    rfl
  · intro x y
    apply forget_injective
    rw [forget_product, normalizedFormula L _ (hzero T), normalizedFormula L x (hzero T),
      normalizedFormula L y (hzero T), MonObj.comp_mul, ← mul_assoc]
    exact combine _ _ _ _ _ _ _ (MOD02.alternating hB L (fst B T) (snd B T ≫ x) (snd B T ≫ y))

theorem closedKernel : Specs.GeoVolumeTwo.TranslationKernel.closedKernel.{u} := by
  intro k _ A _ hA L
  obtain ⟨K,i,hi,hK⟩ := realizes hA L
  have : Mono i := Over.mono_of_mono_left i
  let f (T : SchemeOverRing k) : (T ⟶ A) →* Pic (space A T) :=
    { toFun := fun x => forgetFrame (phi A L x)
      map_one' := by rw [(homomorphism A hA L T).1]; rfl
      map_mul' := fun x y => by rw [(homomorphism A hA L T).2.1, forget_product] }
  have hy (T : SchemeOverRing k) (x : T ⟶ A) :
      (∃ y : T ⟶ K, y ≫ i = x) ↔ x ∈ (f T).ker := by
    rw [hK]
    exact forget_injective.eq_iff.symm
  obtain ⟨g,hg⟩ := subgroupStructure i (fun T => (f T).ker) hy
  refine ⟨K,g,i,hg,hi,fun T x => ?_⟩
  rw [← hK]
  refine ⟨ExistsUnique.exists, ?_⟩
  rintro ⟨y,hy⟩
  exact ⟨y,hy,fun z hz => (cancel_mono i).mp (hz.trans hy.symm)⟩

end

end GeoVolumeTwo.TranslationKernel
