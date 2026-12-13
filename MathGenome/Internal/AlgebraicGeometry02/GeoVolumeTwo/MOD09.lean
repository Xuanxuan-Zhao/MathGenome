import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD09
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicArithmetic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DualSmooth
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PolarFamily
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.OrbitQuotient
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TranslationFinite

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Rigid GeoVolumeTwo.TranslationKernel GeoVolumeTwo.PicDeformation
open scoped MonObj GrpObj
universe u
noncomputable section
namespace GeoVolumeTwo.MOD09
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k : Type u} [Field k] {A D X B : SchemeOverRing k}

private lemma factor (i : B ⟶ X) (e : D ⟶ X) [IsOpenImmersion e.left]
    (h : Set.range i.left ⊆ Set.range e.left) : ∃ b : B ⟶ D, b ≫ e = i := by
  exact ⟨Over.homMk (IsOpenImmersion.lift e.left i.left h) (by
    rw [← Over.w e,← Category.assoc,IsOpenImmersion.lift_fac,Over.w]),
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)⟩

private lemma compareOpen (i : B ⟶ X) (e : D ⟶ X)
    [IsOpenImmersion i.left] [IsOpenImmersion e.left]
    (h : Set.range i.left = Set.range e.left) : ∃ b : B ≅ D, b.hom ≫ e = i := by
  obtain ⟨b,hb⟩ := factor i e h.le
  obtain ⟨c,hc⟩ := factor e i h.ge
  have : Mono i := Over.mono_of_mono_left i
  have : Mono e := Over.mono_of_mono_left e
  exact ⟨⟨b,c,(cancel_mono i).mp (by rw [Category.assoc,hc,hb,Category.id_comp]),
    (cancel_mono e).mp (by rw [Category.assoc,hb,hc,Category.id_comp])⟩,hb⟩

private lemma changeTarget (q : A ⟶ B) (b : B ≅ D) {d : ℕ} (h : Hilb.Degree q.left d) :
    Hilb.Degree (q ≫ b.hom).left d := by
  have : IsIso b.inv.left := ((Over.forget _).mapIso b).isIso_inv
  apply HilbFunctor.pullDegree (p := q.left) (a := 𝟙 A.left) (g := b.inv.left) _ h
  apply IsPullback.of_horiz_isIso
  constructor
  exact congrArg Over.Hom.left (show 𝟙 A ≫ q = (q ≫ b.hom) ≫ b.inv by simp)

variable [GrpObj D]

private lemma rankCriterion (f : A ⟶ D) {d : ℕ} (h : Hilb.Degree f.left d) :
    Hilb.Degree (groupKernel f).hom d ∧ (d = 1 ↔ IsIso f) := by
  constructor
  · change Hilb.Degree (pullback.snd f.left (groupUnit D).left ≫ 𝟙 _) d
    rw [Category.comp_id]
    exact HilbFunctor.pullDegree (.of_hasPullback _ _) h
  obtain ⟨fin,fl,lp,hr⟩ := h
  constructor
  · intro hd
    have : IsIso f.left := (Scheme.Hom.isIso_iff_finrank_eq f.left).mpr
      (funext fun x => (hr x).trans hd)
    exact (isIso_iff_of_reflects_iso f (Over.forget _)).mp this
  · intro hf
    have : IsIso f.left := (Over.forget _).map_isIso f
    let x := (groupUnit D).left (IsLocalRing.closedPoint k)
    exact (hr x).symm.trans (congrFun (Scheme.Hom.finrank_eq_one_of_isIso f.left) x)

variable [GrpObj A]

/-- Keep the rank and dimension data when descending the normalized family. -/
private lemma quotientData (hA : IsAbelianVariety A) :
    letI := hA.1
    letI := QuasiCompact.compactSpace_of_compactSpace A.hom
    ∀ L : LineBundle A.left, IsAmple L →
    ∃ (B : SchemeOverRing k) (_ : GrpObj B) (q : A ⟶ B) (d : ℕ)
      (j : ∀ T : SchemeOverRing k, (T ⟶ B) → P A T),
      IsMonHom q ∧ 0 < d ∧ Hilb.Degree q.left d ∧ Surjective q.left ∧
      IsProper B.hom ∧ GeometricallyIrreducible B.hom ∧
      schemeDimension B.left = schemeDimension A.left ∧
      (∀ T, Function.Injective (j T)) ∧ (∀ T, j T 1 = neutral A T) ∧
      (∀ (T U : SchemeOverRing k) (f : U ⟶ T) b, j U (f ≫ b) = pull f (j T b)) ∧
      (∀ T b c, j T (b * c) = product (j T b) (j T c)) ∧
      ∀ T (x : T ⟶ A), j T (x ≫ q) = phi A L x := by
  let := hA.1
  let := QuasiCompact.compactSpace_of_compactSpace A.hom
  intro L hL
  obtain ⟨K,gK,i,hi,hc,hker⟩ := TranslationKernel.closedKernel A hA L
  have : Mono i := Over.mono_of_mono_left i
  have hz := (hker K i).mp ⟨𝟙 K,Category.id_comp _,fun y hy =>
    (cancel_mono i).mp (hy.trans (Category.id_comp _).symm)⟩
  obtain ⟨hf,ht,hl,d,hd,hr⟩ := TranslationFinite.finiteKernel A hA L hL K i hc hz
  obtain ⟨_,_,_,B,_,q,_,_,_,_,⟨deg,su,_,rel⟩,⟨gB,_,hq⟩,hp,hg,dim⟩ :=
    OrbitQuotient.quotient i hA hd ⟨hf,ht,hl,hr⟩
  obtain ⟨N,_,H⟩ := PolarFamily.descent hA L i q hi hc hker hq deg.2.1 su deg.2.2.1 rel
  exact ⟨B,gB,q,d,fun _ b => pull b (classOfPair N),hq,hd,deg,su,hp,hg,dim,
    fun T => (H T).1,fun T => (H T).2.1,fun T => (H T).2.2.2.2,
    fun T => (H T).2.2.1,fun T => (H T).2.2.2.1⟩

theorem result : Specs.GeoVolumeTwo.MOD09.result.{u} := by
  intro k _ A gA hA
  let := hA.1
  let := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨n,i,hi,he⟩ := (MOD01.structureTheorem A hA).2.2
  obtain ⟨C⟩ := LineMaps.projective.1 (Spec (CommRingCat.of k)) n
  obtain ⟨t,ht,_⟩ := LineMaps.projective.2.1 _ n C
  let M := SchemeFoundations.LineBundles.pullbackLineBundle i t.line
  have hM := Ample.converse A.hom M ⟨n,C,t,Over.homMk i he,ht,hi,⟨Iso.refl _⟩⟩
  obtain ⟨D,gD,p,_,j,_,_,deg,su,hp,hg,dim,inj,one,nat,mul,_⟩ := quotientData hA M hM
  have hD := (DualSmooth.result A D hA p deg.2.1 su hp hg dim j inj one nat).2.1
  obtain ⟨X,R,gX,tensor,_,e,em,eo,ec,_,rangeE⟩ :=
    PicArithmetic.result A D hA p deg.2.1 su hp hg dim j inj one nat mul
  have restrict (T) (b : T ⟶ D) :
      R.classify T (b ≫ e) = pull b (classOfPair (pullPair e R.universal)) := by
    have u := R.natural e (𝟙 X)
    rw [Category.comp_id,R.identity,(PicFunctor.onPairs e R.universal R.universal).1] at u
    rw [R.natural,u]
  refine ⟨X,R,gX,D,gD,e,tensor,em,eo,ec,rangeE,hD,dim,restrict,?_⟩
  intro L hL
  obtain ⟨B,gB,q,d,a,hq,hd,dq,sq,pr,irr,dimB,ai,au,an,am,af⟩ := quotientData hA L hL
  have loc := (PolarOpen.result A B hA q dq.2.1 sq pr irr dimB a ai au an am
    X (R.classify X (𝟙 X))).1
  obtain ⟨r,rm,ro,_,compat,rangeR⟩ := PicArithmetic.identityComponent R tensor a an am loc
  obtain ⟨b,hb⟩ := compareOpen r e (rangeR.trans rangeE.symm)
  let f := q ≫ b.hom
  have formula (T) (x : T ⟶ A) : R.classify T ((x ≫ f) ≫ e) = phi A L x := by
    dsimp only [f]
    rw [Category.assoc,Category.assoc,hb,← Category.assoc,compat,af]
  have me : Mono e := Over.mono_of_mono_left e
  have mf : IsMonHom f := PicArithmetic.monHomOfPoints f fun T x y => by
    apply (cancel_mono e).mp
    conv_rhs => rw [MonObj.mul_comp]
    simp only [f,Category.assoc,hb,MonObj.mul_comp]
  have df := changeTarget q b dq
  have : IsIso b.hom.left := ((Over.forget _).mapIso b).isIso_hom
  have sf : Surjective f.left := inferInstanceAs (Surjective (q.left ≫ b.hom.left))
  obtain ⟨dk,crit⟩ := rankCriterion f df
  refine ⟨f,d,⟨hA,hD,mf,sf,dk.1⟩,hd,df,dk,formula,?_,crit⟩
  have eq := formula A (𝟙 A)
  rw [Category.id_comp,restrict,phi,(PicFunctor.functorial (𝟙 A) (𝟙 A) _).1,
    (PicFunctor.onPairs f _ (pullPair e R.universal)).1] at eq
  exact Quotient.exact eq

end GeoVolumeTwo.MOD09
