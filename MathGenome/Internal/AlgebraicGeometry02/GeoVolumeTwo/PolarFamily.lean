import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PolarFamily
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TranslationFinite
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.OrbitQuotient
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RigidPic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Rigid GeoVolumeTwo.TranslationKernel
open GeoVolumeTwo.OrbitQuotient (Cover coverBase coverEpi)
open scoped MonObj GrpObj
universe u
noncomputable section
namespace GeoVolumeTwo.PolarFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {A D T U : SchemeOverRing k}

private lemma singletonCover {f : U ⟶ T} (hf : Cover f) :
    Presieve.ofArrows (fun _ : PUnit.{1} => U.left) (fun _ => f.left) ∈
      Scheme.fpqcPrecoverage T.left := by
  obtain ⟨a,b,c⟩ := hf
  apply Scheme.fppfPrecoverage_le_fpqcPrecoverage
  rw [Presieve.ofArrows_pUnit]
  exact f.left.singleton_mem_fppfPrecoverage

private lemma localLift {q : A ⟶ D} (hq : Cover q) (b : T ⟶ D) :
    ∃ (V : SchemeOverRing k) (f : V ⟶ T) (x : V ⟶ A), Cover f ∧ f ≫ b = x ≫ q := by
  let V : SchemeOverRing k := Over.mk (pullback.snd q.left b.left ≫ T.hom)
  let f : V ⟶ T := Over.homMk (pullback.snd _ _) rfl
  let x : V ⟶ A := Over.homMk (pullback.fst q.left b.left) (by
    change _ = pullback.snd q.left b.left ≫ T.hom
    rw [← Over.w q, ← Over.w b, ← Category.assoc, pullback.condition, Category.assoc])
  refine ⟨V,f,x,coverBase (IsPullback.of_hasPullback q.left b.left) hq,?_⟩
  exact Over.OverMorphism.ext pullback.condition.symm

private lemma liftTwo {q : A ⟶ D} (hq : Cover q) (b c : T ⟶ D) :
    ∃ (V : SchemeOverRing k) (f : V ⟶ T) (x y : V ⟶ A),
      Cover f ∧ f ≫ b = x ≫ q ∧ f ≫ c = y ≫ q := by
  obtain ⟨W,g,x,⟨a,d,e⟩,hx⟩ := localLift hq b
  obtain ⟨V,f,y,⟨a',d',e'⟩,hy⟩ := localLift hq (g ≫ c)
  refine ⟨V,f ≫ g,f ≫ x,y,?_,by rw [Category.assoc,hx,Category.assoc],
    by rw [Category.assoc,hy]⟩
  unfold Cover
  rw [Over.comp_left]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

theorem descent : Specs.GeoVolumeTwo.PolarFamily.descent.{u} := by
  intro k _ A K D _ _ _ hA L i q _ hclosed kernel hmon flat surj lfp orbits
  have := hA.1
  have := hA.2
  have : Mono i := Over.mono_of_mono_left i
  have hq : Cover q := ⟨flat,surj,lfp⟩
  let e := groupUnit A
  obtain ⟨G,_,hm,_,_,_,_,hp,_⟩ := RigidPic.groups e
  let := G
  have law (V : SchemeOverRing k) (a b : V ⟶ A) :
      phi A L (a * b) = phi A L a * phi A L b :=
    ((homomorphism A hA L V).2.1 a b).trans (hm V _ _).symm
  -- Two lifts give the same class exactly on the orbit relation.
  have eqv (V : SchemeOverRing k) (x y : V ⟶ A) :
      x ≫ q = y ≫ q ↔ phi A L x = phi A L y := by
    have test (a : V ⟶ A) : phi A L a = neutral A V ↔ phi A L (a * x) = phi A L x := by
      rw [law, ← (homomorphism A hA L V).1]
      exact ⟨fun h => by rw [h, ← law, one_mul], fun h => mul_right_cancel
        (h.trans (by rw [← law, one_mul]))⟩
    rw [orbits]
    constructor
    · rintro ⟨z,rfl⟩
      exact ((test _).mp ((kernel V _).mp ⟨z,rfl,fun _ h => (cancel_mono i).mp h⟩)).symm
    · intro h
      obtain ⟨z,hz,_⟩ := (kernel V (y * x⁻¹)).mpr ((test _).mpr (by
        rw [mul_assoc,inv_mul_cancel,mul_one,h]))
      exact ⟨z,by rw [hz,mul_assoc,inv_mul_cancel,mul_one]⟩
  let M := family A L
  obtain ⟨p,ha,_⟩ := RigidPic.descent e (U := fun _ : PUnit.{1} => A)
    (fun _ => q) (singletonCover hq) (fun _ => classOfPair M)
    (fun _ _ V x y h => (eqv V x y).mp h)
  have hM : pull q p = classOfPair M := ha .unit
  let P := Quotient.out (s := relation e D) p
  have hP : classOfPair P = p := Quotient.out_eq _
  refine ⟨P,?_,?_⟩
  · apply Quotient.exact (s := relation e A)
    change classOfPair (pullPair q P) = classOfPair M
    rw [← (PicFunctor.onPairs q P P).1,hP,hM]
  have fac (V : SchemeOverRing k) (x : V ⟶ A) : pull (x ≫ q) (classOfPair P) = phi A L x := by
    rw [(PicFunctor.functorial q x _).2,hP,hM]
    rfl
  intro T
  refine ⟨?_,?_,?_,fac T,fun U f b => (PicFunctor.functorial b f _).2⟩
  · intro b c h
    obtain ⟨V,f,x,y,hf,hx,hy⟩ := liftTwo hq b c
    have := coverEpi hf
    have he := congrArg (pull (e := e) f) h
    change pull f (pull b (classOfPair P)) = pull f (pull c (classOfPair P)) at he
    rw [← (PicFunctor.functorial b f _).2, ← (PicFunctor.functorial c f _).2,
      hx,hy,fac,fac] at he
    exact (cancel_epi f).mp (hx.trans (((eqv V x y).mpr he).trans hy.symm))
  · exact (congrArg (fun z : T ⟶ D => pull z (classOfPair P))
      (MonObj.one_comp (X := T) q)).symm.trans ((fac T 1).trans (homomorphism A hA L T).1)
  · intro b c
    obtain ⟨V,f,x,y,hf,hx,hy⟩ := liftTwo hq b c
    have sep (a d : PicRigid e T) (h : pull f a = pull f d) : a = d := by
      have hh := RigidPic.descent e (U := fun _ : PUnit.{1} => V) (fun _ => f)
        (singletonCover hf) (fun _ => pull f d) (by
          intro _ _ W r s hrs
          rw [← (PicFunctor.functorial f r _).2, ← (PicFunctor.functorial f s _).2,hrs])
      exact hh.unique (fun _ => h) (fun _ => rfl)
    apply sep
    change pull f (pull (b * c) (classOfPair P)) =
      pull f (product (pull b (classOfPair P)) (pull c (classOfPair P)))
    rw [← hm, (hp f).2, ← (PicFunctor.functorial (b * c) f _).2,
      ← (PicFunctor.functorial b f _).2, ← (PicFunctor.functorial c f _).2,
      MonObj.comp_mul,hx,hy,← MonObj.mul_comp,fac,fac,fac,law]

/-- The ample case, constructing the kernel and the quotient as well. -/
theorem ofAmple [GrpObj A] (hA : IsAbelianVariety A) :
    letI := hA.1
    letI := QuasiCompact.compactSpace_of_compactSpace A.hom
    ∀ L : LineBundle A.left, IsAmple L →
    ∃ (K D : SchemeOverRing k) (_ : GrpObj K) (_ : GrpObj D)
      (i : K ⟶ A) (q : A ⟶ D) (P : Pair (groupUnit A) D),
      IsMonHom i ∧ IsClosedImmersion i.left ∧
      (∀ (T : SchemeOverRing k) (x : T ⟶ A),
        (∃! y : T ⟶ K, y ≫ i = x) ↔ phi A L x = neutral A T) ∧
      IsMonHom q ∧ IsFinite q.left ∧ Flat q.left ∧ Surjective q.left ∧
      (∀ (V : SchemeOverRing k) (x y : V ⟶ A),
        x ≫ q = y ≫ q ↔ ∃ h : V ⟶ K, (h ≫ i) * x = y) ∧
      EquivPair (pullPair q P) (family A L) ∧
      ∀ T : SchemeOverRing k,
        let j := fun b : T ⟶ D => pull b (classOfPair P)
        Function.Injective j ∧ j 1 = neutral A T ∧
        (∀ b c, j (b * c) = product (j b) (j c)) ∧
        (∀ x : T ⟶ A, j (x ≫ q) = phi A L x) ∧
        ∀ (U : SchemeOverRing k) (f : U ⟶ T) (b : T ⟶ D),
          pull (f ≫ b) (classOfPair P) = pull f (j b) := by
  let := hA.1
  let := QuasiCompact.compactSpace_of_compactSpace A.hom
  intro L hL
  obtain ⟨K,gK,i,hi,hc,hker⟩ := closedKernel A hA L
  have : Mono i := Over.mono_of_mono_left i
  have hz := (hker K i).mp ⟨𝟙 K,Category.id_comp _,fun y hy =>
    (cancel_mono i).mp (hy.trans (Category.id_comp _).symm)⟩
  obtain ⟨hfin,hflat,hpres,d,hd,hr⟩ := TranslationFinite.finiteKernel A hA L hL K i hc hz
  obtain ⟨_,_,_,D,_,q,_,_,_,_,⟨⟨fin,fl,lp,_⟩,su,_,rel⟩,⟨gD,_,hq⟩,_⟩ :=
    OrbitQuotient.quotient i hA hd ⟨hfin,hflat,hpres,hr⟩
  obtain ⟨P,hP⟩ := descent hA L i q hi hc hker hq fl su lp rel
  exact ⟨K,D,gK,gD,i,q,P,hi,hc,hker,hq,fin,fl,su,rel,hP⟩

end GeoVolumeTwo.PolarFamily
