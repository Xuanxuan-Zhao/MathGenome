import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD06
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RigidPic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.LocalRing.Pullback
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicFunctor
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicTangent
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.KrullDimension.Zero

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GeoVolumeTwo.PicDeformation GeoVolumeTwo.Rigid
open scoped AlgebraicGeometry TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.PicTangent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k F : Type u} [Field k] [Field F] [Algebra k F] (D : Layer k F)

/-- The kernel condition in Layer implies square-zero even before base change. -/
lemma square : RingHom.ker D.q ^ 2 = ⊥ := by
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  obtain ⟨i,rfl⟩ := (D.ker b).mp hb
  change D.q a = 0 at ha
  rw [D.action, ha, map_zero, zero_smul, map_zero]
  exact Ideal.zero_mem _

lemma pushout_square {A B C T : CommRingCat.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ T} {j : C ⟶ T}
    (h : IsPushout f g i j) (hf : Function.Surjective f)
    (hs : RingHom.ker f.hom ^ 2 = ⊥) : RingHom.ker j.hom ^ 2 = ⊥ := by
  let J := (RingHom.ker f.hom).map g.hom
  let q := Ideal.Quotient.mk J
  let a : {a : A →+* C ⧸ J // RingHom.ker f.hom ≤ RingHom.ker a} :=
    ⟨q.comp g.hom, fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)⟩
  let b := CommRingCat.ofHom (f.hom.liftOfSurjective hf a)
  have he : f ≫ b = g ≫ CommRingCat.ofHom q := by
    ext x
    exact f.hom.liftOfSurjective_comp_apply hf a x
  have hl : RingHom.ker j.hom ≤ J := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (CommRingCat.ofHom q) x = 0
    rw [← h.inr_desc b _ he, CommRingCat.comp_apply]
    change j x = 0 at hx
    rw [hx, map_zero]
  apply eq_bot_iff.mpr
  have hj : J ^ 2 = ⊥ := by unfold J; rw [← Ideal.map_pow, hs, Ideal.map_bot]
  rw [sq, eq_bot_iff, Ideal.mul_le] at hj
  rw [sq, Ideal.mul_le]
  exact fun x hx y hy => hj _ (hl hx) _ (hl hy)

lemma transfer_square {A B : CommRingCat.{u}} (f : A ⟶ B)
    (hs : RingHom.ker f.hom ^ 2 = ⊥) :
    RingHom.ker (Spec.map f).appTop.hom ^ 2 = ⊥ := by
  rw [sq, eq_bot_iff, Ideal.mul_le]
  rw [sq, eq_bot_iff, Ideal.mul_le] at hs
  have aux (x) (hx : (Spec.map f).appTop x = 0) :
      (Scheme.ΓSpecIso A).hom x ∈ RingHom.ker f.hom := by
    change f _ = 0
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_naturality,
      CommRingCat.comp_apply, hx, map_zero]
  intro x hx y hy
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).1
  rw [map_mul, map_zero]
  exact hs _ (aux x hx) _ (aux y hy)

lemma closed : IsClosedImmersion (arrow D.q).left :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom D.q.toRingHom) D.onto

lemma base_square {X Y : Scheme.{u}} {i : X ⟶ Y}
    {p : X ⟶ (test k D.R).left} {r : Y ⟶ (test k D.B).left}
    (h : IsPullback i p r (arrow D.q).left) : i.ker ^ 2 = ⊥ := by
  have := closed D
  have : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsAffine (test k D.R).left := inferInstanceAs (IsAffine (Spec _))
  have : IsAffine (test k D.B).left := inferInstanceAs (IsAffine (Spec _))
  apply Scheme.IdealSheafData.ext
  funext U
  change i.ker.ideal U ^ 2 = ⊥
  let V := U.val
  have : IsAffine V.toScheme := U.property
  let W : V.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have he : (⟨V.ι ''ᵁ W.val, W.property.image_of_isOpenImmersion _⟩ : Y.affineOpens) = U :=
    Subtype.ext V.ι_image_top
  suffices hh : (i ∣_ V).ker.ideal W ^ 2 = ⊥ by
    rw [Scheme.ker_morphismRestrict_ideal] at hh
    exact Eq.mp (congrArg (fun W : Y.affineOpens => i.ker.ideal W ^ 2 = ⊥) he) hh
  rw [Scheme.Hom.ker_apply]
  have hp := isPushout_appTop_of_isPullback ((isPullback_morphismRestrict i V).paste_vert h).flip
  exact pushout_square hp
    (IsClosedImmersion.isAffine_surjective_of_isAffine _).2
    (transfer_square (CommRingCat.ofHom D.q.toRingHom) (square D))

lemma smallB : Subsingleton (test k D.B).left :=
  Ring.KrullDimLE.subsingleton_primeSpectrum D.B

lemma smallR : Subsingleton (test k D.R).left := by
  have := closed D
  have := smallB D
  exact Function.Injective.subsingleton (arrow D.q).left.isClosedEmbedding.injective

open SchemeFoundations.LineBundles (unit pullbackPic pullbackPicClass pullbackPicClass_comp
  pullbackPicClass_id pullbackLineBundle)
lemma local_pic {Y : Scheme.{u}} [Subsingleton Y] [Nonempty Y] (b : Pic Y) : b = 1 := by
  refine Quotient.inductionOn (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _) b fun L => ?_
  obtain ⟨U,hx,⟨i⟩⟩ := L.property (Classical.arbitrary Y)
  have ht : U = ⊤ := top_unique fun x _ => (Subsingleton.elim (Classical.arbitrary Y) x) ▸ hx
  subst U
  let j := (⊤ : Y.Opens).ι
  have : IsIso j := Y.topIso.isIso_hom
  have hi : pullbackPicClass j (picClass L) = 1 :=
    Quotient.sound ⟨(Scheme.Modules.restrictFunctorIsoPullback j).symm.app L.val ≪≫ i⟩
  change picClass L = 1
  rw [← pullbackPicClass_id Y (picClass L), ← IsIso.inv_hom_id j,
    pullbackPicClass_comp, hi]
  exact map_one (pullbackPic (inv j))

lemma inhabitedR : Nonempty (test k D.R).left :=
  ⟨(arrow D.res).left (Classical.arbitrary (Spec (CommRingCat.of F)))⟩
lemma inhabitedB : Nonempty (test k D.B).left :=
  ⟨(arrow D.q).left (inhabitedR D).some⟩

lemma lift_section_unit (a : Γ((test k D.R).left, ⊤)) (ha : IsUnit a) :
    ∃ b : Γ((test k D.B).left, ⊤), IsUnit b ∧ (arrow D.q).left.appTop b = a := by
  have := closed D
  have : IsAffine (test k D.B).left := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨b,hb⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine
    (arrow D.q).left).2 a
  refine ⟨b, ?_, hb⟩
  let e := (Scheme.ΓSpecIso (CommRingCat.of D.B)).hom
  let g := (Scheme.ΓSpecIso (CommRingCat.of D.R)).hom
  have nt : Nontrivial D.R := D.residue.nontrivial
  have : IsLocalHom D.q.toRingHom := IsLocalHom.of_surjective _ D.onto
  have he : D.q.toRingHom (e b) = g a := by
    change CommRingCat.ofHom D.q.toRingHom (e b) = _
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
    exact congrArg g hb
  have hu := (isUnit_map_iff D.q.toRingHom (e b)).mp (he.symm ▸ ha.map g.hom)
  let z := Scheme.ΓSpecIso (CommRingCat.of D.B)
  have ht : z.inv (e b) = b := by rw [← CommRingCat.comp_apply, show e ≫ z.inv = 𝟙 _ from z.hom_inv_id]; rfl
  exact ht ▸ hu.map z.inv.hom

open private scale scale_comp scale_pull scale_nat coeff scale_unit coeff_mul from
  MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicFunctor
open PicFunctor (forgetFrame forget_injective forget_lineClass pull_lineClass)
variable {A : SchemeOverRing k} [GrpObj A]

lemma forget_local {T : SchemeOverRing k} [Subsingleton T.left] [Nonempty T.left]
    (L : LineBundle (space A T)) :
    forgetFrame (lineClass (groupUnit A) T L) = picClass L := by
  rw [forget_lineClass, local_pic (pullbackPicClass (mark (groupUnit A) T) (picClass L)), inv_one,
    show pullbackPicClass (proj A T) 1 = 1 from map_one (pullbackPic _), mul_one]

lemma scalar_aut (rig : Specs.GeoVolumeTwo.RigidPic.rigidity.{u})
    (hA : IsAbelianVariety A) (L : LineBundle (space A (test k D.R)))
    (e : L.val ≅ L.val) :
    ∃ a : Γ((test k D.R).left, ⊤), IsUnit a ∧
      e.hom = scale L.val ((proj A _).appTop a) := by
  let T := test k D.R
  have := smallR D
  have := inhabitedR D
  let m := mark (groupUnit A) T
  let p := proj A T
  let M := Scheme.Modules.pullback m
  have h : picClass (pullbackLineBundle m L) =
      picClass (SchemeFoundations.LineBundles.trivialLineBundle T.left) :=
    (local_pic _).trans (local_pic _).symm
  obtain ⟨b⟩ := Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (a := pullbackLineBundle m L) (b := SchemeFoundations.LineBundles.trivialLineBundle T.left) h
  let f : M.obj L.val ≅ unit T.left := b
  let i := f.symm ≪≫ M.mapIso e ≪≫ f
  let a := coeff i.hom
  have ha : IsUnit a := ⟨⟨a, coeff i.inv, coeff_mul _ _ i.inv_hom_id,
    coeff_mul _ _ i.hom_inv_id⟩, rfl⟩
  refine ⟨a, ha, ?_⟩
  let t : L.val ≅ L.val :=
    ⟨scale _ (p.appTop a), scale _ (p.appTop (coeff i.inv)),
      scale_comp _ _ _ (by rw [← map_mul, coeff_mul _ _ i.hom_inv_id, map_one]),
      scale_comp _ _ _ (by rw [← map_mul, coeff_mul _ _ i.inv_hom_id, map_one])⟩
  have ht : M.map t.hom = M.map e.hom := by
    change (Scheme.Modules.pullback m).map (scale _ _) = _
    rw [scale_pull, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      show m ≫ p = 𝟙 _ from mark_proj _ _, Scheme.Hom.id_appTop, CommRingCat.id_apply]
    apply (cancel_mono f.hom).mp
    rw [scale_nat, scale_unit]
    simp [i]
  have := hA.1
  have := hA.2
  have hr := rig (groupUnit A) T ⟨L,f⟩ (e ≪≫ t.symm) (by
    change M.map (e.hom ≫ t.inv) ≫ f.hom = f.hom
    rw [Functor.map_comp, ← ht, ← Functor.map_comp, t.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp])
  change e.hom ≫ t.inv = 𝟙 _ at hr
  change e.hom = t.hom
  simpa using congrArg (fun g => g ≫ t.hom) hr

/-- Correct a mismatch of markings by lifting its scalar from the test ring. -/
lemma adjust (rig : Specs.GeoVolumeTwo.RigidPic.rigidity.{u})
    (hA : IsAbelianVariety A)
    [IsClosedImmersion (testMap A (arrow D.q))]
    {hs : (testMap A (arrow D.q)).ker ^ 2 = ⊥}
    {L : LineBundle (space A (test k D.R))}
    (M N : MarkedLineLift (testMap A (arrow D.q)) hs L)
    (j : M.line.val ≅ N.line.val) : Nonempty (M ≅ N) := by
  let i := testMap A (arrow D.q)
  let P := Scheme.Modules.pullback i
  let p := proj A (test k D.B)
  let r := proj A (test k D.R)
  let e : L.val ≅ L.val := N.marking.symm ≪≫ (P.mapIso j).symm ≪≫ M.marking
  obtain ⟨a,ha,he⟩ := scalar_aut D rig hA L e
  obtain ⟨b,hb,hba⟩ := lift_section_unit D a ha
  let u := hb.unit
  let t : N.line.val ≅ N.line.val :=
    ⟨scale _ (p.appTop b), scale _ (p.appTop (↑u⁻¹ : Γ((test k D.B).left, ⊤))),
      scale_comp _ _ _ (by rw [← map_mul, show (↑u⁻¹ : Γ((test k D.B).left, ⊤)) * b = 1
        from u.inv_val, map_one]),
      scale_comp _ _ _ (by rw [← map_mul, show b * (↑u⁻¹ : Γ((test k D.B).left, ⊤)) = 1
        from u.val_inv, map_one])⟩
  have ht : P.map t.hom ≫ N.marking.hom = N.marking.hom ≫ e.hom := by
    change (Scheme.Modules.pullback i).map (scale _ _) ≫ _ = _
    have comm : i ≫ p = r ≫ (arrow D.q).left := pullback.lift_snd _ _ _
    rw [scale_pull, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, comm,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hba, scale_nat, he]
  suffices f : Nonempty (M ⟶ N) by exact ⟨asIso f.some⟩
  refine ⟨⟨j ≪≫ t, ?_⟩⟩
  change P.map (j.hom ≫ t.hom) ≫ _ = _
  rw [Functor.map_comp, Category.assoc, ht]
  simp [e]

lemma local_equal {T : SchemeOverRing k} [Subsingleton T.left] [Nonempty T.left]
    (L N : LineBundle (space A T)) :
    lineClass (groupUnit A) T L = lineClass (groupUnit A) T N ↔ Nonempty (L.val ≅ N.val) := by
  rw [← (forget_injective (e := groupUnit A) (T := T)).eq_iff, forget_local, forget_local]
  exact ⟨fun h => Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (a := L) (b := N) h, fun h => Quotient.sound h⟩

lemma markings_of_rigidity (rig : Specs.GeoVolumeTwo.RigidPic.rigidity.{u}) :
    Specs.GeoVolumeTwo.PicTangent.markings.{u} := by
  intro k F _ _ _ D A _ hA
  have := closed D
  have := smallB D
  have := smallR D
  have := inhabitedB D
  have := inhabitedR D
  let i := testMap A (arrow D.q)
  have h : IsPullback i (proj A (test k D.R)) (proj A (test k D.B)) (arrow D.q).left := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback A.hom _)
    rw [Over.w]
    unfold i testMap
    rw [pullback.lift_fst]
    exact IsPullback.of_hasPullback _ _
  have hc : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  have hs := base_square D h
  refine ⟨hc,hs,?_⟩
  intro L
  let Y : LineLifting.Thickening := ⟨_, _, i, hc, hs⟩
  let B := Fiber D A (lineClass (groupUnit A) _ L)
  let f : Y.Lift L → B := fun M => ⟨lineClass (groupUnit A) _ M.line, by
    rw [pull_lineClass, local_equal]
    exact ⟨M.marking⟩⟩
  have bij (M N : Y.Lift L) : f M = f N ↔ Nonempty (M ≅ N) := by
    rw [Subtype.ext_iff]
    change lineClass (groupUnit A) _ M.line = lineClass (groupUnit A) _ N.line ↔ _
    rw [local_equal]
    exact ⟨fun ⟨j⟩ => adjust D rig hA M N j, fun ⟨j⟩ => ⟨j.hom.val⟩⟩
  let g : Y.LiftClasses L → B :=
    Quotient.lift (s := isIsomorphicSetoid _) f (fun M N => (bij M N).mpr)
  have hg : Function.Bijective g := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ (s₁ := isIsomorphicSetoid _) (s₂ := isIsomorphicSetoid _)
        x y fun M N he => ?_
      exact Quotient.sound ((bij M N).mp he)
    · rintro ⟨a,ha⟩
      let Q := Quotient.out (s := relation (groupUnit A) (test k D.B)) a
      have hq : lineClass (groupUnit A) _ Q.line = a := by
        apply forget_injective
        rw [forget_local]
        exact congrArg forgetFrame (show classOfPair Q = a from Quotient.out_eq _)
      rw [← hq, pull_lineClass, local_equal] at ha
      obtain ⟨m⟩ := ha
      exact ⟨LineLifting.Thickening.liftClass (D := Y) (L := L) ⟨Q.line,m⟩,
        Subtype.ext hq⟩
  exact ⟨Equiv.ofBijective g hg, fun _ => rfl⟩

open LineLifting
open scoped TensorProduct

lemma test_square (A : SchemeOverRing k) :
    IsPullback (testMap A (arrow D.q)) (proj A (test k D.R)) (proj A (test k D.B))
      (arrow D.q).left := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback A.hom _)
  rw [Over.w]
  unfold testMap
  rw [pullback.lift_fst]
  exact IsPullback.of_hasPullback _ _

def thick (A : SchemeOverRing k) : Thickening where
  X := space A (test k D.R)
  Y := space A (test k D.B)
  i := testMap A (arrow D.q)
  closed := by
    have := closed D
    exact MorphismProperty.of_isPullback (test_square D A).flip inferInstance
  sq := base_square D (test_square D A)

variable {D} {E : Layer k F}

def thickMap (A : SchemeOverRing k) (f : Change D E) :
    Thickening.Map (thick E A) (thick D A) where
  f := testMap A (arrow f.bot)
  g := testMap A (arrow f.top)
  comm := by
    have he : (arrow E.q).left ≫ (arrow f.top).left = (arrow f.bot).left ≫ (arrow D.q).left := by
      change Spec.map (CommRingCat.ofHom E.q.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.top.toRingHom) =
        Spec.map (CommRingCat.ofHom f.bot.toRingHom) ≫ Spec.map (CommRingCat.ofHom D.q.toRingHom)
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext x
      exact f.square x
    change testMap A _ ≫ testMap A _ = testMap A _ ≫ testMap A _
    apply pullback.hom_ext <;> simp [testMap, proj, he]

def rep {T : SchemeOverRing k} (a : P A T) : LineBundle (space A T) :=
  (Quotient.out (s := relation (groupUnit A) T) a).line

lemma rep_class {T : SchemeOverRing k} [Subsingleton T.left] [Nonempty T.left]
    (a : P A T) : lineClass (groupUnit A) T (rep a) = a := by
  apply forget_injective
  rw [forget_local]
  exact congrArg forgetFrame (Quotient.out_eq (s := relation (groupUnit A) T) a)

variable {a : P A (test k D.R)}

def marked (x : Fiber D A a) : (thick D A).Lift (rep a) where
  line := rep x.val
  marking := by
    have := smallB D
    have := smallR D
    have := inhabitedB D
    have := inhabitedR D
    have he : lineClass (groupUnit A) _ (pullbackLineBundle (testMap A (arrow D.q))
        (rep x.val)) = lineClass (groupUnit A) _ (rep a) := by
      rw [← pull_lineClass, rep_class, rep_class, x.property]
    exact ((local_equal _ _).mp he).some

lemma marked_eq (x : Fiber D A a) :
    lineClass (groupUnit A) (test k D.B) (marked x).line = x.val := by
  have := smallB D
  have := inhabitedB D
  exact rep_class _

lemma fiber_of_lift (M : (thick D A).Lift (rep a)) :
    ∃ x : Fiber D A a, Nonempty (M.line.val ≅ (marked x).line.val) := by
  have := smallR D
  have := inhabitedR D
  have := smallB D
  have := inhabitedB D
  have he : pull (arrow D.q) (lineClass (groupUnit A) (test k D.B) M.line) = a := by
    rw [pull_lineClass]
    exact ((local_equal _ (rep a)).mpr ⟨M.marking⟩).trans (rep_class a)
  let x : Fiber D A a := ⟨_, he⟩
  exact ⟨x, (local_equal _ _).mp (marked_eq x).symm⟩

lemma diff_principal (rig : Specs.GeoVolumeTwo.RigidPic.rigidity.{u})
    (hA : IsAbelianVariety A)
    {c : ClassMap (thick D A).X} {d : (thick D A).Diff}
    (hd : (thick D A).Principal c d) (x : Fiber D A a) :
    Function.Bijective (fun y : Fiber D A a => d _ (marked x) (marked y)) := by
  have := smallB D
  have := inhabitedB D
  have : IsClosedImmersion (testMap A (arrow D.q)) := (thick D A).closed
  constructor
  · intro y z h
    have hz := (hd _ (marked x) (marked y)).2.2.1 (marked z)
    rw [← show d _ (marked x) (marked y) = d _ (marked x) (marked z) from h] at hz
    obtain ⟨j⟩ := (hd _ (marked y) (marked z)).2.1.mp
      (add_left_cancel (hz.trans (add_zero _).symm))
    apply Subtype.ext
    rw [← marked_eq y, ← marked_eq z, local_equal]
    exact ⟨j.val⟩
  · intro b
    obtain ⟨M,hM⟩ := (hd _ (marked x) (marked x)).2.2.2 b
    obtain ⟨y,⟨j⟩⟩ := fiber_of_lift M
    obtain ⟨e⟩ := adjust D rig hA M (marked y) j
    refine ⟨y, ?_⟩
    change d _ (marked x) (marked y) = b
    rw [← (hd _ (marked x) M).2.2.1 (marked y),
      (hd _ M (marked y)).2.1.mpr ⟨e.hom⟩, add_zero, hM]

lemma same_marked (rig : Specs.GeoVolumeTwo.RigidPic.rigidity.{u})
    (hA : IsAbelianVariety A) {L : LineBundle (thick D A).X}
    {M N : (thick D A).Lift L}
    (h : lineClass (groupUnit A) (test k D.B) M.line = lineClass (groupUnit A) _ N.line) :
    Nonempty (M ⟶ N) := by
  have : IsClosedImmersion (testMap A (arrow D.q)) := (thick D A).closed
  have := smallB D
  have := inhabitedB D
  obtain ⟨j⟩ := (local_equal _ _).mp h
  obtain ⟨e⟩ := adjust D rig hA M N j
  exact ⟨e.hom⟩

lemma diff_natural (rig : Specs.GeoVolumeTwo.RigidPic.rigidity.{u})
    (hA : IsAbelianVariety A) (f : Change D E)
    {o d e o' d' e'} {c' : ClassMap (thick E A).X}
    (hd' : (thick E A).Principal c' d')
    (hn : Thickening.Natural (thickMap A f) o o' d d' e e') :
    ∃ (p : Pull (thickMap A f).f)
      (r : (thick D A).ideal ⟶ (direct (thickMap A f).f).obj (thick E A).ideal),
      (∀ U t, (thick E A).val _ (r.hom.app (Opposite.op U) t) =
        (thickMap A f).g.appLE _ _ (Thickening.inverseOpen (thickMap A f) U)
          ((thick D A).val U t)) ∧
      ∀ a b (x y : Fiber D A a) (x' y' : Fiber E A b),
        pull (arrow f.top) x.val = x'.val → pull (arrow f.top) y.val = y'.val →
        p.map 1 _ _ r (d _ (marked x) (marked y)) = d' _ (marked x') (marked y') := by
  obtain ⟨p,r,hr,h⟩ := hn
  refine ⟨p,r,hr,?_⟩
  intro a b x y x' y' hx hy
  have := smallR E
  have := inhabitedR E
  have := smallB E
  have := inhabitedB E
  have hb : pull (arrow f.bot) a = b := by
    have comm : arrow f.bot ≫ arrow D.q = arrow E.q ≫ arrow f.top := by
      ext1
      change Spec.map (CommRingCat.ofHom f.bot.toRingHom) ≫ Spec.map (CommRingCat.ofHom D.q.toRingHom) =
        Spec.map (CommRingCat.ofHom E.q.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.top.toRingHom)
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext t
      exact (f.square t).symm
    rw [← x.property, ← (PicFunctor.functorial (arrow D.q) (arrow f.bot) x.val).2,
      comm, (PicFunctor.functorial (arrow f.top) (arrow E.q) x.val).2, hx, x'.property]
  have hl : lineClass (groupUnit A) _ (pullbackLineBundle (testMap A (arrow f.bot)) (rep a)) =
      lineClass (groupUnit A) _ (rep b) := by
    have := smallR D
    have := inhabitedR D
    rw [← pull_lineClass, rep_class, rep_class, hb]
  obtain ⟨l⟩ := (local_equal _ _).mp hl
  obtain ⟨_,lift,nat⟩ := h (rep a) (rep b) l
  obtain ⟨M,j,hj⟩ := lift (marked x)
  obtain ⟨N,k',hk⟩ := lift (marked y)
  have aux (z : Fiber D A a) (w : Fiber E A b) (hz : pull (arrow f.top) z.val = w.val)
      (Z : (thick E A).Lift (rep b))
      (t : (modulePullback (thickMap A f).g).obj (marked z).line.val ≅ Z.line.val) :
      d' _ Z (marked w) = 0 := by
    apply (hd' _ _ _).2.1.mpr
    apply same_marked rig hA
    rw [marked_eq, ← hz, ← marked_eq z, pull_lineClass, local_equal]
    exact ⟨t.symm⟩
  rw [(nat _ _ _ hj).1 _ _ _ hk]
  have h1 := (hd' _ M N).2.2.1 (marked y')
  have h2 := (hd' _ M (marked x')).2.2.1 (marked y')
  rw [aux y y' hy N k', add_zero] at h1
  rw [aux x x' hx M j, zero_add] at h2
  exact h1.trans h2.symm

variable (A) (X : SchemeOverRing F)

/-- The remaining coefficient comparison must commute with the actual
boundary-compatible pullbacks of MOD06. -/
structure Coefficients where
  iso : ∀ D : Layer k F, Coh (thick D A).ideal 1 ≃+ (H X ⊗[F] D.I)
  natural : ∀ {D E : Layer k F} (f : Change D E) (p : Pull (thickMap A f).f)
    (r : (thick D A).ideal ⟶ (direct (thickMap A f).f).obj (thick E A).ideal),
    (∀ U t, (thick E A).val _ (r.hom.app (Opposite.op U) t) =
        (thickMap A f).g.appLE _ _ (Thickening.inverseOpen (thickMap A f) U)
          ((thick D A).val U t)) →
    ∀ t, iso E (p.map 1 _ _ r t) = TensorProduct.map LinearMap.id f.lin (iso D t)

lemma coordinates (rig : Specs.GeoVolumeTwo.RigidPic.rigidity.{u})
    (lifting : Specs.GeoVolumeTwo.MOD06.lifting.{u})
    (hA : IsAbelianVariety A) (e : Coefficients A X) :
    ∃ d : Delta A X, Principal A X d ∧ Natural A X d := by
  obtain ⟨c,o,d,t,_,_,hd,_,_,hn⟩ := lifting
  refine ⟨fun D a x y => e.iso D (d (thick D A) _ (marked x) (marked y)), ?_, ?_⟩
  · intro D a x
    refine ⟨(e.iso D).bijective.comp (diff_principal rig hA (hd _) x), ?_⟩
    intro y z
    rw [← map_add, (hd _ _ _ _).2.2.1]
  · intro D E f a b x y x' y' hx hy
    obtain ⟨p,r,hr,h⟩ := diff_natural rig hA f (hd _) (hn _ _ (thickMap A f))
    dsimp only
    rw [← h _ _ x y x' y' hx hy, e.natural f p r hr]

section Double
variable (D : Layer k F)

abbrev Double := D.q.pullback D.q

lemma double_art : IsArtinianRing (Double D) := by
  let diag : D.B →+* Double D :=
    (RingHom.id D.B |>.prod (RingHom.id D.B)).codRestrict (Double D).toSubring (fun _ => rfl)
  let := diag.toAlgebra
  let t : Double D →ₗ[D.B] D.B × D.B :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have : Module.Finite D.B (Double D) := Module.Finite.of_injective t Subtype.val_injective
  exact IsArtinianRing.of_finite D.B _

lemma double_local : IsLocalRing (Double D) := by
  have nt : Nontrivial D.R := D.residue.nontrivial
  have : IsLocalHom D.q.toRingHom := IsLocalHom.of_surjective _ D.onto
  exact RingHom.isLocalRing_pullback D.q.toRingHom D.q.toRingHom

lemma q_inc (i : D.I) : D.q (D.inc i) = 0 := (D.ker _).mpr ⟨i,rfl⟩

/-- Two independent copies of the same kernel over a common quotient. -/
def doubled : Layer k F where
  B := Double D
  R := D.R
  art := double_art D
  localB := double_local D
  q := D.q.comp (D.q.pullbackFst D.q)
  res := D.res
  onto := D.onto.comp (AlgHom.surjective_pullbackFst_of_surjective _ _ D.onto)
  residue := D.residue
  I := D.I × D.I
  inc :=
    { toFun := fun i => ⟨(D.inc i.1, D.inc i.2), (q_inc D _).trans (q_inc D _).symm⟩
      map_zero' := Subtype.ext (Prod.ext (map_zero D.inc) (map_zero D.inc))
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add D.inc _ _) (map_add D.inc _ _)) }
  inj := fun _ _ h => Prod.ext (D.inj (congrArg (fun z : Double D => z.val.1) h))
    (D.inj (congrArg (fun z : Double D => z.val.2) h))
  ker := by
    intro z
    change D.q z.val.1 = 0 ↔ _
    constructor
    · intro hz
      obtain ⟨a,ha⟩ := (D.ker _).mp hz
      obtain ⟨b,hb⟩ := (D.ker _).mp ((show D.q z.val.1 = D.q z.val.2 from z.property).symm.trans hz)
      exact ⟨(a,b), Subtype.ext (Prod.ext ha hb)⟩
    · rintro ⟨i,rfl⟩
      exact q_inc D _
  action := by
    intro z i
    refine Subtype.ext (Prod.ext (D.action _ _) ?_)
    change z.val.2 * D.inc i.2 = D.inc (D.res (D.q z.val.1) • i.2)
    rw [D.action, show D.q z.val.1 = D.q z.val.2 from z.property]

def fstChange : Change (doubled D) D where
  top := D.q.pullbackFst D.q
  bot := AlgHom.id _ _
  lin := LinearMap.fst _ _ _
  square _ := rfl
  closed _ := rfl
  kernel _ := rfl

def sndChange : Change (doubled D) D where
  top := D.q.pullbackSnd D.q
  bot := AlgHom.id _ _
  lin := LinearMap.snd _ _ _
  square z := (show D.q z.val.1 = D.q z.val.2 from z.property).symm
  closed _ := rfl
  kernel _ := rfl

variable (s : D.R →ₐ[k] D.B) (hs : Function.RightInverse s D.q)
include hs in
lemma diff_mul (a b c d : D.B) (h : D.q a = D.q b) (h' : D.q c = D.q d) :
    (a + b - s (D.q a)) * (c + d - s (D.q c)) =
    a*c + b*d - s (D.q (a*c)) := by
  have z (x y : D.B) (hx : D.q x = 0) (hy : D.q y = 0) : x*y = 0 := by
    obtain ⟨i,rfl⟩ := (D.ker _).mp hy
    rw [D.action, hx, map_zero, zero_smul, map_zero]
  have p := z (a - s (D.q a)) (d - s (D.q c)) (by rw [map_sub, hs _, sub_self])
    (by rw [map_sub, hs _, h', sub_self])
  have q := z (b - s (D.q a)) (c - s (D.q c)) (by rw [map_sub, hs _, h, sub_self])
    (by rw [map_sub, hs _, sub_self])
  rw [map_mul, map_mul]
  linear_combination p + q

def sumChange (hs : Function.RightInverse s D.q) : Change (doubled D) D where
  top :=
    { toFun := fun z : Double D => z.val.1 + z.val.2 - s (D.q z.val.1)
      map_zero' := by change (0 : D.B) + 0 - s (D.q 0) = 0; simp
      map_one' := by change (1 : D.B) + 1 - s (D.q 1) = 1; simp
      map_add' := by
        intro a b
        change (a.val.1 + b.val.1) + (a.val.2 + b.val.2) - s (D.q (a.val.1 + b.val.1)) =
          (a.val.1 + a.val.2 - s (D.q a.val.1)) + (b.val.1 + b.val.2 - s (D.q b.val.1))
        rw [map_add, map_add]
        abel
      map_mul' := fun a b => (diff_mul D s hs _ _ _ _ a.property b.property).symm
      commutes' := by
        intro x
        change algebraMap k D.B x + algebraMap k D.B x -
          s (D.q (algebraMap k D.B x)) = algebraMap k D.B x
        rw [D.q.commutes, s.commutes, add_sub_cancel_right] }
  bot := AlgHom.id _ _
  lin := (fstChange D).lin + (sndChange D).lin
  square := by
    intro z
    change D.q (z.val.1 + z.val.2 - s (D.q z.val.1)) = D.q z.val.1
    rw [map_sub, map_add, hs _, show D.q z.val.1 = D.q z.val.2 from z.property,
      add_sub_cancel_right]
  closed _ := rfl
  kernel := by
    intro i
    change D.inc i.1 + D.inc i.2 - s (D.q (D.inc i.1)) = D.inc (i.1 + i.2)
    rw [q_inc, map_zero, sub_zero, map_add]

def includeLeft (hs : Function.RightInverse s D.q) : D.B →ₐ[k] (doubled D).B :=
  ((AlgHom.id k D.B).prod (s.comp D.q)).codRestrict (Double D)
    (fun x => (hs (D.q x)).symm)
def includeRight (hs : Function.RightInverse s D.q) : D.B →ₐ[k] (doubled D).B :=
  ((s.comp D.q).prod (AlgHom.id k D.B)).codRestrict (Double D)
    (fun x => hs (D.q x))

end Double

variable {A X}
lemma pull_comp {B C T : Type u} [CommRing B] [CommRing C] [CommRing T]
    [Algebra k B] [Algebra k C] [Algebra k T] (f : B →ₐ[k] C) (g : C →ₐ[k] T)
    (x : P A (test k B)) :
    pull (arrow g) (pull (arrow f) x) = pull (arrow (g.comp f)) x := by
  rw [← (PicFunctor.functorial _ _ _).2]
  congr 1
  ext1
  exact (Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)).symm

lemma pull_id {B : Type u} [CommRing B] [Algebra k B] (x : P A (test k B)) :
    pull (arrow (AlgHom.id k B)) x = x := by
  have he : arrow (AlgHom.id k B) = 𝟙 _ := by
    ext1
    exact Spec.map_id _
  rw [he]
  exact (PicFunctor.functorial (𝟙 _) (𝟙 _) _).1

lemma forget_origin (T : SchemeOverRing k) :
    forgetFrame (origin A T) = 1 := by
  unfold origin
  rw [forget_lineClass]
  change (1 : Pic _) * pullbackPic (proj A T) (pullbackPic (mark (groupUnit A) T) 1)⁻¹ = _
  simp

lemma pull_origin {T U : SchemeOverRing k} (f : U ⟶ T) :
    pull f (origin A T) = origin A U := by
  apply forget_injective
  rw [PicFunctor.forget_pull, forget_origin, forget_origin]
  exact map_one (pullbackPic _)

lemma product_origin {T : SchemeOverRing k} (x : P A T) :
    product x (origin A T) = x ∧ product (origin A T) x = x := by
  constructor <;> apply forget_injective <;> simp [PicFunctor.forget_product, forget_origin]

def zeroLift (D : Layer k F) (A : SchemeOverRing k) [GrpObj A] :
    Fiber D A (origin A (test k D.R)) :=
  ⟨origin A _, pull_origin _⟩

/-- On the doubled layer, the sum map on infinitesimals gives tensor product of classes. -/
lemma tangent_of_natural {d : Delta A X} (hn : Natural A X d) : Tangent A X d := by
  intro D _ s hs
  refine ⟨zeroLift D A, rfl, ?_⟩
  intro x y z hxy
  let l := includeLeft D s hs
  let r := includeRight D s hs
  let u := product (pull (arrow l) x.val) (pull (arrow r) y.val)
  let p := fstChange D
  let q := sndChange D
  let t := sumChange D s hs
  have hp : pull (arrow p.top) u = x.val := by
    unfold u
    rw [PicFunctor.pull_product, pull_comp, pull_comp,
      show p.top.comp l = AlgHom.id _ _ from AlgHom.ext fun _ => rfl,
      show p.top.comp r = s.comp D.q from AlgHom.ext fun _ => rfl,
      pull_id, ← pull_comp, y.property, pull_origin, (product_origin _).1]
  have hq : pull (arrow q.top) u = y.val := by
    unfold u
    rw [PicFunctor.pull_product, pull_comp, pull_comp,
      show q.top.comp r = AlgHom.id _ _ from AlgHom.ext fun _ => rfl,
      show q.top.comp l = s.comp D.q from AlgHom.ext fun _ => rfl,
      pull_id, ← pull_comp, x.property, pull_origin, (product_origin _).2]
  have ht : pull (arrow t.top) u = z.val := by
    have hl : t.top.comp l = AlgHom.id _ _ := by
      ext a
      exact add_sub_cancel_right a _
    have hr : t.top.comp r = AlgHom.id _ _ := by
      ext a
      change s (D.q a) + a - s (D.q (s (D.q a))) = a
      rw [hs _, add_sub_cancel_left]
    unfold u
    rw [PicFunctor.pull_product, pull_comp, pull_comp, hl, hr, pull_id, pull_id, hxy]
  have hu : pull (arrow (doubled D).q) u = origin A (test k (doubled D).R) := by
    rw [show (doubled D).q = D.q.comp p.top from rfl, ← pull_comp, hp]
    exact x.property
  let w : Fiber (doubled D) A (origin A _) := ⟨u,hu⟩
  have key (f : Change (doubled D) D) (a : Fiber D A (origin A _))
      (ha : pull (arrow f.top) u = a.val) :=
    hn _ _ f _ _ (zeroLift _ A) w (zeroLift D A) a (pull_origin _) ha
  rw [key t z ht, key p x hp, key q y hq, show t.lin = p.lin + q.lin from rfl,
    TensorProduct.map_add_right, LinearMap.add_apply]

section Joint
variable (D E : Layer k F) (h : Function.Bijective E.res)

def residueMap : D.B →ₐ[k] E.R :=
  (AlgEquiv.ofBijective E.res h).symm.toAlgHom.comp (D.res.comp D.q)

lemma residueMap_apply (a : D.B) :
    E.res (residueMap D E h a) = D.res (D.q a) :=
  (AlgEquiv.ofBijective E.res h).apply_symm_apply _

abbrev Joint := (residueMap D E h).pullback E.q
abbrev first := (residueMap D E h).pullbackFst E.q
abbrev second := (residueMap D E h).pullbackSnd E.q

lemma joint_art : IsArtinianRing (Joint D E h) := by
  let C := Joint D E h
  let := (first D E h).toRingHom.toAlgebra
  let := (second D E h).toRingHom.toAlgebra
  have h1 : Function.Surjective (first D E h) :=
    AlgHom.surjective_pullbackFst_of_surjective _ _ E.onto
  have h2 : Function.Surjective (second D E h) :=
    AlgHom.surjective_pullbackSnd_of_surjective _ _
      ((AlgEquiv.ofBijective E.res h).symm.surjective.comp (D.residue.comp D.onto))
  have : IsArtinian C D.B := isArtinian_of_surjective_algebraMap (R := D.B) h1
  have : IsArtinian C E.B := isArtinian_of_surjective_algebraMap (R := E.B) h2
  let t : C →ₗ[C] D.B × E.B :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact isArtinian_of_injective t Subtype.val_injective

/-- Glue B and a split test algebra along their common residue field. -/
def jointLayer : Layer k F where
  B := Joint D E h
  R := D.B
  art := joint_art D E h
  localB := by
    have nt : Nontrivial E.R := E.residue.nontrivial
    have : IsLocalHom E.q.toRingHom := IsLocalHom.of_surjective _ E.onto
    exact RingHom.isLocalRing_pullback (residueMap D E h).toRingHom E.q.toRingHom
  q := first D E h
  res := D.res.comp D.q
  onto := AlgHom.surjective_pullbackFst_of_surjective _ _ E.onto
  residue := D.residue.comp D.onto
  I := E.I
  inc :=
    { toFun := fun i => ⟨(0, E.inc i), (map_zero (residueMap D E h)).trans (q_inc E i).symm⟩
      map_zero' := Subtype.ext (Prod.ext rfl (map_zero E.inc))
      map_add' := fun _ _ => Subtype.ext (Prod.ext (zero_add _).symm (map_add E.inc _ _)) }
  inj := fun _ _ t => E.inj (congrArg (fun z : Joint D E h => z.val.2) t)
  ker := by
    intro z
    change z.val.1 = 0 ↔ _
    constructor
    · intro hz
      have he : E.q z.val.2 = 0 := by
        rw [← show residueMap D E h z.val.1 = E.q z.val.2 from z.property, hz, map_zero]
      obtain ⟨b,hb⟩ := (E.ker _).mp he
      exact ⟨b, Subtype.ext (Prod.ext hz.symm hb)⟩
    · rintro ⟨i,rfl⟩
      rfl
  action := by
    intro z i
    refine Subtype.ext (Prod.ext (mul_zero _) ?_)
    change z.val.2 * E.inc i = E.inc (D.res (D.q z.val.1) • i)
    rw [E.action, ← show residueMap D E h z.val.1 = E.q z.val.2 from z.property,
      residueMap_apply]

def toSplit : Change (jointLayer D E h) E where
  top := second D E h
  bot := residueMap D E h
  lin := LinearMap.id
  square z := (show residueMap D E h z.val.1 = E.q z.val.2 from z.property).symm
  closed := residueMap_apply D E h
  kernel _ := rfl

variable (s : E.R →ₐ[k] E.B) (hs : Function.RightInverse s E.q)
    (l : E.I ≃ₗ[F] D.I)

include hs in
lemma has_part (a : E.B) : ∃ i, E.inc i = a - s (E.q a) :=
  (E.ker _).mp (by rw [map_sub, hs _, sub_self])

def part (hs : Function.RightInverse s E.q) (a : E.B) := (has_part E s hs a).choose

lemma part_eq (hs : Function.RightInverse s E.q) (a : E.B) :
    E.inc (part E s hs a) = a - s (E.q a) := (has_part E s hs a).choose_spec

include hs in
lemma part_mul (a b : E.B) :
    part E s hs (a*b) = E.res (E.q a) • part E s hs b + E.res (E.q b) • part E s hs a := by
  apply E.inj
  rw [map_add, ← E.action, ← E.action, part_eq, part_eq, part_eq, map_mul, map_mul]
  have hz : (a - s (E.q a)) * (b - s (E.q b)) = 0 := by
    rw [← part_eq E s hs b, E.action, map_sub, hs _, sub_self, map_zero, zero_smul, map_zero]
  linear_combination -hz

include hs in
lemma part_const (a : E.R) : part E s hs (s a) = 0 := by
  apply E.inj
  rw [part_eq, hs _, sub_self, map_zero]

def shift (hs : Function.RightInverse s E.q) : Joint D E h →ₐ[k] D.B where
  toFun z := z.val.1 + D.inc (l (part E s hs z.val.2))
  map_zero' := by
    change (0 : D.B) + D.inc (l (part E s hs 0)) = 0
    rw [show part E s hs 0 = 0 by simpa using part_const E s hs 0]
    simp
  map_one' := by
    change (1 : D.B) + D.inc (l (part E s hs 1)) = 1
    rw [show part E s hs 1 = 0 by simpa using part_const E s hs 1]
    simp
  map_add' := by
    intro z w
    have ha : part E s hs (z.val.2 + w.val.2) =
        part E s hs z.val.2 + part E s hs w.val.2 := by
      apply E.inj
      rw [map_add, part_eq, part_eq, part_eq, map_add, map_add]
      abel
    change z.val.1 + w.val.1 + D.inc (l (part E s hs (z.val.2 + w.val.2))) = _
    rw [ha,map_add,map_add]
    abel
  map_mul' := by
    intro z w
    have he (a : Joint D E h) : E.res (E.q a.val.2) = D.res (D.q a.val.1) :=
      (congrArg E.res (show E.q a.val.2 = residueMap D E h a.val.1 from a.property.symm)).trans
        (residueMap_apply D E h _)
    change z.val.1 * w.val.1 + D.inc (l (part E s hs (z.val.2 * w.val.2))) = _
    rw [part_mul, he, he, map_add, map_smul, map_smul, map_add, ← D.action, ← D.action]
    have hz (i j : D.I) : D.inc i * D.inc j = 0 := by
      rw [D.action, q_inc, map_zero, zero_smul, map_zero]
    rw [add_mul, mul_add, mul_add, hz, add_zero]
    ring
  commutes' := by
    intro a
    change algebraMap k D.B a + D.inc (l (part E s hs (algebraMap k E.B a))) = _
    rw [← s.commutes, part_const, map_zero, map_zero, add_zero]

def toLayer (hs : Function.RightInverse s E.q) : Change (jointLayer D E h) D where
  top := shift D E h s l hs
  bot := D.q
  lin := l.toLinearMap
  square z := by
    change D.q (z.val.1 + D.inc _) = D.q z.val.1
    rw [map_add, q_inc, add_zero]
  closed _ := rfl
  kernel i := by
    change (0 : D.B) + D.inc (l (part E s hs (E.inc i))) = D.inc (l i)
    rw [zero_add, show part E s hs (E.inc i) = i by
      apply E.inj
      rw [part_eq, q_inc, map_zero, sub_zero]]

def sectionMap : D.B →ₐ[k] Joint D E h :=
  ((AlgHom.id k D.B).prod (s.comp (residueMap D E h))).codRestrict (Joint D E h)
    (fun a => (hs (residueMap D E h a)).symm)

end Joint

section Glue
variable (D E : Layer k F) (h : Function.Bijective E.res)
abbrev sm {B R : Type u} [CommRing B] [CommRing R] (p : B →+* R) :=
  Spec.map (CommRingCat.ofHom p)

lemma sm_comp {B R S : Type u} [CommRing B] [CommRing R] [CommRing S]
    (p : B →+* R) (q : R →+* S) : sm (q.comp p) = sm q ≫ sm p :=
  Spec.map_comp (CommRingCat.ofHom p) (CommRingCat.ofHom q)

lemma affine_joint (Z : Scheme.{u}) [IsAffine Z]
    (x : (test k D.B).left ⟶ Z) (v : (test k E.B).left ⟶ Z)
    (hx : (arrow (residueMap D E h)).left ≫ x = (arrow E.q).left ≫ v) :
    ∃! w : (test k (Joint D E h)).left ⟶ Z,
      (arrow (first D E h)).left ≫ w = x ∧ (arrow (second D E h)).left ≫ w = v := by
  obtain ⟨p,hp⟩ := Spec.map_surjective (x ≫ Z.isoSpec.hom)
  obtain ⟨q,hq⟩ := Spec.map_surjective (v ≫ Z.isoSpec.hom)
  have he : (residueMap D E h).toRingHom.comp p.hom = E.q.toRingHom.comp q.hom := by
    have eq : sm ((residueMap D E h).toRingHom.comp p.hom) =
        sm (E.q.toRingHom.comp q.hom) := by
      rw [sm_comp, sm_comp]
      change (arrow (residueMap D E h)).left ≫ Spec.map p = (arrow E.q).left ≫ Spec.map q
      rw [hp, hq, ← Category.assoc, hx, Category.assoc]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective eq)
  let j := (p.hom.prod q.hom).codRestrict (Joint D E h).toSubring
    (fun a => DFunLike.congr_fun he a)
  refine ⟨sm j ≫ Z.isoSpec.inv, ⟨?_,?_⟩, ?_⟩
  · change sm (first D E h).toRingHom ≫ _ = _
    rw [← Category.assoc, ← sm_comp, show (first D E h).toRingHom.comp j = p.hom from rfl]
    change Spec.map p ≫ _ = _
    simp [hp]
  · change sm (second D E h).toRingHom ≫ _ = _
    rw [← Category.assoc, ← sm_comp, show (second D E h).toRingHom.comp j = q.hom from rfl]
    change Spec.map q ≫ _ = _
    simp [hq]
  · rintro w ⟨hw,hw'⟩
    obtain ⟨b,hb⟩ := Spec.map_surjective (w ≫ Z.isoSpec.hom)
    have h1 : (first D E h).toRingHom.comp b.hom = p.hom := by
      have eq : sm ((first D E h).toRingHom.comp b.hom) = Spec.map p := by
        rw [sm_comp]
        change (arrow (first D E h)).left ≫ Spec.map b = _
        rw [hb, ← Category.assoc, hw, hp]
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective eq)
    have h2 : (second D E h).toRingHom.comp b.hom = q.hom := by
      have eq : sm ((second D E h).toRingHom.comp b.hom) = Spec.map q := by
        rw [sm_comp]
        change (arrow (second D E h)).left ≫ Spec.map b = _
        rw [hb, ← Category.assoc, hw', hq]
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective eq)
    have hj : j = b.hom := RingHom.ext fun a =>
      Subtype.ext (Prod.ext (DFunLike.congr_fun h1.symm a) (DFunLike.congr_fun h2.symm a))
    rw [hj]
    change w = Spec.map b ≫ _
    simp [hb]

lemma scheme_joint (Z : Scheme.{u})
    (x : (test k D.B).left ⟶ Z) (v : (test k E.B).left ⟶ Z)
    (hx : (arrow (residueMap D E h)).left ≫ x = (arrow E.q).left ≫ v) :
    ∃! w : (test k (Joint D E h)).left ⟶ Z,
      (arrow (first D E h)).left ≫ w = x ∧ (arrow (second D E h)).left ≫ w = v := by
  let a := (inhabitedR E).some
  let b := (arrow (residueMap D E h)).left a
  let j := Z.affineCover.idx (x b)
  let i := Z.affineCover.f j
  have hi : x b ∈ Set.range i := Z.affineCover.covers _
  have := smallB D
  have := smallB E
  have : Subsingleton (test k (Joint D E h)).left := smallB (jointLayer D E h)
  have h1 : Set.range x ⊆ Set.range i := by
    rintro _ ⟨c,rfl⟩
    rwa [Subsingleton.elim c b]
  have h2 : Set.range v ⊆ Set.range i := by
    rintro _ ⟨c,rfl⟩
    rw [Subsingleton.elim c ((arrow E.q).left a), ← Scheme.Hom.comp_apply, ← hx]
    exact hi
  let u := IsOpenImmersion.lift i x h1
  let t := IsOpenImmersion.lift i v h2
  have hu : u ≫ i = x := IsOpenImmersion.lift_fac _ _ _
  have ht : t ≫ i = v := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨w,⟨hw,hw'⟩,uniq⟩ := affine_joint D E h _ u t (by
    apply (cancel_mono i).mp
    rw [Category.assoc, Category.assoc, hu, ht, hx])
  refine ⟨w ≫ i, ⟨by rw [← Category.assoc, hw, hu], by rw [← Category.assoc, hw', ht]⟩, ?_⟩
  rintro z ⟨hz,hz'⟩
  have h3 : Set.range z ⊆ Set.range i := by
    rintro _ ⟨c,rfl⟩
    rw [Subsingleton.elim c ((arrow (first D E h)).left b), ← Scheme.Hom.comp_apply, hz]
    exact hi
  have he : IsOpenImmersion.lift i z h3 = w := by
    apply uniq
    constructor <;> apply (cancel_mono i).mp <;>
      rw [Category.assoc, IsOpenImmersion.lift_fac] <;> first | rw [hu,hz] | rw [ht,hz']
  rw [← he, IsOpenImmersion.lift_fac]

lemma arrow_comp {B R S : Type u} [CommRing B] [CommRing R] [CommRing S]
    [Algebra k B] [Algebra k R] [Algebra k S] (p : B →ₐ[k] R) (q : R →ₐ[k] S) :
    arrow (q.comp p) = arrow q ≫ arrow p := by
  ext1
  exact sm_comp p.toRingHom q.toRingHom

lemma joint_point (G : SchemeOverRing k)
    (x : test k D.B ⟶ G) (v : test k E.B ⟶ G)
    (hx : arrow (D.res.comp D.q) ≫ x = arrow (E.res.comp E.q) ≫ v) :
    ∃! w : test k (Joint D E h) ⟶ G,
      arrow (first D E h) ≫ w = x ∧ arrow (second D E h) ≫ w = v := by
  have hy : arrow (residueMap D E h) ≫ x = arrow E.q ≫ v := by
    let g := (AlgEquiv.ofBijective E.res h).symm.toAlgHom
    have he : g.comp (E.res.comp E.q) = E.q := by
      ext a
      exact (AlgEquiv.ofBijective E.res h).symm_apply_apply _
    change arrow (g.comp (D.res.comp D.q)) ≫ x = _
    rw [arrow_comp, Category.assoc, hx, ← Category.assoc, ← arrow_comp, he]
  obtain ⟨w,⟨hw,hw'⟩,uniq⟩ := scheme_joint D E h G.left x.left v.left
    (congrArg CommaMorphism.left hy)
  have hb : w ≫ G.hom = (test k (Joint D E h)).hom := by
    obtain ⟨_,_,un⟩ := affine_joint D E h _ (test k D.B).hom (test k E.B).hom
      ((Over.w _).trans (Over.w _).symm)
    exact (un _ ⟨by rw [← Category.assoc, hw, Over.w], by rw [← Category.assoc, hw', Over.w]⟩).trans
      (un _ ⟨Over.w _, Over.w _⟩).symm
  refine ⟨Over.homMk w hb, ⟨by ext1; exact hw, by ext1; exact hw'⟩, ?_⟩
  rintro z ⟨hz,hz'⟩
  ext1
  exact uniq z.left ⟨congrArg CommaMorphism.left hz, congrArg CommaMorphism.left hz'⟩

end Glue

section Differential
variable (D E : Layer k F) (s : E.R →ₐ[k] E.B) (hs : Function.RightInverse s E.q)
    (h : Function.Bijective E.res) (l : E.I ≃ₗ[F] D.I)
    (G : SchemeOverRing k) (x : test k D.B ⟶ G) (v : test k E.B ⟶ G)

include hs h in
/-- An arbitrary witness for Variation factors through the fibre product of rings. -/
lemma variation_unique (hx : arrow (D.res.comp D.q) ≫ x = arrow (E.res.comp E.q) ≫ v) :
    ∃ w : test k (Joint D E h) ⟶ G, arrow (first D E h) ≫ w = x ∧
      arrow (second D E h) ≫ w = v ∧ ∀ y,
        Variation D E G s l x y v ↔ y = arrow (shift D E h s l hs) ≫ w := by
  obtain ⟨w,⟨hw,hw'⟩,uniq⟩ := joint_point D E h G x v hx
  refine ⟨w,hw,hw',fun y => ⟨?_,?_⟩⟩
  · rintro ⟨C,_,_,p,r,t,z,hp,hr,ht,hc⟩
    let f := (p.prod t).codRestrict (Joint D E h) (fun a =>
      h.1 ((residueMap_apply D E h _).trans (hc a).1))
    have h1 : arrow f ≫ z = w := by
      apply uniq
      constructor
      · rw [← Category.assoc, ← arrow_comp]
        exact hp
      · rw [← Category.assoc, ← arrow_comp]
        exact ht
    have h2 : (shift D E h s l hs).comp f = r := by
      ext a
      obtain ⟨i,hi,hi'⟩ := (hc a).2
      have he : part E s hs (t a) = i := E.inj ((part_eq E s hs _).trans hi)
      change p a + D.inc (l (part E s hs (t a))) = r a
      rw [he, ← hi', add_sub_cancel]
    rw [← h1, ← Category.assoc, ← arrow_comp, h2, hr]
  · rintro rfl
    refine ⟨Joint D E h, inferInstance, inferInstance, first D E h, shift D E h s l hs,
      second D E h, w, hw, rfl, hw', ?_⟩
    intro a
    refine ⟨(residueMap_apply D E h _).symm.trans (congrArg E.res a.property),
      part E s hs a.val.2, (part_eq E s hs _).symm, ?_⟩
    exact add_sub_cancel_left _ _

lemma arrow_id {B : Type u} [CommRing B] [Algebra k B] :
    arrow (AlgHom.id k B) = 𝟙 _ := by ext1; exact Spec.map_id _

include hs h in
lemma shift_section :
    (shift D E h s l hs).comp (sectionMap D E h s hs) = AlgHom.id _ _ := by
  ext a
  change a + D.inc (l (part E s hs (s (residueMap D E h a)))) = a
  rw [part_const, map_zero, map_zero, add_zero]

end Differential

variable {A : SchemeOverRing k} [GrpObj A] {X : SchemeOverRing F}

lemma differential_of_natural {d : Delta A X} (hn : Natural A X d) : Differential A X d := by
  intro D E s hs h l G _ _ j hj x v b hv hx
  have hx' : arrow (D.res.comp D.q) ≫ x = arrow (E.res.comp E.q) ≫ v := by
    rw [arrow_comp E.q, Category.assoc, hv, hx]
  obtain ⟨w,hw,hw',he⟩ := variation_unique D E s hs h l G x v hx'
  refine ⟨⟨_, (he _).mpr rfl, fun y hy => (he y).mp hy⟩, ?_⟩
  intro y hy
  rw [(he y).mp hy]
  let J := jointLayer D E h
  let f := toLayer D E h s l hs
  let g := toSplit D E h
  let z := arrow (sectionMap D E h s hs) ≫ x
  have hf : arrow f.top ≫ z = x := by
    unfold z
    rw [← Category.assoc, ← arrow_comp, show f.top.comp (sectionMap D E h s hs) = AlgHom.id _ _ from shift_section D E s hs h l, arrow_id]
    exact Category.id_comp x
  have hg : arrow g.top ≫ z = arrow s ≫ b := by
    have ht : arrow (residueMap D E h) ≫ x = b := by
      rw [← hw, ← hv, ← hw', ← Category.assoc, ← Category.assoc, ← arrow_comp, ← arrow_comp,
        show (residueMap D E h).comp (first D E h) = E.q.comp (second D E h) from
          AlgHom.pullback_comm_sq _ _]
    unfold z
    rw [← Category.assoc, ← arrow_comp,
      show g.top.comp (sectionMap D E h s hs) = s.comp (residueMap D E h) from AlgHom.ext fun _ => rfl,
      arrow_comp, Category.assoc, ht]
  have hq : arrow J.q ≫ z = x := by
    unfold z
    rw [← Category.assoc, ← arrow_comp,
      show J.q.comp (sectionMap D E h s hs) = AlgHom.id _ _ from AlgHom.ext fun _ => rfl,
      arrow_id]
    exact Category.id_comp x
  have hy' : arrow D.q ≫ arrow f.top ≫ w = arrow D.q ≫ x := by
    rw [← Category.assoc, ← arrow_comp, show D.q.comp f.top = D.q.comp J.q from
      AlgHom.ext f.square, arrow_comp, Category.assoc]
    exact congrArg (arrow D.q ≫ ·) hw
  refine ⟨hy', ?_⟩
  let m : Fiber D A (j _ (arrow D.q ≫ x)) := ⟨j _ x, (hj _ _).symm⟩
  let n : Fiber D A (j _ (arrow D.q ≫ x)) := ⟨j _ (arrow f.top ≫ w), by rw [← hj, hy']⟩
  let u : Fiber E A (j _ b) := ⟨j _ (arrow s ≫ b), by
    rw [← hj, ← Category.assoc, ← arrow_comp, show E.q.comp s = AlgHom.id _ _ from AlgHom.ext hs,
      arrow_id, Category.id_comp]⟩
  let t : Fiber E A (j _ b) := ⟨j _ v, by rw [← hj, hv]⟩
  let i : Fiber J A (j _ x) := ⟨j _ z, by rw [← hj, hq]⟩
  let o : Fiber J A (j _ x) := ⟨j _ w, by rw [← hj, show arrow J.q ≫ w = x from hw]⟩
  refine ⟨_,_,m,n,u,t,rfl,rfl,rfl,rfl,?_⟩
  have a := hn _ _ f _ _ i o m n
    ((hj _ _).symm.trans (congrArg (j _) hf)) (hj _ _).symm
  have c := hn _ _ g _ _ i o u t
    ((hj _ _).symm.trans (congrArg (j _) hg)) ((hj _ _).symm.trans (congrArg (j _) hw'))
  rw [a,c]
  have hi : TensorProduct.map (LinearMap.id : H X →ₗ[F] H X) g.lin =
      (LinearMap.id : H X ⊗[F] E.I →ₗ[F] H X ⊗[F] E.I) := by
    exact TensorProduct.map_id
  rw [hi]
  rfl

theorem deformation_of_coefficients
    (rig : Specs.GeoVolumeTwo.RigidPic.rigidity.{u})
    (lifting : Specs.GeoVolumeTwo.MOD06.lifting.{u})
    (hA : IsAbelianVariety A) (e : Coefficients A X) :
    ∃ d : Delta A X, Principal A X d ∧ Natural A X d ∧ Tangent A X d ∧ Differential A X d := by
  obtain ⟨d,hp,hn⟩ := coordinates A X rig lifting hA e
  exact ⟨d,hp,hn,tangent_of_natural hn,differential_of_natural hn⟩

end GeoVolumeTwo.PicTangent
noncomputable section
namespace GeoVolumeTwo.PicTangent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {D E : Layer k F}
open LineLifting

lemma finiteI (D : Layer k F) : Module.Finite F D.I := by
  let := (D.res.comp D.q).toRingHom.toAlgebra
  let := Module.compHom D.I (D.res.comp D.q).toRingHom
  have : IsScalarTower D.B F D.I :=
    ⟨fun a b x => mul_smul (D.res (D.q a)) b x⟩
  let f : D.I →ₗ[D.B] D.B := { D.inc with map_smul' := fun a x => (D.action a x).symm }
  have := Module.Finite.of_injective f D.inj
  exact Module.Finite.of_restrictScalars_finite D.B F D.I

abbrev Ix (D : Layer k F) := Fin (Module.finrank F D.I)
def basisI (D : Layer k F) : Module.Basis (Ix D) F D.I :=
  have := finiteI D
  Module.finBasis _ _

variable (A : SchemeOverRing k) (X : SchemeOverRing F)

structure Components where
  send : ∀ D : Layer k F, D.I →+ (H X →+ Coh (thick D A).ideal 1)
  balanced : ∀ D (a : F) v x, send D (a • v) x = send D v (a • x)
  expand : ∀ D : Layer k F, Function.Bijective (fun y : Ix D → H X =>
    ∑ i, send D (basisI D i) (y i))
  natural : ∀ {D E : Layer k F} (f : Change D E) (p : Pull (thickMap A f).f)
    (r : (thick D A).ideal ⟶ (direct (thickMap A f).f).obj (thick E A).ideal),
    (∀ U t, (thick E A).val _ (r.hom.app (Opposite.op U) t) =
        (thickMap A f).g.appLE _ _ (Thickening.inverseOpen (thickMap A f) U)
          ((thick D A).val U t)) →
    ∀ v x, p.map 1 _ _ r (send D v x) = send E (f.lin v) x

variable {A X}

def Components.lift (e : Components A X) (D : Layer k F) :
    H X ⊗[F] D.I →+ Coh (thick D A).ideal 1 :=
  TensorProduct.liftAddHom (e.send D).flip (fun a x v => (e.balanced D a v x).symm)

lemma Components.lift_tmul (e : Components A X) (D : Layer k F) (x : H X) (v : D.I) :
    e.lift D (x ⊗ₜ[F] v) = e.send D v x :=
  TensorProduct.liftAddHom_tmul _ _ _ _

lemma Components.bijective (e : Components A X) (D : Layer k F) :
    Function.Bijective (e.lift D) := by
  let g : H X ⊗[F] D.I ≃ₗ[F] (Ix D → H X) :=
    (TensorProduct.equivFinsuppOfBasisRight (basisI D)).trans
      (Finsupp.linearEquivFunOnFinite _ _ _)
  let f := fun y : Ix D → H X => ∑ i, e.send D (basisI D i) (y i)
  have he : ⇑(e.lift D) = f ∘ g := by
    funext t
    induction t using TensorProduct.inductionOn with
    | tmul x v =>
      rw [e.lift_tmul, Function.comp_apply]
      have aux (i : Ix D) : g (x ⊗ₜ[F] v) i = (basisI D).repr v i • x :=
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply _ _ _ _
      unfold f
      simp_rw [aux, ← e.balanced]
      rw [← AddMonoidHom.finsetSum_apply, ← map_sum, Module.Basis.sum_repr]
    | add a b ha hb =>
      rw [map_add,ha,hb,Function.comp_apply,Function.comp_apply,Function.comp_apply,map_add]
      simp [f,Finset.sum_add_distrib]
  rw [he]
  exact (e.expand D).comp g.bijective

def Components.coefficients (e : Components A X) : Coefficients A X where
  iso D := (AddEquiv.ofBijective (e.lift D) (e.bijective D)).symm
  natural := by
    intro D E f p r hr t
    obtain ⟨x,rfl⟩ := (e.bijective D).2 t
    let a := AddEquiv.ofBijective (e.lift D) (e.bijective D)
    let b := AddEquiv.ofBijective (e.lift E) (e.bijective E)
    change b.symm _ = TensorProduct.map LinearMap.id f.lin (a.symm (a x))
    rw [a.symm_apply_apply, AddEquiv.symm_apply_eq]
    change p.map 1 _ _ r (e.lift D x) = e.lift E (TensorProduct.map LinearMap.id f.lin x)
    induction x using TensorProduct.inductionOn with
    | tmul x v =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply, e.lift_tmul, e.lift_tmul, e.natural f p r hr]
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

theorem markings : Specs.GeoVolumeTwo.PicTangent.markings.{u} :=
  markings_of_rigidity RigidPic.rigidity

end GeoVolumeTwo.PicTangent
open Opposite
namespace GeoVolumeTwo.PicTangent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open LineLifting Zariski
open AdvancedHomologicalAlgebra.UniversalDeltaFunctors
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors
attribute [local instance] HasDerivedCategory.standard
variable {X Y W : Scheme.{u}}

lemma direct_equiv (f : X ⟶ Y) [IsIso f.base] : (direct f).IsEquivalence := by
  let t := TopCat.Sheaf.pushforward AddCommGrpCat.{u} (inv f.base)
  let e : Ab X ≌ Ab Y := CategoryTheory.Equivalence.mk (direct f) t
    (eqToIso (congrArg (TopCat.Sheaf.pushforward AddCommGrpCat.{u}) (IsIso.hom_inv_id f.base).symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward AddCommGrpCat.{u}) (IsIso.inv_hom_id f.base)))
  exact e.isEquivalence_functor

abbrev CohLaw := ∀ X : Scheme.{u}, IsCohomological (system X)

section Transport
variable (hc : CohLaw.{u}) (u : X ⟶ Y) [(direct u).IsEquivalence]
  (M : Ab X)
local instance dirAdd : (direct u).Additive := by
  let := preservesBinaryBiproducts_of_preservesBinaryProducts (direct u)
  exact Functor.additive_of_preservesBinaryBiproducts _

abbrev pushed := (injectiveSequence_shortExact M).map_of_exact (direct u)
abbrev del := (system X).δ (injectiveSequence_shortExact M) 0
abbrev del' := (system Y).δ (pushed u M) 0

include hc in
lemma del_epi : Epi (del M) :=
  dimensionShift_epi _ (hc X)
    (fun J _ n => (global X).isZero_rightDerived_obj_injective_succ n J) M 0

include hc in
lemma del_epi' : Epi (del' u M) := by
  have ex := (hc Y).exact₁ (pushed u M) 0
  apply ex.exact.epi_f_iff.mpr
  have : Injective ((direct u).obj (Injective.under M)) :=
    (direct u).asEquivalence.symm.toAdjunction.map_injective _ inferInstance
  exact ((global Y).isZero_rightDerived_obj_injective_succ 0
    ((direct u).obj (Injective.under M))).eq_of_tgt _ _

def forward (hc : CohLaw.{u}) : Coh M 1 ⟶ Coh ((direct u).obj M) 1 := by
  have := del_epi hc M
  exact ((hc X).exact₃ (injectiveSequence_shortExact M) 0).exact.desc
    (del' u M) ((hc Y).exact₃ (pushed u M) 0).zero

lemma forward_fac (hc : CohLaw.{u}) :
    del M ≫ forward u M hc = del' u M := by
  have := del_epi hc M
  exact ((hc X).exact₃ (injectiveSequence_shortExact M) 0).exact.g_desc _ _

def backward (hc : CohLaw.{u}) : Coh ((direct u).obj M) 1 ⟶ Coh M 1 := by
  have := del_epi' hc u M
  exact ((hc Y).exact₃ (pushed u M) 0).exact.desc
    (del M) ((hc X).exact₃ (injectiveSequence_shortExact M) 0).zero

lemma backward_fac (hc : CohLaw.{u}) :
    del' u M ≫ backward u M hc = del M := by
  have := del_epi' hc u M
  exact ((hc Y).exact₃ (pushed u M) 0).exact.g_desc _ _

/-- Compare the two cokernels of the same map of global sections. -/
def transportIso (hc : CohLaw.{u}) : Coh M 1 ≅ Coh ((direct u).obj M) 1 where
  hom := forward u M hc
  inv := backward u M hc
  hom_inv_id := by
    have := del_epi hc M
    apply (cancel_epi (del M)).mp
    rw [← Category.assoc, forward_fac, backward_fac]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    have := del_epi' hc u M
    apply (cancel_epi (del' u M)).mp
    rw [← Category.assoc, backward_fac, forward_fac]
    exact (Category.comp_id _).symm

include hc in
lemma transport_nat {N : Ab X} (a : M ⟶ N) :
    (Zariski.H X ⊤ 1).map a ≫ (transportIso u N hc).hom =
      (transportIso u M hc).hom ≫ (Zariski.H Y ⊤ 1).map ((direct u).map a) := by
  let b := injectiveSequenceMap a
  have h₁ : (global X).map b.τ₃ ≫ del N = del M ≫ (Zariski.H X ⊤ 1).map a :=
    (hc X).naturality (injectiveSequence_shortExact M) (injectiveSequence_shortExact N) b 0
  have h₂ : (global X).map b.τ₃ ≫ del' u N =
      del' u M ≫ (Zariski.H Y ⊤ 1).map ((direct u).map a) :=
    (hc Y).naturality (pushed u M) (pushed u N) ((direct u).mapShortComplex.map b) 0
  have := del_epi hc M
  apply (cancel_epi (del M)).mp
  change del M ≫ _ ≫ forward u N hc = del M ≫ forward u M hc ≫ _
  rw [← Category.assoc, ← h₁, Category.assoc, forward_fac, h₂, ← Category.assoc, forward_fac]
end Transport

section Compatibility
variable (hc : CohLaw.{u}) {f : W ⟶ Y} (p : Pull f)

abbrev Presentations (f : W ⟶ Y) :=
  ∀ {I : Ab Y} {J : Ab W} (a : I ⟶ (direct f).obj J),
    ∃ (b : (injectiveSequence I).X₂ ⟶ (direct f).obj (injectiveSequence J).X₂)
      (c : (injectiveSequence I).X₃ ⟶ (direct f).obj (injectiveSequence J).X₃),
      (injectiveSequence I).f ≫ b = a ≫ (direct f).map (injectiveSequence J).f ∧
      (injectiveSequence I).g ≫ c = b ≫ (direct f).map (injectiveSequence J).g

include hc in
lemma pre_natural (cmp : Presentations f) {M I : Ab Y} {J : Ab W}
    (a : M ⟶ I) (r : I ⟶ (direct f).obj J) :
    (Zariski.H Y ⊤ 1).map a ≫ p.map 1 _ _ r = p.map 1 _ _ (a ≫ r) := by
  obtain ⟨b,c,hb,hc'⟩ := cmp r
  let t := injectiveSequenceMap a
  have ha : (global Y).map t.τ₃ ≫ del I = del M ≫ (Zariski.H Y ⊤ 1).map a :=
    (hc Y).naturality (injectiveSequence_shortExact M) (injectiveSequence_shortExact I) t 0
  have h1 : del I ≫ p.map 1 _ _ r = c.hom.app (op ⊤) ≫ del J := by
    have H := p.boundary _ _ (injectiveSequence_shortExact I)
      (injectiveSequence_shortExact J) r b c 0 (by decide) hb hc'
    rw [p.zero] at H
    exact H
  have h2 := p.boundary _ _ (injectiveSequence_shortExact M)
    (injectiveSequence_shortExact J) (a ≫ r) (t.τ₂ ≫ b) (t.τ₃ ≫ c) 0 (by decide)
    (by rw [← Category.assoc, ← t.comm₁₂, Category.assoc,hb,← Category.assoc]; rfl)
    (by rw [← Category.assoc, ← t.comm₂₃, Category.assoc,hc',← Category.assoc])
  rw [p.zero] at h2
  have := del_epi hc M
  apply (cancel_epi (del M)).mp
  rw [← Category.assoc, ← ha, Category.assoc, h1, ← Category.assoc]
  exact h2.symm

end Compatibility

section DirectComparison
variable (hc : CohLaw.{u}) {f : W ⟶ Y} (p : Pull f)
    (v : X ⟶ W) [(direct v).IsEquivalence] [(direct (v ≫ f)).IsEquivalence]

include hc in
lemma pull_direct (M : Ab X) {J : Ab W} (b : (direct v).obj M ⟶ J) :
    (transportIso (v ≫ f) M hc).hom ≫ p.map 1 _ _ ((direct f).map b) =
      (transportIso v M hc).hom ≫ (Zariski.H W ⊤ 1).map b := by
  let t := toInjectiveSequence (pushed v M) ≫ injectiveSequenceMap b
  have ht : t.τ₁ = b := by
    change 𝟙 _ ≫ b = b
    exact Category.id_comp _
  have he := (hc W).naturality (pushed v M) (injectiveSequence_shortExact J) t 0
  rw [ht] at he
  have hq := p.boundary _ _ (pushed (v ≫ f) M) (injectiveSequence_shortExact J)
    ((direct f).map b) ((direct f).map t.τ₂) ((direct f).map t.τ₃) 0 (by decide)
    (by
      have := congrArg (fun a => (direct f).map a) t.comm₁₂.symm
      simp only [Functor.map_comp,ht] at this
      exact this)
    (by
      have := congrArg (fun a => (direct f).map a) t.comm₂₃.symm
      simp only [Functor.map_comp] at this
      exact this)
  rw [p.zero] at hq
  have := del_epi hc M
  apply (cancel_epi (del M)).mp
  change del M ≫ forward (v ≫ f) M hc ≫ _ = del M ≫ forward v M hc ≫ _
  rw [← Category.assoc, forward_fac, ← Category.assoc, forward_fac]
  exact hq.trans he

end DirectComparison
end GeoVolumeTwo.PicTangent
namespace GeoVolumeTwo.PicTangent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open LineLifting
open Zariski (Ab)
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange (multiply)
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {D E : Layer k F}
variable (A : SchemeOverRing k) (X : SchemeOverRing F)
abbrev O := (SheafOfModules.toSheaf X.left.ringCatSheaf).obj (SchemeFoundations.LineBundles.unit X.left)
abbrev times (a : F) : O X ⟶ O X :=
  (SheafOfModules.toSheaf X.left.ringCatSheaf).map
    (multiply (Over.mk X.hom) a (SchemeFoundations.LineBundles.unit X.left))

structure SheafComponents where
  u : ∀ D : Layer k F, X.left ⟶ (thick D A).X
  homeo : ∀ D, IsIso (u D).base
  gen : ∀ D, D.I →+ ((direct (u D)).obj (O X) ⟶ (thick D A).ideal)
  scalar : ∀ D (a : F) i, gen D (a • i) = (direct (u D)).map (times X a) ≫ gen D i
  coord : ∀ D, Ix D → ((thick D A).ideal ⟶ (direct (u D)).obj (O X))
  pair : ∀ D i j, gen D (basisI D i) ≫ coord D j = if i = j then 𝟙 _ else 0
  total : ∀ D, ∑ i, coord D i ≫ gen D (basisI D i) = 𝟙 _
  compatibleBase : ∀ {D E} (f : Change D E), u D = u E ≫ (thickMap A f).f
  natural : ∀ {D E : Layer k F} (f : Change D E)
    (r : (thick D A).ideal ⟶ (direct (thickMap A f).f).obj (thick E A).ideal),
    (∀ U t, (thick E A).val _ (r.hom.app (op U) t) =
        (thickMap A f).g.appLE _ _ (Thickening.inverseOpen (thickMap A f) U)
          ((thick D A).val U t)) →
    ∀ v, gen D v ≫ r = eqToHom (congrArg (fun z => (direct z).obj (O X)) (compatibleBase f)) ≫
      (direct (thickMap A f).f).map (gen E (f.lin v))

def compare (hc : Specs.GeoVolumeTwo.ZCoh.boundaries.{u}) : H X ≃+ Coh (O X) 1 :=
  ((hc.2 (X := X.left) ⊤ 1).some.app (SchemeFoundations.LineBundles.unit X.left)).addCommGroupIsoToAddEquiv

lemma compare_scalar (hc : Specs.GeoVolumeTwo.ZCoh.boundaries.{u})
    (hs : Specs.GeoVolumeTwo.ZCoh.scalarAction.{u}) (a : F) (x : H X) :
    compare X hc (a • x) = (Zariski.H X.left ⊤ 1).map (times X a) (compare X hc x) := by
  let L := SchemeFoundations.LineBundles.unit X.left
  have he : (baseCohomology X.hom ⊤ 1).map (multiply (Over.mk X.hom) a L) x = a • x := by
    rw [hs]
    rfl
  rw [← he]
  exact ConcreteCategory.congr_hom
    ((hc.2 (X := X.left) ⊤ 1).some.hom.naturality (multiply (Over.mk X.hom) a L)) x

lemma matrix_bijective {C : Type*} [Category C] [Preadditive C] {M N : C}
    (L : C ⥤ AddCommGrpCat.{u}) [L.Additive] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → (M ⟶ N)) (p : ι → (N ⟶ M)) (hp : ∀ i j, g i ≫ p j = if i = j then 𝟙 _ else 0)
    (ht : ∑ i, p i ≫ g i = 𝟙 _) :
    Function.Bijective (fun x : ι → L.obj M => ∑ i, L.map (g i) (x i)) := by
  let f := fun x : ι → L.obj M => ∑ i, L.map (g i) (x i)
  let r := fun y : L.obj N => fun i => L.map (p i) y
  have left : Function.LeftInverse r f := by
    intro x
    funext j
    unfold r f
    rw [map_sum]
    rw [Finset.sum_eq_single j]
    · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hp, ite_eq_left rfl,
        CategoryTheory.Functor.map_id]
      rfl
    · intro i _ hij
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hp, ite_eq_right hij, L.map_zero]
      rfl
    · simp
  have right : Function.RightInverse r f := by
    intro x
    unfold f r
    simp_rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    let ev : (L.obj N ⟶ L.obj N) →+ L.obj N := ⟨⟨fun a => a x,rfl⟩,fun _ _ => rfl⟩
    change ∑ i, ev (L.map (p i ≫ g i)) = x
    rw [← map_sum, ← L.map_sum, ht, CategoryTheory.Functor.map_id]
    rfl
  exact ⟨left.injective,right.surjective⟩

lemma pull_component {S Y W : Scheme.{u}} (hc : CohLaw.{u}) {f : W ⟶ Y}
    (p : Pull f) (cmp : Presentations f) (u : S ⟶ Y) (v : S ⟶ W)
    [(direct u).IsEquivalence] [(direct v).IsEquivalence]
    (e : u = v ≫ f) {M : Ab S} {I : Ab Y} {J : Ab W}
    (a : (direct u).obj M ⟶ I) (b : (direct v).obj M ⟶ J) (r : I ⟶ (direct f).obj J)
    (h : a ≫ r = eqToHom (congrArg (fun z => (direct z).obj M) e) ≫ (direct f).map b) :
    (transportIso u M hc).hom ≫ (Zariski.H Y ⊤ 1).map a ≫ p.map 1 _ _ r =
      (transportIso v M hc).hom ≫ (Zariski.H W ⊤ 1).map b := by
  subst u
  rw [pre_natural hc p cmp, h, eqToHom_refl, Category.id_comp]
  exact pull_direct hc p v M b

variable {A X}
section Assembly
variable (e : SheafComponents A X) (hc : CohLaw.{u})
  (hb : Specs.GeoVolumeTwo.ZCoh.boundaries.{u})
  (hs : Specs.GeoVolumeTwo.ZCoh.scalarAction.{u})
  (cmp : ∀ {W Y : Scheme.{u}} (f : W ⟶ Y), Presentations f)

local instance pushEquiv (D : Layer k F) : (direct (e.u D)).IsEquivalence :=
  have := e.homeo D
  direct_equiv _

def baseIso (D : Layer k F) : H X ≃+ Coh ((direct (e.u D)).obj (O X)) 1 :=
  (compare X hb).trans (transportIso (e.u D) (O X) hc).addCommGroupIsoToAddEquiv

def sendComponent (D : Layer k F) : D.I →+ (H X →+ Coh (thick D A).ideal 1) where
  toFun i := ((Zariski.H _ ⊤ 1).map (e.gen D i)).hom.comp (baseIso e hc hb D).toAddMonoidHom
  map_zero' := by have : (Zariski.H (thick D A).X ⊤ 1).Additive := (hc _).additive 1; rw [map_zero, Functor.map_zero]; rfl
  map_add' i j := by have : (Zariski.H (thick D A).X ⊤ 1).Additive := (hc _).additive 1; rw [map_add, Functor.map_add]; rfl

def SheafComponents.components (hs : Specs.GeoVolumeTwo.ZCoh.scalarAction.{u})
    (cmp : ∀ {W Y : Scheme.{u}} (f : W ⟶ Y), Presentations f) : Components A X where
  send := sendComponent e hc hb
  balanced := by
    intro D a v x
    change (Zariski.H _ ⊤ 1).map (e.gen D (a • v)) (baseIso e hc hb D x) =
      (Zariski.H _ ⊤ 1).map (e.gen D v) (baseIso e hc hb D (a • x))
    rw [e.scalar, Functor.map_comp, ConcreteCategory.comp_apply]
    apply congrArg
    change (Zariski.H _ ⊤ 1).map _ ((transportIso (e.u D) (O X) hc).hom (compare X hb x)) =
      (transportIso (e.u D) (O X) hc).hom (compare X hb (a • x))
    rw [compare_scalar X hb hs, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      transport_nat]
  expand := by
    intro D
    let t : (Ix D → H X) ≃ (Ix D → Coh ((direct (e.u D)).obj (O X)) 1) :=
      Equiv.piCongrRight (fun _ => (baseIso e hc hb D).toEquiv)
    have : (Zariski.H (thick D A).X ⊤ 1).Additive := (hc _).additive 1
    exact (matrix_bijective (Zariski.H _ ⊤ 1) (fun i => e.gen D (basisI D i))
      (e.coord D) (e.pair D) (e.total D)).comp t.bijective
  natural := by
    intro D E f p r hr v x
    exact ConcreteCategory.congr_hom
      (pull_component hc p (cmp _) _ _ (e.compatibleBase f) (e.gen D v) (e.gen E (f.lin v))
        r (e.natural f r hr v)) (compare X hb x)

end Assembly

theorem deformation_of_sheaves
    [GrpObj A] (hA : IsAbelianVariety A) (e : SheafComponents A X) :
    ∃ d : Delta A X, Principal A X d ∧ Natural A X d ∧ Tangent A X d ∧ Differential A X d :=
  deformation_of_coefficients RigidPic.rigidity MOD06.lifting hA
    (e.components MOD06.cohomological ZCoh.boundaries ZCoh.scalarAction
      (fun _ => MOD06.compare_presentations)).coefficients

section Algebra
variable (D : Layer k F) {S T : Type u} [CommRing S] [CommRing T] [Algebra D.B S]
  [Module.Flat D.B S] (t : S →+* T) (r : F →+* T)
  (compatibleBase : ∀ b, t (algebraMap D.B S b) = r (D.res (D.q b)))

include compatibleBase in
/-- Tensor the kernel inclusion with the flat affine coordinate ring, then test each basis coordinate. -/
lemma independent (x : Ix D → S)
    (hx : ∑ i, algebraMap D.B S (D.inc (basisI D i)) * x i = 0) :
    ∀ i, t (x i) = 0 := by
  let := Module.compHom D.I (D.res.comp D.q).toRingHom
  let f : D.I →ₗ[D.B] D.B := { D.inc with map_smul' := fun a x => (D.action a x).symm }
  have hz : ∑ i, basisI D i ⊗ₜ[D.B] x i = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap f D.inj
    apply (TensorProduct.lid D.B S).injective
    rw [map_sum,map_zero,map_sum,map_zero]
    simp_rw [LinearMap.rTensor_tmul,TensorProduct.lid_tmul,Algebra.smul_def]
    exact hx
  intro i
  let g : D.I →+ S →+ T :=
    { toFun := fun v => (AddMonoidHom.mulLeft (r ((basisI D).repr v i))).comp t.toAddMonoidHom
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [add_mul] }
  have hg (b : D.B) (v : D.I) (y : S) : g (b • v) y = g v (b • y) := by
    change r ((basisI D).repr (D.res (D.q b) • v) i) * t y =
      r ((basisI D).repr v i) * t (b • y)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul, map_mul, compatibleBase]
    ring
  have he := congrArg (TensorProduct.liftAddHom g hg) hz
  rw [map_sum, map_zero, Finset.sum_eq_single i] at he
  · simpa [TensorProduct.liftAddHom_tmul,g] using he
  · intro j _ hji
    simp [TensorProduct.liftAddHom_tmul,g,hji]
  · simp


lemma kernel_span :
    RingHom.ker D.q = Ideal.span (Set.range (fun i => D.inc (basisI D i))) := by
  apply le_antisymm
  · intro a ha
    obtain ⟨v, rfl⟩ := (D.ker a).mp ha
    apply Ideal.mem_span_range_iff_exists_fun.mpr
    choose b hb using (D.residue.comp D.onto)
    refine ⟨fun i => b ((basisI D).repr v i), ?_⟩
    have hb' (t : F) : D.res (D.q (b t)) = t := hb t
    simp_rw [D.action, hb', ← map_sum, Module.Basis.sum_repr]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact q_inc D _

omit [Module.Flat D.B S] in
lemma expansion (a : S) (ha : a ∈ (RingHom.ker D.q).map (algebraMap D.B S)) :
    ∃ x : Ix D → S, ∑ i, algebraMap D.B S (D.inc (basisI D i)) * x i = a := by
  rw [kernel_span, Ideal.map_span, ← Set.range_comp] at ha
  obtain ⟨x,hx⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  exact ⟨x, by simpa [mul_comm] using hx⟩

omit [Module.Flat D.B S] in
lemma annihilate (i : D.I) (x : S)
    (hx : x ∈ (RingHom.ker (D.res.comp D.q)).map (algebraMap D.B S)) :
    algebraMap D.B S (D.inc i) * x = 0 := by
  let J : Ideal S :=
    { carrier := {x | algebraMap D.B S (D.inc i) * x = 0}
      add_mem' := fun {a b} ha hb => by rw [Set.mem_ofPred_eq,mul_add,ha,hb,add_zero]
      zero_mem' := mul_zero _
      smul_mem' := fun a x hx => by rw [Set.mem_ofPred_eq,smul_eq_mul,mul_left_comm,hx,mul_zero] }
  have h : (RingHom.ker (D.res.comp D.q)).map (algebraMap D.B S) ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change D.res (D.q b) = 0 at hb
    change algebraMap D.B S (D.inc i) * algebraMap D.B S b = 0
    rw [← map_mul,mul_comm,D.action,hb,zero_smul,map_zero,map_zero]
  exact h hx
end Algebra
end GeoVolumeTwo.PicTangent

namespace GeoVolumeTwo.PicTangent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable {A : SchemeOverRing k} {X : SchemeOverRing F}
  {p : X.left ⟶ A.left} (hp : IsPullback p X.hom A.hom (test k F).hom) (D : Layer k F)

def residueIn (hp : IsPullback p X.hom A.hom (test k F).hom) :
    X.left ⟶ (thick D A).X :=
  pullback.lift p (X.hom ≫ (arrow D.res).left) (by rw [Category.assoc, Over.w, hp.w])

lemma residue_cart :
    IsPullback (residueIn D hp) X.hom (proj A (test k D.R)) (arrow D.res).left := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback A.hom _)
  rw [Over.w]
  unfold residueIn
  rw [pullback.lift_fst]
  exact hp

lemma residue_closed : IsClosedImmersion (residueIn D hp) := by
  have : IsClosedImmersion (arrow D.res).left :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom D.res.toRingHom) D.residue
  exact MorphismProperty.of_isPullback (residue_cart hp D).flip inferInstance

lemma residue_homeo : IsIso (residueIn D hp).base := by
  have := smallR D
  have : Surjective (arrow D.res).left :=
    ⟨fun _ => ⟨Classical.arbitrary (Spec (CommRingCat.of F)), Subsingleton.elim _ _⟩⟩
  have hs : Surjective (residueIn D hp) :=
    MorphismProperty.of_isPullback (residue_cart hp D).flip inferInstance
  have := residue_closed hp D
  exact (TopCat.isIso_iff_isHomeomorph _).mpr
    (isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(residueIn D hp).isClosedEmbedding.isEmbedding,hs.1⟩)

lemma residue_natural {D E : Layer k F} (f : Change D E) :
    residueIn D hp = residueIn E hp ≫ (thickMap A f).f := by
  have he : (arrow E.res).left ≫ (arrow f.bot).left = (arrow D.res).left := by
    change Spec.map (CommRingCat.ofHom E.res.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.bot.toRingHom) =
      Spec.map (CommRingCat.ofHom D.res.toRingHom)
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact f.closed a
  apply pullback.hom_ext <;> simp [residueIn,thickMap,testMap,proj,he]

lemma residue_cart' : IsPullback (residueIn D hp ≫ (thick D A).i) X.hom
    (proj A (test k D.B)) (arrow (D.res.comp D.q)).left := by
  have h := (residue_cart hp D).paste_horiz (test_square D A)
  have he : (arrow D.res).left ≫ (arrow D.q).left = (arrow (D.res.comp D.q)).left :=
    (Spec.map_comp (CommRingCat.ofHom D.q.toRingHom) (CommRingCat.ofHom D.res.toRingHom)).symm
  rw [he] at h
  exact h

section Scalars
variable {B R : Type u} [CommRing B] [CommRing R] {Y Z : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of B))

abbrev baseRing (V : Y.Opens) : CommRingCat.of B ⟶ Γ(Y,V) :=
  (Scheme.ΓSpecIso _).inv ≫ g.appLE ⊤ V (by simp)

lemma baseRing_flat [Flat g] (V : Y.Opens) (hV : IsAffineOpen V) :
    (baseRing g V).hom.Flat :=
  (RingHom.Flat.of_bijective (f := (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom)
    (ConcreteCategory.bijective_of_isIso _)).comp (g.flat_appLE (isAffineOpen_top _) hV (by simp))

lemma baseRing_push {j : Z ⟶ Y} {r : Z ⟶ Spec (CommRingCat.of R)} {q : B →+* R}
    (h : IsPullback j r g (Spec.map (CommRingCat.ofHom q)))
    (V : Y.Opens) (hV : IsAffineOpen V) (U : Z.Opens) (hu : U = j ⁻¹ᵁ V) :
    IsPushout (baseRing g V) (CommRingCat.ofHom q) (j.appLE V U hu.le) (baseRing r U) := by
  have e : U = j ⁻¹ᵁ V ⊓ r ⁻¹ᵁ ⊤ := by simp [hu]
  have e1 : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ Spec.map (CommRingCat.ofHom q) ⁻¹ᵁ ⊤ := by simp
  have e2 : V ≤ g ⁻¹ᵁ ⊤ := by simp
  have hs := (isIso_pushoutSection_iff h e1 e2 e).mp
    (isIso_pushoutSection_of_isAffineOpen h e1 e2 e (isAffineOpen_top _)
      (isAffineOpen_top _) hV)
  have et : (Spec.map (CommRingCat.ofHom q)).appLE ⊤ ⊤ e1 =
      (Spec.map (CommRingCat.ofHom q)).appTop := by
    exact Scheme.Hom.appLE_eq_app _ (U := ⊤)
  rw [et] at hs
  refine hs.of_iso (Scheme.ΓSpecIso _) (.refl _) (Scheme.ΓSpecIso _) (.refl _) ?_ ?_ ?_ ?_
  · simp [baseRing]
  · exact Scheme.ΓSpecIso_naturality _
  · simp
  · simp [baseRing]


lemma baseRing_natural {j : Z ⟶ Y} {r : Z ⟶ Spec (CommRingCat.of R)} {q : B →+* R}
    (h : j ≫ g = r ≫ Spec.map (CommRingCat.ofHom q))
    (V : Y.Opens) (U : Z.Opens) (hu : U ≤ j ⁻¹ᵁ V) :
    baseRing g V ≫ j.appLE V U hu = CommRingCat.ofHom q ≫ baseRing r U := by
  have hq : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ Spec.map (CommRingCat.ofHom q) ⁻¹ᵁ ⊤ := by simp
  unfold baseRing
  rw [Category.assoc, Scheme.Hom.appLE_comp_appLE, ← Category.assoc,
    Scheme.ΓSpecIso_inv_naturality, Category.assoc,
    show (Spec.map (CommRingCat.ofHom q)).appTop =
      (Spec.map (CommRingCat.ofHom q)).appLE ⊤ ⊤ hq from (Scheme.Hom.appLE_eq_app _ (U := ⊤)).symm,
    Scheme.Hom.appLE_comp_appLE, h]

lemma baseRing_res (V U : Y.Opens) (i : U ⟶ V) :
    baseRing g V ≫ Y.presheaf.map i.op = baseRing g U := by
  unfold baseRing
  rw [Category.assoc, Scheme.Hom.appLE_map]

end Scalars
lemma pushout_ker {A B C T : CommRingCat.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ T} {j : C ⟶ T}
    (h : IsPushout f g i j) (hf : Function.Surjective f)
    : RingHom.ker j.hom = (RingHom.ker f.hom).map g.hom := by
  let J := (RingHom.ker f.hom).map g.hom
  let q := Ideal.Quotient.mk J
  let a : {a : A →+* C ⧸ J // RingHom.ker f.hom ≤ RingHom.ker a} :=
    ⟨q.comp g.hom, fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)⟩
  let b := CommRingCat.ofHom (f.hom.liftOfSurjective hf a)
  have he : f ≫ b = g ≫ CommRingCat.ofHom q := by
    ext x
    exact f.hom.liftOfSurjective_comp_apply hf a x
  have hl : RingHom.ker j.hom ≤ J := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (CommRingCat.ofHom q) x = 0
    rw [← h.inr_desc b _ he, CommRingCat.comp_apply]
    change j x = 0 at hx
    rw [hx, map_zero]
  refine le_antisymm hl (Ideal.map_le_iff_le_comap.mpr ?_)
  intro x hx
  change j (g x) = 0
  change f x = 0 at hx
  rw [← CommRingCat.comp_apply, ← h.w, CommRingCat.comp_apply,hx,map_zero]

open LineLifting
abbrev good (U : (thick D A).X.Opens) := IsAffineOpen ((thick D A).up U)
abbrev reduceF (U : (thick D A).X.Opens) :=
  (residueIn D hp ≫ (thick D A).i).appLE ((thick D A).up U) (residueIn D hp ⁻¹ᵁ U)
    (fun _ h => LiftGeometry.leUp _ (thick D A).sq U h)

abbrev ground (U : (thick D A).X.Opens) :=
  baseRing (proj A (test k D.B)) ((thick D A).up U)

lemma up_eq (U : (thick D A).X.Opens) :
    residueIn D hp ⁻¹ᵁ U = (residueIn D hp ≫ (thick D A).i) ⁻¹ᵁ (thick D A).up U := by
  exact congrArg (fun V => residueIn D hp ⁻¹ᵁ V) (MOD06Units.pre_up (thick D A).i (thick D A).sq U).symm

lemma reduce_push (U : (thick D A).X.Opens) (hU : good D U) :
    IsPushout (ground D U) (CommRingCat.ofHom (D.res.comp D.q).toRingHom)
      (reduceF hp D U) (baseRing X.hom (residueIn D hp ⁻¹ᵁ U)) :=
  baseRing_push _ (residue_cart' hp D) _ hU _ (up_eq hp D U)

lemma reduce_surj (U : (thick D A).X.Opens) (hU : good D U) :
    Function.Surjective (reduceF hp D U) := by
  have := residue_closed hp D
  let j := residueIn D hp ≫ (thick D A).i
  have aux (V : X.left.Opens) (h : V = j ⁻¹ᵁ ((thick D A).up U)) :
      Function.Surjective (j.appLE _ V h.le) := by
    subst V
    rw [Scheme.Hom.appLE_eq_app]
    exact j.app_surjective _ hU
  exact aux _ (up_eq hp D U)

lemma kernel_ideal (U : (thick D A).X.Opens) (hU : good D U) :
    RingHom.ker ((thick D A).i.app ((thick D A).up U)).hom =
      (RingHom.ker D.q).map (ground D U).hom := by
  have h := baseRing_push (proj A (test k D.B)) (test_square D A) _ hU _ rfl
    (q := D.q.toRingHom)
  rw [Scheme.Hom.appLE_eq_app] at h
  have he := pushout_ker h.flip (show Function.Surjective (CommRingCat.ofHom D.q.toRingHom) from D.onto)
  exact he

lemma ground_flat (U : (thick D A).X.Opens) (hU : good D U) :
    (ground D U).hom.Flat := by
  have : Flat A.hom := by infer_instance
  have : Flat (proj A (test k D.B)) := MorphismProperty.pullback_snd _ _ this
  exact baseRing_flat _ _ hU
end GeoVolumeTwo.PicTangent

namespace GeoVolumeTwo.PicTangent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open LineLifting
open Zariski (Sec)
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable {A : SchemeOverRing k} {X : SchemeOverRing F}
  {p : X.left ⟶ A.left} (hp : IsPullback p X.hom A.hom (test k F).hom) (D : Layer k F)
set_option backward.isDefEq.respectTransparency.types false

lemma val_inj (U : (thick D A).X.Opens) : Function.Injective ((thick D A).val U) :=
  MOD06Units.kinj (MOD06Units.ringMap (thick D A).i) _

abbrev Val (U : (thick D A).X.Opens) : Sec (thick D A).ideal U →+
    Γ((thick D A).Y, (thick D A).up U) :=
  ((kernel.ι (MOD06Units.ringMap (thick D A).i)).hom.app (op ((thick D A).up U))).hom

abbrev OS (U : (thick D A).X.Opens) := Γ(X.left, residueIn D hp ⁻¹ᵁ U)
abbrev BS (U : (thick D A).X.Opens) := Γ((thick D A).Y, (thick D A).up U)
abbrev baseMul (U : (thick D A).X.Opens) (v : D.I) (a : BS D U) :=
  (show BS D U from ground D U (D.inc v)) * a

variable {D} {U : (thick D A).X.Opens}

lemma gen_exists (hU : good D U) (v : D.I) (x : OS hp D U) :
    ∃ z : Sec (thick D A).ideal U, ∀ a : BS D U, reduceF hp D U a = x →
      Val D U z = baseMul D U v a := by
  obtain ⟨a,rfl⟩ := reduce_surj hp D U hU x
  have hz : baseMul D U v a ∈ RingHom.ker ((thick D A).i.app ((thick D A).up U)).hom := by
    rw [kernel_ideal D U hU]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (show D.inc v ∈ RingHom.ker D.q from q_inc D v))
  obtain ⟨z,hz'⟩ := MOD06Units.kexists (MOD06Units.ringMap (thick D A).i) ((thick D A).up U) (baseMul D U v a) hz
  refine ⟨z, fun b hb => ?_⟩
  let _alg : Algebra D.B (BS D U) := (ground D U).hom.toAlgebra
  have hm : a - b ∈ RingHom.ker (reduceF hp D U).hom := by
    change reduceF hp D U (a-b) = 0
    rw [map_sub,hb,sub_self]
  rw [pushout_ker (reduce_push hp D U hU).flip (D.residue.comp D.onto)] at hm
  have he := annihilate (S := BS D U) D v (a-b) hm
  rw [mul_sub, sub_eq_zero] at he
  exact hz'.trans he

/-- Multiply an arbitrary lift of a section on the closed fibre by a kernel element. -/
def generator (hU : good D U) (v : D.I) : OS hp D U →+ Sec (thick D A).ideal U where
  toFun x := (gen_exists hp hU v x).choose
  map_zero' := by
    apply val_inj D U
    exact ((gen_exists hp hU v 0).choose_spec 0 (map_zero _)).trans
      ((mul_zero _).trans (map_zero (Val D U)).symm)
  map_add' x y := by
    obtain ⟨a,ha⟩ := reduce_surj hp D U hU x
    obtain ⟨b,hb⟩ := reduce_surj hp D U hU y
    apply (show Function.Injective (Val D U) from val_inj _ _)
    rw [map_add, (gen_exists hp hU v x).choose_spec a ha,
      (gen_exists hp hU v y).choose_spec b hb,
      (gen_exists hp hU v (x+y)).choose_spec (a+b) (by rw [map_add,ha,hb])]
    exact mul_add _ _ _

lemma gen_val (hU : good D U) (v : D.I) (a : BS D U) :
    Val D U (generator hp hU v (reduceF hp D U a)) = baseMul D U v a :=
  (gen_exists hp hU v _).choose_spec _ rfl

def combine (hU : good D U) : (Ix D → OS hp D U) →+ Sec (thick D A).ideal U where
  toFun x := ∑ i, generator hp hU (basisI D i) (x i)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

lemma combine_val (hU : good D U) (a : Ix D → BS D U) :
    Val D U (combine hp hU (fun i => reduceF hp D U (a i))) =
      ∑ i, baseMul D U (basisI D i) (a i) := by
  change Val D U (∑ i, generator hp hU (basisI D i) (reduceF hp D U (a i))) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => gen_val hp hU _ _)

lemma combine_bijective (hU : good D U) : Function.Bijective (combine hp hU) := by
  let _alg : Algebra D.B (BS D U) := (ground D U).hom.toAlgebra
  have : Module.Flat D.B (BS D U) := (RingHom.flat_algebraMap_iff.mp (ground_flat D U hU))
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    choose a ha using fun i => reduce_surj hp D U hU (x i)
    have hz := combine_val hp hU a
    rw [show (fun i => reduceF hp D U (a i)) = x from funext ha, hx, map_zero] at hz
    have he := independent (S := BS D U) (T := OS hp D U) D (reduceF hp D U).hom
      (baseRing X.hom (residueIn D hp ⁻¹ᵁ U)).hom
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (reduce_push hp D U hU).w)) a hz.symm
    funext i
    exact (ha i).symm.trans (he i)
  · intro z
    have hz : Val D U z ∈ RingHom.ker ((thick D A).i.app ((thick D A).up U)).hom :=
      MOD06Units.value_zero (thick D A).i (thick D A).sq U z
    rw [kernel_ideal D U hU] at hz
    obtain ⟨a,ha⟩ := expansion (S := BS D U) D (Val D U z) hz
    exact ⟨_, (show Function.Injective (Val D U) from val_inj D U)
      ((combine_val hp hU a).trans ha)⟩
end GeoVolumeTwo.PicTangent

namespace GeoVolumeTwo.PicTangent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open LineLifting
open Zariski (Sec Ab)
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable {A : SchemeOverRing k} {X : SchemeOverRing F}
  {p : X.left ⟶ A.left} (hp : IsPullback p X.hom A.hom (test k F).hom) (D : Layer k F)

lemma up_pre (Y : Thickening.{u}) (V : Y.Y.Opens) :
    Y.up (Y.i ⁻¹ᵁ V) = V := by
  ext x
  let e := thickeningHomeomorph Y.i Y.sq
  change e (e.symm x) ∈ V ↔ x ∈ V
  rw [e.apply_symm_apply]

abbrev Basic (A : SchemeOverRing k) := { U : (thick D A).X.Opens // good D U }
abbrev basic (V : Basic D A) := V.val
lemma basic_basis (A : SchemeOverRing k) :
    TopologicalSpace.Opens.IsBasis (Set.range (basic D (A := A))) := by
  let Y := thick D A
  have h := Y.Y.isBasis_affineOpens.of_isInducing Y.i.isClosedEmbedding.isEmbedding.isInducing
  convert h using 1
  ext U
  constructor
  · rintro ⟨V,rfl⟩
    exact ⟨Y.up V.val, V.property, MOD06Units.pre_up Y.i Y.sq _⟩
  · rintro ⟨V,hV,rfl⟩
    exact ⟨⟨Y.i ⁻¹ᵁ V, by change IsAffineOpen (Y.up _); rw [up_pre]; exact hV⟩,rfl⟩

variable {D}
section Extend
variable {M N : Ab (thick D A).X}
    (a : ∀ U : Basic D A, Sec M U.val →+ Sec N U.val)
    (ha : ∀ U V : Basic D A, ∀ i : V.val ⟶ U.val, ∀ x,
       N.obj.map i.op (a U x) = a V (M.obj.map i.op x))

def extendBasic (ha : ∀ U V : Basic D A, ∀ i : V.val ⟶ U.val, ∀ x,
       N.obj.map i.op (a U x) = a V (M.obj.map i.op x)) : M ⟶ N :=
  ⟨TopCat.Sheaf.restrictHomEquivHom M.obj N (basic_basis D A)
    { app := fun U => AddCommGrpCat.ofHom (a U.unop)
      naturality := fun U V i => AddCommGrpCat.ext fun x =>
        (ha U.unop V.unop ((inducedFunctor (basic D (A := A))).map i.unop) x).symm }⟩

include ha in
lemma extendBasic_app (U : Basic D A) :
    (extendBasic a ha).hom.app (op U.val) = AddCommGrpCat.ofHom (a U) := by
  exact TopCat.Sheaf.extend_hom_app _ _ (basic_basis D A) _ U

lemma basic_ext {f g : M ⟶ N} (h : ∀ U : Basic D A,
    ∀ x, f.hom.app (op U.val) x = g.hom.app (op U.val) x) : f = g :=
  Sheaf.hom_ext_iff.mpr (TopCat.Sheaf.hom_ext _ _ (basic_basis D A)
    (fun U => AddCommGrpCat.ext (h U)))
end Extend
end GeoVolumeTwo.PicTangent

namespace GeoVolumeTwo.PicTangent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open LineLifting
open Zariski (Sec Ab)
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable {A : SchemeOverRing k} {X : SchemeOverRing F}
  {p : X.left ⟶ A.left} (hp : IsPullback p X.hom A.hom (test k F).hom) {D : Layer k F}

abbrev Ores {U V : Basic D A} (i : V.val ⟶ U.val) :=
  X.left.presheaf.map ((TopologicalSpace.Opens.map (residueIn D hp).base).map i).op

lemma generator_res (v : D.I) (U V : Basic D A) (i : V.val ⟶ U.val) (x : OS hp D U.val) :
    (thick D A).ideal.obj.map i.op (generator hp U.property v x) =
      generator hp V.property v (Ores hp (U := U) (V := V) i x) := by
  obtain ⟨a,rfl⟩ := reduce_surj hp D U.val U.property x
  let j := (TopologicalSpace.Opens.map (thick D A).back).map i
  let ρ := (thick D A).Y.presheaf.map j.op
  have he : reduceF hp D U.val ≫ Ores hp (U := U) (V := V) i =
      ρ ≫ reduceF hp D V.val := by
    unfold reduceF ρ Ores
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  have hr : ground D U.val ≫ ρ = ground D V.val :=
    baseRing_res _ _ _ j
  apply (show Function.Injective (Val D V.val) from val_inj D V.val)
  have hv (z : Sec (thick D A).ideal U.val) :
      Val D V.val ((thick D A).ideal.obj.map i.op z) = ρ (Val D U.val z) :=
    MOD06Compare.val_res _ _ i z
  rw [hv, gen_val, ← CommRingCat.comp_apply, he, CommRingCat.comp_apply, gen_val]
  unfold baseMul
  rw [map_mul]
  exact congrArg (fun t => t * ρ a) (ConcreteCategory.congr_hom hr (D.inc v))

def decompose (U : Basic D A) :
    Sec (thick D A).ideal U.val ≃+ (Ix D → OS hp D U.val) :=
  (AddEquiv.ofBijective (combine hp U.property) (combine_bijective hp U.property)).symm

lemma combine_res (U V : Basic D A) (i : V.val ⟶ U.val) (x : Ix D → OS hp D U.val) :
    (thick D A).ideal.obj.map i.op (combine hp U.property x) =
      combine hp V.property (fun j => Ores hp (U := U) (V := V) i (x j)) := by
  change (thick D A).ideal.obj.map i.op (∑ j, generator hp U.property (basisI D j) (x j)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => generator_res hp _ U V i _

lemma decompose_res (U V : Basic D A) (i : V.val ⟶ U.val) (x : Sec (thick D A).ideal U.val)
    (j : Ix D) :
    Ores hp (U := U) (V := V) i (decompose hp U x j) =
      decompose hp V ((thick D A).ideal.obj.map i.op x) j := by
  have h : (fun j => Ores hp (U := U) (V := V) i (decompose hp U x j)) =
      decompose hp V ((thick D A).ideal.obj.map i.op x) := by
    apply (combine_bijective hp V.property).1
    rw [← combine_res]
    exact (congrArg ((thick D A).ideal.obj.map i.op) ((decompose hp U).symm_apply_apply x)).trans
      ((decompose hp V).symm_apply_apply _).symm
  exact congrFun h j

abbrev Odir (D : Layer k F) : Ab (thick D A).X := (direct (residueIn D hp)).obj (O X)

def gen (v : D.I) : Odir hp D ⟶ (thick D A).ideal :=
  extendBasic (M := Odir hp D) (N := (thick D A).ideal)
    (fun U => generator hp U.property v) (generator_res hp v)

def coordinate (j : Ix D) : (thick D A).ideal ⟶ Odir hp D :=
  extendBasic (M := (thick D A).ideal) (N := Odir hp D)
    (fun U => (Pi.evalAddMonoidHom _ j).comp (decompose hp U).toAddMonoidHom)
    (fun U V i x => decompose_res hp U V i x j)

lemma gen_apply (v : D.I) (U : Basic D A) (x : OS hp D U.val) :
    (gen hp v).hom.app (op U.val) x = generator hp U.property v x :=
  by unfold gen; rw [extendBasic_app]; rfl

lemma coord_apply (j : Ix D) (U : Basic D A) (x : Sec (thick D A).ideal U.val) :
    (coordinate hp j).hom.app (op U.val) x = decompose hp U x j :=
  by unfold coordinate; rw [extendBasic_app]; rfl

lemma gen_add (v w : D.I) : gen hp (v+w) = gen hp v + gen hp w := by
  apply basic_ext
  intro U x
  obtain ⟨a,ha⟩ := reduce_surj hp D U.val U.property x
  change (gen hp (v+w)).hom.app (op U.val) x =
    (gen hp v).hom.app (op U.val) x + (gen hp w).hom.app (op U.val) x
  rw [← ha, gen_apply, gen_apply, gen_apply]
  apply (show Function.Injective (Val D U.val) from val_inj D U.val)
  rw [map_add, gen_val, gen_val, gen_val]
  unfold baseMul
  simp only [map_add,add_mul]

def generators (D : Layer k F) : D.I →+ (Odir hp D ⟶ (thick D A).ideal) :=
  AddMonoidHom.mk' _ (gen_add hp)

lemma decompose_gen (U : Basic D A) (i : Ix D) (x : OS hp D U.val) :
    decompose hp U (generator hp U.property (basisI D i) x) =
      fun j => if i = j then x else 0 := by
  apply (combine_bijective hp U.property).1
  refine ((decompose hp U).symm_apply_apply _).trans ?_
  change _ = ∑ j, generator hp U.property (basisI D j) (if i = j then x else 0)
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

lemma pair (i j : Ix D) : gen hp (basisI D i) ≫ coordinate hp j =
    if i = j then 𝟙 _ else 0 := by
  apply basic_ext
  intro U x
  change (coordinate hp j).hom.app (op U.val) ((gen hp (basisI D i)).hom.app (op U.val) x) = _
  rw [gen_apply,coord_apply,decompose_gen]
  dsimp only
  split <;> rfl

lemma total (D : Layer k F) :
    ∑ i, coordinate hp i ≫ gen hp (basisI D i) = 𝟙 _ := by
  apply basic_ext
  intro U x
  let ev : ((thick D A).ideal ⟶ (thick D A).ideal) →+ Sec (thick D A).ideal U.val :=
    ⟨⟨fun a => a.hom.app (op U.val) x,rfl⟩,fun _ _ => rfl⟩
  change ev (∑ i, coordinate hp i ≫ gen hp (basisI D i)) = x
  rw [map_sum]
  refine Eq.trans (b := combine hp U.property (decompose hp U x)) ?_
    ((decompose hp U).symm_apply_apply _)
  apply Finset.sum_congr rfl
  intro i _
  change (gen hp (basisI D i)).hom.app (op U.val) ((coordinate hp i).hom.app (op U.val) x) =
    generator hp U.property (basisI D i) (decompose hp U x i)
  rw [coord_apply, gen_apply]

lemma times_app (a : F) (U : Basic D A) (x : OS hp D U.val) :
    ((direct (residueIn D hp)).map (times X a)).hom.app (op U.val) x =
      baseRing X.hom (residueIn D hp ⁻¹ᵁ U.val) a * x := by
  change (show OS hp D U.val from LinearAlgebraicGroups.Specs.OrderedCechComparison.groundRingHomOpen
      (Over.mk X.hom) (residueIn D hp ⁻¹ᵁ U.val) a) * x = _
  rw [Specs.SchemeFoundations.AffineCoverCohomology.groundRingHomOpen_eq]
  rfl

lemma scalar_gen (a : F) (v : D.I) :
    gen hp (a • v) = (direct (residueIn D hp)).map (times X a) ≫ gen hp v := by
  apply basic_ext
  intro U x
  obtain ⟨b,hb⟩ := (D.residue.comp D.onto) a
  change D.res (D.q b) = a at hb
  obtain ⟨c,hc⟩ := reduce_surj hp D U.val U.property x
  change (gen hp (a • v)).hom.app (op U.val) x = (gen hp v).hom.app (op U.val)
    (((direct (residueIn D hp)).map (times X a)).hom.app (op U.val) x)
  have eq : reduceF hp D U.val (ground D U.val b) =
      baseRing X.hom (residueIn D hp ⁻¹ᵁ U.val) a := by
    rw [← hb]
    exact ConcreteCategory.congr_hom (reduce_push hp D U.val U.property).w b
  let d : BS D U.val := ground D U.val b
  have he : reduceF hp D U.val (d * c) =
      baseRing X.hom (residueIn D hp ⁻¹ᵁ U.val) a * reduceF hp D U.val c := by
    rw [map_mul, show reduceF hp D U.val d = _ from eq]
  rw [gen_apply, gen_apply, times_app, ← hc, ← he]
  apply (show Function.Injective (Val D U.val) from val_inj D U.val)
  rw [gen_val,gen_val, ← hb]
  unfold baseMul
  rw [← D.action]
  change (show BS D U.val from ground D U.val (b * D.inc v)) * c =
    (show BS D U.val from ground D U.val (D.inc v)) * (d * c)
  have hd : (show BS D U.val from ground D U.val (b * D.inc v)) =
      d * (show BS D U.val from ground D U.val (D.inc v)) := map_mul _ _ _
  rw [hd, mul_assoc, mul_left_comm]
end GeoVolumeTwo.PicTangent

namespace GeoVolumeTwo.PicTangent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open LineLifting
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable {A : SchemeOverRing k} {X : SchemeOverRing F}
  {p : X.left ⟶ A.left} (hp : IsPullback p X.hom A.hom (test k F).hom)
  {D E : Layer k F} (f : Change D E)

lemma up_change {Y Z : Thickening.{u}} (m : Thickening.Map Z Y) (U : Y.X.Opens) :
    Z.up (m.f ⁻¹ᵁ U) = m.g ⁻¹ᵁ Y.up U := by
  rw [← up_pre Z (m.g ⁻¹ᵁ Y.up U), ← Scheme.Hom.comp_preimage, m.comm,
    Scheme.Hom.comp_preimage]
  exact congrArg (fun V => Z.up (m.f ⁻¹ᵁ V)) (MOD06Units.pre_up _ Y.sq U).symm

def inverseBasic (U : Basic D A) : Basic E A :=
  ⟨(thickMap A f).f ⁻¹ᵁ U.val, by
    have : IsAffineHom (arrow f.top).left := by
      have : IsAffine (test k D.B).left := inferInstanceAs (IsAffine (Spec _))
      have : IsAffine (test k E.B).left := inferInstanceAs (IsAffine (Spec _))
      infer_instance
    have : IsAffineHom (thickMap A f).g :=
      MorphismProperty.of_isPullback (RigidPic.test_square A (arrow f.top)).flip this
    change IsAffineOpen ((thick E A).up ((thickMap A f).f ⁻¹ᵁ U.val))
    rw [up_change]
    exact IsAffineOpen.preimage (show IsAffineOpen ((thick D A).up U.val) from U.property) (thickMap A f).g⟩

abbrev liftTop (U : Basic D A) : BS D U.val ⟶ BS E (inverseBasic f U).val :=
  (thickMap A f).g.appLE _ _ (Thickening.inverseOpen (thickMap A f) U.val)

lemma liftGround (U : Basic D A) (v : D.I) (a : BS D U.val) :
    liftTop f U (baseMul D U.val v a) =
      baseMul E (inverseBasic f U).val (f.lin v) (liftTop f U a) := by
  have he : ground D U.val ≫ liftTop f U =
      CommRingCat.ofHom f.top.toRingHom ≫ ground E (inverseBasic f U).val :=
    baseRing_natural (proj A (test k D.B)) (r := proj A (test k E.B))
      (q := f.top.toRingHom) (j := (thickMap A f).g)
      (pullback.lift_snd _ _ _) _ _ _
  unfold baseMul
  rw [map_mul]
  have hk := ConcreteCategory.congr_hom he (D.inc v)
  rw [CommRingCat.comp_apply,CommRingCat.comp_apply] at hk
  change liftTop f U _ = ground E (inverseBasic f U).val (f.top (D.inc v)) at hk
  rw [f.kernel] at hk
  exact congrArg (fun t => t * liftTop f U a) hk

lemma cast_sections {Y : Scheme.{u}} (X : SchemeOverRing F)
    (u v : X.left ⟶ Y) (e : u = v) (U : Y.Opens) (x : Γ(X.left,u ⁻¹ᵁ U)) :
    (eqToHom (congrArg (fun z => (direct z).obj (O X)) e)).hom.app (op U) x =
      X.left.presheaf.map (eqToHom (congrArg (fun z : X.left ⟶ Y => z ⁻¹ᵁ U) e.symm)).op x := by
  subst v
  change x = X.left.presheaf.map (𝟙 (op (u ⁻¹ᵁ U))) x
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma lift_reduction (U : Basic D A) (a : BS D U.val) :
    (eqToHom (congrArg (fun z => (direct z).obj (O X)) (residue_natural hp f))).hom.app
      (op U.val) (reduceF hp D U.val a) =
      reduceF hp E (inverseBasic f U).val (liftTop f U a) := by
  have hw : (residueIn E hp ≫ (thick E A).i) ≫ (thickMap A f).g =
      residueIn D hp ≫ (thick D A).i := by
    rw [Category.assoc, (thickMap A f).comm, ← Category.assoc, ← residue_natural hp f]
  rw [cast_sections X _ _ (residue_natural hp f)]
  unfold reduceF liftTop
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map,
    Scheme.Hom.appLE_comp_appLE]
  have aux {Y : Scheme.{u}} {j l : X.left ⟶ Y} (e : j = l) (V : Y.Opens) (W : X.left.Opens)
      (hj : W ≤ j ⁻¹ᵁ V) (hl : W ≤ l ⁻¹ᵁ V) : j.appLE V W hj = l.appLE V W hl := by
    subst l
    rfl
  exact ConcreteCategory.congr_hom (aux hw.symm _ _ _ _) a

lemma gen_natural (r : (thick D A).ideal ⟶ (direct (thickMap A f).f).obj (thick E A).ideal)
    (hr : ∀ U t, (thick E A).val _ (r.hom.app (op U) t) =
        (thickMap A f).g.appLE _ _ (Thickening.inverseOpen (thickMap A f) U)
          ((thick D A).val U t)) (v : D.I) :
    gen hp v ≫ r =
      eqToHom (congrArg (fun z => (direct z).obj (O X)) (residue_natural hp f)) ≫
        (direct (thickMap A f).f).map (gen hp (f.lin v)) := by
  apply basic_ext
  intro U x
  obtain ⟨a,ha⟩ := reduce_surj hp D U.val U.property x
  let V := inverseBasic f U
  change r.hom.app (op U.val) ((gen hp v).hom.app (op U.val) x) =
    (gen hp (f.lin v)).hom.app (op V.val)
      ((eqToHom (congrArg (fun z => (direct z).obj (O X)) (residue_natural hp f))).hom.app
        (op U.val) x)
  rw [← ha, lift_reduction,gen_apply,gen_apply]
  apply (show Function.Injective (Val E V.val) from val_inj E V.val)
  have ht (z : Zariski.Sec (thick D A).ideal U.val) :
      Val E V.val (r.hom.app (op U.val) z) = liftTop f U (Val D U.val z) := hr _ _
  rw [ht, gen_val, gen_val, liftGround]

/-- The basis is used only for the inverse coordinates. The generator maps commute with every change of layer. -/
def sheafModel : SheafComponents A X :=
  ⟨fun D => residueIn D hp, residue_homeo hp, generators hp, fun _ => scalar_gen hp,
    fun _ => coordinate hp, fun _ => pair hp, total hp, fun f => residue_natural hp f,
    fun f r hr v => gen_natural hp f r hr v⟩

theorem deformation : Specs.GeoVolumeTwo.PicTangent.deformation.{u} := by
  intro k F _ _ _ A _ hA X p hp
  exact deformation_of_sheaves hA (sheafModel hp)

end GeoVolumeTwo.PicTangent
