import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicJac
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Curves
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCech
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaKummer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicFunctor
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicJac
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD03
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Av
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA04
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.Etale.Field
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Limits Opposite
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Torsors
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus
open Specs.GeoVolumeTwo.PicOpen
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.ETA04
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

lemma picardOf (h : Specs.GeoVolumeTwo.EtaPic.comparison.{u}) :
    Specs.GeoVolumeTwo.ETA04.picard.{u} := by
  intro d X
  obtain ⟨e,_,_,_,_,ht,_⟩ := h d
  refine ⟨{ toEquiv := Additive.toMul.trans (e X)
            map_add' := ?_ }⟩
  intro x y
  change e X (x.toMul * y.toMul) = e X x.toMul + e X y.toMul
  exact Quotient.inductionOn₂ (s₁ := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (s₂ := SchemeFoundations.LineBundleSpecs.lineBundleIso _) x.toMul y.toMul
    fun L M => ht X L M (SchemeFoundations.LineBundles.tensorLineBundle L M).property

lemma power_eq (d : rootsDescent.{u}) (X : Scheme.{u}) (n : ℕ) :
    kummerPower d X n = n • 𝟙 (Gm d X) := by
  induction n with
  | zero => ext U x; simp [kummerPower]
  | succ n ih =>
    rw [succ_nsmul, ← ih]
    ext U x
    change (n+1) • x = n • x + x
    exact succ_nsmul _ _

/-- In the long exact sequence, surjectivity on H⁰ kills the connecting map.
Exactness at H¹ then identifies the image of the inclusion with the n-torsion. -/
lemma cohomKernel (d : rootsDescent.{u}) (X : Scheme.{u}) (n : ℕ)
    (hk : Epi (kummerPower d X n) ∧ ∃ w : kummerIn d X n ≫ kummerPower d X n = 0,
      Nonempty (IsLimit (KernelFork.ofι (kummerIn d X n) w)))
    (hex : Specs.GeoVolumeTwo.EtaDerived.exactness.{u,u})
    (hs : Function.Surjective (fun x : (H AddCommGrpCat.{u} X 0).obj (Gm d X) => n • x)) :
    let f := (H AddCommGrpCat.{u} X 1).map (kummerIn d X n)
    Function.Injective f ∧ ∀ y, n • y = 0 ↔ ∃ x, f x = y := by
  obtain ⟨he,w,⟨l⟩⟩ := hk
  let S := ShortComplex.mk _ _ w
  have hm : Mono (kummerIn d X n) := mono_of_isLimit_fork l
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel l) hm he
  obtain ⟨ht,_,hl⟩ := hex (AbSheaf X)
  have seq := hl _ (RGamma AddCommGrpCat.{u} X) _ (ht hS)
  obtain ⟨_,⟨w₀,h₀⟩,⟨w₁,h₁⟩⟩ := seq 0
  obtain ⟨⟨w₂,h₂⟩,_⟩ := seq 1
  have eq (i : ℕ) (x : (H AddCommGrpCat.{u} X i).obj (Gm d X)) :
      (H AddCommGrpCat.{u} X i).map (kummerPower d X n) x = n • x := by
    rw [power_eq, Functor.map_nsmul, CategoryTheory.Functor.map_id]
    exact DFunLike.congr_fun (AddCommGrpCat.hom_nsmul n _) x
  have ep : Epi ((H AddCommGrpCat.{u} X 0).map (kummerPower d X n)) := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    simpa only [Function.Surjective,eq] using hs
  constructor
  · apply (AddCommGrpCat.mono_iff_injective _).mp
    apply h₁.mono_g
    apply (cancel_epi ((H AddCommGrpCat.{u} X 0).map (kummerPower d X n))).mp
    exact w₀.trans (comp_zero.symm)
  · intro y
    rw [← eq 1 y]
    constructor
    · exact (ShortComplex.ab_exact_iff _).mp h₂ y
    · rintro ⟨x,rfl⟩
      exact (ShortComplex.mk _ _ w₂).ab_zero_apply x

lemma kernelEquiv {A : Type*} [AddCommGroup A]
    {C D : AddCommGrpCat.{u}} (f : C ⟶ D) (e : A ≃+ D) (n : ℕ)
    (hf : Function.Injective f) (hr : ∀ y, n • y = 0 ↔ ∃ x, f x = y) :
    ∃ i : C ≃+ (nsmulAddMonoidHom (α := A) n).ker, ∀ x, e (i x).val = f x := by
  let g := (e.symm.toAddMonoidHom.comp f.hom).codRestrict
    (nsmulAddMonoidHom (α := A) n).ker (by
      intro x
      change n • e.symm (f x) = 0
      rw [← map_nsmul, (hr _).mpr ⟨x,rfl⟩,map_zero])
  have hg (x) : e (g x).val = f x := e.apply_symm_apply _
  have hb : Function.Bijective g := by
    constructor
    · intro x y h
      apply hf
      rw [← hg,← hg y,h]
    · rintro ⟨a,ha⟩
      change n • a = 0 at ha
      obtain ⟨x,hx⟩ := (hr (e a)).mp (by rw [← map_nsmul,ha,map_zero])
      exact ⟨x, Subtype.ext (e.injective ((hg x).trans hx))⟩
  exact ⟨AddEquiv.ofBijective g hb,hg⟩

lemma divisible (d : rootsDescent.{u}) {k : Type u} [Field k] [IsAlgClosed k]
    (X : Scheme.{u}) (a : k ≃+* Γ(X, ⊤)) (n : ℕ) (hn : 0 < n)
    (e : (H AddCommGrpCat.{u} X 0).obj (Gm d X) ≅
      (sections AddCommGrpCat.{u} X).obj (Gm d X)) :
    Function.Surjective (fun x : (H AddCommGrpCat.{u} X 0).obj (Gm d X) => n • x) := by
  let b := e.addCommGroupIsoToAddEquiv
  intro y
  have : Nontrivial Γ(X, ⊤) := a.injective.nontrivial
  let v : Roots 0 X := b y
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.symm v.toMul.val.val) hn
  have eq : a z ^ n = v.toMul.val.val := by rw [← map_pow,hz,a.apply_symm_apply]
  have hu : IsUnit (a z) := by
    apply IsUnit.map a
    apply isUnit_iff_ne_zero.mpr
    intro h
    rw [h,map_zero,zero_pow hn.ne'] at eq
    exact v.toMul.val.ne_zero eq.symm
  let w : Roots 0 X := Additive.ofMul ⟨hu.unit, (mem_rootsOfUnity _ _).mpr (pow_zero _)⟩
  refine ⟨b.symm w,b.injective ?_⟩
  rw [map_nsmul,b.apply_symm_apply]
  change n • w = v
  exact Additive.toMul.injective (Subtype.ext (Units.ext eq))

/-- Compute both models of degree-zero cohomology with the same injective resolution. -/
def degreeZero (d : rootsDescent.{u}) (X : Scheme.{u}) :
    (H AddCommGrpCat.{u} X 0).obj (Gm d X) ≅ (sections AddCommGrpCat.{u} X).obj (Gm d X) := by
  let I := InjectiveResolution.of (Gm d X)
  let F := sections AddCommGrpCat.{u} X
  exact EtaCech.resolutionIso F I 0 ≪≫ (I.isoRightDerivedObj F 0).symm ≪≫
    F.rightDerivedZeroIsoSelf.app _

open SchemeFoundations.LineBundleSpecs (unit)
open private frameOfTrivialization topBasis from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence
variable {k : Type u} [Field k] {Y : Scheme.{u}}

/-- A local frame at the unique point of Spec k is a global frame. -/
lemma globalRank (p : Y ⟶ Spec (.of k)) (d : ℕ)
    (hr : IsLocallyFreeOfRank ((Scheme.Modules.pushforward p).obj (unit Y)) d) :
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
    Module.finrank k Γ(Y, ⊤) = d := by
  letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
  obtain ⟨U,hx,⟨f⟩⟩ := hr (IsLocalRing.closedPoint k)
  have h : U = ⊤ := top_unique fun x _ => by
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint k)]
  subst U
  let M := (Scheme.Modules.pushforward p).obj (unit Y)
  let b := (topBasis (frameOfTrivialization (M := M) (U := ⊤) (n := d) f)).equivFun
  let a := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let e : Γ(Y, ⊤) ≃ₗ[k] (Fin d → k) :=
    { b.toEquiv.trans (Equiv.arrowCongr (Equiv.refl (Fin d)) a.toEquiv) with
      map_add' := by
        intro x y
        funext i
        change a (b (x + y) i) = a (b x i) + a (b y i)
        rw [map_add,Pi.add_apply,map_add]
      map_smul' := by
        intro c x
        funext i
        change a (b (a.symm c • (show Γ(M, ⊤) from x)) i) = c * a (b x i)
        rw [map_smul,Pi.smul_apply,smul_eq_mul,map_mul,a.apply_symm_apply] }
  exact e.finrank_eq.trans ((Module.finrank_pi k).trans (Fintype.card_fin d))

abbrev basePt (k : Type u) [Field k] : SchemeOverRing k := Over.mk (𝟙 (Spec (.of k)))

/-- Over an algebraically closed field a finite étale algebra splits into
one copy of the field for each point of its spectrum. Every point is closed. -/
lemma pointCount [IsAlgClosed k] (Z : SchemeOverRing k) [IsFinite Z.hom] [Etale Z.hom]
    (d : ℕ) (hr : IsLocallyFreeOfRank ((Scheme.Modules.pushforward Z.hom).obj (unit Z.left)) d) :
    Nat.card (basePt k ⟶ Z) = d := by
  let p := Z.hom
  have : IsAffine Z.left := isAffine_of_isAffineHom Z.hom
  let a := (Scheme.ΓSpecIso (.of k)).inv
  letI := (a ≫ p.appTop).hom.toAlgebra
  have hf : Module.Finite k Γ(Z.left, ⊤) :=
    p.finite_appTop.comp (RingHom.Finite.of_surjective a.hom
      (ConcreteCategory.bijective_of_isIso _).2)
  have he : Algebra.Etale k Γ(Z.left, ⊤) := by
    apply RingHom.etale_algebraMap.mp
    have h : p.appTop.hom.Etale := HasRingHomProperty.appTop (P := @Etale) p inferInstance
    exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective
      (ConcreteCategory.bijective_of_isIso a)) h
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed k Γ(Z.left, ⊤)
  have : IsArtinianRing Γ(Z.left, ⊤) := IsArtinianRing.of_finite k _
  let t : Z.left ≃ₜ PrimeSpectrum Γ(Z.left, ⊤) := Z.left.isoSpec.hom.homeomorph
  letI : T1Space Z.left := t.symm.t1Space
  let r : (basePt k ⟶ Z) ≃ {f : Spec (.of k) ⟶ Z.left // f ≫ Z.hom = 𝟙 _} :=
    { toFun := fun f => ⟨f.left,Over.w f⟩
      invFun := fun f => Over.homMk f.val f.property
      left_inv := fun f => by ext; rfl
      right_inv := fun f => rfl }
  let s : closedPoints Z.left ≃ Z.left :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x,isClosed_singleton⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI := Fintype.ofFinite (PrimeSpectrum Γ(Z.left, ⊤))
  rw [Nat.card_congr (r.trans ((pointEquivClosedPoint Z.hom).trans (s.trans t.toEquiv))),
    Nat.card_eq_fintype_card, ← Module.finrank_pi k, ← e.toLinearEquiv.finrank_eq]
  exact globalRank Z.hom d hr

open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open scoped CategoryTheory.Obj
abbrev torsion (G : Type*) [Group G] (n : ℕ) := {x : G // x ^ n = 1}

/-- The defining pullback of the kernel parametrizes points killed by n. -/
def kernelPoints (J : SchemeOverRing k) [GrpObj J] (n : ℕ) :
    torsion (basePt k ⟶ J) n ≃ (basePt k ⟶ groupKernel (intMultiplication J n)) := by
  let f := intMultiplication J n
  let z := (groupUnit J).left
  have one : (1 : basePt k ⟶ J).left = z := by
    change (toUnit (basePt k)).left ≫ z = z
    rw [show (toUnit (basePt k)).left = 𝟙 _ from
      (Category.comp_id _).symm.trans (Over.w (toUnit (basePt k))), Category.id_comp]
  have iff (x : basePt k ⟶ J) : x ^ n = 1 ↔ x.left ≫ f.left = z := by
    have h : x ≫ f = x ^ n := by
      unfold f intMultiplication
      rw [zpow_natCast,comp_pow,Category.comp_id]
    rw [← h,← one]
    exact ⟨fun e => congrArg (fun a => a.left) e,fun e => Over.OverMorphism.ext e⟩
  let K := groupKernel f
  have snd (a : basePt k ⟶ K) : a.left ≫ pullback.snd f.left z = 𝟙 _ := by
    have w := Over.w a
    change a.left ≫ pullback.snd f.left z ≫ 𝟙 _ = 𝟙 _ at w
    rwa [Category.comp_id] at w
  have proj (a : basePt k ⟶ K) : (a.left ≫ pullback.fst f.left z) ≫ f.left = z := by
    rw [Category.assoc,pullback.condition,← Category.assoc,snd,Category.id_comp]
  let x (a : basePt k ⟶ K) : basePt k ⟶ J := Over.homMk (a.left ≫ pullback.fst f.left z)
    (by rw [← Over.w f,← Category.assoc,proj]; exact Over.w (groupUnit J))
  have w (a : torsion (basePt k ⟶ J) n) : a.val.left ≫ f.left = 𝟙 _ ≫ z :=
    ((iff _).mp a.property).trans (Category.id_comp _).symm
  refine { toFun := fun a => Over.homMk (pullback.lift _ _ (w a)) ?_
           invFun := fun a => ⟨x a,(iff _).mpr (proj a)⟩
           left_inv := ?_
           right_inv := ?_ }
  · change pullback.lift _ _ _ ≫ pullback.snd f.left z ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id,pullback.lift_snd]
  · intro a
    exact Subtype.ext (Over.OverMorphism.ext (pullback.lift_fst _ _ (w a)))
  · intro a
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (snd a).symm

open GeoVolumeTwo.Rigid Specs.GeoVolumeTwo.PicCurve Specs.GeoVolumeTwo.PicJac
open SchemeFoundations.LineBundles (pullbackPic pullbackPicClass pullbackPicClass_comp pullbackPicClass_id)
open SchemeFoundations.ProjectiveMorphismCalculus
open _root_.GeoVolumeTwo.PicFunctor (forgetFrame forget_injective forget_product forget_lineClass pull_product)
variable {X P J : SchemeOverRing k} {e : basePt k ⟶ X}

lemma hasPoint [IsAlgClosed k] (hx : Hyp X) : Nonempty (basePt k ⟶ X) := by
  have : LocallyOfFiniteType X.hom := hx.1.1
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have : GeometricallyIntegral X.hom := hx.2.2.2
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨x,_,h⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X.left))
    isOpen_univ.isLocallyClosed
  exact ⟨Over.homMk (pointOfClosedPoint X.hom x h) (pointOfClosedPoint_comp _ _ _)⟩

def pullToCurve (X : SchemeOverRing k) :
    Pic (space X (basePt k)) ≃* Pic X.left := by
  let f := pullback.fst X.hom (𝟙 _)
  have : IsIso f := inferInstanceAs (IsIso (pullback.fst X.hom (𝟙 _)))
  exact { toFun := pullbackPicClass (inv f)
          invFun := pullbackPicClass f
          left_inv := fun a => by rw [← pullbackPicClass_comp,IsIso.hom_inv_id,pullbackPicClass_id]
          right_inv := fun a => by rw [← pullbackPicClass_comp,IsIso.inv_hom_id,pullbackPicClass_id]
          map_mul' := fun a b => map_mul (pullbackPic (inv f)) a b }

/-- Normalization along the marking leaves the Picard class unchanged
because every line on the base field is trivial. -/
lemma forgetSurj (e : basePt k ⟶ X) (triv : ∀ b : Pic (Spec (.of k)), b = 1) :
    Function.Surjective (forgetFrame (e := e) (T := basePt k)) := by
  intro a
  refine Quotient.inductionOn (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _) a
    fun L => ⟨lineClass e (basePt k) L,?_⟩
  rw [forget_lineClass,triv (pullbackPicClass (mark e (basePt k)) (picClass L)),inv_one,
    show pullbackPicClass (proj X (basePt k)) 1 = 1 from map_one (pullbackPic _),_root_.mul_one]
  rfl

section
variable [GrpObj P] (R : Representation e P)
    (mul : ∀ (T : SchemeOverRing k) (f g : T ⟶ P),
      R.classify T (f * g) = product (R.classify T f) (R.classify T g))
include mul in
def picPoints (triv : ∀ b : Pic (Spec (.of k)), b = 1) :
    (basePt k ⟶ P) ≃* Pic X.left := by
  let g : PicRigid e (basePt k) ≃ Pic (space X (basePt k)) :=
    Equiv.ofBijective forgetFrame ⟨forget_injective,forgetSurj e triv⟩
  let h : (basePt k ⟶ P) ≃* Pic (space X (basePt k)) :=
    { toEquiv := (R.classify _).trans g
      map_mul' := fun x y => (congrArg forgetFrame (mul _ x y)).trans (forget_product _ _) }
  exact h.trans (pullToCurve X)

lemma degree_zero_of_torsion {G : Type*} [Group G] (δ : G → ℤ)
    (add : ∀ x y, δ (x*y) = δ x + δ y) (x : G) (n : ℕ) (hn : 0 < n) (h : x ^ n = 1) :
    δ x = 0 := by
  have ho := add 1 1
  rw [_root_.one_mul] at ho
  have pow (m : ℕ) : δ (x ^ m) = (m : ℤ) * δ x := by
    induction m with
    | zero => rw [pow_zero]; simp; omega
    | succ m ih => rw [pow_succ,add,ih,Nat.cast_succ,add_mul,_root_.one_mul]
  have z := pow n
  rw [h,show δ 1 = 0 by omega] at z
  exact (mul_eq_zero.mp z.symm).resolve_left (by omega)

def liftTorsion [GrpObj J] (j : J ⟶ P) [IsMonHom j] [Mono j] (n : ℕ)
    (fac : ∀ x : torsion (basePt k ⟶ P) n, ∃ y : basePt k ⟶ J, y ≫ j = x.val) :
    torsion (basePt k ⟶ J) n ≃ torsion (basePt k ⟶ P) n :=
  Equiv.ofBijective (fun y => ⟨y.val ≫ j, by rw [← pow_comp,y.property,one_comp]⟩)
    ⟨fun _ _ h => Subtype.ext ((cancel_mono j).mp (congrArg Subtype.val h)),fun x => by
      obtain ⟨y,hy⟩ := fac x
      exact ⟨⟨y,(cancel_mono j).mp (by rw [pow_comp,hy,x.property,one_comp])⟩,Subtype.ext hy⟩⟩
end

def mapTorsion {G H : Type*} [Group G] [Group H] (a : G ≃* H) (n : ℕ) :
    torsion G n ≃ torsion H n :=
  a.toEquiv.subtypeEquiv (fun x => by
    change x ^ n = 1 ↔ a x ^ n = 1
    rw [← map_pow, map_eq_one_iff _ a.injective])

lemma countJac [IsAlgClosed k] (J : SchemeOverRing k) [GrpObj J] (ha : IsAbelianVariety J)
    (g : ℕ) (hg : schemeDimension J.left = g) (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : k))
    (rankLaw : Specs.GeoVolumeTwo.MultRank.multiplication.{u})
    (etaleLaw : Specs.GeoVolumeTwo.MOD03.multiplication.{u}) :
    Nat.card (torsion (basePt k ⟶ J) n) = n ^ (2*g) := by
  obtain ⟨_,_,_,hf,hr⟩ := rankLaw J ha g hg n hn
  have he : Etale (intMultiplication J n).left :=
    (etaleLaw J ha g hg n hn).2.2.2.mpr (.inr hu)
  have : Etale (groupKernel (intMultiplication J n)).hom := by
    change Etale (pullback.snd (intMultiplication J n).left (groupUnit J).left ≫ 𝟙 _)
    rw [Category.comp_id]
    infer_instance
  exact (Nat.card_congr (kernelPoints J n)).trans (pointCount _ _ hr)

/-- Test the degree of a torsion class after every algebraically closed field
extension. Each degree vanishes, so the class factors through the Jacobian. -/
lemma picCard [IsAlgClosed k] (hx : Hyp X) (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : k)) :
    Nat.card (torsion (Pic X.left) n) = n ^ (2 * genus X.hom) := by
  obtain ⟨e⟩ := hasPoint hx
  obtain ⟨P,G,R,mul,_,_,J,GJ,j,mj,hj,_,_,ha,_⟩ := PicJac.jacobian hx e
  have : Mono j := PicJac.stratumMono hj
  have fac (x : torsion (basePt k ⟶ P) n) : ∃ y : basePt k ⟶ J, y ≫ j = x.val := by
    apply (hj.2.2.2.2 _ _).mp
    apply (PicJac.degree_test _ _).mpr
    intro E _ _ _ t
    let δ (a : basePt k ⟶ P) := PicJac.degPic X E (forgetFrame (pull t (R.classify _ a)))
    apply degree_zero_of_torsion δ _ x.val n hn x.property
    intro a b
    unfold δ
    rw [mul,pull_product,forget_product,PicJac.deg_add hx]
  let m := picPoints R mul (fun b => PicOpen.fieldTrivial (F := k) b)
  let i := (liftTorsion j n fac).trans (mapTorsion m n)
  exact (Nat.card_congr i.symm).trans (countJac J ha _ hj.2.2.2.1 n hn hu
    MultRank.multiplication MOD03.multiplication)

theorem kummer : Specs.GeoVolumeTwo.ETA04.kummer.{u} := EtaKummer.exactSequence

theorem picard : Specs.GeoVolumeTwo.ETA04.picard.{u} := picardOf EtaPic.comparison

theorem curve : Specs.GeoVolumeTwo.ETA04.curve.{u} := by
  intro d k _ _ X hx n hn hu
  have : IsProper X.hom := isProper_of_classicallyProjective X.hom hx.2.2.1
  have : GeometricallyIntegral X.hom := hx.2.2.2
  have : IsIso X.hom.appTop := ProperConstants.constants X.hom
  let a := ((Scheme.ΓSpecIso (.of k)).symm ≪≫ asIso X.hom.appTop).commRingCatIsoToRingEquiv
  have hunit : IsUnit (n : Γ(X.left, ⊤)) := by simpa only [map_natCast] using hu.map a
  obtain ⟨e⟩ := picard d X.left
  obtain ⟨hi,hr⟩ := cohomKernel d X.left n (kummer d X.left n hn hunit)
    EtaDerived.exactness (divisible d X.left a n hn (degreeZero d X.left))
  obtain ⟨i,he⟩ := kernelEquiv _ e n hi hr
  refine ⟨⟨e,i,he⟩,(Nat.card_congr i.toEquiv).trans ?_⟩
  let t : (nsmulAddMonoidHom (α := Additive (Pic X.left)) n).ker ≃ torsion (Pic X.left) n :=
    Additive.toMul.subtypeEquiv (fun x => Iff.rfl)
  exact (Nat.card_congr t).trans (picCard hx n hn hu)

end GeoVolumeTwo.ETA04
