import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DES02
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RigidPic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicFunctor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProperConstants
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundles
open GeoVolumeTwo.Rigid
open GeoVolumeTwo.PicFunctor (forgetFrame forget_injective forget_product forget_lineClass)
universe u t
noncomputable section
namespace GeoVolumeTwo.RigidPic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Group
variable {S : Scheme.{u}} {X : Over S} (e : Over.mk (𝟙 S) ⟶ X) (T : Over S)

def twist (a : Pic (space X T)) : PicRigid e T :=
  lineClass e T (Quotient.out (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _) a)

lemma forget_twist (a : Pic (space X T)) :
    forgetFrame (twist e T a) = a * (pullbackPic (proj X T) (pullbackPic (mark e T) a))⁻¹ := by
  unfold twist
  rw [forget_lineClass]
  change picClass _ * pullbackPic (proj X T) (pullbackPic (mark e T) (picClass _))⁻¹ = _
  rw [map_inv]
  unfold picClass SchemeFoundations.LineBundleSpecs.picClass
  rw [Quotient.out_eq]

lemma marked (a : PicRigid e T) : pullbackPic (mark e T) (forgetFrame a) = 1 := by
  refine Quotient.inductionOn (s := relation e T) a fun A => ?_
  exact Quotient.sound ⟨A.frame⟩

lemma retract (a : PicRigid e T) : twist e T (forgetFrame a) = a := by
  apply forget_injective
  rw [forget_twist, marked, map_one, inv_one, mul_one]

instance group : CommGroup (PicRigid e T) where
  mul := product
  one := twist e T 1
  inv a := twist e T (forgetFrame a)⁻¹
  mul_assoc a b c := by
    apply forget_injective
    change forgetFrame (product (product a b) c) = forgetFrame (product a (product b c))
    simp only [forget_product, mul_assoc]
  mul_comm a b := by
    apply forget_injective
    change forgetFrame (product a b) = forgetFrame (product b a)
    simp only [forget_product, mul_comm]
  one_mul a := by
    apply forget_injective
    change forgetFrame (product (twist e T 1) a) = _
    simp [forget_product, forget_twist]
  mul_one a := by
    apply forget_injective
    change forgetFrame (product a (twist e T 1)) = _
    simp [forget_product, forget_twist]
  inv_mul_cancel a := by
    apply forget_injective
    change forgetFrame (product (twist e T (forgetFrame a)⁻¹) a) = forgetFrame (twist e T 1)
    simp [forget_product, forget_twist, marked]

def quotientMap : Pic (space X T) →* PicRigid e T where
  toFun := twist e T
  map_one' := rfl
  map_mul' a b := by
    apply forget_injective
    change _ = forgetFrame (product _ _)
    rw [forget_product, forget_twist, forget_twist, forget_twist, map_mul, map_mul,
      mul_inv, mul_mul_mul_comm]

lemma field_pic {K : Type u} [Field K] (b : Pic (Spec (CommRingCat.of K))) : b = 1 := by
  refine Quotient.inductionOn (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _) b fun L => ?_
  let Y := Spec (CommRingCat.of K)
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

theorem groups : Specs.GeoVolumeTwo.RigidPic.groups.{u} := by
  intro S X e
  refine ⟨group e, quotientMap e, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T L
    apply forget_injective
    change forgetFrame (twist e T _) = _
    rw [forget_twist, forget_lineClass]
    exact congrArg (fun z => picClass L * z)
      (map_inv (pullbackPic (proj X T)) (pullbackPic (mark e T) (picClass L))).symm
  · exact fun T a => ⟨forgetFrame a, retract e T a⟩
  · intro T a
    change twist e T a = twist e T 1 ↔ _
    rw [← forget_injective.eq_iff, forget_twist, forget_twist, map_one, map_one,
      inv_one, mul_one, mul_inv_eq_one]
    constructor
    · intro h
      exact ⟨_, h.symm⟩
    · rintro ⟨b,rfl⟩
      change _ = pullbackPicClass _ (pullbackPicClass _ (pullbackPicClass _ b))
      rw [← pullbackPicClass_comp (mark e T), mark_proj, pullbackPicClass_id]
  · intro T U f a
    refine Quotient.inductionOn (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _) a fun L => ?_
    have h (V : Over S) (M : LineBundle (space X V)) :
        quotientMap e V (picClass M) = lineClass e V M := by
      unfold quotientMap twist
      apply forget_injective
      change forgetFrame (twist e V _) = _
      rw [forget_twist, forget_lineClass]
      exact congrArg (fun z => picClass M * z)
        (map_inv (pullbackPic (proj X V)) (pullbackPic (mark e V) (picClass M))).symm
    exact (congrArg (pull f) (h T L)).trans ((PicFunctor.pull_lineClass e f L).trans
      (h U (pullbackLineBundle (testMap X f) L)).symm)
  · intro T U f
    refine ⟨?_, PicFunctor.pull_product f⟩
    apply forget_injective
    change forgetFrame (pull f (twist e T 1)) = forgetFrame (twist e U 1)
    rw [PicFunctor.forget_pull]
    simp only [forget_twist, map_one, inv_one, mul_one]
    exact map_one (pullbackPic _)
  · intro K _ g
    let T := Over.mk g
    have h (a : Pic (space X T)) : forgetFrame (quotientMap e T a) = a := by
      change forgetFrame (twist e T a) = _
      rw [forget_twist, field_pic (pullbackPic (mark e T) a), map_one, inv_one, mul_one]
    exact ⟨Function.LeftInverse.injective h, fun a => ⟨_, retract e T a⟩⟩
end Group

open private scale scale_pull scale_nat scale_unit coeff coeff_action res from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicFunctor
open private pullbackTensorHom_naturality tensorUnitLeft_section from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

section Rigidity
variable {Y Z : Scheme.{u}}

lemma unit_detect (p : Y ⟶ Z) (s : Z ⟶ Y) (h : s ≫ p = 𝟙 Z)
    [IsIso p.c] (i : unit Y ⟶ unit Y)
    (hi : (modulePullback s).map i = 𝟙 _) : i = 𝟙 _ := by
  have : IsIso p.appTop := inferInstanceAs (IsIso (p.c.app (op ⊤)))
  obtain ⟨a,ha⟩ := (ConcreteCategory.bijective_of_isIso p.appTop).2 (coeff i)
  rw [← scale_unit i, ← ha] at hi ⊢
  change (Scheme.Modules.pullback s).map _ = _ at hi
  rw [scale_pull, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h,
    Scheme.Hom.id_appTop, CommRingCat.id_apply] at hi
  have ht : scale (unit Z) a = 𝟙 _ := by
    apply (cancel_epi (pullbackUnitIso s).hom).mp
    rw [← scale_nat, hi, Category.id_comp, Category.comp_id]
  have he : a = 1 := by
    have hb := congrArg coeff ht
    change res (⊤ : Z.Opens) a * 1 = (1 : Γ(Z,⊤)) at hb
    have hr : res (⊤ : Z.Opens) = 𝟙 _ := Z.presheaf.map_id _
    rwa [hr, CommRingCat.id_apply, mul_one] at hb
  rw [he, map_one]
  exact scale_unit (𝟙 _ : unit Y ⟶ unit Y)

lemma detect_trivial (p : Y ⟶ Z) (s : Z ⟶ Y) (h : s ≫ p = 𝟙 Z)
    [IsIso p.c] {M : Y.Modules} (b : M ≅ unit Y) (i : M ⟶ M)
    (hi : (modulePullback s).map i = 𝟙 _) : i = 𝟙 _ := by
  have he := unit_detect p s h (b.inv ≫ i ≫ b.hom) (by simp [hi])
  apply (cancel_epi b.inv).mp
  apply (cancel_mono b.hom).mp
  simpa using he

lemma tm_id (M N : Y.Modules) : tensorMap (𝟙 M) (𝟙 N) = 𝟙 _ := by
  apply tensor_hom_ext
  intro U a b
  rw [tensorMap_section]
  rfl

lemma cancel_tensor_trivial {M N : Y.Modules} (b : M ≅ unit Y) (i : N ⟶ N)
    (hi : tensorMap (𝟙 M) i = 𝟙 _) : i = 𝟙 _ := by
  let E := tensorIso b (Iso.refl N) ≪≫ tensorUnitLeft N
  have he : tensorMap (𝟙 M) i ≫ E.hom = E.hom ≫ i := by
    apply tensor_hom_ext
    intro U a c
    change ((tensorMap b.hom (𝟙 N)) ≫ (tensorUnitLeft N).hom).app U
      ((tensorMap (𝟙 M) i).app U (tensorSection M N U a c)) =
      i.app U (((tensorMap b.hom (𝟙 N)) ≫ (tensorUnitLeft N).hom).app U
        (tensorSection M N U a c))
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, tensorMap_section,
      Scheme.Modules.Hom.id_app, tensorUnitLeft_section]
    exact (i.app_smul _ _).symm
  rw [hi, Category.id_comp] at he
  exact (cancel_epi E.hom).mp (he.symm.trans (Category.comp_id _).symm)

lemma pull_tensor_id (g : Z ⟶ Y) (L M : LineBundle Y) (i : M.val ⟶ M.val)
    (hi : tensorMap (𝟙 L.val) i = 𝟙 _) :
    tensorMap (𝟙 ((modulePullback g).obj L.val)) ((modulePullback g).map i) = 𝟙 _ := by
  have h := pullbackTensorHom_naturality g (𝟙 L.val) i
  rw [hi, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  have := isIso_pullbackTensorHom g L.property M.property
  exact (cancel_epi (pullbackTensorHom g L.val M.val)).mp
    (h.symm.trans (Category.comp_id _).symm)

lemma detect_tensor (p : Y ⟶ Z) (s : Z ⟶ Y) (h : s ≫ p = 𝟙 Z)
    [IsIso p.c] (M : LineBundle Y) (i : M.val ⟶ M.val)
    (hi : (modulePullback s).map i = 𝟙 _) :
    tensorMap (𝟙 (dual M.val)) i = 𝟙 _ := by
  apply detect_trivial p s h (tensorSymmetry _ _ ≪≫ evaluationIso M)
  have hn := pullbackTensorHom_naturality s (𝟙 (dual M.val)) i
  change (Scheme.Modules.pullback s).map i = _ at hi
  rw [CategoryTheory.Functor.map_id, hi, tm_id, Category.comp_id] at hn
  have : IsIso (pullbackTensorHom s (dual M.val) M.val) := isIso_pullbackTensorHom s (dualLineBundle M).property M.property
  exact (cancel_mono (pullbackTensorHom s (dual M.val) M.val)).mp
    (hn.trans (Category.id_comp _).symm)

lemma detect_line (p : Y ⟶ Z) (s : Z ⟶ Y) (h : s ≫ p = 𝟙 Z)
    [IsIso p.c] (M : LineBundle Y) (i : M.val ⟶ M.val)
    (hi : (modulePullback s).map i = 𝟙 _) : i = 𝟙 _ := by
  have ht := detect_tensor p s h M i hi
  apply DesModules.map_ext_open
  intro x
  obtain ⟨U,hx,⟨b⟩⟩ := (dualLineBundle M).property x
  refine ⟨_, U.ι, inferInstance, ⟨x,hx⟩, rfl, ?_⟩
  rw [CategoryTheory.Functor.map_id]
  exact cancel_tensor_trivial ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app _ ≪≫ b)
    _ (pull_tensor_id U.ι (dualLineBundle M) M i ht)

theorem rigidity : Specs.GeoVolumeTwo.RigidPic.rigidity.{u} := by
  intro k _ X _ _ e T A i hi
  have hc : IsIso (proj X T).c := ProperConstants.universal X.hom T.hom
  apply detect_line _ _ (mark_proj e T) A.line
  exact (cancel_mono A.frame.hom).mp (hi.trans (Category.id_comp _).symm)
end Rigidity

open Descent Pseudofunctor.LocallyDiscreteOpToCat
section Transfer
variable {A B C Y Z W : Scheme.{u}} {M : A.Modules} {N : B.Modules} {L : C.Modules}
    {a : Y ⟶ A} {b : Y ⟶ B} {c : Y ⟶ C}
abbrev transfer (i : (modulePullback a).obj M ⟶ (modulePullback b).obj N)
    (g : Z ⟶ Y) (r : Z ⟶ A) (s : Z ⟶ B) (hr : g ≫ a = r) (hs : g ≫ b = s) :
    (modulePullback r).obj M ⟶ (modulePullback s).obj N :=
  pullHom (F := modules) (M₁ := M) (M₂ := N) (f₁ := a) (f₂ := b) i g r s hr hs

lemma tr_comp (i : (modulePullback a).obj M ⟶ (modulePullback b).obj N)
    (j : (modulePullback b).obj N ⟶ (modulePullback c).obj L)
    (g : Z ⟶ Y) (r : Z ⟶ A) (s : Z ⟶ B) (t : Z ⟶ C)
    (hr : g ≫ a = r) (hs : g ≫ b = s) (ht : g ≫ c = t) :
    transfer (i ≫ j) g r t hr ht = transfer i g r s hr hs ≫ transfer j g s t hs ht :=
  DesModulesLocal.pull_comp (F := modules) (M := M) (N := N) (L := L)
    (a := a) (b := b) (c := c) i j g r s t hr hs ht

lemma tr_id (M : A.Modules) (a : Y ⟶ A) (g : Z ⟶ Y) (r : Z ⟶ A) (hr : g ≫ a = r) :
    transfer (𝟙 ((modulePullback a).obj M)) g r r hr hr = 𝟙 _ := by
  subst r
  change (DesModulesLocal.iter (F := modules) M a g _ rfl).hom ≫ (modulePullback g).map (𝟙 _) ≫ (DesModulesLocal.iter (F := modules) M a g _ rfl).inv = _
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
  rfl

lemma tr_twice (i : (modulePullback a).obj M ⟶ (modulePullback b).obj N)
    (g : Z ⟶ Y) (r : Z ⟶ A) (s : Z ⟶ B) (hr : g ≫ a = r) (hs : g ≫ b = s)
    (d : W ⟶ Z) (u : W ⟶ A) (v : W ⟶ B) (hu : d ≫ r = u) (hv : d ≫ s = v) :
    transfer (transfer i g r s hr hs) d u v hu hv =
    transfer i (d ≫ g) u v (by rw [Category.assoc,hr,hu]) (by rw [Category.assoc,hs,hv]) :=
  pullHom_pullHom (F := modules) (M₁ := M) (M₂ := N) (f₁ := a) (f₂ := b)
    i g r s d u v hr hs hu hv

def trIso (i : (modulePullback a).obj M ≅ (modulePullback b).obj N)
    (g : Z ⟶ Y) (r : Z ⟶ A) (s : Z ⟶ B) (hr : g ≫ a = r) (hs : g ≫ b = s) :
    (modulePullback r).obj M ≅ (modulePullback s).obj N where
  hom := transfer i.hom g r s hr hs
  inv := transfer i.inv g s r hs hr
  hom_inv_id := by rw [← tr_comp, i.hom_inv_id, tr_id]
  inv_hom_id := by rw [← tr_comp, i.inv_hom_id, tr_id]

abbrev expandAt (M : A.Modules) (a : Y ⟶ A) (g : Z ⟶ Y) (r : Z ⟶ A) (hr : g ≫ a = r) :
    (modulePullback r).obj M ≅ (modulePullback g).obj ((modulePullback a).obj M) :=
  DesModulesLocal.iter (F := modules) M a g r hr
lemma transfer_eq (i : (modulePullback a).obj M ⟶ (modulePullback b).obj N)
    (g : Z ⟶ Y) (r : Z ⟶ A) (s : Z ⟶ B) (hr : g ≫ a = r) (hs : g ≫ b = s) :
    transfer i g r s hr hs = (expandAt M a g r hr).hom ≫
      (modulePullback g).map i ≫ (expandAt N b g s hs).inv := rfl

end Transfer
set_option maxHeartbeats 1600000
section Compare
variable {k : Type u} [Field k]
abbrev fieldBase (K : Type u) [Field K] := Spec (CommRingCat.of K)
variable {X : Over (fieldBase k)} [IsProper X.hom] [GeometricallyIntegral X.hom]
  {e : Over.mk (𝟙 _) ⟶ X} {T U V W U' U'' : Over (fieldBase k)}

def framed (A : Pair e U) (f : U ⟶ T) :
    (modulePullback (mark e U)).obj A.line.val ≅ (modulePullback f.left).obj (unit T.left) :=
  A.frame ≪≫ (pullbackUnitIso f.left).symm

def frameAt (A : Pair e U) (f : U ⟶ T) (q : V ⟶ T) (r : V ⟶ U) (h : r ≫ f = q) :
    (modulePullback (r.left ≫ mark e U)).obj A.line.val ≅ (modulePullback q.left).obj (unit T.left) :=
  trIso (framed A f) r.left _ _ rfl (congrArg CommaMorphism.left h)

def refFrame (A : Pair e U) (f : U ⟶ T) (q : V ⟶ T) (r : V ⟶ U) (h : r ≫ f = q) :
    (modulePullback (mark e V)).obj ((modulePullback (testMap X r)).obj A.line.val) ≅ unit V.left :=
  (expandAt A.line.val (testMap X r) (mark e V) _ (mark_testMap e r)).symm ≪≫
    frameAt A f q r h ≪≫ pullbackUnitIso q.left

def revised (A : Pair e U) (f : U ⟶ T) (q : V ⟶ T) (r : V ⟶ U) (h : r ≫ f = q) :
    Pair e V := ⟨(pullPair r A).line, refFrame A f q r h⟩

variable (A : Pair e U) (D : Pair e U') (f : U ⟶ T) (g : U' ⟶ T)
    (q : V ⟶ T) (r : V ⟶ U) (s : V ⟶ U') (hr : r ≫ f = q) (hs : s ≫ g = q)
    (eq : pull r (classOfPair A) = pull s (classOfPair D))

include eq in
lemma compare_exists :
    EquivPair (revised A f q r hr) (revised D g q s hs) := by
  apply Quotient.exact (s := relation e V)
  change classOfPair _ = classOfPair _
  rw [(PicFunctor.onPairs r A A).1, (PicFunctor.onPairs s D D).1] at eq
  exact (PicFunctor.sameClass (A := revised A f q r hr) (B := pullPair r A)
    (Iso.refl _)).trans (eq.trans (PicFunctor.sameClass (Iso.refl _)))

def comparison (eq : pull r (classOfPair A) = pull s (classOfPair D)) :
    (modulePullback (testMap X r)).obj A.line.val ≅ (modulePullback (testMap X s)).obj D.line.val :=
  (compare_exists A D f g q r s hr hs eq).choose

def markedMap (A : Pair e U) (D : Pair e U') (r : V ⟶ U) (s : V ⟶ U')
    (i : (modulePullback (testMap X r)).obj A.line.val ⟶
      (modulePullback (testMap X s)).obj D.line.val) :=
  transfer i (mark e V) _ _ (mark_testMap e r) (mark_testMap e s)

include eq in
lemma comparison_spec :
    markedMap A D r s (comparison A D f g q r s hr hs eq).hom ≫
      (frameAt D g q s hs).hom = (frameAt A f q r hr).hom := by
  have he := (compare_exists A D f g q r s hr hs eq).choose_spec
  let i := comparison A D f g q r s hr hs eq
  let R := expandAt A.line.val (testMap X r) (mark e V) _ (mark_testMap e r)
  let S := expandAt D.line.val (testMap X s) (mark e V) _ (mark_testMap e s)
  change (modulePullback (mark e V)).map i.hom ≫ S.inv ≫ (frameAt D g q s hs).hom ≫
    (pullbackUnitIso q.left).hom = R.inv ≫ (frameAt A f q r hr).hom ≫ (pullbackUnitIso q.left).hom at he
  apply (cancel_mono (pullbackUnitIso q.left).hom).mp
  rw [Category.assoc]
  unfold markedMap
  rw [transfer_eq]
  change (R.hom ≫ (modulePullback (mark e V)).map i.hom ≫ S.inv) ≫ _ ≫ _ = _
  simp only [Category.assoc, he, Iso.hom_inv_id_assoc]

include eq in
lemma comparison_unique
    (i : (modulePullback (testMap X r)).obj A.line.val ≅
      (modulePullback (testMap X s)).obj D.line.val)
    (hi : markedMap A D r s i.hom ≫ (frameAt D g q s hs).hom = (frameAt A f q r hr).hom) :
    i.hom = (comparison A D f g q r s hr hs eq).hom := by
  let j := comparison A D f g q r s hr hs eq
  have hj := comparison_spec A D f g q r s hr hs eq
  have he := (cancel_mono (frameAt D g q s hs).hom).mp (hi.trans hj.symm)
  let R := expandAt A.line.val (testMap X r) (mark e V) _ (mark_testMap e r)
  let S := expandAt D.line.val (testMap X s) (mark e V) _ (mark_testMap e s)
  let F := modulePullback (mark e V)
  unfold markedMap at he
  rw [transfer_eq,transfer_eq] at he
  change R.hom ≫ F.map i.hom ≫ S.inv = R.hom ≫ F.map j.hom ≫ S.inv at he
  have he' := (cancel_mono S.inv).mp ((cancel_epi R.hom).mp he)
  apply (cancel_mono j.inv).mp
  change _ = j.hom ≫ j.inv
  rw [j.hom_inv_id]
  have hc : IsIso (proj X V).c := ProperConstants.universal X.hom V.hom
  apply detect_line _ _ (mark_proj e V) (pullPair r A).line
  change F.map (i.hom ≫ j.inv) = _
  rw [CategoryTheory.Functor.map_comp, he', ← CategoryTheory.Functor.map_comp,
    j.hom_inv_id, CategoryTheory.Functor.map_id]
  rfl

lemma test_comp (X : Over (fieldBase k)) (r : V ⟶ U) (d : W ⟶ V) (r' : W ⟶ U) (hr' : d ≫ r = r') :
    testMap X d ≫ testMap X r = testMap X r' := by
  subst r'
  apply pullback.hom_ext <;> simp [testMap, proj]

lemma frameAt_nat (d : W ⟶ V) (q' : W ⟶ T) (r' : W ⟶ U)
    (hq : d ≫ q = q') (hd : d ≫ r = r') (hr' : r' ≫ f = q') :
    transfer (frameAt A f q r hr).hom d.left (r'.left ≫ mark e U) q'.left
      (by rw [← Category.assoc]; exact congrArg (fun z : W ⟶ U => z.left ≫ mark e U) hd)
      (congrArg CommaMorphism.left hq) = (frameAt A f q' r' hr').hom := by
  subst r' q'
  unfold frameAt trIso
  dsimp only
  rw [tr_twice]
  rfl

include eq in
lemma comparison_nat (d : W ⟶ V) (q' : W ⟶ T) (r' : W ⟶ U) (s' : W ⟶ U')
    (hq : d ≫ q = q') (hd : d ≫ r = r') (hd' : d ≫ s = s')
    (hr' : r' ≫ f = q') (hs' : s' ≫ g = q')
    (eq' : pull r' (classOfPair A) = pull s' (classOfPair D)) :
    transfer (comparison A D f g q r s hr hs eq).hom (testMap X d)
      (testMap X r') (testMap X s') (test_comp X r d r' hd) (test_comp X s d s' hd') =
      (comparison A D f g q' r' s' hr' hs' eq').hom := by
  refine comparison_unique A D f g q' r' s' hr' hs' eq'
    (trIso (comparison A D f g q r s hr hs eq) (testMap X d) _ _ (test_comp X r d r' hd) (test_comp X s d s' hd')) ?_
  have h₁ : d.left ≫ r.left ≫ mark e U = r'.left ≫ mark e U := by
    subst r'; rw [← Category.assoc]; rfl
  have h₂ : d.left ≫ s.left ≫ mark e U' = s'.left ≫ mark e U' := by
    subst s'; rw [← Category.assoc]; rfl
  have h₃ : d.left ≫ q.left = q'.left := congrArg CommaMorphism.left hq
  have he := congrArg (fun z => transfer z d.left _ _ h₁ h₃)
    (comparison_spec A D f g q r s hr hs eq)
  rw [tr_comp _ _ _ _ _ _ h₁ h₂ h₃, frameAt_nat D g q s hs d q' s' hq hd' hs',
    frameAt_nat A f q r hr d q' r' hq hd hr'] at he
  unfold markedMap at *
  try dsimp only [trIso]
  rw [tr_twice] at he
  rw [tr_twice]
  generalize_proofs
  simpa only [mark_testMap] using he

include eq in
lemma comparison_comp (E : Pair e U'') (l : U'' ⟶ T) (t : V ⟶ U'') (ht : t ≫ l = q)
    (eq₂ : pull s (classOfPair D) = pull t (classOfPair E)) :
    (comparison A D f g q r s hr hs eq).hom ≫ (comparison D E g l q s t hs ht eq₂).hom =
    (comparison A E f l q r t hr ht (eq.trans eq₂)).hom := by
  refine comparison_unique A E f l q r t hr ht _ (comparison A D f g q r s hr hs eq ≪≫
    comparison D E g l q s t hs ht eq₂) ?_
  rw [Iso.trans_hom]
  unfold markedMap
  rw [tr_comp _ _ _ _ _ _ (mark_testMap e r) (mark_testMap e s) (mark_testMap e t), Category.assoc]
  exact (congrArg (fun z => markedMap A D r s (comparison A D f g q r s hr hs eq).hom ≫ z)
    (comparison_spec D E g l q s t hs ht eq₂)).trans (comparison_spec A D f g q r s hr hs eq)

lemma comparison_id :
    (comparison A A f f q r r hr hr rfl).hom = 𝟙 _ := by
  symm
  refine comparison_unique A A f f q r r hr hr rfl (Iso.refl _) ?_
  unfold markedMap
  rw [Iso.refl_hom, tr_id, Category.id_comp]

end Compare

section Graph
variable {S : Scheme.{u}} {X T U : Over S} {Y Z : Scheme.{u}}

lemma test_square (X : Over S) (f : U ⟶ T) :
    IsPullback (testMap X f) (proj X U) (proj X T) f.left := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback X.hom T.hom)
  rw [Over.w f]
  unfold testMap
  rw [pullback.lift_fst]
  exact IsPullback.of_hasPullback _ _

def baseOf (x : Y ⟶ space X T) : Over S := Over.mk (x ≫ proj X T ≫ T.hom)
def baseArrow (x : Y ⟶ space X T) : baseOf x ⟶ T := Over.homMk (x ≫ proj X T) (Category.assoc ..)

def factor (x : Y ⟶ space X T) (f : U ⟶ T) (a : Y ⟶ space X U)
    (ha : a ≫ testMap X f = x) : baseOf x ⟶ U :=
  Over.homMk (a ≫ proj X U) (by
    change _ = x ≫ proj X T ≫ T.hom
    rw [← ha, Category.assoc, Category.assoc, (test_square X f).w_assoc, Over.w])

lemma factor_eq (x : Y ⟶ space X T) (f : U ⟶ T) (a : Y ⟶ space X U)
    (ha : a ≫ testMap X f = x) : factor x f a ha ≫ f = baseArrow x := by
  ext
  change (a ≫ proj X U) ≫ f.left = x ≫ proj X T
  rw [Category.assoc, ← (test_square X f).w, ← Category.assoc, ha]

def graph (x : Y ⟶ space X T) : Y ⟶ space X (baseOf x) :=
  pullback.lift (x ≫ pullback.fst _ _) (𝟙 _) (by
    rw [Category.id_comp, Category.assoc, pullback.condition]; rfl)

lemma graph_fac (x : Y ⟶ space X T) (f : U ⟶ T) (a : Y ⟶ space X U)
    (ha : a ≫ testMap X f = x) : graph x ≫ testMap X (factor x f a ha) = a := by
  subst x
  apply pullback.hom_ext <;> simp [graph, testMap, proj, factor]

def baseMap (x : Y ⟶ space X T) (z : Z ⟶ space X T) (d : Z ⟶ Y) (hd : d ≫ x = z) :
    baseOf z ⟶ baseOf x :=
  Over.homMk d (by subst z; simp [baseOf])

lemma graph_nat (x : Y ⟶ space X T) (z : Z ⟶ space X T) (d : Z ⟶ Y) (hd : d ≫ x = z) :
    graph z ≫ testMap X (baseMap x z d hd) = d ≫ graph x := by
  subst z
  apply pullback.hom_ext <;> simp [graph, testMap, baseMap, proj]
end Graph
section Line
open DesModules
variable {Y : Scheme.{u}} {ι : Type t} {Z : ι → Scheme.{u}} {f : ∀ i, Z i ⟶ Y}

def rankOneIso (Y : Scheme.{u}) :
    SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin 1)) ≅ unit Y :=
  coproductUniqueIso (fun _ : ULift.{u} (Fin 1) => SheafOfModules.unit Y.ringCatSheaf)

lemma line_frames (L : LineBundle Y) : Frames (some 1) L.val := by
  apply (frames_some 1).mpr
  intro x
  obtain ⟨U,hx,⟨e⟩⟩ := L.property x
  exact ⟨U,hx,⟨e ≪≫ (rankOneIso _).symm⟩⟩

lemma descend_line (hf : Presieve.ofArrows Z f ∈ fpqcPrecoverage Y)
    (D : modules.DescentData f) (hD : ∀ i, SchemeFoundations.LineBundleSpecs.IsLineBundle
      (X := Z i) (D.obj i)) :
    ∃ L : LineBundle Y, ∀ i, Nonempty ((modulePullback (f i)).obj L.val ≅ D.obj i) := by
  have hd (i : ι) : Frames (X := Z i) (some 1) (D.obj i) := line_frames ⟨_,hD i⟩
  obtain ⟨M,hM,⟨e⟩⟩ := descend_object hf D (fun i => (hd i).qc)
  have he (i : ι) : (modulePullback (f i)).obj M ≅ D.obj i :=
    ⟨e.hom.hom i, e.inv.hom i, congrArg (fun x => x.hom i) e.hom_inv_id,
      congrArg (fun x => x.hom i) e.inv_hom_id⟩
  have h := frames_fpqc f hf hM (fun i => (hd i).iso (he i))
  refine ⟨⟨M,?_⟩,fun i => ⟨he i⟩⟩
  intro x
  obtain ⟨U,hx,⟨b⟩⟩ := (frames_some 1).mp h x
  exact ⟨U,hx,⟨b ≪≫ rankOneIso _⟩⟩

open DesModules.Glue
lemma descend_iso (hf : Presieve.ofArrows Z f ∈ fpqcPrecoverage Y) (L N : LineBundle Y)
    (i : ∀ j, (modulePullback (f j)).obj L.val ≅ (modulePullback (f j)).obj N.val)
    (h : Compatible f (M := L.val) (N := N.val) (fun j => (i j).hom))
    (h' : Compatible f (M := N.val) (N := L.val) (fun j => (i j).inv)) :
    Nonempty (L.val ≅ N.val) := by
  have hl := (line_frames L).qc
  have hn := (line_frames N).qc
  obtain ⟨a,ha⟩ := compatible_full hf hl hn h
  obtain ⟨b,hb⟩ := compatible_full hf hn hl h'
  refine ⟨⟨a,b,map_ext_fpqc f hf hl hl ?_,map_ext_fpqc f hf hn hn ?_⟩⟩
  · intro j
    rw [CategoryTheory.Functor.map_comp, ha, hb, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  · intro j
    rw [CategoryTheory.Functor.map_comp, hb, ha, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
end Line

section Separated
open DesModules.Glue
lemma along_transfer {Y Z W : Scheme.{u}} {M N : Y.Modules}
    (f : Z ⟶ Y) (i : LocalMap f M N) (a : W ⟶ Z) (x : W ⟶ Y) (ha : a ≫ f = x) :
    along f i a x ha = transfer i a x x ha ha := by
  rw [transfer_eq]
  rfl
variable {k : Type u} [Field k] {X : Over (fieldBase k)}
  [IsProper X.hom] [GeometricallyIntegral X.hom] {e : Over.mk (𝟙 _) ⟶ X}
  {T V : Over (fieldBase k)} (A D : Pair e T)

def liftIso (f : V ⟶ T) (h : pull f (classOfPair A) = pull f (classOfPair D)) :
    (modulePullback (testMap X f)).obj A.line.val ≅ (modulePullback (testMap X f)).obj D.line.val :=
  comparison A D (𝟙 T) (𝟙 T) f f f (Category.comp_id _) (Category.comp_id _) h

lemma lift_inv (f : V ⟶ T) (h : pull f (classOfPair A) = pull f (classOfPair D)) :
    (liftIso A D f h).inv = (liftIso D A f h.symm).hom := by
  apply (cancel_epi (liftIso A D f h).hom).mp
  rw [Iso.hom_inv_id]
  unfold liftIso
  rw [comparison_comp, comparison_id]

lemma lift_local {Y : Scheme.{u}} (x : Y ⟶ space X T) (f : V ⟶ T)
    (a : Y ⟶ space X V) (ha : a ≫ testMap X f = x)
    (h : pull f (classOfPair A) = pull f (classOfPair D))
    (h' : pull (baseArrow x) (classOfPair A) = pull (baseArrow x) (classOfPair D)) :
    along (testMap X f) (M := A.line.val) (N := D.line.val) (liftIso A D f h).hom a x ha =
    transfer (liftIso A D (baseArrow x) h').hom (graph x) x x
      (by apply pullback.hom_ext <;> simp [graph,testMap,baseArrow,proj])
      (by apply pullback.hom_ext <;> simp [graph,testMap,baseArrow,proj]) := by
  rw [along_transfer]
  unfold liftIso
  have he := factor_eq x f a ha
  rw [← comparison_nat A D (𝟙 T) (𝟙 T) f f f (Category.comp_id _) (Category.comp_id _) h
    _ _ _ _ he he he, tr_twice]
  simp only [graph_fac]

variable {ι : Type t} {U : ι → Over (fieldBase k)} (f : ∀ i, U i ⟶ T)
  (h : ∀ i, pull (f i) (classOfPair A) = pull (f i) (classOfPair D))

include h in
lemma lift_compatible :
    Compatible (fun i => testMap X (f i)) (M := A.line.val) (N := D.line.val)
      (fun i => (liftIso A D (f i) (h i)).hom) := by
  intro i j Y a b x ha hb
  have hx : pull (baseArrow x) (classOfPair A) = pull (baseArrow x) (classOfPair D) := by
    rw [← factor_eq x (f i) a ha, (PicFunctor.functorial _ _ _).2,
      (PicFunctor.functorial _ _ (classOfPair D)).2, h]
  rw [lift_local A D x _ a ha (h i) hx, lift_local A D x _ b hb (h j) hx]

lemma sep (hf : Presieve.ofArrows (fun i => (U i).left) (fun i => (f i).left) ∈
      Scheme.fpqcPrecoverage T.left) (a b : PicRigid e T)
    (hab : ∀ i, pull (f i) a = pull (f i) b) : a = b := by
  refine Quotient.inductionOn₂ (s₁ := relation e T) (s₂ := relation e T) a b ?_ hab
  intro L M h
  have hc := Precoverage.mem_coverings_of_isPullback _ hf (proj X T)
    (fun i => testMap X (f i)) (fun i => proj X (U i)) (fun i => test_square X (f i))
  obtain ⟨i⟩ := descend_iso hc L.line M.line (fun i => liftIso L M (f i) (h i))
    (lift_compatible L M f h) (by
      simp only [lift_inv]
      exact lift_compatible M L f (fun i => (h i).symm))
  exact PicFunctor.sameClass i
end Separated

section Glue
variable {k : Type u} [Field k] {X : Over (fieldBase k)}
  [IsProper X.hom] [GeometricallyIntegral X.hom] {e : Over.mk (𝟙 _) ⟶ X}
  {ι : Type t} {T : Over (fieldBase k)} {U : ι → Over (fieldBase k)}
  (f : ∀ i, U i ⟶ T) (A : ∀ i, Pair e (U i))
  (matchA : ∀ (i j : ι) (V : Over (fieldBase k)) (r : V ⟶ U i) (s : V ⟶ U j),
    r ≫ f i = s ≫ f j → pull r (classOfPair (A i)) = pull s (classOfPair (A j)))

include matchA in
def datum : modules.DescentData (fun i => testMap X (f i)) where
  obj i := (A i).line.val
  hom Y x i j a b ha hb :=
    transfer (comparison (A i) (A j) (f i) (f j) (baseArrow x)
      (factor x (f i) a ha) (factor x (f j) b hb)
      (factor_eq x _ _ ha) (factor_eq x _ _ hb)
      (matchA i j _ _ _ ((factor_eq x _ _ ha).trans (factor_eq x _ _ hb).symm))).hom
      (graph x) a b (graph_fac x _ _ ha) (graph_fac x _ _ hb)
  hom_self Y x i a ha := by
    rw [comparison_id, tr_id]
    rfl
  hom_comp Y x i j l a b c ha hb hc := by
    rw [← tr_comp, comparison_comp]
  pullHom_hom Z Y d x z hd i j a b ha hb a' b' ha' hb' := by
    have hq : baseMap x z d hd ≫ baseArrow x = baseArrow z := by
      ext; subst z; simp [baseMap,baseArrow]
    have hr : baseMap x z d hd ≫ factor x (f i) a ha = factor z (f i) a'
        (by rw [← ha', Category.assoc,ha,hd]) := by
      ext; subst a'; simp [baseMap,factor]
    have hs : baseMap x z d hd ≫ factor x (f j) b hb = factor z (f j) b'
        (by rw [← hb', Category.assoc,hb,hd]) := by
      ext; subst b'; simp [baseMap,factor]
    rw [← comparison_nat (A i) (A j) (f i) (f j) (baseArrow x) _ _
      (factor_eq x _ _ ha) (factor_eq x _ _ hb)
      (matchA i j _ _ _ ((factor_eq x _ _ ha).trans (factor_eq x _ _ hb).symm))
      _ _ _ _ hq hr hs, tr_twice]
    simp only [graph_nat, transfer, pullHom_pullHom]
end Glue

theorem descent : Specs.GeoVolumeTwo.RigidPic.descent.{u,t} := by
  intro k _ X _ _ e ι T U f hf a h
  let A (i : ι) := Quotient.out (s := relation e (U i)) (a i)
  have ha (i : ι) : classOfPair (A i) = a i := Quotient.out_eq _
  have hm (i j : ι) (V : Over (fieldBase k)) (r : V ⟶ U i) (s : V ⟶ U j)
      (hrs : r ≫ f i = s ≫ f j) :
      pull r (classOfPair (A i)) = pull s (classOfPair (A j)) := by
    rw [ha,ha]
    exact h i j V r s hrs
  let D := datum f A hm
  have hc := Precoverage.mem_coverings_of_isPullback _ hf (proj X T)
    (fun i => testMap X (f i)) (fun i => proj X (U i)) (fun i => test_square X (f i))
  obtain ⟨L,hL⟩ := descend_line hc D (fun i => (A i).line.property)
  have hl (i : ι) : pull (f i) (lineClass e T L) = a i := by
    rw [PicFunctor.pull_lineClass, ← ha]
    have he : picClass (pullbackLineBundle (testMap X (f i)) L) = picClass (A i).line :=
      Quotient.sound (hL i)
    apply forget_injective
    rw [forget_lineClass,he]
    have ht : pullbackPicClass (mark e (U i)) (picClass (A i).line) = 1 :=
      marked e (U i) (classOfPair (A i))
    rw [ht,inv_one,show pullbackPicClass (proj X (U i)) 1 = 1 from map_one (pullbackPic _),mul_one]
    rfl
  exact ⟨_, hl, fun b hb => sep f hf b _ (fun i => (hb i).trans (hl i).symm)⟩

end GeoVolumeTwo.RigidPic
