import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ShortCubic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ShortChanges
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.LinearCombination

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo.Elliptic
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open SchemeFoundations.RepresentableProjectivePoints
open private exists_chart_hom chart_hom_ext from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
universe u
noncomputable section
namespace GeoVolumeTwo.ShortChanges
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {T : Over base.{u}} {p q r : T ⟶ U} {C D E : StandardCharts T.left 2}

lemma carries_iff (v : Γ(T.left,⊤)ˣ) : Carries p q v ↔
    ∀ i, params q (coeff i) = v.val ^ weight i * params p (coeff i) := by
  unfold Carries
  constructor
  · rintro rfl i
    rw [act_coeff, Equiv.apply_symm_apply]
  · intro h
    apply params_ext
    intro i
    rw [h,act_coeff, Equiv.apply_symm_apply]

theorem composition : Specs.GeoVolumeTwo.ShortChanges.composition.{u} := by
  intro T p q r C D E X Y Z e f v w hv he hw hf
  constructor
  · apply (carries_iff _).mpr
    intro i
    rw [(carries_iff _).mp hw,(carries_iff _).mp hv,Units.val_mul,mul_pow,mul_assoc]
  · intro W a x y h
    simpa only [Iso.trans_hom, Category.assoc, Units.val_mul,map_mul,mul_pow,mul_assoc]
      using hf _ _ _ (he a x y h)

section Charts
variable {B W V : Scheme.{u}} {A A' : StandardCharts B 2}
abbrev Plane (B : Scheme.{u}) := projectiveSpace B 2
abbrev InChart (A : StandardCharts B 2) (f : W ⟶ (Plane B).left) (i : Fin 3) :=
  ⊤ ≤ f ⁻¹ᵁ A.opens i
variable {f g : W ⟶ (Plane B).left} {i j : Fin 3}
def ratio (h : InChart A f i) (k : Fin 3) := f.appLE (A.opens i) ⊤ h (A.coord i k)
lemma inside (a : V ⟶ W) (h : InChart A f i) : InChart A (a ≫ f) i :=
  fun x _ => h (show a x ∈ ⊤ from trivial)
lemma ratio_pre (a : V ⟶ W) (h : InChart A f i) (k : Fin 3) :
    ratio (inside a h) k = a.appTop (ratio h k) := by
  unfold ratio
  rw [← CommRingCat.comp_apply,Scheme.Hom.appTop,Scheme.Hom.app_eq_appLE,
    Scheme.Hom.appLE_comp_appLE]
  rfl
lemma ratio_mul (h : InChart A f i) (l : InChart A f j) (k : Fin 3) :
    ratio l k * ratio h j = ratio h k := by
  have e : ⊤ ≤ f ⁻¹ᵁ (A.opens i ⊓ A.opens j) := le_inf h l
  have d := congrArg (f.appLE _ _ e) (A.overlap i j k)
  rw [map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    ← CommRingCat.comp_apply,Scheme.Hom.map_appLE,Scheme.Hom.map_appLE] at d
  exact d

lemma ratio_open (h : InChart A f i) (k : Fin 3) :
    W.basicOpen (ratio h k) = f ⁻¹ᵁ A.opens k := by
  unfold ratio
  rw [Scheme.basicOpen_appLE,SchemeFoundations.RelativeProjectiveSpace.standardCharts_overlapOpen,
    Scheme.Hom.preimage_inf,top_unique h,top_inf_eq,top_inf_eq]

abbrev Diag (B : Scheme.{u}) := Fin 3 → Γ(B,⊤)ˣ
def Same (A A' : StandardCharts B 2) (d : Diag B) (f g : W ⟶ (Plane B).left) (i : Fin 3) :=
  ∃ (h : InChart A f i) (l : InChart A' g i),
    g ≫ (Plane B).hom = f ≫ (Plane B).hom ∧
    ∀ k, ratio l k = (f ≫ (Plane B).hom).appTop ((d k * (d i)⁻¹).val) * ratio h k

variable {d : Diag B}

lemma Same.pre (h : Same A A' d f g i) (a : V ⟶ W) : Same A A' d (a ≫ f) (a ≫ g) i := by
  obtain ⟨x,y,e,r⟩ := h
  refine ⟨inside a x,inside a y,by simp [e],fun k => ?_⟩
  rw [ratio_pre a y,ratio_pre a x,r,map_mul,Category.assoc]; rfl

lemma Same.change (h : Same A A' d f g i) (z : InChart A f j) : Same A A' d f g j := by
  obtain ⟨x,y,e,r⟩ := h
  let b := (f ≫ (Plane B).hom).appTop
  have t : InChart A' g j := by
    unfold InChart
    rw [← ratio_open y,r,Scheme.basicOpen_mul,Scheme.basicOpen_of_isUnit _
      ((d j * (d i)⁻¹).isUnit.map b.hom),top_inf_eq,ratio_open x]
    exact z
  refine ⟨z,t,e,fun k => ?_⟩
  have hu : IsUnit (ratio y j) := IsUnit.of_mul_eq_one _ (show ratio y j * ratio t i = 1 by
    rw [mul_comm,ratio_mul y t]; simp [ratio,A'.self])
  apply hu.mul_left_inj.mp
  rw [ratio_mul y t,r,r]
  have m : d k * (d i)⁻¹ = (d k * (d j)⁻¹) * (d j * (d i)⁻¹) := by simp [mul_assoc]
  rw [m,Units.val_mul,map_mul,← ratio_mul x z k]
  ring

lemma Same.unique {g' : W ⟶ (Plane B).left}
    (h : Same A A' d f g i) (l : Same A A' d f g' j) : g = g' := by
  obtain ⟨x,y,e,r⟩ := h
  obtain ⟨_,y',e',r'⟩ := l.change x
  exact chart_hom_ext A' i y y' (e.trans e'.symm) fun k => (r k).trans (r' k).symm

lemma local_diag (A' : StandardCharts B 2) (d : Diag B) (h : InChart A f i) :
    ∃ g, Same A A' d f g i := by
  obtain ⟨g,hg,b,c⟩ := exists_chart_hom A' i (f ≫ (Plane B).hom)
    (fun k => (f ≫ (Plane B).hom).appTop ((d k * (d i)⁻¹).val) * ratio h k)
    (by simp [ratio,A.self])
  exact ⟨g,h,hg,b,c⟩

def Acts (A A' : StandardCharts B 2) (d : Diag B) (m : Plane B ⟶ Plane B) : Prop :=
  ∀ {W : Scheme.{u}} (f : W ⟶ (Plane B).left) {i}, InChart A f i → Same A A' d f (f ≫ m.left) i

lemma chartCover (A : StandardCharts B 2) (f : W ⟶ (Plane B).left) :
    ⨆ i, f ⁻¹ᵁ A.opens i = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (show f x ∈ ⨆ i, A.opens i by rw [A.cover]; trivial)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,hi⟩

lemma on_charts (A : StandardCharts B 2) (f : W ⟶ (Plane B).left)
    {Y : Scheme.{u}} {a b : W ⟶ Y}
    (h : ∀ {V : Scheme.{u}} (l : V ⟶ W) (i : Fin 3), InChart A (l ≫ f) i → l ≫ a = l ≫ b) :
    a = b := by
  let c := W.openCoverOfIsOpenCover _ (chartCover A f)
  exact c.hom_ext _ _ fun i => h _ i (fun x _ => x.2)

/-- Glue a diagonal change of projective coordinates. Source and target may use different standard chart data. -/
lemma diagonal (A A' : StandardCharts B 2) (d : Diag B) :
    ∃ m, Acts A A' d m := by
  let P := (Plane B).left
  let c := P.openCoverOfIsOpenCover A.opens A.cover
  choose a ha using fun i => local_diag A' d (show InChart A (A.opens i).ι i from fun x _ => x.2)
  have hc (i j : Fin 3) :
      pullback.fst (A.opens i).ι (A.opens j).ι ≫ a i =
      pullback.snd (A.opens i).ι (A.opens j).ι ≫ a j := by
    have l := (ha i).pre (pullback.fst (A.opens i).ι (A.opens j).ι)
    rw [pullback.condition] at l
    exact l.unique ((ha j).pre _)
  let b := c.glueMorphisms a hc
  have hb (i : Fin 3) : (A.opens i).ι ≫ b = a i := c.ι_glueMorphisms a hc i
  have hbbase : b ≫ (Plane B).hom = (Plane B).hom := by
    refine c.hom_ext _ _ (fun i => ?_)
    change (A.opens i).ι ≫ b ≫ _ = (A.opens i).ι ≫ _
    rw [← Category.assoc,hb]
    obtain ⟨_,_,e,_⟩ := ha i
    exact e
  refine ⟨Over.homMk _ hbbase, ?_⟩
  intro W f i h
  let t := IsOpenImmersion.lift (A.opens i).ι f (by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨f x,h (show x ∈ ⊤ from trivial)⟩,rfl⟩)
  have ht : t ≫ (A.opens i).ι = f := IsOpenImmersion.lift_fac _ _ _
  have l := (ha i).pre t
  rw [← hb,← Category.assoc,ht] at l
  exact l

lemma Acts.cancel {m n : Plane B ⟶ Plane B} (h : Acts A A' d m)
    (k : Acts A' A d⁻¹ n) : m ≫ n = 𝟙 _ := by
  apply Over.OverMorphism.ext
  refine on_charts A (𝟙 _) (fun l i hl => ?_)
  rw [Category.comp_id] at hl
  obtain ⟨x,y,e,r⟩ := h l hl
  obtain ⟨_,z,e',s⟩ := k _ y
  rw [Over.comp_left,← Category.assoc,Over.id_left,Category.comp_id]
  apply chart_hom_ext A i z x (e'.trans e)
  intro j
  change ratio z j = ratio x j
  rw [s,r,e,← mul_assoc,← map_mul,← Units.val_mul]
  simp [mul_assoc,mul_comm,mul_left_comm]

end Charts
section Cubics
variable {W : Over T.left}

def diag (v : Γ(T.left,⊤)ˣ) : Diag T.left := ![v^2,v^3,1]

lemma acts_open {v : Diag T.left} {m n : Plane T.left ⟶ Plane T.left}
    (h : Acts C D v m) (k : Acts D C v⁻¹ n)
    (a : W ⟶ Plane T.left) (i : Fin 3) :
    (a ≫ m).left ⁻¹ᵁ D.opens i = a.left ⁻¹ᵁ C.opens i := by
  have le {A A' : StandardCharts T.left 2} {d : Diag T.left} {b : Plane T.left ⟶ Plane T.left}
      (l : Acts A A' d b) (f : W ⟶ Plane T.left) :
      f.left ⁻¹ᵁ A.opens i ≤ (f ≫ b).left ⁻¹ᵁ A'.opens i := by
    let O := f.left ⁻¹ᵁ A.opens i
    obtain ⟨_,y,_⟩ := l (O.ι ≫ f.left) (i := i) (fun x _ => x.2)
    exact fun x hx => y (show (⟨x,hx⟩ : O) ∈ ⊤ from trivial)
  have e := le k (a ≫ m)
  rw [Category.assoc,h.cancel k,Category.comp_id] at e
  exact le_antisymm e (le h a)

lemma test_chart (a : W ⟶ Plane T.left) :
    OnCubic p C a ↔ ∀ (V : Scheme.{u}) (l : V ⟶ W.left) (i : Fin 3)
      (h : InChart C (l ≫ a.left) i),
    equation ((l ≫ W.hom).appTop (params p (coeff false)))
      ((l ≫ W.hom).appTop (params p (coeff true))) (ratio h 0) (ratio h 1) (ratio h 2) := by
  have aux (V : Scheme.{u}) (l : V ⟶ W.left) (i : Fin 3)
      (h : InChart C (l ≫ a.left) i) :
      let O := a.left ⁻¹ᵁ C.opens i
      let b := l.appLE O ⊤ h
      (∀ j, (l ≫ W.hom).appTop (params p (coeff j)) =
        b (W.hom.appLE ⊤ O (by simp) (params p (coeff j)))) ∧
      ∀ j, ratio h j = b (a.left.app (C.opens i) (C.coord i j)) := by
    dsimp only
    constructor
    · intro j
      rw [← CommRingCat.comp_apply,Scheme.Hom.appLE_comp_appLE,
        Scheme.Hom.appTop,Scheme.Hom.app_eq_appLE]
      rfl
    · intro j
      unfold ratio
      rw [← CommRingCat.comp_apply,Scheme.Hom.app_eq_appLE,Scheme.Hom.appLE_comp_appLE]
  constructor
  · intro H V l i h
    obtain ⟨e,r⟩ := aux V l i h
    rw [e,e true,r,r,r]
    exact (show ∀ {R S : Type u} [CommRing R] [CommRing S] (b : R →+* S) {a c x y z : R},
      equation a c x y z → equation (b a) (b c) (b x) (b y) (b z) from by
        intros R S _ _ b a c x y z H
        simpa [equation] using congrArg b (show y^2*z = _ from H))
        (l.appLE _ _ h).hom (H i)
  · intro H i
    let O := a.left ⁻¹ᵁ C.opens i
    have h : InChart C (O.ι ≫ a.left) i := fun x _ => x.2
    specialize H _ O.ι i h
    obtain ⟨e,r⟩ := aux _ O.ι i h
    rw [e,e true,r,r,r] at H
    have ho : O.ι.appLE O ⊤ h = O.topIso.inv := by rw [Scheme.Opens.ι_appLE]; rfl
    dsimp only at H ⊢
    unfold equation at H ⊢
    apply (ConcreteCategory.bijective_of_isIso O.topIso.inv).injective
    rw [← ho]
    simpa only [map_mul,map_pow,map_add] using H

lemma eq_scale {R : Type u} [CommRing R] (v s : R) {a b x y z : R}
    (e : equation a b x y z) :
    equation (v^4*a) (v^6*b) (v^2*s*x) (v^3*s*y) (1*s*z) := by
  unfold equation at *
  linear_combination v^6*s^3*e

variable {v : Γ(T.left,⊤)ˣ} {m n : Plane T.left ⟶ Plane T.left}

lemma acts_cubic (hv : Carries p q v) (h : Acts C D (diag v) m)
    (k : Acts D C (diag v)⁻¹ n) (a : W ⟶ Plane T.left) (ha : OnCubic p C a) :
    OnCubic q D (a ≫ m) := by
  apply (test_chart _).mpr
  intro V l i z
  have x : InChart C (l ≫ a.left) i := by
    unfold InChart at z ⊢
    rw [Scheme.Hom.comp_preimage,acts_open h k] at z
    exact z
  have e := (test_chart a).mp ha V l i x
  obtain ⟨_,y,_,s⟩ := h _ x
  have eq : (l ≫ a.left) ≫ (Plane T.left).hom = l ≫ W.hom := by rw [Category.assoc,Over.w]
  rw [eq] at s
  have hx := (carries_iff v).mp hv
  simp only [Over.comp_left, ← Category.assoc] at z ⊢
  rw [s 0,s 1,s 2,hx false,hx true]
  simp only [Units.val_mul,map_mul,map_pow]
  change equation _ _ (_ * _ * _) (_ * _ * _) (_ * _ * _)
  have d0 : diag v 0 = v^2 := rfl
  have d1 : diag v 1 = v^3 := rfl
  have d2 : diag v 2 = 1 := rfl
  rw [d0,d1,d2,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,Units.val_one,
    map_pow,map_pow,map_one]
  exact eq_scale _ _ e

lemma inclusion_mono (X : PointedCubic p C) {a b : W ⟶ X.curve}
    (h : a ≫ X.inclusion = b ≫ X.inclusion) : a = b := by
  let := X.closed
  apply Over.OverMorphism.ext
  exact (cancel_mono X.inclusion.left).mp (congrArg (fun l => l.left) h)

lemma lift_diag (X : PointedCubic p C) (Y : PointedCubic q D)
    (hv : Carries p q v) (h : Acts C D (diag v) m) (k : Acts D C (diag v)⁻¹ n) :
    ∃ a : X.curve ⟶ Y.curve, a ≫ Y.inclusion = X.inclusion ≫ m := by
  have e : OnCubic p C X.inclusion := (X.represents _).mpr
    ⟨𝟙 _,Category.id_comp _,fun b hb => inclusion_mono X (by simpa using hb)⟩
  exact ((Y.represents _).mp (acts_cubic hv h k _ e)).exists

lemma marked_ratio (X : PointedCubic p C) :
    ∃ h : InChart C (X.origin ≫ X.inclusion).left 1, ratio h 0 = 0 ∧ ratio h 2 = 0 := by
  obtain ⟨e,a,b⟩ := X.marked
  refine ⟨e.ge,?_,?_⟩ <;> simp only [ratio,Scheme.Hom.appLE,CommRingCat.comp_apply,a,b,map_zero]

lemma preserves_origin (X : PointedCubic p C) (Y : PointedCubic q D)
    {d : Diag T.left} (h : Acts C D d m)
    {a : X.curve ⟶ Y.curve} (ha : a ≫ Y.inclusion = X.inclusion ≫ m) :
    X.origin ≫ a = Y.origin := by
  apply inclusion_mono Y
  rw [Category.assoc,ha,← Category.assoc]
  obtain ⟨x,x0,x2⟩ := marked_ratio X
  obtain ⟨y,y0,y2⟩ := marked_ratio Y
  obtain ⟨_,z,_,s⟩ := h _ x
  apply Over.OverMorphism.ext
  apply chart_hom_ext D 1 z y
  · simp [Plane]
  · intro j
    change ratio z j = ratio y j
    fin_cases j
    · change ratio z 0 = ratio y 0; rw [s,x0,y0,mul_zero]
    · simp [ratio,D.self]
    · change ratio z 2 = ratio y 2; rw [s,x2,y2,mul_zero]

lemma scale_of_diag (X : PointedCubic p C) (Y : PointedCubic q D)
    (h : Acts C D (diag v) m) (e : X.curve ≅ Y.curve)
    (ha : e.hom ≫ Y.inclusion = X.inclusion ≫ m) : Scales X Y e v := by
  intro W f x y hx
  obtain ⟨l,rfl,rfl⟩ := hx
  obtain ⟨_,z,_,s⟩ := h (f ≫ X.inclusion).left (i := 2) l
  unfold AffinePoint
  rw [Category.assoc,ha,← Category.assoc]
  refine ⟨z,?_,?_⟩
  · have t := s 0
    rw [Over.w,show diag v 2 = 1 from rfl,show diag v 0 = v^2 from rfl,
      inv_one,mul_one,Units.val_pow_eq_pow_val,map_pow] at t
    exact t
  · have t := s 1
    rw [Over.w,show diag v 2 = 1 from rfl,show diag v 1 = v^3 from rfl,
      inv_one,mul_one,Units.val_pow_eq_pow_val,map_pow] at t
    exact t

lemma diag_inv (v : Γ(T.left,⊤)ˣ) : diag v⁻¹ = (diag v)⁻¹ := by
  funext i
  fin_cases i <;> simp [diag,inv_pow]

lemma carries_inv (hv : Carries p q v) : Carries q p v⁻¹ := by
  apply (carries_iff _).mpr
  intro i
  rw [(carries_iff _).mp hv,← mul_assoc,← mul_pow,← Units.val_mul,inv_mul_cancel,
    Units.val_one,one_pow,one_mul]

lemma cancels {X : PointedCubic p C} {Y : PointedCubic q D}
    {a : X.curve ⟶ Y.curve} {b : Y.curve ⟶ X.curve}
    (ha : a ≫ Y.inclusion = X.inclusion ≫ m)
    (hb : b ≫ X.inclusion = Y.inclusion ≫ n)
    (hm : m ≫ n = 𝟙 _) : a ≫ b = 𝟙 _ := by
  apply inclusion_mono X
  rw [Category.assoc,hb,← Category.assoc,ha,Category.assoc,hm,Category.comp_id,Category.id_comp]

lemma realize (X : PointedCubic p C) (Y : PointedCubic q D)
    (hv : Carries p q v) (h : Acts C D (diag v) m) (k : Acts D C (diag v)⁻¹ n) :
    ∃ e : Pointed X Y, Scales X Y e.val v ∧ e.val.hom ≫ Y.inclusion = X.inclusion ≫ m := by
  obtain ⟨a,ha⟩ := lift_diag X Y hv h k
  have l : Acts D C (diag v⁻¹) n := by rw [diag_inv]; exact k
  obtain ⟨b,hb⟩ := lift_diag Y X (carries_inv hv) l (by rw [diag_inv,inv_inv]; exact h)
  let e : X.curve ≅ Y.curve :=
    ⟨a,b,cancels ha hb (h.cancel k),cancels hb ha (k.cancel (by rw [inv_inv]; exact h))⟩
  exact ⟨⟨e,preserves_origin X Y h ha⟩,scale_of_diag X Y h e ha,ha⟩

lemma exists_scale (X : PointedCubic p C) (Y : PointedCubic q D)
    (hv : Carries p q v) : ∃ e : Pointed X Y, Scales X Y e.val v := by
  obtain ⟨m,h⟩ := diagonal C D (diag v)
  obtain ⟨n,k⟩ := diagonal D C (diag v)⁻¹
  obtain ⟨e,s,_⟩ := realize X Y hv h k
  exact ⟨e,s⟩

theorem inversion : Specs.GeoVolumeTwo.ShortChanges.inversion.{u} := by
  intro T p C X
  have hv : Carries p p (-1) := by
    apply (carries_iff _).mpr
    intro i
    cases i <;> norm_num [weight]
  obtain ⟨m,h⟩ := diagonal C C (diag (-1))
  have k : Acts C C (diag (-1))⁻¹ m := by rw [← diag_inv,inv_neg,inv_one]; exact h
  obtain ⟨e,s,a⟩ := realize X X hv h k
  refine ⟨hv,e,cancels a a (h.cancel k),s,?_⟩
  intro W f x y hx
  simpa [pow_succ] using s f x y hx

end Cubics

section Comparison
variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (x y : S)

/-- Independence in the sixth pole space, including nilpotent coefficients. -/
def IndependentSix : Prop :=
  ∀ a b c d e g : R, f a + f b*x + f c*y + f d*x^2 + f e*x*y + f g*x^3 = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ g = 0

def linX (A r : R) := f A*x + f r
def linY (B s t : R) := f B*y + f s*x + f t

lemma leading_units (ind : IndependentSix f x y) {A r B s t A' r' B' s' t' : R}
    (hx : linX f (linX f x A r) A' r' = x)
    (hy : linY f (linX f x A r) (linY f x y B s t) B' s' t' = y) :
    IsUnit A ∧ IsUnit B := by
  unfold linY linX at *
  have u := ind (A'*r+r') (A*A'-1) 0 0 0 0 (by
    simp only [map_add,map_sub,map_mul,map_one,map_zero]; linear_combination hx)
  have v := ind (B'*t+s'*r+t') (B'*s+s'*A) (B*B'-1) 0 0 0 (by
    simp only [map_add,map_sub,map_mul,map_one,map_zero]; linear_combination hy)
  exact ⟨IsUnit.of_mul_eq_one A' (sub_eq_zero.mp u.2.1),
    IsUnit.of_mul_eq_one B' (sub_eq_zero.mp v.2.2.1)⟩

lemma compare_short (ind : IndependentSix f x y) (h6 : IsUnit (6:R))
    {A r B s t a b c d : R} (hA : IsUnit A) (hB : IsUnit B)
    (eq₁ : y^2 = x^3 + f a*x + f b)
    (eq₂ : linY f x y B s t ^ 2 = linX f x A r ^ 3 + f c * linX f x A r + f d) :
    r = 0 ∧ s = 0 ∧ t = 0 ∧
      ∃! u : Rˣ, A = u.val^2 ∧ B = u.val^3 ∧ c = u.val^4*a ∧ d = u.val^6*b := by
  have h23 : IsUnit ((2:R)*3) := by norm_num; exact h6
  obtain ⟨h2,h3⟩ := IsUnit.mul_iff.mp h23
  unfold linX linY at eq₂
  obtain ⟨hd,hc,ht,hr,hs,h⟩ :=
    ind (B^2*b+t^2-r^3-c*r-d) (B^2*a+2*s*t-3*A*r^2-c*A) (2*B*t)
      (s^2-3*A^2*r) (2*B*s) (B^2-A^3) (by
        simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
        linear_combination eq₂ - (f B)^2*eq₁)
  have es := (h2.mul hB).mul_left_cancel (hs.trans (mul_zero _).symm)
  have et := (h2.mul hB).mul_left_cancel (ht.trans (mul_zero _).symm)
  subst s t
  have er : r = 0 := (h3.mul (hA.pow 2)).mul_left_cancel (by simpa using hr)
  subst r
  have rel := sub_eq_zero.mp h
  let u := hB.unit * hA.unit⁻¹
  have hu : u.val*A = B := by simp [u,mul_assoc]
  have ha : A = u.val^2 := by
    apply (hA.pow 2).mul_right_cancel
    rw [← mul_pow,hu,rel]; ring
  have hb : B = u.val^3 := by rw [← hu,ha]; ring
  refine ⟨rfl,rfl,rfl,u,⟨ha,hb,?_,?_⟩,?_⟩
  · apply hA.mul_right_cancel
    rw [ha]
    rw [ha,hb] at hc
    linear_combination -hc
  · rw [hb] at hd
    linear_combination -hd
  · rintro w ⟨e,g,_,_⟩
    apply Units.ext
    apply hA.mul_right_cancel
    rw [hu,e,g]; ring

end Comparison

section PoleBound
open ShortCubic
variable {R S L : Type u} [CommRing R] [CommRing S] [CommRing L]

/-- A punctured neighbourhood with parameter d and normalized coordinates. -/
structure PoleTest (φ : R →+* L) (x y : L) (S : Type u) [CommRing S] where
  f : R →+* S
  o : S →+* R
  g : S →+* L
  comp : g.comp f = φ
  retract : ∀ r, o (f r) = r
  inj : Function.Injective g
  d : S
  a : S
  b : S
  zero : o d = 0
  ax : o a = 1
  by' : o b = 1
  unit : IsUnit (g d)
  hx : x * (g d)^2 = g a
  hy : y * (g d)^3 = g b

variable {φ : R →+* L} {x y : L} (P : PoleTest φ x y S)
include P in
lemma pole_bound (p : Terms R) (m : ℕ)
    (reg : ∃ c, expand φ x y p * (P.g P.d)^m = P.g c) :
    ∀ j ∈ p.support, ShortCubic.weight true j ≤ m := by
  obtain ⟨c,hc⟩ := reg
  intro j hj
  obtain ⟨i,hi,hmax⟩ := extreme true (show p ≠ 0 from
    Finsupp.support_nonempty_iff.mp ⟨j,hj⟩)
  let n := ShortCubic.weight true i
  change ∀ k ∈ p.support, ShortCubic.weight true k ≤ n at hmax
  suffices n ≤ m from le_trans (hmax j hj) this
  by_contra! hm
  let term := fun k : Fin 3 × ℕ =>
    P.f (p k) * P.a^k.1.val * P.b^k.2 * P.d^(n - ShortCubic.weight true k)
  have e : ∑ k ∈ p.support, term k = c * P.d^(n-m) := by
    apply P.inj
    rw [map_sum,map_mul,map_pow,← hc,mul_assoc,← pow_add,Nat.add_sub_of_le hm.le]
    unfold expand Finsupp.sum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hn := hmax k hk
    simp only [term,map_mul,map_pow,← P.hx,← P.hy,mul_pow,← pow_mul,← P.comp,
      RingHom.comp_apply]
    have hpow : (P.g P.d)^(2*k.1.val) * (P.g P.d)^(3*k.2) *
        (P.g P.d)^(n - ShortCubic.weight true k) = (P.g P.d)^n := by
      rw [← pow_add,← pow_add,show 2*k.1.val + 3*k.2 = ShortCubic.weight true k by rfl,
        Nat.add_sub_of_le hn]
    linear_combination P.g (P.f (p k)) * x^k.1.val * y^k.2 * hpow
  have w := congrArg P.o e
  rw [map_sum, Finset.sum_eq_single_of_mem i hi] at w
  · apply Finsupp.mem_support_iff.mp hi
    have hn : n - m ≠ 0 := by omega
    simpa [term,P.ax,P.by',P.zero,P.retract,hn,show n - ShortCubic.weight true i = 0 by exact Nat.sub_self _] using w
  · intro k hk hki
    have hn : n - ShortCubic.weight true k ≠ 0 :=
      Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (hmax k hk) (fun e => hki (weight_inj true e)))
    simp [term,P.zero,hn]

lemma small_terms (p : Terms R) (hp : ∀ j ∈ p.support, ShortCubic.weight true j ≤ 3) :
    p = Finsupp.single (0,0) (p (0,0)) + Finsupp.single (1,0) (p (1,0)) +
      Finsupp.single (0,1) (p (0,1)) := by
  ext ⟨i,n⟩
  by_cases h : (i,n) ∈ p.support
  · specialize hp _ h
    change 2*i.val + 3*n ≤ 3 at hp
    fin_cases i
    · have hn : n ≤ 1 := by omega
      interval_cases n <;> simp
    · change 2*1+3*n ≤ 3 at hp
      have : n = 0 := by omega
      simp [this]
    · change 2*2+3*n ≤ 3 at hp; omega
  · have hz := not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr h)
    simp only [Finsupp.add_apply,Finsupp.single_apply]
    split_ifs <;> simp_all

include P in
lemma filtered (p q : Terms R)
    (r : ∃ c, expand φ x y p * (P.g P.d)^2 = P.g c)
    (s : ∃ c, expand φ x y q * (P.g P.d)^3 = P.g c) :
    ∃ A u B v w : R, ∀ (M : Type u) [CommRing M] (f : R →+* M) (a b : M),
      expand f a b p = linX f a A u ∧ expand f a b q = linY f a b B v w := by
  have hp := pole_bound P p 2 r
  have hq := pole_bound P q 3 s
  have hz : p (0,1) = 0 := by
    by_contra h
    exact (by decide : ¬ ShortCubic.weight true (0,1) ≤ 2) (hp _ (Finsupp.mem_support_iff.mpr h))
  refine ⟨p (1,0),p (0,0),q (0,1),q (1,0),q (0,0),fun M _ f a b => ?_⟩
  constructor
  · conv_lhs => rw [small_terms p (fun j hj => le_trans (hp j hj) (by decide))]
    simp [expand_add,expand_term,hz,linX,add_comm]
  · conv_lhs => rw [small_terms q hq]
    simp [expand_add,expand_term,linY,add_comm,add_left_comm]

end PoleBound
open private dense from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ShortCubicOrders
variable {W : Over T.left}
abbrev ZOpen (X : PointedCubic p C) := X.inclusion.left ⁻¹ᵁ C.opens 2

lemma on_curve (X : PointedCubic p C) (a : W ⟶ X.curve) :
    OnCubic p C (a ≫ X.inclusion) :=
  (X.represents _).mpr ⟨a,rfl,fun _ e => inclusion_mono X e⟩

lemma ratio_eqn (X : PointedCubic p C) (a : W ⟶ X.curve) {i : Fin 3}
    (h : InChart C (a ≫ X.inclusion).left i) :
    equation (W.hom.appTop (params p (coeff false))) (W.hom.appTop (params p (coeff true)))
      (ratio h 0) (ratio h 1) (ratio h 2) := by
  have s := (test_chart _).mp (on_curve X a) W.left (𝟙 _) i
  rw [Category.id_comp,Category.id_comp] at s
  exact s h

def sectionAt (X : PointedCubic p C) (W : Over T.left) : W ⟶ X.curve :=
  Over.homMk W.hom (by simp) ≫ X.origin

lemma at_infinity (X : PointedCubic p C) (a : W ⟶ X.curve)
    (h : InChart C (a ≫ X.inclusion).left 1)
    (x : ratio h 0 = 0) (z : ratio h 2 = 0) : a = sectionAt X W := by
  obtain ⟨l,lx,lz⟩ := marked_ratio X
  apply inclusion_mono X
  unfold sectionAt
  rw [Category.assoc]
  apply Over.OverMorphism.ext
  apply chart_hom_ext C 1 h (inside W.hom l)
  · rw [Over.w,Category.assoc,Over.w]; simp
  intro i
  change ratio h i = ratio (inside W.hom l) i
  rw [ratio_pre W.hom l]
  fin_cases i
  · exact x.trans ((map_zero W.hom.appTop.hom).symm.trans (congrArg W.hom.appTop lx.symm))
  · simp [ratio,C.self]
  · exact z.trans ((map_zero W.hom.appTop.hom).symm.trans (congrArg W.hom.appTop lz.symm))

lemma off_z (X : PointedCubic p C) (a : W ⟶ X.curve) [IsReduced W.left]
    (ha : a.left ⁻¹ᵁ ZOpen X = ⊥) : a = sectionAt X W := by
  have h : InChart C (a ≫ X.inclusion).left 1 := by
    intro x _
    obtain ⟨b,hb⟩ := ShortCubicImage.cover C (a ≫ X.inclusion)
      (a := params p (coeff false)) (b := params p (coeff true)) (on_curve X a) x
    cases b
    · exact hb
    · change x ∈ a.left ⁻¹ᵁ ZOpen X at hb
      rw [ha] at hb
      exact False.elim hb
  have z : ratio h 2 = 0 := eq_zero_of_basicOpen_eq_bot _ (by rw [ratio_open]; exact ha)
  apply at_infinity X a h _ z
  have he := ratio_eqn X a h
  simp [equation,z] at he
  exact (isNilpotent_iff_eq_zero.mp ⟨3,he.symm⟩)

lemma outside (X : PointedCubic p C) (x : X.curve.left) :
    x ∉ ZOpen X ↔ x ∈ Set.range X.origin.left := by
  constructor
  · intro hx
    let a := X.curve.left.fromSpecResidueField x
    let W := Over.mk (a ≫ X.curve.hom)
    let b : W ⟶ X.curve := Over.homMk a rfl
    have h : b.left ⁻¹ᵁ ZOpen X = ⊥ := by
      apply le_bot_iff.mp
      intro y hy
      change a y ∈ ZOpen X at hy
      simp [a,hx] at hy
    have hr : IsReduced W.left := by dsimp [W]; infer_instance
    have he := off_z X b h
    have hx' : x ∈ Set.range b.left := (X.curve.left.range_fromSpecResidueField x).ge (Set.mem_singleton x)
    rw [he] at hx'
    obtain ⟨y,hxy⟩ := hx'
    exact ⟨W.hom y,hxy⟩
  · rintro ⟨y,rfl⟩ hy
    obtain ⟨h,_,e⟩ := marked_ratio X
    have : y ∈ T.left.basicOpen (ratio h 2) := by rw [ratio_open]; exact hy
    rw [e,Scheme.basicOpen_zero] at this
    exact this

lemma pointed_open (X : PointedCubic p C) (Y : PointedCubic q D) (e : Pointed X Y) :
    e.val.hom.left ⁻¹ᵁ ZOpen Y = ZOpen X := by
  ext x
  change e.val.hom.left x ∈ ZOpen Y ↔ x ∈ ZOpen X
  rw [← not_iff_not, outside,outside]
  have hi : Function.Injective e.val.hom.left := (asIso e.val.hom.left).hom.homeomorph.injective
  have ee : X.origin.left ≫ e.val.hom.left = Y.origin.left := congrArg (fun m => m.left) e.property
  rw [← ee]
  exact ⟨fun ⟨y,h⟩ => ⟨y,hi h⟩,fun ⟨y,h⟩ => ⟨y,congrArg e.val.hom.left h⟩⟩

/-- The complement of the marked section is schematically dense, by local regular equations for the Cartier divisor. -/
lemma restrict_inj (X : PointedCubic p C) {A B : X.curve.left.Opens}
    (h : B ≤ A) (l : A ⊓ ZOpen X ≤ B) :
    Function.Injective (X.curve.left.presheaf.map (homOfLE h).op).hom := by
  obtain ⟨hs,_,hg⟩ := ShortCubic.families T p C X
  have cart : IsEffectiveCartier X.origin.left.ker :=
    (EllipticPoles.cartier _ T.hom (ShortCubic.toFamily X hs hg)).2.1
  apply dense h
  intro x hx
  obtain ⟨V,hv,a,ha,he⟩ := cart x
  obtain ⟨W,hw,hy,le⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ A ⊓ V.1 from ⟨hx,hv⟩)
  let U' : X.curve.left.affineOpens := ⟨W,hw⟩
  obtain ⟨b,hb,eb⟩ := DivFamilies.restrictEquation (show U' ≤ V from le.trans inf_le_right) ha he
  refine ⟨U',le.trans inf_le_left,hy,b,hb,?_⟩
  apply le_trans _ l
  refine le_inf ((X.curve.left.basicOpen_le b).trans (le.trans inf_le_left)) ?_
  intro y hy
  by_contra hn
  obtain ⟨z,rfl⟩ := (outside X y).mp hn
  have hmem : b ∈ X.origin.left.ker.ideal U' := by rw [eb]; exact Ideal.mem_span_singleton_self _
  have hz := RingHom.mem_ker.mp (X.origin.left.ideal_ker_le U' hmem)
  change z ∈ X.origin.left ⁻¹ᵁ X.curve.left.basicOpen b at hy
  rw [Scheme.preimage_basicOpen,show X.origin.left.app U'.1 b = 0 from hz,
    Scheme.basicOpen_zero] at hy
  exact hy

lemma z_ker (X : PointedCubic p C) : (ZOpen X).ι.ker = ⊥ := by
  apply le_bot_iff.mp
  intro A r hr
  change r = 0
  have e := RingHom.mem_ker.mp ((ZOpen X).ι.ideal_ker_le A hr)
  rw [Scheme.Opens.ι_app] at e
  refine restrict_inj X _ ?_ (show _ = _ from e.trans (map_zero _).symm)
  intro x hx
  exact ⟨⟨x,hx.2⟩,hx.1,rfl⟩

lemma affine_ext (Y : PointedCubic q D) {a b : W ⟶ Y.curve} {x y : Γ(W.left,⊤)}
    (h : AffinePoint Y a x y) (k : AffinePoint Y b x y) : a = b := by
  obtain ⟨l,lx,ly⟩ := h
  obtain ⟨r,rx,ry⟩ := k
  apply inclusion_mono Y
  apply Over.OverMorphism.ext
  apply chart_hom_ext D 2 l r ((Over.w _).trans (Over.w _).symm)
  intro j
  fin_cases j
  · exact lx.trans rx.symm
  · exact ly.trans ry.symm
  · change ratio l 2 = ratio r 2
    simp [ratio,D.self]

lemma unique_scale (X : PointedCubic p C) (Y : PointedCubic q D)
    {v : Γ(T.left,⊤)ˣ} {e f : Pointed X Y}
    (he : Scales X Y e.val v) (hf : Scales X Y f.val v) : e = f := by
  let O := ZOpen X
  let W := Over.mk (O.ι ≫ X.curve.hom)
  let a : W ⟶ X.curve := Over.homMk O.ι rfl
  have h : InChart C (a ≫ X.inclusion).left 2 := fun x _ => x.2
  have hx : AffinePoint X a (ratio h 0) (ratio h 1) := ⟨h,rfl,rfl⟩
  have eq := affine_ext Y (he _ _ _ hx) (hf _ _ _ hx)
  have := ShortCubic.proper Y
  let i := equalizer.ι e.val.hom f.val.hom
  have hi : i.left.ker = ⊥ := by
    have l := Scheme.Hom.le_ker_comp (equalizer.lift a eq).left i.left
    rw [← Over.comp_left,show equalizer.lift a eq ≫ i = a from equalizer.lift_ι _ _] at l
    exact le_bot_iff.mp (l.trans (z_ker X).le)
  have : IsIso i.left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hi
  apply Subtype.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  rw [← cancel_epi i.left, ← Over.comp_left,← Over.comp_left]
  exact congrArg Over.Hom.left (equalizer.condition e.val.hom f.val.hom)
lemma aff_pre {X : PointedCubic p C} {a : W ⟶ X.curve} {x y : Γ(W.left,⊤)}
    (h : AffinePoint X a x y) {V : Over T.left} (l : V ⟶ W) :
    AffinePoint X (l ≫ a) (l.left.appTop x) (l.left.appTop y) := by
  obtain ⟨i,rfl,rfl⟩ := h
  unfold AffinePoint
  rw [Category.assoc]
  exact ⟨inside l.left i,ratio_pre l.left i 0,ratio_pre l.left i 1⟩

lemma aff_eqn {X : PointedCubic p C} {a : W ⟶ X.curve} {x y : Γ(W.left,⊤)}
    (h : AffinePoint X a x y) :
    y^2 = x^3 + W.hom.appTop (params p (coeff false))*x + W.hom.appTop (params p (coeff true)) := by
  obtain ⟨i,rfl,rfl⟩ := h
  have t := ratio_eqn X a i
  rw [show ratio i 2 = 1 by simp [ratio,C.self]] at t
  simpa [equation,ratio] using t

lemma aff_unique {X : PointedCubic p C} {a : W ⟶ X.curve} {x y u v : Γ(W.left,⊤)}
    (h : AffinePoint X a x y) (k : AffinePoint X a u v) : x = u ∧ y = v := by
  obtain ⟨i,rfl,rfl⟩ := h
  exact ⟨k.choose_spec.1,k.choose_spec.2⟩

lemma aff_exists (X : PointedCubic p C) (x y : Γ(W.left,⊤))
    (h : y^2 = x^3 + W.hom.appTop (params p (coeff false))*x + W.hom.appTop (params p (coeff true))) :
    ∃ a : W ⟶ X.curve, AffinePoint X a x y := by
  obtain ⟨b,hb,e,s⟩ := exists_chart_hom C 2 W.hom ![x,y,1] rfl
  let a : W ⟶ Plane T.left := Over.homMk b e
  have eq : OnCubic p C a := by
    apply (test_chart a).mpr
    intro V l i hi
    have z := inside l hb
    have r (j : Fin 3) : ratio z j = l.appTop (![x,y,1] j) :=
      (ratio_pre l hb j).trans (congrArg l.appTop (s j))
    have hx : ratio z 0 = l.appTop x := r 0
    have hy : ratio z 1 = l.appTop y := r 1
    have t := congrArg l.appTop h
    simp only [map_add,map_pow,map_mul] at t
    unfold equation
    rw [← ratio_mul hi z 1,← ratio_mul hi z 0,hx,hy,Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply,CommRingCat.comp_apply]
    linear_combination (ratio hi 2)^3*t
  obtain ⟨f,hf,_⟩ := (X.represents a).mp eq
  refine ⟨f,?_⟩
  unfold AffinePoint
  rw [hf]
  exact ⟨hb,s 0,s 1⟩

lemma aff_forward (X : PointedCubic p C) (Y : PointedCubic q D)
    (e : Pointed X Y) {a : W ⟶ X.curve} {x y : Γ(W.left,⊤)}
    (h : AffinePoint X a x y) :
    ∃ u v, AffinePoint Y (a ≫ e.val.hom) u v := by
  have hi : InChart D ((a ≫ e.val.hom) ≫ Y.inclusion).left 2 := by
    change ⊤ ≤ a.left ⁻¹ᵁ (e.val.hom.left ⁻¹ᵁ ZOpen Y)
    rw [pointed_open]
    exact h.choose
  exact ⟨_,_,hi,rfl,rfl⟩

open ShortCubic
lemma of_global {A B : Scheme.{u}} [IsAffine A] (f : Γ(A,⊤) →+* Γ(B,⊤)) :
    ∃ l : B ⟶ A, l.appTop.hom = f := by
  obtain ⟨a,ha⟩ := (ringPoints B Γ(A,⊤)).surjective f
  refine ⟨a ≫ A.isoSpec.inv,?_⟩
  have h := rp_pre (a ≫ A.isoSpec.inv) A.toSpecΓ
  rw [Category.assoc, Scheme.isoSpec_inv_toSpecΓ,rp_id] at h
  exact h.symm.trans ((congrArg (ringPoints B Γ(A,⊤)) (Category.comp_id a)).trans ha)

section Universal
variable {R : Type u} [CommRing R]
open MvPolynomial
abbrev N := ULift.{u} Bool

lemma quotient_eq {S : Type u} [CommRing S] (a b i j : R) (φ : R →+* S)
    (h : φ (j^2 - (i^3 + a * i + b)) = 0) :
    (φ j)^2 = (φ i)^3 + φ a * φ i + φ b := by
  rw [map_sub,map_pow,map_add,map_add,map_pow,map_mul,sub_eq_zero] at h
  exact h

/-- Use a universal affine point to obtain polynomial formulas valid on every test scheme over an affine base. -/
lemma universal_ring (a b : R) :
    ∃ (Z : Scheme.{u}) (f : R →+* Γ(Z,⊤)) (x y : Γ(Z,⊤)),
      y^2 = x^3 + f a*x + f b ∧
      (∀ c : Γ(Z,⊤), ∃ p : Terms R, c = expand f x y p) ∧
      ∀ (V : Scheme.{u}) (g : R →+* Γ(V,⊤)) (u v : Γ(V,⊤)),
        v^2 = u^3 + g a*u + g b →
        ∃ l : V ⟶ Z, l.appTop.hom.comp f = g ∧ l.appTop x = u ∧ l.appTop y = v := by
  let i : N.{u} := ⟨true⟩
  let j : N.{u} := ⟨false⟩
  let F : MvPolynomial N.{u} R := X j^2 - (X i^3 + MvPolynomial.C a * X i + MvPolynomial.C b)
  let I := Ideal.span ({F} : Set (MvPolynomial N.{u} R))
  let A := MvPolynomial N.{u} R ⧸ I
  let Z := Spec (.of A)
  let φ := (Scheme.ΓSpecIso (.of A)).inv.hom.comp (Ideal.Quotient.mk I)
  let f := φ.comp MvPolynomial.C
  let x := φ (X i)
  let y := φ (X j)
  have he : y^2 = x^3 + f a*x + f b := by
    have h : φ F = 0 := by
      dsimp [φ]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),map_zero]
    exact quotient_eq (MvPolynomial.C a) (MvPolynomial.C b) (X i) (X j) φ h
  refine ⟨Z,f,x,y,he,?_,?_⟩
  · intro c
    obtain ⟨P,hP⟩ := Ideal.Quotient.mk_surjective (I := I) ((Scheme.ΓSpecIso (.of A)).hom c)
    obtain ⟨t,ht⟩ := normal_form true a b (fun k : N.{u} => k.down) P
    have hφ : eval₂Hom f (fun k : N.{u} => if k.down then x else y) = φ := by
      apply MvPolynomial.ringHom_ext
      · intro r; rw [eval₂Hom_C]; rfl
      · intro k; rw [eval₂Hom_X']; rcases k with ⟨_ | _⟩ <;> rfl
    refine ⟨t,?_⟩
    have hr : reduced true (f a) (f b) x y := reduced_of_equation true (by simp only [ite_true,equation,one_pow,mul_one];exact he)
    rw [← ht _ f x y hr,hφ]
    change c = (Scheme.ΓSpecIso (.of A)).inv (Ideal.Quotient.mk I P)
    rw [hP,CommRingCat.inv_hom_apply]
  · intro V g u v h
    let ψ := eval₂Hom g (fun k : N.{u} => if k.down then u else v)
    have hI : I ≤ RingHom.ker ψ := by
      rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
      simp [ψ,F,i,j,h]
    let ρ := Ideal.Quotient.lift I ψ hI
    obtain ⟨l,hl⟩ := (ringPoints V A).surjective ρ
    have e (P : MvPolynomial N.{u} R) : l.appTop (φ P) = ψ P :=
      DFunLike.congr_fun hl (Ideal.Quotient.mk I P)
    refine ⟨l,RingHom.ext (fun r => ?_),?_,?_⟩
    · exact (e (MvPolynomial.C r)).trans (eval₂Hom_C _ _ _)
    · exact (e (X i)).trans (eval₂Hom_X' _ _ _)
    · exact (e (X j)).trans (eval₂Hom_X' _ _ _)
end Universal

variable {B : Scheme.{u}} (β : B ⟶ T.left)
    (X : PointedCubic p C) (Y : PointedCubic q D) (e : Pointed X Y)

def Coordinates (P Q : Terms Γ(B,⊤)) : Prop :=
  ∀ {W : Over T.left} (l : W.left ⟶ B), l ≫ β = W.hom →
    ∀ (a : W ⟶ X.curve) (x y : Γ(W.left,⊤)), AffinePoint X a x y →
      AffinePoint Y (a ≫ e.val.hom) (expand l.appTop.hom x y P) (expand l.appTop.hom x y Q)

lemma coordinates [IsAffine B] : ∃ P Q, Coordinates β X Y e P Q := by
  let A := β.appTop (params p (coeff false))
  let B' := β.appTop (params p (coeff true))
  obtain ⟨Z,f,x,y,h,gen,univ⟩ := universal_ring A B'
  obtain ⟨b,rfl⟩ := of_global f
  let S := Over.mk (b ≫ β)
  obtain ⟨a,ha⟩ := aff_exists (W := S) X x y h
  obtain ⟨u,v,hu⟩ := aff_forward X Y e ha
  obtain ⟨P,hP⟩ := gen u
  obtain ⟨Q,hQ⟩ := gen v
  rw [hP,hQ] at hu
  refine ⟨P,Q,?_⟩
  intro W l hl c x' y' hc
  have eq := aff_eqn hc
  rw [← hl] at eq
  obtain ⟨k,hk,hx,hy⟩ := univ W.left l.appTop.hom x' y' eq
  have hkl : k ≫ b = l := by
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop]
    exact CommRingCat.hom_ext hk
  let t : W ⟶ S := Over.homMk k (by change k ≫ b ≫ β = _; rw [← Category.assoc,hkl,hl])
  have ht : t ≫ a = c := affine_ext X (aff_pre ha t) (by
    change AffinePoint X c (k.appTop x) (k.appTop y)
    rw [hx,hy]; exact hc)
  have w := aff_pre hu t
  rw [← Category.assoc,ht] at w
  have aux (p : Terms Γ(B,⊤)) :
      t.left.appTop (expand b.appTop.hom x y p) = expand l.appTop.hom x' y' p := by
    change k.appTop.hom (expand _ _ _ _) = _
    rw [map_expand,hk,show k.appTop.hom x = x' from hx,show k.appTop.hom y = y' from hy]
  rw [aux,aux] at w
  exact w
section Geometry
variable {X : PointedCubic p C} {Y : PointedCubic q D} {a : W ⟶ X.curve}
abbrev Near (X : PointedCubic p C) (a : W ⟶ X.curve) :=
  InChart C (a ≫ X.inclusion).left 1

def factor (h : Near X a) : Γ(W.left,⊤) :=
  1 - W.hom.appTop (params p (coeff false))*ratio h 0*ratio h 2 -
    W.hom.appTop (params p (coeff true))*(ratio h 2)^2

lemma factor_eq (h : Near X a) : (ratio h 0)^3 = ratio h 2 * factor h := by
  have e := ratio_eqn X a h
  rw [equation,show ratio h 1 = 1 by simp [ratio,C.self]] at e
  unfold factor
  linear_combination -e

lemma pre_near (h : Near X a) {V : Over T.left} (l : V ⟶ W) :
    Near X (l ≫ a) := by
  unfold Near
  rw [Category.assoc]
  exact inside l.left h

lemma near_pre (h : Near X a) {V : Over T.left} (l : V ⟶ W) (k : Fin 3) :
    ratio (pre_near h l) k = l.left.appTop (ratio h k) := by
  have e : ((l ≫ a) ≫ X.inclusion).left = l.left ≫ (a ≫ X.inclusion).left := by
    rw [Category.assoc]; rfl
  exact (show ∀ (b : V.left ⟶ (Plane T.left).left), b = l.left ≫ (a ≫ X.inclusion).left →
      ∀ hb : InChart C b 1, ratio hb k = l.left.appTop (ratio h k) from by
        rintro _ rfl _
        exact ratio_pre l.left h k) _ e _

lemma factor_pre (h : Near X a) {V : Over T.left} (l : V ⟶ W) :
    factor (pre_near h l) = l.left.appTop (factor h) := by
  unfold factor
  rw [near_pre h l 0,near_pre h l 2]
  simp only [map_sub,map_mul,map_one,map_pow,← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop,Over.w]

lemma origin_values (h : Near X a) (ha : a = sectionAt X W) :
    ratio h 0 = 0 ∧ ratio h 2 = 0 ∧ factor h = 1 := by
  subst a
  obtain ⟨l,lx,lz⟩ := marked_ratio X
  let t : W ⟶ Over.mk (𝟙 T.left) := Over.homMk W.hom (by simp)
  have e (k : Fin 3) : ratio h k = W.hom.appTop (ratio l k) := near_pre l t k
  rw [factor,e 0,e 2,lx,lz]
  simp

lemma value_at_origin (h : Near X a) {B : Scheme.{u}} (s : B ⟶ W.left)
    (hs : s ≫ a.left = (s ≫ W.hom) ≫ X.origin.left) :
    s.appTop (ratio h 0) = 0 ∧ s.appTop (ratio h 2) = 0 ∧ s.appTop (factor h) = 1 := by
  let t : Over.mk (s ≫ W.hom) ⟶ W := Over.homMk s rfl
  have ht : t ≫ a = sectionAt X _ := Over.OverMorphism.ext hs
  have z := origin_values (pre_near h t) ht
  rw [near_pre,near_pre,factor_pre] at z
  exact z

lemma quotient_test {S : Scheme.{u}} [IsAffine S] (d r : Γ(S,⊤))
    (h : ∀ (B : Scheme.{u}) (t : B ⟶ S), t.appTop d = 0 → t.appTop r = 0) : d ∣ r := by
  let I := Ideal.span {d}
  let A := Γ(S,⊤) ⧸ I
  let φ := (Scheme.ΓSpecIso (.of A)).inv.hom
  obtain ⟨t,ht⟩ := of_global (φ.comp (Ideal.Quotient.mk I))
  have e (x : Γ(S,⊤)) : t.appTop x = φ (Ideal.Quotient.mk I x) := DFunLike.congr_fun ht x
  have hd : t.appTop d = 0 := by
    rw [e,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self d),map_zero]
  have hr := h _ t hd
  rw [e,← map_zero φ] at hr
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).injective hr))

/-- Cut out the target parameter on an affine neighbourhood. The cubic then forces the image to be the origin, so the source parameter vanishes on this entire closed subscheme. -/
lemma divides [IsAffine W.left] (e : Pointed X Y) (h : Near X a)
    (h' : Near Y (a ≫ e.val.hom)) (hu : IsUnit (factor h')) :
    ratio h' 0 ∣ ratio h 0 := by
  apply quotient_test
  intro B t ht
  have z := congrArg t.appTop (factor_eq h')
  rw [map_mul,map_pow,ht,zero_pow (by decide)] at z
  have hz : t.appTop (ratio h' 2) = 0 :=
    (hu.map t.appTop.hom).mul_right_cancel (z.symm.trans (zero_mul _).symm)
  let k : Over.mk (t ≫ W.hom) ⟶ W := Over.homMk t rfl
  have he := at_infinity Y _ (pre_near h' k) ((near_pre h' k 0).trans ht)
    ((near_pre h' k 2).trans hz)
  have he' : k ≫ a = sectionAt X _ := by
    apply (cancel_mono e.val.hom).mp
    rw [Category.assoc,he]
    unfold sectionAt
    rw [Category.assoc,e.property]
  exact (value_at_origin h t (congrArg Over.Hom.left he')).1

/-- In the y-chart put d = X/Y and z = Z/Y. Since d³ = z · factor, both x d² and y d³ are the same regular function. -/
lemma pole_coords (h : Near X a) (l : InChart C (a ≫ X.inclusion).left 2) :
    ratio l 0 * ratio h 0 ^ 2 = factor h ∧ ratio l 1 * ratio h 0 ^ 3 = factor h := by
  have y := ratio_mul h l 1
  rw [show ratio h 1 = 1 by simp [ratio,C.self]] at y
  have x := ratio_mul h l 0
  have eq := factor_eq h
  constructor
  · apply (IsUnit.of_mul_eq_one_right _ y).mul_right_cancel
    linear_combination (ratio h 0)^2*x + eq
  · rw [eq,← mul_assoc,y,one_mul]

lemma liftOpen {A B : Scheme.{u}} (f : A ⟶ B) (O : B.Opens) (l : ⊤ ≤ f ⁻¹ᵁ O) :
    ∃ g : A ⟶ O.toScheme, g ≫ O.ι = f := by
  have t : Set.range f ⊆ Set.range O.ι := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨f x,l (show x ∈ ⊤ from trivial)⟩,rfl⟩
  exact ⟨IsOpenImmersion.lift O.ι f t, IsOpenImmersion.lift_fac _ _ _⟩

lemma affine_patch {A B : Scheme.{u}} (π : A ⟶ B) (s : B ⟶ A) (e : s ≫ π = 𝟙 _)
    (b : B) (H : B.Opens) (hH : b ∈ H) (U : A.Opens) (hb : s b ∈ U) :
    ∃ V : B.affineOpens, b ∈ V.1 ∧ V.1 ≤ H ∧ ∃ O : A.affineOpens, O.1 ≤ U ∧
      ∃ (l : O.1.toScheme ⟶ V.1.toScheme) (o : V.1.toScheme ⟶ O.1.toScheme),
        l ≫ V.1.ι = O.1.ι ≫ π ∧ o ≫ O.1.ι = V.1.ι ≫ s ∧ o ≫ l = 𝟙 _ := by
  have es (x : B) : π (s x) = x := congrArg (fun f : B ⟶ B => f x) e
  obtain ⟨V,hv,hbV,leH⟩ := exists_isAffineOpen_mem_and_subset hH
  obtain ⟨W,hw,hbW,le⟩ := exists_isAffineOpen_mem_and_subset
    (show s b ∈ U ⊓ π ⁻¹ᵁ V from ⟨hb,show π (s b) ∈ V by rw [es];exact hbV⟩)
  obtain ⟨r,hr,br⟩ := hv.exists_basicOpen_le (⟨b,hbW⟩ : s ⁻¹ᵁ W) hbV
  let V' := B.basicOpen r
  let O := W ⊓ π ⁻¹ᵁ V'
  have ho : IsAffineOpen O := by
    have h := hw.basicOpen (π.appLE V W (le.trans inf_le_right) r)
    rw [Scheme.basicOpen_appLE] at h
    exact h
  obtain ⟨l,hl⟩ := liftOpen (O.ι ≫ π) V' (fun x _ => x.2.2)
  obtain ⟨o,he⟩ := liftOpen (V'.ι ≫ s) O (by
    intro x _
    exact ⟨hr x.2,show π (s x.val) ∈ V' by rw [es]; exact x.2⟩)
  refine ⟨⟨V',hv.basicOpen r⟩,br,(B.basicOpen_le r).trans leH,⟨O,ho⟩,inf_le_left.trans (le.trans inf_le_left),l,o,hl,he,?_⟩
  apply (cancel_mono V'.ι).mp
  rw [Category.assoc,hl,← Category.assoc,he,Category.assoc,e,Category.comp_id,Category.id_comp]

open private basicUnit from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ShortCubicOrders
lemma unit_on {A B : Scheme.{u}} (f : A ⟶ B) (r : Γ(B,⊤)) (h : ⊤ ≤ f ⁻¹ᵁ B.basicOpen r) :
    IsUnit (f.appTop r) := by
  have hr : ⊤ ≤ A.basicOpen (f.appTop r) := h.trans (Scheme.preimage_basicOpen f r).le
  have hu := basicUnit (f.appTop r) hr le_rfl
  change IsUnit (A.presheaf.map (homOfLE (le_refl (⊤ : A.Opens))).op (f.appTop r)) at hu
  simpa using hu

def patch (X : PointedCubic p C) (O : X.curve.left.Opens) : Over T.left :=
  Over.mk (O.ι ≫ X.curve.hom)
def incl (X : PointedCubic p C) (O : X.curve.left.Opens) : patch X O ⟶ X.curve :=
  Over.homMk O.ι rfl

lemma good_patch (e : Pointed X Y) (b : T.left) (H : T.left.Opens) (hH : b ∈ H) :
    ∃ V : T.left.affineOpens, b ∈ V.1 ∧ V.1 ≤ H ∧ ∃ O : X.curve.left.affineOpens,
      ∃ (l : O.1.toScheme ⟶ V.1.toScheme) (o : V.1.toScheme ⟶ O.1.toScheme),
        l ≫ V.1.ι = O.1.ι ≫ X.curve.hom ∧ o ≫ O.1.ι = V.1.ι ≫ X.origin.left ∧ o ≫ l = 𝟙 _ ∧
        ∃ (h : Near X (incl X O.1)) (k : Near Y (incl X O.1 ≫ e.val.hom)),
          IsUnit (factor h) ∧ IsUnit (factor k) := by
  let U := (X.inclusion.left ⁻¹ᵁ C.opens 1) ⊓ ((e.val.hom ≫ Y.inclusion).left ⁻¹ᵁ D.opens 1)
  have h : Near X (incl X U) := fun x _ => x.2.1
  have k : Near Y (incl X U ≫ e.val.hom) := fun x _ => x.2.2
  have ee : X.origin.left ≫ e.val.hom.left = Y.origin.left := congrArg Over.Hom.left e.property
  obtain ⟨s,hs⟩ := liftOpen X.origin.left U (by
    intro x _
    refine ⟨(marked_ratio X).choose (show x ∈ ⊤ from trivial),?_⟩
    change (X.origin.left ≫ e.val.hom.left) x ∈ Y.inclusion.left ⁻¹ᵁ D.opens 1
    rw [ee]
    exact (marked_ratio Y).choose (show x ∈ ⊤ from trivial))
  have es : s ≫ (patch X U).hom = 𝟙 _ := by
    change s ≫ U.ι ≫ X.curve.hom = _
    rw [← Category.assoc,hs,Over.w]; rfl
  have fh := (value_at_origin h s (by rw [es,Category.id_comp];exact hs)).2.2
  have fk := (value_at_origin k s (by
    change s ≫ U.ι ≫ e.val.hom.left = _
    rw [← Category.assoc,hs,ee,es,Category.id_comp])).2.2
  let G := U.toScheme.basicOpen (factor h) ⊓ U.toScheme.basicOpen (factor k)
  have sb : s b ∈ G := by
    change b ∈ s ⁻¹ᵁ G
    unfold G
    rw [Scheme.Hom.preimage_inf,Scheme.preimage_basicOpen,Scheme.preimage_basicOpen]
    rw [show s.app ⊤ (factor h) = 1 from fh,show s.app ⊤ (factor k) = 1 from fk,Scheme.basicOpen_one,inf_idem];trivial
  obtain ⟨V,hb,hHV,O,le,l,o,hl,ho,hol⟩ := affine_patch X.curve.hom X.origin.left
    (Over.w X.origin) b H hH (U.ι ''ᵁ G) (by rw [← hs]; exact ⟨s b,sb,rfl⟩)
  have le' : O.1 ≤ U := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := le hx
    exact y.2
  let t : patch X O.1 ⟶ patch X U := Over.homMk (X.curve.left.homOfLE le') (by
    change _ ≫ U.ι ≫ X.curve.hom = O.1.ι ≫ _
    rw [← Category.assoc,Scheme.homOfLE_ι])
  have ht : ⊤ ≤ t.left ⁻¹ᵁ G := by
    intro x _
    obtain ⟨y,hy,eq⟩ := le x.2
    change X.curve.left.homOfLE le' x ∈ G
    have ey : X.curve.left.homOfLE le' x = y := Subtype.ext ((Scheme.homOfLE_apply le' x).trans eq.symm)
    rw [ey]; exact hy
  have et : t ≫ incl X U = incl X O.1 := Over.OverMorphism.ext (Scheme.homOfLE_ι _ le')
  refine ⟨V,hb,hHV,O,l,o,hl,ho,hol,?_⟩
  rw [← et,Category.assoc]
  refine ⟨pre_near h t,pre_near k t,?_,?_⟩
  · rw [factor_pre h t]; exact unit_on _ _ (ht.trans (fun _ hx => hx.1))
  · rw [factor_pre k t]; exact unit_on _ _ (ht.trans (fun _ hx => hx.2))

lemma punctured (X : PointedCubic p C) (O : X.curve.left.Opens) :
    ∃ (V : Over T.left) (l : V ⟶ patch X O), Function.Injective l.left.appTop.hom ∧
      InChart C ((l ≫ incl X O) ≫ X.inclusion).left 2 := by
  let H := O ⊓ ZOpen X
  let t := X.curve.left.homOfLE (show H ≤ O from inf_le_left)
  let V := Over.mk (t ≫ (patch X O).hom)
  refine ⟨V,Over.homMk t rfl,?_,?_⟩
  · change Function.Injective t.appTop.hom
    unfold t
    rw [Scheme.homOfLE_appTop]
    apply restrict_inj X
    rw [Scheme.Opens.ι_image_top,Scheme.Hom.preimage_top,Scheme.Opens.ι_image_top]
  · intro x _
    change (t ≫ O.ι) x ∈ ZOpen X
    rw [Scheme.homOfLE_ι]
    exact x.2.2

def reverse (e : Pointed X Y) : Pointed Y X :=
  ⟨e.val.symm,by exact (congrArg (fun f => f ≫ e.val.inv) e.property.symm).trans (by simp)⟩

lemma reverse_eq (e : Pointed X Y) : (a ≫ e.val.hom) ≫ (reverse e).val.hom = a := by
  change (a ≫ e.val.hom) ≫ e.val.inv = a
  simp
end Geometry
lemma independent {R S L : Type u} [CommRing R] [CommRing S] [CommRing L]
    {f : R →+* L} {x y : L} (P : PoleTest f x y S) {a b : R}
    (he : y^2 = x^3 + f a*x + f b) : IndependentSix f x y := by
  intro c d e r s t h
  let v : Terms R := Finsupp.single (0,0) (c-t*b) + Finsupp.single (1,0) (d-t*a) +
    Finsupp.single (0,1) e + Finsupp.single (2,0) r + Finsupp.single (1,1) s +
    Finsupp.single (0,2) t
  have hv : expand f x y v = 0 := by
    simp only [v,expand_add,expand_term,map_sub,map_mul]; norm_num
    linear_combination h + f t * he
  rw [← P.comp] at hv
  have z := leading_term true v P.f P.o P.retract P.d P.a P.b P.zero P.ax P.by'
    P.g P.inj P.unit x y P.hx P.hy hv
  have z' (i : Fin 3 × ℕ) : v i = 0 := by rw [z]; rfl
  have ht : t = 0 := by simpa [v,Finsupp.single_apply] using z' (0,2)
  subst t
  exact ⟨by simpa [v,Finsupp.single_apply] using z' (0,0),
    by simpa [v,Finsupp.single_apply] using z' (1,0),
    by simpa [v,Finsupp.single_apply] using z' (0,1),
    by simpa [v,Finsupp.single_apply] using z' (2,0),
    by simpa [v,Finsupp.single_apply] using z' (1,1),rfl⟩
section Recognition
variable {X : PointedCubic p C} {Y : PointedCubic q D} {B : Scheme.{u}} {V : Over T.left}

def Tri (β : B ⟶ T.left) (e : Pointed X Y) (A r B' s t : Γ(B,⊤)) : Prop :=
  ∀ {W : Over T.left} (l : W.left ⟶ B), l ≫ β = W.hom →
    ∀ (a : W ⟶ X.curve) (x y : Γ(W.left,⊤)), AffinePoint X a x y →
      AffinePoint Y (a ≫ e.val.hom) (linX l.appTop.hom x A r) (linY l.appTop.hom x y B' s t)

lemma near_aff {a : W ⟶ X.curve} (h : Near X a) (l : V ⟶ W)
    {x y : Γ(V.left,⊤)} (u : AffinePoint X (l ≫ a) x y) :
    x * l.left.appTop (ratio h 0) ^ 2 = l.left.appTop (factor h) ∧
    y * l.left.appTop (ratio h 0) ^ 3 = l.left.appTop (factor h) := by
  obtain ⟨i,rfl,rfl⟩ := u
  have t := pole_coords (pre_near h l) i
  rw [near_pre h l 0, factor_pre h l] at t
  exact t

lemma triangular [IsAffine B] [IsAffine W.left] (β : B ⟶ T.left)
    (e : Pointed X Y) (a : W ⟶ X.curve) (b : W ⟶ Y.curve) (hab : a ≫ e.val.hom = b)
    (h : Near X a) (k : Near Y b) (hu : IsUnit (factor h)) (ku : IsUnit (factor k))
    (l : W.left ⟶ B) (hl : l ≫ β = W.hom) (o : B ⟶ W.left)
    (ho : o ≫ a.left = β ≫ X.origin.left) (hol : o ≫ l = 𝟙 _)
    (j : V ⟶ W) (hj : Function.Injective j.left.appTop.hom)
    {x y : Γ(V.left,⊤)} (hx : AffinePoint X (j ≫ a) x y) :
    IndependentSix (j.left ≫ l).appTop.hom x y ∧ ∃ A r B' s t, Tri β e A r B' s t := by
  subst b
  have hβ : o ≫ W.hom = β := by rw [← hl,← Category.assoc,hol,Category.id_comp]
  obtain ⟨hd,_,hf⟩ := value_at_origin h o (by rw [hβ]; exact ho)
  obtain ⟨xx,yy⟩ := near_aff h j hx
  have hd' : IsUnit (j.left.appTop (ratio h 0)) := by
    have u := hu.map j.left.appTop.hom
    change IsUnit (j.left.appTop (factor h)) at u
    rw [← xx,pow_two,IsUnit.mul_iff,IsUnit.mul_iff] at u
    exact u.2.1
  let P : PoleTest (j.left ≫ l).appTop.hom x y Γ(W.left,⊤) :=
    { f := l.appTop.hom
      o := o.appTop.hom
      g := j.left.appTop.hom
      comp := rfl
      retract := fun r => by
        change o.appTop (l.appTop r) = r
        rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,hol,Scheme.Hom.id_appTop]
        rfl
      inj := hj
      d := ratio h 0
      a := factor h
      b := factor h
      zero := hd
      ax := hf
      by' := hf
      unit := hd'
      hx := xx
      hy := yy }
  have hjl : (j.left ≫ l) ≫ β = V.hom := by rw [Category.assoc,hl,Over.w]
  constructor
  · apply independent P (a := β.appTop (params p (coeff false))) (b := β.appTop (params p (coeff true)))
    have hw := aff_eqn hx
    rw [← hjl] at hw
    exact hw
  obtain ⟨c,d,poly⟩ := coordinates β X Y e
  have hh := poly _ hjl _ _ _ hx
  rw [Category.assoc] at hh
  obtain ⟨u,v⟩ := near_aff k j hh
  obtain ⟨r,hr⟩ := divides e h k ku
  have aux {m : ℕ} {w : Γ(V.left,⊤)}
      (hw : w * j.left.appTop (ratio k 0)^m = j.left.appTop (factor k)) :
      ∃ z, w * P.g P.d ^ m = P.g z := by
    refine ⟨factor k * r^m,?_⟩
    change w * j.left.appTop (ratio h 0)^m = j.left.appTop _
    rw [hr,map_mul,mul_pow,← mul_assoc,hw,map_mul,map_pow]
  obtain ⟨A,r',B',s,t,st⟩ := filtered P c d (aux u) (aux v)
  refine ⟨A,r',B',s,t,?_⟩
  intro S g hg a' x' y' z
  have z' := poly _ hg _ _ _ z
  rw [(st _ g.appTop.hom x' y').1,(st _ g.appTop.hom x' y').2] at z'
  exact z'
def LocalScale (β : B ⟶ T.left) (e : Pointed X Y) (v : Γ(B,⊤)) : Prop :=
  ∀ {W : Over T.left} (l : W.left ⟶ B), l ≫ β = W.hom →
    ∀ (a : W ⟶ X.curve) (x y : Γ(W.left,⊤)), AffinePoint X a x y →
      AffinePoint Y (a ≫ e.val.hom) (l.appTop v ^ 2 * x) (l.appTop v ^ 3 * y)

def LocalWeights (β : B ⟶ T.left) (v : Γ(B,⊤)) (p q : T ⟶ U) : Prop :=
  ∀ i, β.appTop (params q (coeff i)) = v^Elliptic.weight i * β.appTop (params p (coeff i))

lemma unique_at {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S} {x y : S}
    (ind : IndependentSix f x y) {v w : R} (hv : IsUnit v)
    (hx : f v^2*x = f w^2*x) (hy : f v^3*y = f w^3*y) : v = w := by
  have d := ind 0 (v^2-w^2) (v^3-w^3) 0 0 0 (by
    simp only [map_zero,map_sub,map_pow]; linear_combination hx+hy)
  apply (hv.pow 2).mul_right_cancel
  calc
    _ = v^3 := by ring
    _ = w^3 := sub_eq_zero.mp d.2.2.1
    _ = _ := by rw [sub_eq_zero.mp d.2.1]; ring

lemma recognize {β : B ⟶ T.left} {e : Pointed X Y}
    (l : V.left ⟶ B) (hl : l ≫ β = V.hom)
    {a : V ⟶ X.curve} {x y : Γ(V.left,⊤)} (ha : AffinePoint X a x y)
    (ind : IndependentSix l.appTop.hom x y)
    (tri : ∃ A r B' s t, Tri β e A r B' s t)
    (inv : ∃ A r B' s t, Tri β (reverse e) A r B' s t) :
    ∃ v : Γ(B,⊤), IsUnit v ∧ LocalWeights β v p q ∧ LocalScale β e v ∧
      ∀ w, LocalScale β e w → v = w := by
  obtain ⟨A,r,B',s,t,h⟩ := tri
  obtain ⟨A',r',B'',s',t',g⟩ := inv
  have hb := h l hl a x y ha
  have hc := g l hl _ _ _ hb
  rw [reverse_eq] at hc
  obtain ⟨hx,hy⟩ := aff_unique hc ha
  obtain ⟨hu,hv⟩ := leading_units _ _ _ ind hx hy
  have h6 : IsUnit (6 : Γ(B,⊤)) := ShortCubic.base_six (Over.mk (β ≫ T.hom))
  have f := aff_eqn ha
  have k := aff_eqn hb
  rw [← hl] at f k
  obtain ⟨rfl,rfl,rfl,u,⟨uA,uB,ua,ub⟩,_⟩ := compare_short _ _ _ ind h6
    (a := β.appTop (params p (coeff false))) (b := β.appTop (params p (coeff true)))
    (c := β.appTop (params q (coeff false))) (d := β.appTop (params q (coeff true))) hu hv f k
  have sc : LocalScale β e u.val := by
    intro S m hm c x' y' h'
    simpa only [linX,linY,uA,uB,map_pow,map_zero,zero_mul,add_zero] using h m hm c x' y' h'
  refine ⟨u.val,u.isUnit,?_,sc,?_⟩
  · intro i; cases i
    · exact ua
    · exact ub
  · intro w sw
    obtain ⟨ex,ey⟩ := aff_unique (sc _ hl _ _ _ ha) (sw _ hl _ _ _ ha)
    exact unique_at ind u.isUnit ex ey

/-- Find a scaling on an arbitrarily small neighbourhood. Apply the filtration to both directions of the isomorphism so the leading coefficients are units. -/
lemma local_result (e : Pointed X Y) (b : T.left) (H : T.left.Opens) (hb : b ∈ H) :
    ∃ U : T.left.Opens, b ∈ U ∧ U ≤ H ∧
      ∃ v : Γ(U.toScheme,⊤), IsUnit v ∧ LocalWeights U.ι v p q ∧ LocalScale U.ι e v ∧
        ∀ w, LocalScale U.ι e w → v = w := by
  obtain ⟨V,hV,le,O,l,o,hl,ho,hol,h,k,hu,ku⟩ := good_patch e b H hb
  have : IsAffine V.1.toScheme := V.2
  have : IsAffine (patch X O.1).left := O.2
  obtain ⟨S,j,hj,i⟩ := punctured X O.1
  let a := incl X O.1
  have ha : AffinePoint X (j ≫ a) (ratio i 0) (ratio i 1) := ⟨i,rfl,rfl⟩
  obtain ⟨ind,t⟩ := triangular V.1.ι e a _ rfl h k hu ku l hl o ho hol j hj ha
  obtain ⟨u,v,hy⟩ := aff_forward X Y e ha
  rw [Category.assoc] at hy
  have he : o ≫ (a ≫ e.val.hom).left = V.1.ι ≫ Y.origin.left := by
    have ee : X.origin.left ≫ e.val.hom.left = Y.origin.left := congrArg Over.Hom.left e.property
    change o ≫ O.1.ι ≫ e.val.hom.left = _
    rw [← Category.assoc,ho,Category.assoc,ee]
  have inv := (triangular V.1.ι (reverse e) (a ≫ e.val.hom) a (reverse_eq e)
    k h ku hu l hl o he hol j hj hy).2
  have hlj : (j.left ≫ l) ≫ V.1.ι = S.hom := by
    rw [Category.assoc,hl]; exact Over.w j
  exact ⟨V.1,hV,le,recognize _ hlj ha ind t inv⟩
end Recognition
section Gluing
variable {X : PointedCubic p C} {Y : PointedCubic q D} {e : Pointed X Y}

section Restriction
variable {S : Scheme.{u}} {O P : S.Opens}
def restrict (l : P ≤ O) (x : Γ(S,O)) : Γ(S,P) := S.presheaf.map (homOfLE l).op x
lemma restrict_top (O : S.Opens) (v : Γ(S,⊤)) :
    O.topIso.inv (restrict le_top v) = O.ι.appTop v := by
  unfold restrict
  rw [Scheme.Opens.ι_appTop,Scheme.Opens.topIso_inv,← CommRingCat.comp_apply,
    ← Functor.map_comp]
  rfl

lemma restrict_more (l : P ≤ O) (x : Γ(S,O)) :
    P.topIso.inv (restrict l x) = (S.homOfLE l).appTop (O.topIso.inv x) := by
  unfold restrict
  rw [Scheme.homOfLE_appTop,Scheme.Opens.topIso_inv,Scheme.Opens.topIso_inv,
    ← CommRingCat.comp_apply,← CommRingCat.comp_apply,← Functor.map_comp,← Functor.map_comp]
  rfl

lemma ext_top {x y : Γ(S,⊤)} (h : ∀ b : S, ∃ O : S.Opens, b ∈ O ∧
    O.ι.appTop x = O.ι.appTop y) : x = y := by
  refine S.IsSheaf.section_ext fun b _ => ?_
  obtain ⟨O,hb,he⟩ := h b
  refine ⟨O,le_top,hb,?_⟩
  apply (ConcreteCategory.bijective_of_isIso O.topIso.inv).injective
  exact (restrict_top O x).trans (he.trans (restrict_top O y).symm)
end Restriction

def OnOpen (e : Pointed X Y) (O : T.left.Opens) (v : Γ(T.left,O)) :=
  LocalScale O.ι e (O.topIso.inv v)

lemma LocalScale.pre {A B : Scheme.{u}} {β : B ⟶ T.left} {v : Γ(B,⊤)}
    (h : LocalScale β e v) (l : A ⟶ B) {α : A ⟶ T.left} (hl : l ≫ β = α) :
    LocalScale α e (l.appTop v) := by
  intro W g hg a x y ha
  exact h (g ≫ l) (by rw [Category.assoc,hl,hg]) a x y ha

lemma OnOpen.res {O P : T.left.Opens} {v : Γ(T.left,O)} (h : OnOpen e O v) (le : P ≤ O) :
    OnOpen e P (restrict le v) := by
  unfold OnOpen
  rw [restrict_more]
  exact LocalScale.pre h _ (Scheme.homOfLE_ι _ _)

lemma OnOpen.unique {O : T.left.Opens} {v w : Γ(T.left,O)}
    (h : OnOpen e O v) (k : OnOpen e O w) : v = w := by
  refine T.left.IsSheaf.section_ext fun b hb => ?_
  obtain ⟨P,hb',le,u,_,_,_,uniq⟩ := local_result e b O hb
  refine ⟨P,le,hb',?_⟩
  apply (ConcreteCategory.bijective_of_isIso P.topIso.inv).injective
  exact (uniq _ (h.res le)).symm.trans (uniq _ (k.res le))

/-- Glue local sections by uniqueness on arbitrarily small opens. Check the resulting action after pulling the cover back to each test scheme. -/
lemma global_data (e : Pointed X Y) :
    ∃ v : Γ(T.left,⊤)ˣ, Carries p q v ∧ Scales X Y e.val v := by
  choose O hb _ v hu hw hs _ using fun b : T.left => local_result e b ⊤ (by trivial)
  let w := fun b => (O b).topIso.hom (v b)
  have ho (b) : OnOpen e (O b) (w b) := by
    unfold OnOpen w
    rw [CommRingCat.inv_hom_apply]
    exact hs b
  have cov : ⊤ ≤ iSup O := fun b _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨b,hb b⟩
  have agree : TopCat.Presheaf.IsCompatible T.left.presheaf O w :=
    fun i j => OnOpen.unique (OnOpen.res (ho i) inf_le_left) (OnOpen.res (ho j) inf_le_right)
  obtain ⟨g,hg,_⟩ : ∃ g : Γ(T.left,⊤), (∀ b, restrict (show O b ≤ ⊤ from le_top) g = w b) ∧ _ :=
    T.left.sheaf.existsUnique_gluing' O ⊤ (fun _ => homOfLE le_top) cov w agree
  have loc (b) : (O b).ι.appTop g = v b := by
    rw [← restrict_top,hg]
    exact CommRingCat.inv_hom_apply _ _
  have unit : IsUnit g := by
    have he : Scheme.Hom.appTop (𝟙 T.left) g = g := by rw [Scheme.Hom.id_appTop];rfl
    refine he ▸ (unit_on (𝟙 T.left) g ?_)
    intro b _
    have h := hu b
    rw [← loc] at h
    have hh := Scheme.basicOpen_of_isUnit _ h
    rw [← Scheme.preimage_basicOpen_top] at hh
    exact hh.ge (show (⟨b,hb b⟩ : O b) ∈ ⊤ from trivial)
  refine ⟨unit.unit,(carries_iff _).mpr ?_,?_⟩
  · intro i
    apply ext_top
    intro b
    refine ⟨O b,hb b,?_⟩
    change _ = (O b).ι.appTop (g^_ * _)
    rw [map_mul,map_pow,loc]
    exact hw b i
  · intro W a x y ha
    obtain ⟨x',y',ha'⟩ := aff_forward X Y e ha
    have step (z : W.left) :
        ∃ P : W.left.Opens, z ∈ P ∧
          P.ι.appTop x' = P.ι.appTop (W.hom.appTop g ^ 2 * x) ∧
          P.ι.appTop y' = P.ι.appTop (W.hom.appTop g ^ 3 * y) := by
      let b := W.hom z
      let P := W.hom ⁻¹ᵁ O b
      let V := Over.mk (P.ι ≫ W.hom)
      let j : V ⟶ W := Over.homMk P.ι rfl
      obtain ⟨f,hf⟩ := liftOpen (P.ι ≫ W.hom) (O b) (fun x _ => x.2)
      have u := hs b f (show f ≫ (O b).ι = V.hom from hf) _ _ _ (aff_pre ha j)
      have d := aff_pre ha' j
      rw [← Category.assoc] at d
      have hg' : f.appTop (v b) = P.ι.appTop (W.hom.appTop g) := by
        rw [← loc,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,hf];rfl
      erw [hg'] at u
      refine ⟨P,hb b,?_⟩
      rw [map_mul,map_mul,map_pow,map_pow]
      exact aff_unique d u
    have ex := ext_top (x := x') (y := W.hom.appTop g^2*x) fun z => by
      obtain ⟨P,hz,hx,_⟩ := step z; exact ⟨P,hz,hx⟩
    have ey := ext_top (x := y') (y := W.hom.appTop g^3*y) fun z => by
      obtain ⟨P,hz,_,hy⟩ := step z; exact ⟨P,hz,hy⟩
    rw [ex,ey] at ha'
    exact ha'

lemma scale_open {v : Γ(T.left,⊤)ˣ} (h : Scales X Y e.val v) :
    OnOpen e ⊤ v.val := by
  intro W l hl a x y ha
  have eq : (⊤ : T.left.Opens).topIso.inv v.val = (⊤ : T.left.Opens).ι.appTop v.val := by
    simpa [restrict] using restrict_top (⊤ : T.left.Opens) v.val
  rw [eq,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,hl]
  exact h a x y ha

theorem classification : Specs.GeoVolumeTwo.ShortChanges.classification.{u} := by
  intro T p q C D X Y
  constructor
  · intro e
    obtain ⟨v,hv,s⟩ := global_data e
    refine ⟨v,⟨hv,s⟩,fun w hw => ?_⟩
    exact Units.ext (OnOpen.unique (scale_open (e := e) hw.2) (scale_open (e := e) s))
  · intro v hv
    obtain ⟨e,h⟩ := exists_scale X Y hv
    exact ⟨e,h,fun f k => unique_scale X Y k h⟩

end Gluing

/-- The involution realizes the Weierstrass negation formula on all affine
test points, with the marked point fixed by construction. -/
theorem weierstrass_negation {T : Over base.{u}} {p : T ⟶ U}
    {C : StandardCharts T.left 2} (X : PointedCubic p C) :
    ∃ e : Pointed X X, Scales X X e.val (-1) ∧
      ∀ {W : Over T.left} (f : W ⟶ X.curve) (x y : Γ(W.left,⊤)),
        AffinePoint X f x y →
        let a := W.hom.appTop (params p (coeff false))
        let b := W.hom.appTop (params p (coeff true))
        AffinePoint X (f ≫ e.val.hom) x
          ((WeierstrassCurve.mk 0 0 0 a b).toAffine.negY x y) := by
  obtain ⟨_,e,_,s,h⟩ := inversion X
  refine ⟨e,s,?_⟩
  intro W f x y hf
  simpa [WeierstrassCurve.Affine.negY,WeierstrassCurve.toAffine] using h f x y hf

end GeoVolumeTwo.ShortChanges
