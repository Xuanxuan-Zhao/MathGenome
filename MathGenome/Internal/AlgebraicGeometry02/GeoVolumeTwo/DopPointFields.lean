import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopPointFields
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopSpencer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ComplexPoints
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DOP01

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Filter
namespace GeoVolumeTwo.DopPointFields
open Analytification GeoVolumeTwo.Differential AnalyticD Spencer
set_option backward.isDefEq.respectTransparency false

variable {X : Space} [Fact (good X)] {B : AnalyticFunctor} {H : Functions (An X)}

theorem regularExists : regularExistsType := by
  intro X inst B H ho
  have aux (U : X.left.Opens) (V : Opens (An X)) (h : Above X V U) (f : Γ(X.left,U)) :
      (fun x : V => (B.O X).ev x.val ((B.O X).reg x.val
        (X.left.presheaf.germ U _ (h x) f))) ∈ Set.range (H.ev V) := by
    apply (ho.2.2.2.2.2 V _).mpr
    intro x
    obtain ⟨s,hs,e⟩ := (B.O X).regular x.val U (h x) f
    refine ⟨s,hs,?_⟩
    filter_upwards [e] with y hy
    intro hyV
    rw [hy.choose_spec]
  choose pull e using aux
  exact ⟨⟨fun {U V} => pull U V, fun {U V} h f x => congrFun (e U V h f) x⟩⟩

variable {n : ℕ} {U U' : X.left.Opens} {V W : Opens (An X)}
  {P : Op X U} {Q : Operator H V} (r : RegularMap X B H)

lemma pullRes (h : Above X V U) (k : Above X W U') (i : U' ≤ U) (j : W ≤ V)
    (f : Γ(X.left,U)) :
    restrict H.F j (r.pull h f) = r.pull k (X.left.presheaf.map (homOfLE i).op f) := by
  apply H.faithful
  funext x
  rw [H.natural,r.value,r.value,X.left.presheaf.germ_res_apply]

lemma pullAdd (h : Above X V U) (f g : Γ(X.left,U)) :
    r.pull h (f+g) = r.pull h f + r.pull h g := by
  apply H.faithful
  funext x
  simp only [map_add,Pi.add_apply,r.value]

lemma pullZero (h : Above X V U) : r.pull h 0 = 0 := by
  apply H.faithful
  funext x
  simp only [map_zero,Pi.zero_apply,r.value]

lemma pullMul (h : Above X V U) (f g : Γ(X.left,U)) :
    r.pull h (f*g) = H.mul (r.pull h f) (r.pull h g) := by
  apply H.faithful
  funext x
  simp only [H.product,Pi.mul_apply,r.value,map_mul]

lemma pullOne (h : Above X V U) : r.pull h 1 = H.one V := by
  apply H.faithful
  funext x
  simp only [H.unit,Pi.one_apply,r.value,map_one]

lemma pullSum {I : Type} (h : Above X V U) (s : Finset I) (v : I → Γ(X.left,U)) :
    r.pull h (∑ i ∈ s, v i) = ∑ i ∈ s, r.pull h (v i) :=
  map_sum (⟨⟨r.pull h,pullZero r h⟩,pullAdd r h⟩ : Γ(X.left,U) →+ Sec H.F V) _ _

lemma frameChart {T : TopCat.{0}} {O : Functions T} {Z : Opens T}
    {x : Fin n → Sec O.F Z} {b : Fin n → Operator O Z} :
    AnalyticFrame x b ↔ Coordinates.Chart x b :=
  ⟨fun a => ⟨a.field,a.dual,a.detect⟩,fun a => ⟨a.field,a.dual,a.detect⟩⟩

omit [Fact (good X)] in
lemma fieldRes (p : AlgebraicField P) (i : U' ≤ U) : AlgebraicField (res i P) :=
  ⟨fun A l => p.1 A (l.trans i), fun A l => p.2 A (l.trans i)⟩

omit [Fact (good X)] in
lemma fieldCut (q : VectorField Q) (j : W ≤ V) : VectorField (cut j Q) :=
  ⟨fun A l => q.1 A (l.trans j), fun A l => q.2 A (l.trans j)⟩

variable {r}
lemma extendsSub {h : Above X V U} (a : ExtendsField r h P Q)
    (i : U' ≤ U) (j : W ≤ V) (k : Above X W U') :
    ExtendsField r k (res i P) (cut j Q) :=
  ⟨fieldRes a.1 i, fieldCut a.2.1 j, fun A C l m => a.2.2 A C (l.trans i) (m.trans j)⟩

lemma extendsSum {h : Above X V U} {d : Fin n → Op X U} {b : Fin n → Operator H V}
    (a : ∀ i, ExtendsField r h (d i) (b i)) (p : AlgebraicField P)
    (f : Fin n → Γ(X.left,U)) (e : P = ∑ i, mult (f i) * d i) :
    ExtendsField r h P (∑ i, times H (r.pull h (f i)) * b i) := by
  refine ⟨p,?_,?_⟩
  · generalize (Finset.univ : Finset (Fin n)) = s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact HolExtension.zeroVec
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact HolExtension.vecAdd (vectorScale (a i).2.1 _) ih
  intro A C l m k g
  rw [e,Finset.sum_apply,Finset.sum_apply,DOP01.sumEval,pullSum]
  simp only [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change H.mul (restrict H.F m (r.pull h (f i))) (b i ⟨C,m⟩ (r.pull k g)) =
    r.pull k (X.left.presheaf.map (homOfLE l).op (f i) * d i ⟨A,l⟩ g)
  rw [pullRes r h k l m,(a i).2.2 A C l m k,pullMul]

lemma pullSame (r : RegularMap X B H) (h : Above X V U) (k : Above X V U')
    (i : U' ≤ U) (f : Γ(X.left,U)) :
    r.pull h f = r.pull k (X.left.presheaf.map (homOfLE i).op f) := by
  exact (Internal.res_id H.F (r.pull h f)).symm.trans (pullRes r h k i (le_refl V) f)

lemma enlarge {h : Above X V U} (p : AlgebraicField P) (i : U' ≤ U)
    (k : Above X V U') (a : ExtendsField r k (res i P) Q) : ExtendsField r h P Q := by
  refine ⟨p,a.2.1,?_⟩
  intro A C l m t f
  have s : Above X C (A ⊓ U') := fun x => ⟨t x,k ⟨x.val,m x.property⟩⟩
  rw [pullSame r t s inf_le_left f,pullSame r t s inf_le_left (P ⟨A,l⟩ f),
    (p.1 A l f).2 (A ⊓ U') inf_le_left]
  exact a.2.2 _ C inf_le_right m s _

/-- Uniqueness on all subopens ensures that local extensions agree on overlaps. -/
structure Patch (r : RegularMap X B H) (P : Op X U) (h : Above X V U) where
  D : Opens (An X)
  le : D ≤ V
  op : Operator H D
  ext : ExtendsField r (show Above X D U from fun x => h ⟨x.val,le x.property⟩) P op
  unique : ∀ W (j : W ≤ D) (Q : Operator H W)
    (k : Above X W U), ExtendsField r k P Q → cut j op = Q

variable {h : Above X V U}

lemma patchCover (a : CompatibleFrames n r) (p : AlgebraicField P) (h : Above X V U) :
    V ≤ ⨆ w : Patch r P h, w.D := by
  intro z hz
  obtain ⟨A,ha,C,hc,t,x,d,b,_,fd,_,ed,ca⟩ := a z
  let D := V ⊓ C
  have l : D ≤ V := inf_le_left
  have m : D ≤ C := inf_le_right
  have u : Above X D U := fun y => h ⟨y.val,l y.property⟩
  have s : Above X D (U ⊓ A) := fun y => ⟨u y,t ⟨y.val,m y.property⟩⟩
  have i : U ⊓ A ≤ U := inf_le_left
  have j : U ⊓ A ≤ A := inf_le_right
  obtain ⟨f,e,_⟩ := (fd _ j).2.2 _ (tanAlg (fieldRes p i))
  have eq := extendsSum (fun k => extendsSub (ed k) j m s) (fieldRes p i) f e
  have ee := enlarge (h := u) p i s eq
  apply Opens.mem_iSup.mpr
  refine ⟨⟨D,l,_,ee,?_⟩,hz,hc⟩
  intro W v Q k q
  have sc : Above X W (U ⊓ A) := fun y => s ⟨y.val,v y.property⟩
  apply HolExtension.vecEqual ((frameChart.mp ca).sub (v.trans m)) (fieldCut ee.2.1 v) q.2.1
  intro o
  rw [pullRes r t sc j (v.trans m)]
  exact (vectorComm (fieldCut ee.2.1 v) le_rfl _).trans
    ((congrArg (times H) ((ee.2.2 _ W i v sc _).trans
      (q.2.2 _ W i le_rfl sc _).symm)).trans (vectorComm q.2.1 le_rfl _).symm)

lemma Patch.agree (w t : Patch r P h) (i : W ≤ w.D) (j : W ≤ t.D) :
    cut i w.op = cut j t.op := by
  have k : Above X W U := fun x => h ⟨x.val,w.le (i x.property)⟩
  exact w.unique W i _ k (extendsSub t.ext le_rfl j k)

variable (a : CompatibleFrames n r) (p : AlgebraicField P) (h : Above X V U)
include a p in
lemma patchEq {s t : Sec H.F V}
    (e : ∀ w : Patch r P h, restrict H.F w.le s = restrict H.F w.le t) : s = t :=
  H.F.eq_of_locally_eq' (fun w : Patch r P h => w.D) V (fun w => homOfLE w.le)
    (patchCover a p h) s t e

include a p in
lemma patchGlue (s : Sec H.F V) : ∃ t : Sec H.F V, ∀ w : Patch r P h,
    restrict H.F w.le t = w.op ⟨w.D,le_refl w.D⟩ (restrict H.F w.le s) := by
  let v (w : Patch r P h) := w.op ⟨w.D,le_refl w.D⟩ (restrict H.F w.le s)
  have c : TopCat.Presheaf.IsCompatible H.F.obj (fun w : Patch r P h => w.D) v := by
    intro i j
    have k : i.D ⊓ j.D ≤ i.D := inf_le_left
    have l : i.D ⊓ j.D ≤ j.D := inf_le_right
    change restrict H.F k (i.op ⟨i.D,le_refl i.D⟩ _) = restrict H.F l (j.op ⟨j.D,le_refl j.D⟩ _)
    rw [i.ext.2.1.1 _ _ _ k,j.ext.2.1.1 _ _ _ l,Internal.res_res,Internal.res_res]
    exact congrArg (fun A : Operator H (i.D ⊓ j.D) =>
      A ⟨_,le_refl (i.D ⊓ j.D)⟩ (restrict H.F (k.trans i.le) s)) (i.agree j k l)
  exact (H.F.existsUnique_gluing' (fun w : Patch r P h => w.D) V (fun w => homOfLE w.le)
    (patchCover a p h) v c).exists

def gluedMap : Module.End ℂ (Sec H.F V) where
  toFun s := (patchGlue a p h s).choose
  map_add' s t := by
    apply patchEq a p h
    intro w
    rw [map_add,(patchGlue a p h _).choose_spec w,(patchGlue a p h s).choose_spec w,
      (patchGlue a p h t).choose_spec w,map_add,map_add]
  map_smul' c s := by
    apply patchEq a p h
    intro w
    rw [RingHom.id_apply,map_smul,(patchGlue a p h _).choose_spec w,
      (patchGlue a p h s).choose_spec w,map_smul,map_smul]

lemma gluedRes (w : Patch r P h) (s : Sec H.F V) :
    restrict H.F w.le (gluedMap a p h s) =
      w.op ⟨w.D,le_refl w.D⟩ (restrict H.F w.le s) :=
  (patchGlue a p h s).choose_spec w

omit [Fact (good X)] in
lemma down (h : Above X V U) (j : W ≤ V) : Above X W U := fun x => h ⟨x.val,j x.property⟩

def glued : Operator H V := fun W => gluedMap a p (down h W.property)

lemma gluedVector : VectorField (glued a p h) := by
  constructor
  · intro C i D j s
    change restrict H.F j (gluedMap a p (down h i) s) =
      gluedMap a p (down h (j.trans i)) (restrict H.F j s)
    apply patchEq a p (down h (j.trans i))
    intro w
    let t : Patch r P (down h i) := ⟨w.D,w.le.trans j,w.op,w.ext,w.unique⟩
    rw [Internal.res_res,gluedRes a p _ w,Internal.res_res]
    exact gluedRes a p _ t s
  intro C i f g
  change gluedMap a p (down h i) _ =
    H.mul (gluedMap a p (down h i) f) g + H.mul f (gluedMap a p (down h i) g)
  apply patchEq a p (down h i)
  intro w
  rw [map_add,mulRes,mulRes,gluedRes a p _ w,gluedRes a p _ w,gluedRes a p _ w,
    mulRes,w.ext.2.1.2]

include a in
theorem extensions : FieldExtensions r := by
  intro U V h P p
  refine ⟨glued a p h,p,gluedVector a p h,?_⟩
  intro A C i j k f
  apply patchEq a p (down h j)
  intro w
  change restrict H.F w.le (gluedMap a p (down h j) _) = _
  rw [gluedRes a p _ w,pullRes r k (down k w.le) le_rfl w.le,
    pullRes r k (down k w.le) le_rfl w.le]
  simp only [show ∀ a : Γ(X.left,A), X.left.presheaf.map (homOfLE (le_refl A)).op a = a from DOP01.rsId]
  exact w.ext.2.2 _ _ i le_rfl (down k w.le) f

variable (r)

lemma pullConstant (h : Above X V U) (c : ℂ) :
    r.pull h (constant X U c) = c • H.one V := by
  apply H.faithful
  funext x
  rw [r.value,constant,X.left.presheaf.germ_res_apply,(B.O X).evaluates,map_smul,H.unit,
    Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  let z : origin ⟶ X := x.val
  let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  change e.hom ((z.left ≫ X.hom).appTop (e.inv c)) = c
  rw [Over.w]
  have eq : origin.hom = 𝟙 base := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
    exact Spec.map_id _
  rw [eq,Scheme.Hom.id_appTop]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e.inv_hom_id) c

lemma pointValue {Y : Variety} [Fact (good Y)] (j : Y ⟶ X) (y : Points Y)
    (f : Γ(X.left,U)) (hy : underlying (push j y) ∈ U)
    (s : Γ(Y.left,⊤)) (k : ⊤ ≤ j.left ⁻¹ᵁ U) (e : j.left.appLE U ⊤ k f = s) :
    (B.O X).ev _ ((B.O X).reg _ (X.left.presheaf.germ U _ hy f)) = value (X := Y) s y := by
  rw [← B.eval_pull j y,B.regular_pull,← (B.O Y).evaluates,← e]
  apply congrArg ((B.O Y).ev y)
  apply congrArg ((B.O Y).reg y)
  exact (j.left.germ_stalkMap_apply U (underlying y) hy f).trans
    (Y.left.presheaf.germ_res_apply (homOfLE k) (underlying y) trivial (j.left.app U f)).symm

omit [Fact (good X)] in
lemma algebraicChart (hs : SmoothOfRelativeDimension n X.hom) (p : Points X) :
    ∃ U : X.left.Opens, underlying p ∈ U ∧ ∃ g : MvPolynomial (Fin n) ℂ →+* Γ(X.left,U),
    DOP01.chart X U n g ∧
    ∃ f : U.toScheme ⟶ (A n).left, f ≫ (A n).hom = U.ι ≫ X.hom ∧ Etale f ∧
    ∀ i, f.appTop (AffineSpace.coord base i) = U.topIso.inv (g (MvPolynomial.X i)) := by
  obtain ⟨W,_,U,hu,hz,j,sm⟩ := hs.exists_isStandardSmoothOfRelativeDimension (underlying p)
  have top : W = ⊤ := by
    apply top_unique
    intro y _
    exact (Subsingleton.elim (α := PrimeSpectrum ℂ) (X.hom (underlying p)) y) ▸
      (show X.hom (underlying p) ∈ W from j hz)
  subst W
  obtain ⟨g,hg,et⟩ := sm.exists_etale_mvPolynomial
  let e := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv
  let u := MvPolynomial.mapEquiv (Fin n) e
  refine ⟨U,hz,g.comp u.toRingHom,⟨hu,RingHom.Etale.respectsIso.2 g u et,?_⟩,
    hu.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g) ≫
      (AffineSpace.isoOfIsAffine (Fin n) base).inv,?_,?_,?_⟩
  · intro c
    change g (MvPolynomial.map e.toRingHom (MvPolynomial.C c)) = _
    rw [MvPolynomial.map_C]
    exact DFunLike.congr_fun hg (e c)
  · change _ ≫ AffineSpace (Fin n) base ↘ base = _
    rw [Category.assoc, Category.assoc, AffineSpace.isoOfIsAffine_inv_over,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hg, CommRingCat.ofHom_hom,
      hu.isoSpec_hom, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, Scheme.Opens.toSpecΓ_top,
      ← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι]
    simp [Scheme.isoSpec]
  · have : Etale (Spec.map (CommRingCat.ofHom g)) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr et
    infer_instance
  · intro i
    rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,hu.isoSpec_hom_appTop,
      CommRingCat.comp_apply,CommRingCat.comp_apply,CommRingCat.comp_apply
      ]
    apply congrArg (fun a => U.topIso.inv a)
    erw [AffineSpace.isoOfIsAffine_inv_appTop_coord base i]
    rw [← CommRingCat.comp_apply,← CommRingCat.comp_apply,
      Scheme.ΓSpecIso_naturality,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
    change g (MvPolynomial.X i) = g (MvPolynomial.map e.toRingHom (MvPolynomial.X i))
    rw [MvPolynomial.map_X]

lemma evalReg (h : Above X V U) (y : V) :
    ∃ v : Γ(X.left,U) →+* ℂ, ∀ f, H.ev V (r.pull h f) y = v f :=
  ⟨((B.O X).ev y.val).comp (((B.O X).reg y.val).comp
    (X.left.presheaf.germ U _ (h y)).hom), fun f => r.value h f y⟩

/-- A point derivation vanishing on the coordinates factors through the zero module of relative differentials. -/
lemma uniqueDeriv {R : Type} [CommRing R] {n : ℕ} (g : MvPolynomial (Fin n) ℂ →+* R)
    (hg : g.Etale) (v : R →+* ℂ) (d : R → ℂ)
    (add : ∀ a b, d (a + b) = d a + d b)
    (mul : ∀ a b, d (a*b) = v a * d b + v b * d a)
    (c : ∀ z, d (g (MvPolynomial.C z)) = 0)
    (x : ∀ i, d (g (MvPolynomial.X i)) = 0) (a : R) : d a = 0 := by
  let A := MvPolynomial (Fin n) ℂ
  let := g.toAlgebra
  let := v.toAlgebra
  let := (v.comp g).toAlgebra
  have : IsScalarTower A R ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale A R := RingHom.etale_algebraMap.mp hg
  have z (f : MvPolynomial (Fin n) ℂ) : d (g f) = 0 := by
    induction f using MvPolynomial.induction_on with
    | C t => exact c t
    | add a b ha hb => rw [map_add,add,ha,hb,add_zero]
    | mul_X a i ha => rw [map_mul,mul,ha,x,mul_zero,mul_zero,add_zero]
  let L : R →ₗ[A] ℂ := {
    toFun := d
    map_add' := add
    map_smul' := by
      intro r b
      change d (g r * b) = v (g r) * d b
      rw [mul,z,mul_zero,add_zero] }
  let D : Derivation A R ℂ := Derivation.mk' L mul
  have e : KaehlerDifferential.D A R a = 0 := Subsingleton.elim _ _
  exact (D.liftKaehlerDifferential_comp_D a).symm.trans
    ((congrArg D.liftKaehlerDifferential e).trans (map_zero _))

/-- Evaluate the difference of the two actions at each complex point and use étale uniqueness. -/
lemma affineCompare {g : MvPolynomial (Fin n) ℂ →+* Γ(X.left,U)}
    (hg : DOP01.chart X U n g) (h : Above X V U) {P : Op X U} (p : AlgebraicField P)
    {Q : Operator H V} (q : VectorField Q)
    (coord : ∀ i, Q ⟨V,le_refl V⟩ (r.pull h (g (MvPolynomial.X i))) =
      r.pull h (P ⟨U,le_refl U⟩ (g (MvPolynomial.X i)))) (f : Γ(X.left,U)) :
    Q ⟨V,le_refl V⟩ (r.pull h f) = r.pull h (P ⟨U,le_refl U⟩ f) := by
  apply H.faithful
  funext y
  obtain ⟨v,hv⟩ := evalReg r h y
  let d (a : Γ(X.left,U)) := H.ev V (Q ⟨V,le_refl V⟩ (r.pull h a)) y - v (P ⟨U,le_refl U⟩ a)
  rw [hv]
  apply sub_eq_zero.mp
  apply uniqueDeriv g hg.2.1 v d
  · intro a b
    simp only [d,pullAdd,map_add,Pi.add_apply]
    ring
  · intro a b
    simp only [d,pullMul,q.2,map_add,Pi.add_apply,H.product,Pi.mul_apply,hv,p.2,map_mul]
    ring
  · intro c
    have po : P ⟨U,le_refl U⟩ 1 = 0 := by
      have t := p.2 U le_rfl 1 1
      simp only [one_mul,mul_one] at t
      exact add_left_cancel (t.symm.trans (add_zero _).symm)
    have qo : Q ⟨V,le_refl V⟩ (H.one V) = 0 := by
      have e (b : Sec H.F V) : H.mul (H.one V) b = b := by
        apply H.faithful
        rw [H.product,H.unit,one_mul]
      have e' (b : Sec H.F V) : H.mul b (H.one V) = b := by
        apply H.faithful
        rw [H.product,H.unit,mul_one]
      have t := q.2 V le_rfl (H.one V) (H.one V)
      rw [e,e',e] at t
      exact add_left_cancel (t.symm.trans (add_zero _).symm)
    have pc := (p.1 U le_rfl 1).1 c
    rw [mul_one,po,mul_zero] at pc
    simp only [d,hg.2.2,pullConstant,map_smul,qo,smul_zero,map_zero,Pi.zero_apply,pc,sub_zero]
  · intro i
    simp only [d,coord,hv,sub_self]

lemma shrinkAbove (B : AnalyticFunctor) (y : Points X) (hy : y ∈ V) (h : underlying y ∈ U) :
    ∃ W : Opens (An X), W ≤ V ∧ y ∈ W ∧ Above X W U := by
  obtain ⟨s,_,e⟩ := (B.O X).regular y U h 0
  obtain ⟨t,ht,ot,yt⟩ := mem_nhds_iff.mp (e.and (V.isOpen.eventually_mem hy))
  exact ⟨⟨t,ot⟩,fun _ a => (ht a).2,yt,fun x => (ht x.property).1.choose⟩

omit [Fact (good X)] in
lemma appLE_top (k : ⊤ ≤ U.ι ⁻¹ᵁ U) (f : Γ(X.left,U)) :
    U.ι.appLE U ⊤ k f = U.topIso.inv f := by
  rw [Scheme.Opens.ι_appLE,Scheme.Opens.topIso_inv]
  rfl

open ComplexPoints ComplexPoints.Analytic

lemma adaptedOfLift {Y : Variety} [Fact (good Y)] (ho : Holomorphic X B H)
    (j : Y ⟶ X) (f : Y ⟶ A n) (hj : Etale j.left) (hf : Etale f.left)
    (e : OpenPartialHomeomorph (Points X) (Fin n → ℂ))
    (lift : ∀ z ∈ e.source, ∃ y, push j y = z ∧
      ∀ᶠ t in 𝓝 y, e (push j t) = coords n (push f t)) :
    adapted B e := by
  intro z hz a
  obtain ⟨y,rfl,eq⟩ := lift z hz
  obtain ⟨lj,bj⟩ := ho.2.2.1 j hj
  obtain ⟨lf,bf⟩ := ho.2.2.1 f hf
  rw [eq.self_of_nhds,(ho.1 n _).2,represented_pull B j y lj (bj y).surjective]
  change represented B (push f y) ((a ∘ e.symm) ∘ coords n) ↔ _
  rw [represented_pull B f y lf (bf y).surjective]
  apply represented_congr
  filter_upwards [eq, (ComplexPoints.continuousMaps j).continuousAt
    (x := y) |>.eventually (e.eventually_left_inverse hz)] with t ht he
  simp only [Function.comp_apply,← ht,he]

/-- Use the same étale map for the algebraic coordinates and the local analytic homeomorphism. -/
lemma compatibleChart (hs : SmoothOfRelativeDimension n X.hom) (ho : Holomorphic X B H)
    (p : Points X) :
    ∃ U : X.left.Opens, underlying p ∈ U ∧ ∃ g : MvPolynomial (Fin n) ℂ →+* Γ(X.left,U),
    DOP01.chart X U n g ∧
    ∃ e : OpenPartialHomeomorph (Points X) (Fin n → ℂ), adapted B e ∧ p ∈ e.source ∧
    ∃ h : Above X (⟨e.source,e.open_source⟩ : Opens (An X)) U,
      ∀ i (z : (⟨e.source,e.open_source⟩ : Opens (An X))),
        H.ev _ (r.pull h (g (MvPolynomial.X i))) z = e z.val i := by
  obtain ⟨U,hp,g,hg,f,hOver,et,coord⟩ := algebraicChart hs p
  let Y : Variety := Over.mk (U.ι ≫ X.hom)
  let j : Y ⟶ X := Over.homMk U.ι rfl
  let F : Y ⟶ A n := Over.homMk f hOver
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsAffine Y.left := hg.1
  have : Fact (good Y) := ⟨good_open_affine j (Fact.out : good X)⟩
  have inY : p ∈ Set.range (push j) := by
    rw [mem_range]
    change underlying p ∈ U.ι.opensRange
    rwa [Scheme.Opens.opensRange_ι]
  obtain ⟨y,ey⟩ := inY
  obtain ⟨J,yJ,hJ⟩ := (ho.2.2.1 j inferInstance).1 y
  obtain ⟨L,yL,hL⟩ := ((affineHomeomorph n).isLocalHomeomorph.comp (ho.2.2.1 F et).1) y
  let e := J.symm.trans L
  have lift (z : Points X) (hz : z ∈ e.source) :
      ∃ t, push j t = z ∧ ∀ᶠ w in 𝓝 t, e (push j w) = coords n (push F w) := by
    have zJ : z ∈ J.target := hz.1
    refine ⟨J.symm z,(congrFun hJ _).trans (J.right_inv zJ),?_⟩
    filter_upwards [J.open_source.eventually_mem (J.map_target zJ)] with w hw
    change L (J.symm (push j w)) = _
    rw [hJ,J.left_inv hw]
    exact (congrFun hL w).symm
  have eU (z : Points X) (hz : z ∈ e.source) : underlying z ∈ U := by
    obtain ⟨t,rfl,_⟩ := lift z hz
    exact (show U from underlying t).property
  refine ⟨U,hp,g,hg,e,adaptedOfLift ho j F inferInstance et e lift,?_,
    fun z => eU _ z.property,?_⟩
  · rw [← ey,hJ]
    exact ⟨J.map_source yJ,by change J.symm (J y) ∈ L.source; rwa [J.left_inv yJ]⟩
  intro i z
  rw [r.value]
  suffices ∀ w : Points X, ∀ hw : w ∈ e.source,
      (B.O X).ev w ((B.O X).reg w (X.left.presheaf.germ U _ (eU w hw) (g (MvPolynomial.X i)))) =
        e w i from this _ z.property
  intro w hw
  obtain ⟨t,rfl,eq⟩ := lift w hw
  rw [eq.self_of_nhds]
  apply pointValue (B := B) j t _ _ (f.appTop (AffineSpace.coord base i))
    (show ⊤ ≤ j.left ⁻¹ᵁ U from fun x _ => (show U from x).property)
  exact (appLE_top _ _).trans (coord i).symm

/-- Shrink around each complex point into an affine subopen of the given algebraic open. -/
lemma chartCompare {g : MvPolynomial (Fin n) ℂ →+* Γ(X.left,U)}
    (hg : DOP01.chart X U n g) (h : Above X V U) (p : AlgebraicField P)
    (q : VectorField Q)
    (coord : ∀ i, Q ⟨V,le_refl V⟩ (r.pull h (g (MvPolynomial.X i))) =
      r.pull h (P ⟨U,le_refl U⟩ (g (MvPolynomial.X i)))) : ExtendsField r h P Q := by
  refine ⟨p,q,?_⟩
  intro A C l m k f
  apply TopCat.Presheaf.IsSheaf.section_ext H.F.property
  intro y hy
  obtain ⟨D,hd,yd,i⟩ := Opens.isBasis_iff_nbhd.mp X.left.isBasis_affineOpens
    (show underlying y ∈ A from k ⟨y,hy⟩)
  obtain ⟨W,j,yw,s⟩ := shrinkAbove B y hy yd
  refine ⟨W,j,yw,?_⟩
  rw [q.1 C m W j,pullRes r k s i j,pullRes r k s i j,(p.1 A l f).2 D i]
  apply affineCompare r (DOP01.subChart hg (i.trans l) hd) s
    (fieldRes p (i.trans l)) (fieldCut q (j.trans m))
  intro o
  have t := congrArg (fun a => restrict H.F (j.trans m) a) (coord o)
  dsimp only at t
  rw [q.1 V _ W _,pullRes r h s (i.trans l) (j.trans m),
    pullRes r h s (i.trans l) (j.trans m),(p.1 U _ _).2 D (i.trans l)] at t
  exact t

lemma frameFromChart {g : MvPolynomial (Fin n) ℂ →+* Γ(X.left,U)}
    (hg : DOP01.chart X U n g) (h : Above X V U) {b : Fin n → Operator H V}
    (c : Coordinates.Chart (fun i => r.pull h (g (MvPolynomial.X i))) b) :
    ∃ d : Fin n → Op X U, DOP01.frame d ∧
      (∀ W (i : W ≤ U), DOP01.frame (fun j => res i (d j))) ∧
      (∀ i j, d i ⟨U,le_refl U⟩ (g (MvPolynomial.X j)) = if i = j then 1 else 0) ∧
      ∀ i, ExtendsField r h (d i) (b i) := by
  have a : DOP01.localChart g := fun _ l hl => DOP01.subChart hg l hl
  have d := DOP01.fdFrame a
  refine ⟨_,DOP01.frameThm a d,fun W i =>
    DOP01.frameThm (DOP01.locSub a i) (DOP01.subPartial d i),d.2,?_⟩
  intro i
  apply chartCompare r hg h (Extension.algOfTan (d.1 i)) (c.field i)
  intro j
  apply HolExtension.timesInj
  refine (vectorComm (c.field i) (le_refl V) _).symm.trans ((c.dual i j).trans ?_)
  rw [d.2]
  split
  · rw [pullOne,Coordinates.timesUnit]
  · rw [pullZero,Coordinates.timesZero]

theorem fields : fieldsType := by
  intro X inst n B H _ hs ho r
  suffices a : CompatibleFrames n r from ⟨extensions a,a⟩
  intro p
  obtain ⟨U,hp,g,hg,e,ad,he,h,val⟩ := compatibleChart r hs ho p
  let s := Coordinates.suitableOfAdapted ho e ad
  have eq : (fun i => r.pull h (g (MvPolynomial.X i))) = Coordinates.coordinate s := by
    funext i
    apply H.faithful
    funext z
    exact (val i z).trans ((Coordinates.coordExists s i).choose_spec z).symm
  have c := Coordinates.chart s
  rw [← eq] at c
  obtain ⟨d,fd,rs,dual,ex⟩ := frameFromChart r hg h c
  exact ⟨U,hp,_,he,h,_,d,_,fd,rs,dual,ex,frameChart.mpr c⟩

end GeoVolumeTwo.DopPointFields
