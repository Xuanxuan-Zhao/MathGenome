import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Analysis.Analytic.Constructions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ComplexPoints
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.AffineJointProduct
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ClosedPullbackKernel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaleAmbientChart
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtalePolynomialDerivative

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
noncomputable section
namespace GeoVolumeTwo.ComplexPoints
open Analytification

variable {X Y Z : Variety}

lemma push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Points X) :
    push (f ≫ g) x = push g (push f x) :=
  (Category.assoc (x : origin ⟶ X) f g).symm

lemma value_push (f : X ⟶ Y) (s : Γ(Y.left, ⊤)) (x : Points X) :
    value (X := Y) s (push f x) = value (X := X) (f.left.appTop s) x := rfl

lemma test_open (f : X ⟶ Y) [IsOpenImmersion f.left] (s : Γ(X.left, ⊤))
    {V : Set ℂ} (hV : IsOpen V) :
    IsOpen (push f '' (value (X := X) s ⁻¹' V)) :=
  isOpen_generateFrom_of_mem (g := tests Y) ⟨X, f, inferInstance, s, V, hV, rfl⟩

theorem continuousMaps : Analytification.continuousMaps := by
  intro X Y f
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨U, j, hj, s, V, hV, rfl⟩
  let P : Variety := Over.mk (pullback.fst f.left j.left ≫ X.hom)
  let p : P ⟶ X := Over.homMk (pullback.fst f.left j.left) rfl
  let q : P ⟶ U := Over.homMk (pullback.snd f.left j.left) (by
    change _ = pullback.fst f.left j.left ≫ X.hom
    rw [← Over.w f, ← Category.assoc, pullback.condition, Category.assoc, Over.w])
  have hp : IsOpenImmersion p.left := by
    change IsOpenImmersion (pullback.fst f.left j.left)
    infer_instance
  suffices push f ⁻¹' (push j '' (value (X := U) s ⁻¹' V)) =
      push p '' (value (X := P) (q.left.appTop s) ⁻¹' V) by
    rw [this]
    exact test_open p _ hV
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    have e : (x : origin ⟶ X).left ≫ f.left = (y : origin ⟶ U).left ≫ j.left :=
      congrArg (fun t : origin ⟶ Y => t.left) he.symm
    let z : Points P := Over.homMk (pullback.lift _ _ e) (by
      change _ ≫ pullback.fst f.left j.left ≫ X.hom = _
      rw [pullback.lift_fst_assoc]; exact Over.w (x : origin ⟶ X))
    have eq : push q z = y := Over.OverMorphism.ext (pullback.lift_snd _ _ e)
    refine ⟨z, ?_, Over.OverMorphism.ext (pullback.lift_fst _ _ e)⟩
    change value (X := U) s (push q z) ∈ V
    rwa [eq]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨push q z, hz, ?_⟩
    rw [← push_comp, ← push_comp]
    exact congrArg (fun t : P ⟶ Y => push t z)
      (Over.OverMorphism.ext (pullback.condition (f := f.left) (g := j.left)).symm)

lemma push_injective (f : X ⟶ Y) [Mono f.left] : Function.Injective (push f) := by
  intro a b h
  exact Over.OverMorphism.ext ((cancel_mono f.left).mp
    (congrArg (fun t : origin ⟶ Y => t.left) h))

theorem openMaps : Analytification.openMaps := by
  intro X Y f hf
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuousMaps f, push_injective f, ?_⟩
  intro S hS
  change GenerateOpen (tests X) S at hS
  induction hS with
  | basic S h =>
    obtain ⟨U, j, hj, s, V, hV, rfl⟩ := h
    rw [Set.image_image]
    have : IsOpenImmersion (j ≫ f).left := by rw [Over.comp_left]; infer_instance
    simpa only [push_comp] using test_open (j ≫ f) s hV
  | univ =>
    simpa using test_open f 0 isOpen_univ
  | inter S T _ _ ih it =>
    rw [Set.image_inter (push_injective f)]
    exact ih.inter it
  | sUnion S _ ih =>
    rw [Set.sUnion_eq_biUnion, Set.image_iUnion₂]
    exact isOpen_iUnion fun s => isOpen_iUnion fun hs => ih s hs

lemma continuous_value (X : Variety) (s : Γ(X.left, ⊤)) :
    Continuous (value (X := X) s) := by
  apply continuous_def.mpr
  intro V hV
  have e : push (𝟙 X) = id := funext fun x => Category.comp_id (x : origin ⟶ X)
  have h : IsOpenImmersion (𝟙 X : X ⟶ X).left := by rw [Over.id_left]; infer_instance
  simpa only [e, Set.image_id] using test_open (𝟙 X) s hV

abbrev space (ι : Type) : Variety := Over.mk (AffineSpace ι base ↘ base)
def vector (ι : Type) (x : Points (space ι)) (i : ι) : ℂ :=
  value (X := space ι) (AffineSpace.coord base i) x

lemma continuous_coords (n : Type) : Continuous (vector n) :=
  continuous_pi fun i => continuous_value (space n) (AffineSpace.coord base i)

lemma bijective_coords (n : Type) : Function.Bijective (vector n) := by
  constructor
  · intro x y h
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · exact (Over.w (x : origin ⟶ space n)).trans (Over.w (y : origin ⟶ space n)).symm
    · intro i
      exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.injective
        (congrFun h i)
  · intro v
    let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
    let f := AffineSpace.homOfVector origin.hom (fun i => e.inv (v i))
    refine ⟨Over.homMk f (AffineSpace.homOfVector_over _ _), ?_⟩
    funext i
    change e.hom (f.appTop (AffineSpace.coord base i)) = v i
    unfold f
    rw [AffineSpace.homOfVector_appTop_coord]
    exact e.commRingCatIsoToRingEquiv.apply_symm_apply _

lemma product_bijective (p : Z ⟶ X) (q : Z ⟶ Y)
    (h : IsPullback p.left q.left X.hom Y.hom) :
    Function.Bijective (fun z => (push p z, push q z)) := by
  constructor
  · intro a b e
    apply Over.OverMorphism.ext
    apply h.hom_ext
    · exact congrArg (fun t : origin ⟶ X => t.left) (congrArg Prod.fst e)
    · exact congrArg (fun t : origin ⟶ Y => t.left) (congrArg Prod.snd e)
  · rintro ⟨a,b⟩
    have e := (Over.w (a : origin ⟶ X)).trans (Over.w (b : origin ⟶ Y)).symm
    let z : Points Z := Over.homMk (h.lift _ _ e) (by
      rw [← Over.w p, h.lift_fst_assoc]
      exact Over.w (a : origin ⟶ X))
    exact ⟨z, Prod.ext (Over.OverMorphism.ext (h.lift_fst _ _ e))
      (Over.OverMorphism.ext (h.lift_snd _ _ e))⟩

open IsLocalRing

lemma mem_range (j : X ⟶ Y) [IsOpenImmersion j.left] (x : Points Y) :
    x ∈ Set.range (push j) ↔ underlying x ∈ j.left.opensRange := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨underlying y, rfl⟩
  · intro h
    let t : origin ⟶ Y := x
    have hr : Set.range t.left ⊆ Set.range j.left := by
      rintro _ ⟨p,rfl⟩
      have he : p = (closedPoint ℂ : base) := @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _
      rw [he]
      exact h
    let u := IsOpenImmersion.lift j.left t.left hr
    have hu : u ≫ j.left = t.left := IsOpenImmersion.lift_fac _ _ _
    refine ⟨Over.homMk u ?_, Over.OverMorphism.ext hu⟩
    rw [← Over.w j, ← Category.assoc, hu, Over.w]

lemma mem_basic (x : Points X) (r : Γ(X.left,⊤)) :
    underlying x ∈ X.left.basicOpen r ↔ value (X := X) r x ≠ 0 := by
  let t : origin ⟶ X := x
  change closedPoint ℂ ∈ t.left ⁻¹ᵁ X.left.basicOpen r ↔ _
  rw [Scheme.preimage_basicOpen_top]
  change (closedPoint ℂ : base) ∈ (Spec (CommRingCat.of ℂ)).basicOpen (t.left.appTop r) ↔ _
  rw [basicOpen_eq_of_affine']
  change value (X := X) r x ∉ maximalIdeal ℂ ↔ _
  exact notMem_maximalIdeal.trans isUnit_iff_ne_zero

lemma regular_fraction [IsAffine Y.left] (j : X ⟶ Y) [IsOpenImmersion j.left]
    (s : Γ(X.left,⊤)) (x : Points X) :
    ∃ r a : Γ(Y.left,⊤), ∃ n : ℕ, value (X := Y) r (push j x) ≠ 0 ∧
      ∀ y : Points Y, value (X := Y) r y ≠ 0 →
        ∃ z : Points X, push j z = y ∧
          value (X := X) s z = value (X := Y) a y / value (X := Y) r y ^ n := by
  let W := j.left ''ᵁ ⊤
  have hw : underlying (push j x) ∈ W := ⟨underlying x, trivial, rfl⟩
  obtain ⟨r,hr,hx⟩ := (isAffineOpen_top Y.left).exists_basicOpen_le
    (V := W) ⟨_, hw⟩ trivial
  let D := Y.left.basicOpen r
  let t : Γ(Y.left,W) := (j.left.appIso ⊤).inv s
  let u : Γ(Y.left,D) := Y.left.presheaf.map (homOfLE hr).op t
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj r u
  refine ⟨r,a,n,(mem_basic _ _).mp hx, ?_⟩
  intro y hy
  have hd := (mem_basic y r).mpr hy
  have hm : y ∈ Set.range (push j) := by
    rw [mem_range, ← Scheme.Hom.image_top_eq_opensRange]
    exact hr hd
  obtain ⟨z,rfl⟩ := hm
  refine ⟨z,rfl,(eq_div_iff (pow_ne_zero n hy)).mpr ?_⟩
  let f : origin ⟶ X := z
  let g := f.left ≫ j.left
  have hD : ⊤ ≤ g ⁻¹ᵁ D := by
    intro p _
    have he : p = (closedPoint ℂ : base) := @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _
    rw [he]
    exact hd
  let e := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
  let E := g.appLE D ⊤ hD ≫ e
  have er (b : Γ(Y.left,⊤)) : E (algebraMap Γ(Y.left,⊤) Γ(Y.left,D) b) =
      value (X := Y) b (push j z) := by
    change (Y.left.presheaf.map (homOfLE (show D ≤ ⊤ from le_top)).op ≫ g.appLE D ⊤ hD ≫ e) b = _
    rw [← Category.assoc, Scheme.Hom.map_appLE]
    rfl
  have es : E u = value (X := X) s z := by
    change (Y.left.presheaf.map (homOfLE hr).op ≫ g.appLE D ⊤ hD ≫ e) t = _
    rw [← Category.assoc, Scheme.Hom.map_appLE]
    have heq : (j.left.appIso ⊤).hom ≫ f.left.appTop =
        g.appLE W ⊤ (by exact fun p hp => hr (hD hp)) := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      exact Scheme.Hom.appLE_comp_appLE f.left j.left W ⊤ ⊤ (j.left.preimage_image_eq ⊤).ge le_rfl
    rw [← heq, CommRingCat.comp_apply, CommRingCat.comp_apply]
    unfold t
    rw [Iso.inv_hom_id_apply]
    rfl
  have h := congrArg (fun b => E b) ha
  simpa only [map_mul, map_pow, er, es] using h

lemma continuous_into_affine [IsAffine X.left] {T : Type*} [TopologicalSpace T]
    (f : T → Points X) (h : ∀ s, Continuous (fun t => value (X := X) s (f t))) :
    Continuous f := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨U,j,hj,s,V,hV,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨x,hx,he⟩
  obtain ⟨r,a,n,hr,ha⟩ := regular_fraction j s x
  rw [he] at hr
  have hv : value (X := X) a (f t) / value (X := X) r (f t) ^ n ∈ V := by
    obtain ⟨y,hy,eq⟩ := ha _ hr
    rw [← eq, push_injective j (hy.trans he.symm)]
    exact hx
  have hc := (h a).continuousAt.div ((h r).continuousAt.pow n) (pow_ne_zero n hr)
  filter_upwards [hc (hV.mem_nhds hv), (h r).continuousAt.eventually_ne hr] with u hu hn
  obtain ⟨z,hz,e⟩ := ha (f u) hn
  exact ⟨z, show value (X := U) s z ∈ V from e.symm ▸ hu, hz⟩

set_option backward.isDefEq.respectTransparency false in
lemma affine_polynomial {n : Type} (s : Γ((space n).left,⊤)) :
    ∃ p : MvPolynomial n Γ(base,⊤),
      MvPolynomial.eval₂Hom (space n).hom.appTop.hom (AffineSpace.coord base) p = s := by
  let e := AffineSpace.isoOfIsAffine n base
  have eq := congrArg (fun f : (space n).left ⟶ (space n).left => f.appTop s) e.hom_inv_id
  dsimp only at eq
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, CommRingCat.comp_apply] at eq
  unfold e at eq
  rw [AffineSpace.isoOfIsAffine_hom_appTop, CommRingCat.comp_apply] at eq
  exact ⟨_,eq⟩

set_option backward.isDefEq.respectTransparency false in
lemma continuous_into_space {n : Type} {T : Type*} [TopologicalSpace T]
    (f : T → Points (space n)) (h : Continuous (fun t => vector n (f t))) :
    Continuous f := by
  have : IsAffine (space n).left := by
    change IsAffine (AffineSpace n base)
    infer_instance
  apply continuous_into_affine
  intro s
  obtain ⟨p,rfl⟩ := affine_polynomial s
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂Hom_C]
    have eq (x : Points (space n)) :
        value (X := space n) ((space n).hom.appTop a) x =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (origin.hom.appTop a) :=
      congrArg (fun g : origin.left ⟶ base =>
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (g.appTop a)) (Over.w (x : origin ⟶ space n))
    simp only [eq]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add, value] at *
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', value] at *
    exact hp.mul ((continuous_apply i).comp h)

def spaceHomeomorph (n : Type) : Points (space n) ≃ₜ (n → ℂ) :=
  let e := Equiv.ofBijective _ (bijective_coords n)
  { e with
    continuous_toFun := continuous_coords n
    continuous_invFun := continuous_into_space e.symm (by
      change Continuous (fun t => e (e.symm t))
      simp; exact continuous_id) }

abbrev affineHomeomorph (n : ℕ) := spaceHomeomorph (Fin n)

theorem affineComparison : Analytification.affineComparison :=
  fun n => (affineHomeomorph n).isHomeomorph

def lineHomeomorph : Points (A 1) ≃ₜ ℂ :=
  (affineHomeomorph 1).trans {
    toFun := fun v => v 0
    invFun := fun z _ => z
    left_inv := fun v => funext fun i => congrArg v (Subsingleton.elim 0 i)
    right_inv := fun _ => rfl
    continuous_toFun := continuous_apply _
    continuous_invFun := continuous_pi fun _ => continuous_id }

theorem punctured : Analytification.punctured := by
  intro X j hj h
  have eq (x : Points (A 1)) : x ∈ Set.range (push j) ↔ lineHomeomorph x ≠ 0 := by
    rw [mem_range, h]
    exact mem_basic x _
  exact ⟨(openMaps j hj).toIsEmbedding.toHomeomorph.trans
    (lineHomeomorph.subtype eq), fun x => rfl⟩

def pair (p : Z ⟶ X) (q : Z ⟶ Y) (z : Points Z) := (push p z, push q z)

def continuousSections {T : Type*} [TopologicalSpace T] (u : T → Points Z) :
    Subring Γ(Z.left,⊤) where
  carrier := { s | Continuous (fun t => value (X := Z) s (u t)) }
  zero_mem' := by simp only [Set.mem_ofPred_eq, value, map_zero]; exact continuous_const
  one_mem' := by simp only [Set.mem_ofPred_eq, value, map_one]; exact continuous_const
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, value, map_add] at *
    exact ha.add hb
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, value, map_neg] at *
    exact ha.neg
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, value, map_mul] at *
    exact ha.mul hb

lemma affineProduct [IsAffine X.left] [IsAffine Y.left]
    (p : Z ⟶ X) (q : Z ⟶ Y) (h : IsPullback p.left q.left X.hom Y.hom) :
    IsOpenMap (pair p q) := by
  let e := Equiv.ofBijective (pair p q) (product_bijective p q h)
  have : IsAffine Z.left := IsAffine.of_isPullback h
  have hc : Continuous e.symm := by
    apply continuous_into_affine
    let R := continuousSections e.symm
    let i : CommRingCat.of R ⟶ Γ(Z.left,⊤) := CommRingCat.ofHom R.subtype
    have hi : Function.Injective i := Subtype.val_injective
    have hp (a : Γ(X.left,⊤)) : p.left.appTop a ∈ R := by
      change Continuous (fun t => value (X := X) a (e (e.symm t)).1)
      simp only [Equiv.apply_symm_apply]
      exact (continuous_value X a).comp continuous_fst
    have hq (a : Γ(Y.left,⊤)) : q.left.appTop a ∈ R := by
      change Continuous (fun t => value (X := Y) a (e (e.symm t)).2)
      simp only [Equiv.apply_symm_apply]
      exact (continuous_value Y a).comp continuous_snd
    let a : Γ(X.left,⊤) ⟶ CommRingCat.of R :=
      CommRingCat.ofHom (p.left.appTop.hom.codRestrict R hp)
    let b : Γ(Y.left,⊤) ⟶ CommRingCat.of R :=
      CommRingCat.ofHom (q.left.appTop.hom.codRestrict R hq)
    have H := isPushout_appTop_of_isPullback h
    have w : X.hom.appTop ≫ a = Y.hom.appTop ≫ b := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      exact hi (congrArg (fun f : Γ(base,⊤) ⟶ Γ(Z.left,⊤) => f x) H.w)
    have eq : H.desc a b w ≫ i = 𝟙 _ := by
      apply H.hom_ext
      · rw [H.inl_desc_assoc, Category.comp_id]; rfl
      · rw [H.inr_desc_assoc, Category.comp_id]; rfl
    intro s
    have he : i (H.desc a b w s) = s :=
      congrArg (fun f : Γ(Z.left,⊤) ⟶ Γ(Z.left,⊤) => f s) eq
    rw [← he]
    exact (H.desc a b w s).property
  let E : Points Z ≃ₜ Points X × Points Y :=
    { e with continuous_toFun := (continuousMaps p).prodMk (continuousMaps q)
             continuous_invFun := hc }
  exact E.isOpenMap

lemma affine_neighborhood (x : Points X) :
    ∃ (U : Variety) (j : U ⟶ X), IsAffine U.left ∧ IsOpenImmersion j.left ∧
      x ∈ Set.range (push j) := by
  obtain ⟨R,i,hi,hx,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := X.left) (U := ⊤) (x := underlying x) trivial
  let U : Variety := Over.mk (i ≫ X.hom)
  let j : U ⟶ X := Over.homMk i rfl
  have : IsOpenImmersion j.left := hi
  exact ⟨U,j,show IsAffine (Spec R) by infer_instance,hi,(mem_range j x).mpr hx⟩

lemma localize_product (Y : Variety)
    (H : ∀ {U W : Variety}, IsAffine U.left → ∀ (a : W ⟶ U) (b : W ⟶ Y),
      IsPullback a.left b.left U.hom Y.hom → IsOpenMap (pair a b))
    (p : Z ⟶ X) (q : Z ⟶ Y) (h : IsPullback p.left q.left X.hom Y.hom) :
    IsOpenMap (pair p q) := by
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨U,j,hU,hj,x,hx⟩ := affine_neighborhood (push p z)
  let W : Variety := Over.mk (pullback.fst j.left p.left ≫ U.hom)
  let a : W ⟶ U := Over.homMk (pullback.fst j.left p.left) rfl
  let l : W ⟶ Z := Over.homMk (pullback.snd j.left p.left) (by
    change _ = pullback.fst j.left p.left ≫ U.hom
    rw [← Over.w j, ← Category.assoc, pullback.condition, Category.assoc, Over.w])
  have hl : IsPullback a.left l.left j.left p.left := IsPullback.of_hasPullback _ _
  have hb : IsPullback a.left (l ≫ q).left U.hom Y.hom := by
    have hh := hl.paste_vert h
    rw [Over.w j] at hh
    exact hh
  have hm := ((openMaps j hj).isOpenMap.prodMap (show IsOpenMap (@id (Points Y)) from IsOpenMap.id)).comp
    (H hU a (l ≫ q) hb)
  have eq : (Prod.map (push j) id) ∘ pair a (l ≫ q) = pair p q ∘ push l := by
    funext w
    apply Prod.ext
    · change push j (push a w) = push p (push l w)
      rw [← push_comp, ← push_comp]
      exact congrArg (fun t : W ⟶ X => push t w) (Over.OverMorphism.ext hl.w)
    · exact push_comp l q w
  rw [eq] at hm
  obtain ⟨w,hw⟩ := (product_bijective a (l ≫ q) hb).surjective (x,push q z)
  have he : push l w = z := by
    apply (product_bijective p q h).injective
    change (pair p q ∘ push l) w = _
    rw [← eq]
    change Prod.map (push j) id (pair a (l ≫ q) w) = _
    change pair a (l ≫ q) w = _ at hw
    rw [hw]
    exact Prod.ext hx rfl
  refine Filter.mem_of_superset ((hm _ (hS.preimage (continuousMaps l))).mem_nhds
    ⟨w, show push l w ∈ S from he.symm ▸ hz, congrArg (pair p q) he⟩) ?_
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨_,hu,rfl⟩

theorem products : Analytification.products := by
  intro X Y Z p q _ _ h
  refine ⟨(continuousMaps p).prodMk (continuousMaps q), ?_, product_bijective p q h⟩
  apply localize_product Y _ p q h
  intro U W hU a b H
  have ho : IsOpenMap (pair b a) := localize_product U
    (fun hV p q hp => affineProduct p q hp) b a H.flip
  exact (Homeomorph.prodComm (Points Y) (Points U)).isOpenMap.comp ho

lemma affine_closed_range [IsAffine Y.left] (f : X ⟶ Y) [IsClosedImmersion f.left] :
    IsClosed (Set.range (push f)) := by
  let I := RingHom.ker f.left.appTop.hom
  have eq : Set.range (push f) =
      ⋂ s : I, (value (X := Y) s.val) ⁻¹' ({0} : Set ℂ) := by
    ext y
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨x,rfl⟩ s
      change value (X := X) (f.left.appTop s.val) x = 0
      have hs : f.left.appTop s.val = 0 := s.property
      rw [hs]
      simp [value]
    · intro hy
      let g : origin ⟶ Y := y
      have hk : I ≤ RingHom.ker g.left.appTop.hom := by
        intro s hs
        apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.injective
          (a₁ := g.left.appTop s) (a₂ := 0)
        rw [map_zero]
        exact hy ⟨s,hs⟩
      have he : f.left.ker ≤ g.left.ker := by
        rw [Scheme.ker_of_isAffine, Scheme.ker_of_isAffine]
        intro U
        exact Ideal.map_mono hk
      let l := IsClosedImmersion.lift f.left g.left he
      have hl : l ≫ f.left = g.left := IsClosedImmersion.lift_fac _ _ _
      exact ⟨Over.homMk l (by rw [← Over.w f, ← Category.assoc, hl, Over.w]),
        Over.OverMorphism.ext hl⟩
  rw [eq]
  exact isClosed_iInter fun s => isClosed_singleton.preimage (continuous_value Y s.val)

lemma affine_closed_embedding [IsAffine Y.left] (f : X ⟶ Y) [IsClosedImmersion f.left] :
    IsClosedEmbedding (push f) := by
  obtain ⟨hX,hs⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine f.left
  let e := Equiv.ofInjective _ (push_injective f)
  have hc : Continuous e.symm := by
    apply continuous_into_affine
    intro s
    obtain ⟨r,rfl⟩ := hs s
    change Continuous (fun t => value (X := Y) r (e (e.symm t)).val)
    simp only [Equiv.apply_symm_apply]
    exact (continuous_value Y r).comp continuous_subtype_val
  let E : Points X ≃ₜ Set.range (push f) :=
    { e with continuous_invFun := hc
             continuous_toFun := (continuousMaps f).subtype_mk _ }
  exact (affine_closed_range f).isClosedEmbedding_subtypeVal.comp E.isClosedEmbedding

lemma closed_embedding (f : X ⟶ Y) [IsClosedImmersion f.left] :
    IsClosedEmbedding (push f) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (continuousMaps f) (push_injective f) ?_
  intro S hS
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨U,j,hU,hj,u,hu⟩ := affine_neighborhood y
  let W : Variety := Over.mk (pullback.fst j.left f.left ≫ U.hom)
  let a : W ⟶ U := Over.homMk (pullback.fst j.left f.left) rfl
  let b : W ⟶ X := Over.homMk (pullback.snd j.left f.left) (by
    change _ = pullback.fst j.left f.left ≫ U.hom
    rw [← Over.w j, ← Category.assoc, pullback.condition, Category.assoc, Over.w])
  have : IsClosedImmersion a.left := by
    change IsClosedImmersion (pullback.fst j.left f.left)
    infer_instance
  have eq : push j ⁻¹' (push f '' S) = push a '' (push b ⁻¹' S) := by
    ext v
    constructor
    · rintro ⟨x,hx,he⟩
      have e : (v : origin ⟶ U).left ≫ j.left = (x : origin ⟶ X).left ≫ f.left :=
        congrArg (fun t : origin ⟶ Y => t.left) he.symm
      let z : Points W := Over.homMk (pullback.lift _ _ e) (by
        change _ ≫ pullback.fst j.left f.left ≫ U.hom = _
        rw [pullback.lift_fst_assoc]; exact Over.w (v : origin ⟶ U))
      have hb : push b z = x := Over.OverMorphism.ext (pullback.lift_snd _ _ e)
      exact ⟨z, show push b z ∈ S from hb.symm ▸ hx,
        Over.OverMorphism.ext (pullback.lift_fst _ _ e)⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨push b z,hz,?_⟩
      rw [← push_comp, ← push_comp]
      exact congrArg (fun t : W ⟶ Y => push t z)
        (Over.OverMorphism.ext (pullback.condition (f := j.left) (g := f.left)).symm)
  have hc : IsClosed (push j ⁻¹' (push f '' S)) := by
    rw [eq]
    exact (affine_closed_embedding a).isClosedMap _ (hS.preimage (continuousMaps b))
  exact Filter.mem_of_superset (((openMaps j hj).isOpenMap _ hc.isOpen_compl).mem_nhds
    ⟨u, show push j u ∈ (push f '' S)ᶜ from hu.symm ▸ hy,hu⟩)
      (by rintro _ ⟨v,hv,rfl⟩; exact hv)

lemma hausdorff (X : Variety) (hX : good X) : T2Space (Points X) := by
  have : IsSeparated X.hom := hX.2.2
  let W : Variety := Over.mk (pullback.fst X.hom X.hom ≫ X.hom)
  let p : W ⟶ X := Over.homMk (pullback.fst X.hom X.hom) rfl
  let q : W ⟶ X := Over.homMk (pullback.snd X.hom X.hom) pullback.condition.symm
  let d : X ⟶ W := Over.homMk (pullback.diagonal X.hom) (by
    change _ ≫ pullback.fst X.hom X.hom ≫ X.hom = _
    simp)
  have : IsClosedImmersion d.left := by
    change IsClosedImmersion (pullback.diagonal X.hom)
    infer_instance
  have h := products p q hX hX (IsPullback.of_hasPullback _ _)
  have hp : d ≫ p = 𝟙 X := Over.OverMorphism.ext (pullback.diagonal_fst _)
  have hq : d ≫ q = 𝟙 X := Over.OverMorphism.ext (pullback.diagonal_snd _)
  have eq : pair p q '' Set.range (push d) = Set.diagonal (Points X) := by
    rw [← Set.range_comp]
    have e : pair p q ∘ push d = fun x => (x,x) := by
      funext x
      unfold Function.comp pair
      rw [← push_comp, ← push_comp, hp, hq]
      exact Prod.ext (Category.comp_id (x : origin ⟶ X)) (Category.comp_id (x : origin ⟶ X))
    rw [e]
    ext ⟨x,y⟩
    simp [Set.diagonal, eq_comm]
  rw [t2_iff_isClosed_diagonal, ← eq]
  exact h.homeomorph.isClosedMap _ (closed_embedding d).isClosed_range

lemma good_open_affine (j : X ⟶ Y) [IsOpenImmersion j.left] [IsAffine X.left]
    (h : good Y) : good X := by
  have := h.1
  have := h.2.2
  unfold good
  refine ⟨?_,?_,?_⟩
  · rw [← Over.w j]; infer_instance
  · infer_instance
  · rw [← Over.w j]; infer_instance

set_option backward.isDefEq.respectTransparency false in
lemma affine_model (X : Variety) [IsAffine X.left] (hX : good X) :
    ∃ (n : ℕ) (i : X ⟶ A n), IsClosedImmersion i.left := by
  have := hX.1
  let := X.hom.appTop.hom.toAlgebra
  have ht : Algebra.FiniteType Γ(base,⊤) Γ(X.left,⊤) := by
    exact (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp hX.1
  obtain ⟨n,g,hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ht
  let v (i : Fin n) := g (MvPolynomial.X i)
  let i : X ⟶ A n := Over.homMk (AffineSpace.homOfVector X.hom v)
    (AffineSpace.homOfVector_over _ _)
  let R := MvPolynomial.eval₂Hom (A n).hom.appTop.hom (AffineSpace.coord base (n := Fin n))
  have eq : i.left.appTop.hom.comp R = g.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, R, MvPolynomial.eval₂Hom_C]
      change ((i.left ≫ (A n).hom).appTop a) = g (algebraMap Γ(base,⊤) _ a)
      rw [Over.w, g.commutes]
      rfl
    · intro k
      simp only [RingHom.comp_apply, R, MvPolynomial.eval₂Hom_X']
      exact AffineSpace.homOfVector_appTop_coord X.hom v k
  have : IsAffine (A n).left := inferInstanceAs (IsAffine (AffineSpace (Fin n) base))
  refine ⟨n,i,IsClosedImmersion.of_surjective_of_isAffine _ ?_⟩
  intro s
  obtain ⟨p,rfl⟩ := hg s
  exact ⟨R p, DFunLike.congr_fun eq p⟩

lemma second_countable (X : Variety) (hX : good X) : SecondCountableTopology (Points X) := by
  have := hX.2.1
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let C := X.left.affineCover.finiteSubcover
  let U (i : C.I₀) : Variety := Over.mk (C.f i ≫ X.hom)
  let j (i : C.I₀) : U i ⟶ X := Over.homMk (C.f i) rfl
  have hj (i : C.I₀) : IsOpenImmersion (j i).left := inferInstanceAs (IsOpenImmersion (C.f i))
  have hs (i : C.I₀) : SecondCountableTopology (Set.range (push (j i))) := by
    have : IsAffine (U i).left := by dsimp [U,C]; infer_instance
    obtain ⟨n,k,hk⟩ := affine_model (U i) (good_open_affine (j i) hX)
    have : SecondCountableTopology (Points (A n)) :=
      (affineHomeomorph n).isEmbedding.secondCountableTopology
    have : SecondCountableTopology (Points (U i)) :=
      (closed_embedding k).isEmbedding.secondCountableTopology
    exact (openMaps (j i) (hj i)).toIsEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  apply secondCountableTopology_of_countable_cover
    (fun i => (openMaps (j i) (hj i)).isOpen_range)
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i,y,hy⟩ := C.exists_eq (underlying x)
  exact Set.mem_iUnion.mpr ⟨i, (mem_range (j i) x).mpr ⟨y,hy⟩⟩

theorem localModels : Analytification.localModels := by
  intro X hX
  refine ⟨hausdorff X hX, second_countable X hX, ?_⟩
  intro x
  obtain ⟨U,j,hU,hj,hx⟩ := affine_neighborhood x
  have hu := good_open_affine j hX
  obtain ⟨n,i,hi⟩ := affine_model U hu
  exact ⟨U,j,n,i,hu,hj,hx,hi⟩

set_option backward.isDefEq.respectTransparency false in
theorem smoothCharts : Analytification.smoothCharts := by
  intro X n hX hs
  refine ⟨hausdorff X hX, second_countable X hX, ?_⟩
  intro x
  obtain ⟨V,hV,U,hU,hx,e,he⟩ := hs.exists_isStandardSmoothOfRelativeDimension (underlying x)
  have hv : V = ⊤ := by
    apply top_unique
    intro z _
    have eq : z = X.hom (underlying x) := @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _
    rw [eq]
    exact e hx
  subst V
  obtain ⟨g,hg,het⟩ := he.exists_etale_mvPolynomial
  let W : Variety := Over.mk (U.ι ≫ X.hom)
  let j : W ⟶ X := Over.homMk U.ι rfl
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsAffine W.left := hU
  let f := hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g) ≫
    (AffineSpace.isoOfIsAffine (Fin n) base).inv
  have hf : f ≫ (A n).hom = W.hom := by
    change f ≫ AffineSpace (Fin n) base ↘ base = U.ι ≫ X.hom
    unfold f
    rw [Category.assoc, Category.assoc, AffineSpace.isoOfIsAffine_inv_over,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hg, CommRingCat.ofHom_hom,
      hU.isoSpec_hom, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, Scheme.Opens.toSpecΓ_top,
      ← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι]
    simp [Scheme.isoSpec]
  have ht : Etale (Spec.map (CommRingCat.ofHom g)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact het
  refine ⟨W,j,Over.homMk f hf,good_open_affine j hX,hj,?_,?_⟩
  · rw [mem_range]
    change underlying x ∈ U.ι.opensRange
    rwa [Scheme.Opens.opensRange_ι]
  · change Etale f
    unfold f
    infer_instance

open Specs.SchemeFoundations.RelativeProjectiveSpace
open SchemeFoundations.RelativeProjectiveSpace (standardCharts standardCharts_overlapOpen)
namespace Projective
variable {n : ℕ}
abbrev P (n : ℕ) := projectiveSpace base n
abbrev Idx (n : ℕ) := Fin (n+1)
abbrev Vars (i : Idx n) := ULift.{0} (CoordinateIndices i)
abbrev Vector (n : ℕ) := {z : Idx n → ℂ // z ≠ 0}

variable (C : StandardCharts base n)

def inside (x : Points (P n)) (i : Idx n) := underlying x ∈ C.opens i

lemma over_chart (x : Points (P n)) (i : Idx n) (h : inside C x i) :
    ⊤ ≤ (x : origin ⟶ P n).left ⁻¹ᵁ C.opens i := by
  intro p _
  have he : p = (closedPoint ℂ : base) := @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _
  rw [he]
  exact h

def eval (x : Points (P n)) (i : Idx n) (h : inside C x i) :
    Γ((P n).left,C.opens i) →+* ℂ :=
  ((x : origin ⟶ P n).left.appLE _ ⊤ (over_chart C x i h) ≫
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom

def ratio (x : Points (P n)) (i : Idx n) (h : inside C x i) (k : Idx n) :=
  eval C x i h (C.coord i k)

lemma ratio_self (x : Points (P n)) (i : Idx n) (h : inside C x i) :
    ratio C x i h i = 1 := by simp [ratio,C.self]

lemma ratio_ne (x : Points (P n)) (i : Idx n) (h : inside C x i) (j : Idx n) :
    inside C x j ↔ ratio C x i h j ≠ 0 := by
  let t : origin ⟶ P n := x
  have e := Scheme.basicOpen_appLE t.left ⊤ (C.opens i) (over_chart C x i h) (C.coord i j)
  rw [standardCharts_overlapOpen, top_inf_eq] at e
  have hh := SetLike.ext_iff.mp e (closedPoint ℂ)
  change (closedPoint ℂ : base) ∈ (Spec (CommRingCat.of ℂ)).basicOpen _ ↔
    inside C x i ∧ inside C x j at hh
  rw [basicOpen_eq_of_affine', and_iff_right h] at hh
  exact hh.symm.trans (notMem_maximalIdeal.trans isUnit_iff_ne_zero)

lemma transition (x : Points (P n)) (i j : Idx n) (hi : inside C x i)
    (hj : inside C x j) (k : Idx n) :
    ratio C x j hj k * ratio C x i hi j = ratio C x i hi k := by
  let t : origin ⟶ P n := x
  let U := C.opens i ⊓ C.opens j
  have h : ⊤ ≤ t.left ⁻¹ᵁ U :=
    fun _ hp => ⟨over_chart C x i hi hp,over_chart C x j hj hp⟩
  let g := t.left.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
  have e (l : Idx n) (hl : inside C x l) (hU : U ≤ C.opens l)
      (s : Γ((P n).left,C.opens l)) :
      g ((P n).left.presheaf.map (homOfLE hU).op s) = eval C x l hl s := by
    change ((P n).left.presheaf.map (homOfLE hU).op ≫ t.left.appLE U ⊤ h ≫ _) s = _
    rw [← Category.assoc, Scheme.Hom.map_appLE]
    rfl
  have eq := congrArg (fun a => g a) (C.overlap i j k)
  rw [map_mul,e j hj inf_le_right,e i hi inf_le_left,e i hi inf_le_left] at eq
  exact eq

structure Chart (i : Idx n) where
  toPoint : (Vars i → ℂ) → Points (P n)
  embedding : IsOpenEmbedding toPoint
  range : ∀ x, x ∈ Set.range toPoint ↔ inside C x i
  coord : ∀ v h k, ratio C (toPoint v) i h (ULift.down k : CoordinateIndices i).val = v k

set_option backward.isDefEq.respectTransparency false in
lemma chart_exists (i : Idx n) : Nonempty (Chart C i) := by
  obtain ⟨e,he,hec⟩ := C.affineCoordinates i
  let d := C.affineIso i ≪≫ e
  let O := C.opens i
  let j : space (Vars i) ⟶ P n := Over.homMk (d.inv ≫ O.ι) (by
    rw [Category.assoc, Iso.inv_comp_eq]
    change O.ι ≫ (P n).hom = ((C.affineIso i).hom ≫ e.hom) ≫ _
    rw [Category.assoc]
    exact (C.over i).symm.trans (congrArg (fun f => (C.affineIso i).hom ≫ f) he.symm))
  have hj : IsOpenImmersion j.left := by
    change IsOpenImmersion (d.inv ≫ O.ι)
    infer_instance
  let E := (spaceHomeomorph (Vars i)).symm
  refine ⟨push j ∘ E,(openMaps j hj).comp E.isOpenEmbedding,?_,?_⟩
  · intro x
    rw [E.surjective.range_comp, mem_range]
    change underlying x ∈ (d.inv ≫ O.ι).opensRange ↔ _
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
    rfl
  · intro v h k
    let f := (E v : origin ⟶ space (Vars i)).left ≫ d.inv
    have w := Scheme.Hom.appLE_comp_appLE f O.ι O ⊤ ⊤ (by simp) (by simp)
    have a : O.ι.appLE O ⊤ (by simp) = O.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; congr 1
    have b : f.appLE ⊤ ⊤ (by simp) = f.appTop := by
      unfold Scheme.Hom.appTop Scheme.Hom.appLE
      simp
    rw [a,b] at w
    have cc : O.topIso.inv (C.coord i k.down.val) = d.hom.appTop (AffineSpace.coord base k) := by
      rw [← hec k.down]
      exact Iso.hom_inv_id_apply _ _
    let t := (E v : origin ⟶ space (Vars i)).left
    have eq : (push j (E v) : origin ⟶ P n).left = f ≫ O.ι := (Category.assoc t d.inv O.ι).symm
    unfold ratio eval
    change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((push j (E v) : origin ⟶ P n).left.appLE O ⊤ _ (C.coord i k.down.val)) = _
    simp only [eq]
    rw [← w, CommRingCat.comp_apply, cc]
    unfold f
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← CommRingCat.comp_apply d.hom.appTop,
      ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
    exact congrFun ((spaceHomeomorph (Vars i)).apply_symm_apply v) k

def chart (i : Idx n) := Classical.choice (chart_exists C i)
def normalize (z : Vector n) (i : Idx n) (k : Vars i) := z.val k.down.val / z.val i

def Represents (z : Vector n) (x : Points (P n)) : Prop :=
  ∀ i, (inside C x i ↔ z.val i ≠ 0) ∧
    ∀ h k, ratio C x i h k = z.val k / z.val i

lemma represents_of_chart (z : Vector n) (i : Idx n) (hi : z.val i ≠ 0) :
    Represents C z ((chart C i).toPoint (normalize z i)) := by
  let x := (chart C i).toPoint (normalize z i)
  have h : inside C x i := ((chart C i).range x).mp ⟨_,rfl⟩
  have e (k : Idx n) : ratio C x i h k = z.val k / z.val i := by
    by_cases hk : k = i
    · subst k
      rw [ratio_self, div_self hi]
    · exact (chart C i).coord _ h (ULift.up ⟨k,hk⟩)
  intro j
  have he : inside C x j ↔ z.val j ≠ 0 := by
    rw [ratio_ne C x i h j, e]
    simp [hi]
  refine ⟨he,fun hj k => ?_⟩
  have hh := transition C x i j h hj k
  rw [e,e] at hh
  apply (mul_right_cancel₀ (div_ne_zero (he.mp hj) hi))
  rw [hh, ← mul_div_assoc, div_mul_cancel₀ _ (he.mp hj)]

lemma nonzero_coord (z : Vector n) : ∃ i, z.val i ≠ 0 :=
  Function.ne_iff.mp z.property

lemma chart_of_rep {z : Vector n} {x : Points (P n)} (h : Represents C z x)
    (i : Idx n) (hi : z.val i ≠ 0) :
    x = (chart C i).toPoint (normalize z i) := by
  obtain ⟨v,rfl⟩ := ((chart C i).range _).mpr ((h i).1.mpr hi)
  apply congrArg
  funext k
  have hj := (h i).1.mpr hi
  exact ((chart C i).coord v hj k).symm.trans ((h i).2 hj _)

def quotient (z : Vector n) :=
  (chart C (nonzero_coord z).choose).toPoint (normalize z (nonzero_coord z).choose)

lemma rep (z : Vector n) : Represents C z (quotient C z) :=
  represents_of_chart C z _ (nonzero_coord z).choose_spec

lemma quotient_chart (z : Vector n) (i : Idx n) (hi : z.val i ≠ 0) :
    quotient C z = (chart C i).toPoint (normalize z i) := chart_of_rep C (rep C z) _ hi

lemma fiber (z w : Vector n) :
    quotient C z = quotient C w ↔ ∃ c : ℂˣ, w.val = c • z.val := by
  obtain ⟨i,hi⟩ := nonzero_coord z
  constructor
  · intro e
    have hz := rep C z
    rw [e] at hz
    have h := (hz i).1.mpr hi
    have hw := ((rep C w) i).1.mp h
    refine ⟨Units.mk0 _ (div_ne_zero hw hi), ?_⟩
    funext k
    change w.val k = w.val i / z.val i * z.val k
    have eq := (((rep C w) i).2 h k).symm.trans ((hz i).2 h k)
    rw [div_eq_div_iff hw hi] at eq
    rw [div_mul_eq_mul_div, eq_div_iff hi, eq, mul_comm]
  · rintro ⟨c,h⟩
    have hw (k) : w.val k = (c : ℂ) * z.val k := congrFun h k
    rw [quotient_chart C z i hi, quotient_chart C w i (by rw [hw]; exact mul_ne_zero c.ne_zero hi)]
    apply congrArg
    funext k
    unfold normalize
    rw [hw,hw,mul_div_mul_left _ _ c.ne_zero]

def insertOne (i : Idx n) (v : Vars i → ℂ) : Vector n :=
  ⟨fun k => if h : k = i then 1 else v (ULift.up ⟨k,h⟩), by
    intro e
    simpa using congrFun e i⟩

lemma insert_continuous (i : Idx n) : Continuous (insertOne i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  by_cases h : k = i
  · simp only [dite_eq_left h]; exact continuous_const
  · simp only [dite_eq_right h]; exact continuous_apply _

lemma quotient_insert (i : Idx n) (v : Vars i → ℂ) :
    quotient C (insertOne i v) = (chart C i).toPoint v := by
  rw [quotient_chart C _ i (by simp [insertOne])]
  apply congrArg
  funext k
  simp [normalize,insertOne,k.down.property]

lemma covering (x : Points (P n)) : ∃ i v, (chart C i).toPoint v = x := by
  have h : underlying x ∈ ⨆ i, C.opens i := by rw [C.cover]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h
  exact ⟨i, ((chart C i).range x).mpr hi⟩

lemma continuous_quotient : Continuous (quotient C) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨i,hi⟩ := nonzero_coord z
  have hc (j : Idx n) : Continuous (fun w : Vector n => w.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  have hd : ContinuousAt (fun w : Vector n => normalize w i) z :=
    continuousAt_pi.mpr fun k => (hc k.down.val).continuousAt.div (hc i).continuousAt hi
  apply (continuousAt_congr (g := (chart C i).toPoint ∘ fun w => normalize w i) ?_).mpr
  · exact (chart C i).embedding.continuous.continuousAt.comp hd
  filter_upwards [(hc i).continuousAt.eventually_ne hi] with w hw
  exact quotient_chart C w i hw

lemma quotientMap : IsQuotientMap (quotient C) := by
  constructor
  · apply IsCoinducing.of_isOpen_preimage_iff_isOpen
    intro S
    refine ⟨fun h => ?_,fun h => h.preimage (continuous_quotient C)⟩
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨i,v,rfl⟩ := covering C x
    have ho := h.preimage (insert_continuous i)
    have he : insertOne i ⁻¹' (quotient C ⁻¹' S) = (chart C i).toPoint ⁻¹' S := by
      ext w
      simp only [Set.mem_preimage,quotient_insert]
    rw [he] at ho
    exact Filter.mem_of_superset (((chart C i).embedding.isOpenMap _ ho).mem_nhds ⟨v,hx,rfl⟩)
      (Set.image_preimage_subset _ _)
  · intro x
    obtain ⟨i,v,rfl⟩ := covering C x
    exact ⟨insertOne i v, quotient_insert C i v⟩

end Projective
open Projective

theorem projectiveComparison : Analytification.projectiveComparison := by
  intro n
  obtain ⟨C⟩ := standardCharts base n
  refine ⟨C, quotient C, quotientMap C, Projective.fiber C, fun z i =>
    ⟨(rep C z i).1,fun h k => ?_⟩⟩
  exact (rep C z i).2 (h (show (closedPoint ℂ : base) ∈ (⊤ : base.Opens) from trivial)) k

lemma compact_space (n : ℕ) : CompactSpace (Points (P n)) := by
  obtain ⟨C⟩ := standardCharts base n
  let S := Metric.sphere (0 : Idx n → ℂ) 1
  let i : S → Projective.Vector n := fun x => ⟨x.val, by
    have h : ‖x.val‖ = 1 := by simp
    intro e
    simp [e] at h⟩
  have hc : Continuous i := Continuous.subtype_mk continuous_subtype_val _
  apply Function.Surjective.compactSpace ((continuous_quotient C).comp hc)
  intro x
  obtain ⟨z,rfl⟩ := (quotientMap C).surjective x
  have hz := norm_ne_zero_iff.mpr z.property
  let c : ℂˣ := Units.mk0 (‖z.val‖ : ℂ)⁻¹ (inv_ne_zero (by exact_mod_cast hz))
  have h : (c : ℂ) • z.val ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul]
    change ‖(‖z.val‖ : ℂ)⁻¹‖ * ‖z.val‖ = 1
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hz]
  exact ⟨⟨_,h⟩, ((Projective.fiber C z (i ⟨_,h⟩)).mpr ⟨c,rfl⟩).symm⟩

theorem compactProjective : Analytification.compactProjective := by
  rintro X ⟨n,f,hf,he⟩
  let i : X ⟶ P n := Over.homMk f he
  have : IsClosedImmersion i.left := hf
  have := compact_space n
  exact (closed_embedding i).compactSpace

open Filter
namespace Analytic
variable (F : AnalyticFunctor) [Fact (good X)] [Fact (good Y)]

def represented (x : Points X) (h : Points X → ℂ) :=
  ∃ s ∈ (F.O X).sections x, ∀ᶠ y in 𝓝 x, (F.O X).ev y (s y) = h y

lemma represented_congr (x : Points X) {h k : Points X → ℂ} (he : h =ᶠ[𝓝 x] k) :
    represented F x h ↔ represented F x k := by
  unfold represented
  apply exists_congr
  intro s
  exact and_congr_right fun _ => ⟨fun hs => Filter.EventuallyEq.trans hs he, fun hs => Filter.EventuallyEq.trans hs he.symm⟩

lemma represented_pull (f : X ⟶ Y) (x : Points X)
    (hl : IsLocalHomeomorph (push f)) (hs : Function.Surjective (F.pull f x))
    (h : Points Y → ℂ) :
    represented F (push f x) h ↔ represented F x (h ∘ push f) := by
  constructor
  · rintro ⟨s,hs',he⟩
    refine ⟨_,F.sections_pull f x s hs',?_⟩
    rw [← hl.map_nhds_eq x, eventually_map] at he
    exact he.mono fun y hy => (F.eval_pull f y _).trans hy
  · rintro ⟨s,hs',he⟩
    obtain ⟨a,ha⟩ := hs (s x)
    obtain ⟨t,ht,htx⟩ := (F.O Y).realize _ a
    refine ⟨t,ht,?_⟩
    have hz := (F.O X).detect x _ ((F.O X).sections x |>.sub_mem
      (F.sections_pull f x t ht) hs') (by
        rw [Pi.sub_apply,htx,ha,sub_self])
    rw [← hl.map_nhds_eq x, eventually_map]
    filter_upwards [hz,he] with y hy hey
    rw [Pi.sub_apply,sub_eq_zero] at hy
    rw [← F.eval_pull f y,hy]
    exact hey

def adapted {n : ℕ} (e : OpenPartialHomeomorph (Points X) (Fin n → ℂ)) :=
  ∀ x ∈ e.source, ∀ h : Points X → ℂ,
    AnalyticAt ℂ (h ∘ e.symm) (e x) ↔ represented F x h

lemma adapted_cover (ha : affineSheaf F) (he : etaleComparison F)
    (X : Variety) (n : ℕ) [hX : Fact (good X)] (hs : SmoothOfRelativeDimension n X.hom)
    (x : Points X) :
    ∃ e : OpenPartialHomeomorph (Points X) (Fin n → ℂ), adapted F e ∧ x ∈ e.source := by
  obtain ⟨U,j,p,hU,hj,⟨u,rfl⟩,hp⟩ := (smoothCharts X n hX.out hs).2.2 x
  let : Fact (good U) := ⟨hU⟩
  obtain ⟨lj,bj⟩ := he j inferInstance
  obtain ⟨lp,bp⟩ := he p hp
  obtain ⟨J,hJ,ej⟩ := lj u
  obtain ⟨D,hD,ed⟩ := ((affineHomeomorph n).isLocalHomeomorph.comp lp) u
  let e := J.symm.trans D
  have eq (v : Points U) (hv : v ∈ J.source) :
      coords n (push p v) = e (push j v) := by
    change ((affineHomeomorph n) ∘ push p) v = D (J.symm (push j v))
    rw [ej,J.left_inv hv]
    exact congrFun ed v
  refine ⟨e,?_,?_⟩
  · intro y hy h
    have h1 : y ∈ J.target := hy.1
    let v := J.symm y
    have hv : v ∈ J.source := J.map_target h1
    have ey : push j v = y := (congrFun ej v).trans (J.right_inv h1)
    rw [← ey] at hy ⊢
    rw [← eq v hv, (ha n _).2, represented_pull F j v lj (bj v).surjective]
    change represented F (push p v) ((h ∘ e.symm) ∘ coords n) ↔ _
    rw [represented_pull F p v lp (bp v).surjective]
    apply represented_congr
    have hl := (continuousMaps j).continuousAt (x := v) |>.eventually (e.eventually_left_inverse hy)
    filter_upwards [J.open_source.eventually_mem hv,hl] with w hw ew
    simp only [Function.comp_apply,eq w hw,ew]
  · change push j u ∈ J.target ∧ J.symm (push j u) ∈ D.source
    rw [ej,J.left_inv hJ]
    exact ⟨J.map_source hJ,hD⟩

lemma atlas (ha : affineSheaf F) (he : etaleComparison F) : holomorphicAtlas F := by
  intro X n hX hs
  refine ⟨{e | adapted F e},adapted_cover F ha he X n hs,?_,fun e he => he⟩
  intro e he d hd x hx
  change adapted F e at he
  change adapted F d at hd
  apply AnalyticAt.pi (f := fun i y => d (e.symm y) i)
  intro i
  apply (he x hx.1 (fun z => d z i)).mpr
  apply (hd x hx.2 _).mp
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt (d x)).congr
    ((d.eventually_right_inverse' hx.2).mono fun y hy => (congrFun hy i).symm)
end Analytic

namespace Holomorphic
variable {n : ℕ}
abbrev E (n : ℕ) := Fin n → ℂ

/-- Analytic germs are a subring of ordinary germs. -/
def stalk (x : E n) : Subring (Germ (𝓝 x) ℂ) where
  carrier := {a | ∃ f : E n → ℂ, AnalyticAt ℂ f x ∧ a = Germ.ofFun f}
  zero_mem' := ⟨fun _ => 0, analyticAt_const,rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.add hg,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_,hf.neg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.mul hg,rfl⟩

def evaluation (x : E n) : Germ (𝓝 x) ℂ →+* ℂ where
  toFun a := a.liftOn (fun f => f x) (fun _ _ h => h.self_of_nhds)
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := Germ.inductionOn₂ a b fun _ _ => rfl
  map_mul' a b := Germ.inductionOn₂ a b fun _ _ => rfl

def ev (x : E n) : stalk x →+* ℂ := (evaluation x).comp (stalk x).subtype

lemma unit (x : E n) (a : stalk x) : IsUnit a ↔ ev x a ≠ 0 := by
  constructor
  · exact fun h => (h.map (ev x)).ne_zero
  · obtain ⟨a,f,hf,rfl⟩ := a
    intro h
    change f x ≠ 0 at h
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨Germ.ofFun f⁻¹,_,hf.inv h,rfl⟩,Subtype.ext ?_⟩
    change (Germ.ofFun (f * f⁻¹) : Germ (𝓝 x) ℂ) = Germ.ofFun (fun _ => 1)
    apply Germ.coe_eq.mpr
    exact (hf.continuousAt.eventually_ne h).mono fun y hy => mul_inv_cancel₀ hy

def sections (x : E n) : Subring (∀ y : E n, stalk y) where
  carrier := {s | ∃ f : E n → ℂ, ∀ᶠ y in 𝓝 x, (s y).val = Germ.ofFun f}
  zero_mem' := ⟨fun _ => 0,Eventually.of_forall fun _ => rfl⟩
  one_mem' := ⟨fun _ => 1,Eventually.of_forall fun _ => rfl⟩
  add_mem' := by
    rintro s t ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨f+g,?_⟩
    filter_upwards [hf,hg] with y hy hz
    exact congrArg₂ (· + ·) hy hz
  neg_mem' := by
    rintro s ⟨f,hf⟩
    exact ⟨-f,hf.mono fun _ hy => congrArg Neg.neg hy⟩
  mul_mem' := by
    rintro s t ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨f*g,?_⟩
    filter_upwards [hf,hg] with y hy hz
    exact congrArg₂ (· * ·) hy hz

lemma sections_iff (x : E n) (s : ∀ y : E n, stalk y) :
    s ∈ sections x ↔ ∀ᶠ y in 𝓝 x, (s y).val = Germ.ofFun (fun z => ev z (s z)) := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨f,hf⟩
  filter_upwards [hf,eventually_eventually_nhds.mpr hf] with y hy h
  rw [hy]
  apply Germ.coe_eq.mpr
  exact h.mono fun z hz => congrArg (evaluation z) hz.symm

lemma realize (x : E n) (f : E n → ℂ) (h : AnalyticAt ℂ f x) :
    ∃ s ∈ sections x, ∀ᶠ y in 𝓝 x, (s y).val = Germ.ofFun f := by
  classical
  let s (y : E n) : stalk y :=
    if hy : AnalyticAt ℂ f y then ⟨Germ.ofFun f, f, hy, rfl⟩ else 0
  have he : ∀ᶠ y in 𝓝 x, (s y).val = Germ.ofFun f := by
    filter_upwards [h.eventually_analyticAt] with y hy
    simp [s,hy]
  exact ⟨s,⟨f,he⟩,he⟩

lemma detection (x : E n) (s : ∀ y : E n, stalk y) (hs : s ∈ sections x) :
    s x = 0 ↔ ∀ᶠ y in 𝓝 x, ev y (s y) = 0 := by
  have h := ((sections_iff x s).mp hs).self_of_nhds
  rw [Subtype.ext_iff,h]
  exact Germ.coe_eq (g := fun _ => 0)

lemma analytic_iff (x : E n) (f : E n → ℂ) :
    AnalyticAt ℂ f x ↔ ∃ s ∈ sections x, ∀ᶠ y in 𝓝 x, ev y (s y) = f y := by
  constructor
  · intro h
    obtain ⟨s,hs,he⟩ := realize x f h
    exact ⟨s,hs,he.mono fun y hy => congrArg (evaluation y) hy⟩
  · rintro ⟨s,hs,he⟩
    obtain ⟨g,hg,eg⟩ := (s x).property
    have h := ((sections_iff x s).mp hs).self_of_nhds
    exact hg.congr ((Germ.coe_eq.mp (eg.symm.trans h)).trans he)

abbrev point (n : ℕ) := (affineHomeomorph n).symm
abbrev R (n : ℕ) := Γ((A n).left,⊤)
def function (s : R n) (z : E n) := value (X := A n) s (point n z)

set_option backward.isDefEq.respectTransparency false in
lemma analytic_function (s : R n) (z : E n) : AnalyticAt ℂ (function s) z := by
  unfold function
  obtain ⟨p,rfl⟩ := affine_polynomial (n := Fin n) s
  induction p using MvPolynomial.induction_on with
  | C a =>
    have eq (x : Points (A n)) :
        value (X := A n) ((A n).hom.appTop a) x =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (origin.hom.appTop a) :=
      congrArg (fun g : origin.left ⟶ base =>
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (g.appTop a)) (Over.w (x : origin ⟶ A n))
    simp only [MvPolynomial.eval₂Hom_C]
    exact (analyticAt_const (v := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (origin.hom.appTop a))).congr
      (Eventually.of_forall fun w => (eq (point n w)).symm)
  | add p q hp hq =>
    simp only [value,map_add] at *
    exact hp.add hq
  | mul_X p i hp =>
    have hi : function (n := n) (AffineSpace.coord base i) = fun w => w i :=
      funext fun w => congrFun ((affineHomeomorph n).apply_symm_apply w) i
    have h : AnalyticAt ℂ (function (n := n) (AffineSpace.coord base i)) z := by
      rw [hi]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _
    simp only [value,map_mul,MvPolynomial.eval₂Hom_X'] at *
    unfold function value at h
    exact hp.mul h

def polynomials (x : Points (A n)) : R n →+* stalk (coords n x) where
  toFun s := ⟨Germ.ofFun (function s),_,analytic_function s _,rfl⟩
  map_one' := Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun z => by
    change function (n := n) 1 z = 1
    simp [function,value]))
  map_zero' := Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun z => by
    change function (n := n) 0 z = 0
    simp [function,value]))
  map_add' s t := Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun z => by
    change function (s+t) z = function s z + function t z
    simp [function,value]))
  map_mul' s t := Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun z => by
    change function (s*t) z = function s z * function t z
    simp [function,value]))

lemma poly_value (x : Points (A n)) (s : R n) :
    ev _ (polynomials x s) = value (X := A n) s x := by
  change value (X := A n) s (point n (affineHomeomorph n x)) = _
  exact congrArg (value (X := A n) s) ((affineHomeomorph n).symm_apply_apply x)

lemma poly_unit (x : Points (A n)) (s : R n) :
    IsUnit (polynomials x s) ↔ IsUnit ((A n).left.presheaf.germ ⊤ (underlying x) trivial s) := by
  rw [unit,poly_value,← mem_basic,Scheme.mem_basicOpen_top]

local instance affine (n : ℕ) : IsAffine (A n).left :=
  inferInstanceAs (IsAffine (AffineSpace (Fin n) base))

abbrev prime (x : Points (A n)) :=
  (isAffineOpen_top (A n).left).primeIdealOf ⟨underlying x,trivial⟩
abbrev denominators (x : Points (A n)) := (prime x).asIdeal.primeCompl

lemma poly_units (x : Points (A n)) (s : denominators x) :
    IsUnit (polynomials x s.val) := by
  rw [poly_unit]
  have h : s.val ∉ (prime x).asIdeal := s.property
  unfold prime at h
  rw [IsAffineOpen.primeIdealOf_eq_map_closedPoint] at h
  exact notMem_maximalIdeal.mp h

def reg (x : Points (A n)) : AlgStalk x →+* stalk (coords n x) := by
  let := (A n).left.presheaf.algebra_section_stalk
    (⟨underlying x,trivial⟩ : (⊤ : (A n).left.Opens))
  have := (isAffineOpen_top (A n).left).isLocalization_stalk ⟨underlying x,trivial⟩
  exact IsLocalization.lift (S := AlgStalk x) (M := denominators x) (poly_units x)

abbrev germ (x : Points (A n)) := (A n).left.presheaf.germ ⊤ (underlying x) trivial

lemma reg_germ (x : Points (A n)) (s : R n) : reg x (germ x s) = polynomials x s := by
  let := (A n).left.presheaf.algebra_section_stalk
    (⟨underlying x,trivial⟩ : (⊤ : (A n).left.Opens))
  have := (isAffineOpen_top (A n).left).isLocalization_stalk ⟨underlying x,trivial⟩
  exact IsLocalization.lift_eq (S := AlgStalk x) (M := denominators x) (poly_units x) s

lemma fraction (x : Points (A n)) (a : AlgStalk x) :
    ∃ s t : R n, IsUnit (germ x t) ∧ a * germ x t = germ x s := by
  let := (A n).left.presheaf.algebra_section_stalk
    (⟨underlying x,trivial⟩ : (⊤ : (A n).left.Opens))
  have := (isAffineOpen_top (A n).left).isLocalization_stalk ⟨underlying x,trivial⟩
  obtain ⟨⟨s,t⟩,hst⟩ := IsLocalization.surj (denominators x) a
  exact ⟨s,t.val,(poly_unit x _).mp (poly_units x t),hst⟩

lemma local_reg (x : Points (A n)) : IsLocalHom (reg x) := by
  constructor
  intro a ha
  obtain ⟨s,t,ht,e⟩ := fraction x a
  have h : IsUnit (germ x s) := by
    rw [← poly_unit,← reg_germ,← e,map_mul]
    exact ha.mul (ht.map _)
  rw [← e] at h
  exact isUnit_of_mul_isUnit_left h

lemma underlying_continuous (X : Variety) : Continuous (underlying (X := X)) := by
  apply continuous_def.mpr
  intro S hS
  let O : X.left.Opens := ⟨S,hS⟩
  let V : Variety := Over.mk (O.ι ≫ X.hom)
  let j : V ⟶ X := Over.homMk O.ι rfl
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion O.ι)
  have e : underlying (X := X) ⁻¹' S = Set.range (push j) := by
    ext y
    rw [mem_range]
    change underlying y ∈ O ↔ underlying y ∈ O.ι.opensRange
    rw [Scheme.Opens.opensRange_ι]
  rw [e]
  exact (openMaps j hj).isOpen_range

lemma local_fraction (x : Points (A n)) (U : (A n).left.Opens)
    (hx : underlying x ∈ U) (s : Γ((A n).left,U)) :
    ∃ a b : R n, IsUnit (germ x b) ∧
      ∀ᶠ y in 𝓝 x, ∃ hy : underlying y ∈ U,
        (A n).left.presheaf.germ U (underlying y) hy s * germ y b = germ y a := by
  let L := (A n).left.presheaf
  obtain ⟨a,b,hb,eq⟩ := fraction x (L.germ U _ hx s)
  let i : U ⟶ ⊤ := homOfLE le_top
  have e : L.germ U (underlying x) hx (s * L.map i.op b) =
      L.germ ⊤ _ trivial a := by
    rw [map_mul,L.germ_res_apply]
    exact eq
  obtain ⟨W,hw,j,k,h⟩ := L.germ_eq (V := ⊤) _ hx trivial _ _ e
  refine ⟨a,b,hb,?_⟩
  filter_upwards [(underlying_continuous (A n)).continuousAt
    (W.isOpen.mem_nhds hw)] with y hy
  refine ⟨j.le hy,?_⟩
  have he := congrArg (fun v => L.germ W (underlying y) hy v) h
  dsimp only at he
  rw [L.germ_res_apply,L.germ_res_apply,map_mul,L.germ_res_apply] at he
  exact he

abbrev Family (n : ℕ) := ∀ y : Points (A n), stalk (coords n y)

def families (x : Points (A n)) : Subring (Family n) where
  carrier := {s | ∃ f : E n → ℂ, ∀ᶠ y in 𝓝 x, (s y).val = Germ.ofFun f}
  zero_mem' := ⟨fun _ => 0,Eventually.of_forall fun _ => rfl⟩
  one_mem' := ⟨fun _ => 1,Eventually.of_forall fun _ => rfl⟩
  add_mem' := by
    rintro s t ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨f+g,?_⟩
    filter_upwards [hf,hg] with y hy hz
    exact congrArg₂ (· + ·) hy hz
  neg_mem' := by
    rintro s ⟨f,hf⟩
    exact ⟨-f,hf.mono fun _ hy => congrArg Neg.neg hy⟩
  mul_mem' := by
    rintro s t ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨f*g,?_⟩
    filter_upwards [hf,hg] with y hy hz
    exact congrArg₂ (· * ·) hy hz

lemma coords_eventually (x : Points (A n)) (p : E n → Prop) :
    (∀ᶠ z in 𝓝 (coords n x), p z) ↔ ∀ᶠ y in 𝓝 x, p (coords n y) := by
  have e : map (coords n) (𝓝 x) = 𝓝 (coords n x) := (affineHomeomorph n).map_nhds_eq x
  rw [← e,eventually_map]

lemma family_realize (x : Points (A n)) (f : E n → ℂ) (h : AnalyticAt ℂ f (coords n x)) :
    ∃ s ∈ families x, ∀ᶠ y in 𝓝 x, (s y).val = Germ.ofFun f := by
  obtain ⟨t,_,ht⟩ := realize _ f h
  have he := (coords_eventually x _).mp ht
  exact ⟨fun y => t (coords n y),⟨f,he⟩,he⟩

lemma regular (x : Points (A n)) (U : (A n).left.Opens)
    (hx : underlying x ∈ U) (s : Γ((A n).left,U)) :
    ∃ t ∈ families x, ∀ᶠ y in 𝓝 x, ∃ hy : underlying y ∈ U,
      t y = reg y ((A n).left.presheaf.germ U _ hy s) := by
  obtain ⟨a,b,hb,he⟩ := local_fraction x U hx s
  have hn : function b (coords n x) ≠ 0 :=
    (unit _ _).mp ((poly_unit x b).mpr hb)
  obtain ⟨t,ht,et⟩ := family_realize x (function a / function b)
    ((analytic_function a _).div (analytic_function b _) hn)
  refine ⟨t,ht,?_⟩
  filter_upwards [he,et,(coords_eventually x _).mp
    ((analytic_function b _).continuousAt.eventually_ne hn)] with y hy ey hn'
  obtain ⟨hu,eu⟩ := hy
  refine ⟨hu,?_⟩
  apply ((unit _ (polynomials y b)).mpr hn').mul_left_inj.mp
  rw [← reg_germ,← map_mul,eu,reg_germ,reg_germ]
  apply Subtype.ext
  change (t y).val * Germ.ofFun (function b) = Germ.ofFun (function a)
  rw [ey]
  apply Germ.coe_eq.mpr
  exact ((analytic_function b _).continuousAt.eventually_ne hn').mono fun z hz =>
    div_mul_cancel₀ _ hz

def affineGerms (n : ℕ) : Germs (A n) where
  ring x := CommRingCat.of (stalk (coords n x))
  ev x := ev _
  unit x := unit _
  reg := reg
  localReg := local_reg
  sections := families
  congr := by
    rintro x a b ⟨f,hf⟩ he
    refine ⟨f,?_⟩
    filter_upwards [hf,he] with y hy ey
    rwa [← ey]
  locality := by
    rintro x s ⟨f,hf⟩
    exact (eventually_eventually_nhds.mpr hf).mono fun _ h => ⟨f,h⟩
  realize := by
    intro x a
    obtain ⟨f,hf,he⟩ := (show stalk (coords n x) from a).property
    obtain ⟨s,hs,es⟩ := family_realize x f hf
    exact ⟨s,hs,Subtype.ext (es.self_of_nhds.trans he.symm)⟩
  detect := by
    rintro x s ⟨f,hf⟩ h
    have h0 : ∀ᶠ w in 𝓝 (coords n x), f w = 0 := by
      apply (Germ.coe_eq (f := f) (g := fun _ => 0)).mp
      exact hf.self_of_nhds.symm.trans (congrArg Subtype.val h)
    filter_upwards [hf,(coords_eventually x _).mp (eventually_eventually_nhds.mpr h0)] with y hy hz
    exact Subtype.ext (hy.trans (Germ.coe_eq.mpr hz))
  regular := regular
  evaluates x s := by
    change ev _ (reg x (germ x s)) = _
    rw [reg_germ,poly_value]

lemma affine_comparison (n : ℕ) (x : Points (A n)) :
    let O := affineGerms n
    (∀ s ∈ O.sections x, s x = 0 ↔ ∀ᶠ y in 𝓝 x, O.ev y (s y) = 0) ∧
    ∀ h : E n → ℂ, AnalyticAt ℂ h (coords n x) ↔
      ∃ s ∈ O.sections x, ∀ᶠ y in 𝓝 x, O.ev y (s y) = h (coords n y) := by
  constructor
  · intro s hs
    refine ⟨fun h => ((affineGerms n).detect x s hs h).mono (fun y hy => ?_),?_⟩
    · rw [hy,map_zero]
    · intro he
      obtain ⟨f,hf⟩ := (show s ∈ families x from hs)
      refine Subtype.ext (hf.self_of_nhds.trans ?_)
      apply (Germ.coe_eq (f := f) (g := fun _ => 0)).mpr
      apply (coords_eventually x (fun z => f z = 0)).mpr
      filter_upwards [hf,he] with y hy ey
      exact (congrArg (evaluation _) hy.symm).trans ey
  · intro h
    constructor
    · intro hh
      obtain ⟨s,hs,e⟩ := family_realize x h hh
      exact ⟨s,hs,e.mono fun y hy => congrArg (evaluation _) hy⟩
    · rintro ⟨s,hs,he⟩
      obtain ⟨f,hf⟩ := (show s ∈ families x from hs)
      obtain ⟨g,hg,eg⟩ := (show stalk (coords n x) from s x).property
      apply (hg.congr (Germ.coe_eq.mp (eg.symm.trans hf.self_of_nhds))).congr
      apply (coords_eventually x (fun z => f z = h z)).mpr
      filter_upwards [hf,he] with y hy ey
      exact (congrArg (evaluation _) hy.symm).trans ey
end Holomorphic

namespace ClosedModel
variable (O : Germs Y) (i : X ⟶ Y) (x : Points X)

abbrev algebraic : AlgStalk (push i x) →+* AlgStalk x := (i.left.stalkMap (underlying x)).hom
def equations := Ideal.map (O.reg (push i x)) (RingHom.ker (algebraic i x))
abbrev ring := (O.ring (push i x)) ⧸ equations O i x
abbrev project := Ideal.Quotient.mk (equations O i x)

lemma eval_zero : equations O i x ≤ RingHom.ker (O.ev (push i x)) := by
  rw [equations, Ideal.map_le_iff_le_comap]
  intro a ha
  change O.ev _ (O.reg _ a) = 0
  by_contra hn
  have := O.localReg (push i x)
  have h := (isUnit_map_iff (O.reg (push i x)) a).mp ((O.unit _ _).mpr hn)
  have hu := h.map (algebraic i x)
  exact hu.ne_zero ha

def ev := Ideal.Quotient.lift _ (O.ev (push i x)) (eval_zero O i x)

lemma unit (b : ring O i x) : IsUnit b ↔ ev O i x b ≠ 0 := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨fun h => (h.map (ev O i x)).ne_zero,
    fun h => ((O.unit _ a).mpr h).map (project O i x)⟩

variable [IsClosedImmersion i.left]

def reg : AlgStalk x →+* ring O i x :=
  RingHom.liftOfSurjective (algebraic i x) (i.left.stalkMap_surjective _)
    ⟨(project O i x).comp (O.reg _),fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem _ ha)⟩

lemma reg_apply (a : AlgStalk (push i x)) :
    reg O i x (algebraic i x a) = project O i x (O.reg _ a) :=
  RingHom.liftOfSurjective_comp_apply (algebraic i x) _ _ a

lemma local_reg : IsLocalHom (reg O i x) := by
  constructor
  intro a ha
  obtain ⟨b,rfl⟩ := (show Function.Surjective (algebraic i x) from i.left.stalkMap_surjective (underlying x)) a
  change IsUnit (reg O i x (algebraic i x b)) at ha
  rw [reg_apply,unit] at ha
  have := O.localReg (push i x)
  exact ((isUnit_map_iff (O.reg (push i x)) b).mp ((O.unit _ _).mpr ha)).map (algebraic i x)

lemma germ_equal (U V : X.left.Opens) (hu : underlying x ∈ U) (hv : underlying x ∈ V)
    (s : Γ(X.left,U)) (t : Γ(X.left,V))
    (h : X.left.presheaf.germ U _ hu s = X.left.presheaf.germ V _ hv t) :
    ∀ᶠ y in 𝓝 x, ∃ (hy : underlying y ∈ U) (hz : underlying y ∈ V),
      X.left.presheaf.germ U _ hy s = X.left.presheaf.germ V _ hz t := by
  obtain ⟨W,hw,j,k,e⟩ := X.left.presheaf.germ_eq _ hu hv _ _ h
  filter_upwards [(Holomorphic.underlying_continuous X).continuousAt
    (W.isOpen.mem_nhds hw)] with y hy
  refine ⟨j.le hy,k.le hy,?_⟩
  have he := congrArg (fun v => X.left.presheaf.germ W (underlying y) hy v) e
  dsimp only at he
  rw [X.left.presheaf.germ_res_apply,X.left.presheaf.germ_res_apply] at he
  exact he


def vanishing : Ideal (O.ring (push i x)) where
  carrier := {a | ∃ t ∈ O.sections (push i x), t (push i x) = a ∧
    ∀ᶠ y in 𝓝 x, project O i y (t (push i y)) = 0}
  zero_mem' := ⟨0,zero_mem _,rfl,Eventually.of_forall fun y => map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,rfl,e⟩ ⟨t,ht,rfl,d⟩
    refine ⟨s+t,add_mem hs ht,rfl,?_⟩
    filter_upwards [e,d] with y he hd
    rw [Pi.add_apply,map_add,he,hd,zero_add]
  smul_mem' := by
    rintro c _ ⟨s,hs,rfl,e⟩
    obtain ⟨t,ht,rfl⟩ := O.realize (push i x) c
    refine ⟨t*s,mul_mem ht hs,rfl,?_⟩
    filter_upwards [e] with y he
    rw [Pi.mul_apply,map_mul,he,mul_zero]

lemma reg_section (a : AlgStalk (push i x)) (U : X.left.Opens)
    (hx : underlying x ∈ U) (s : Γ(X.left,U))
    (ha : algebraic i x a = X.left.presheaf.germ U (underlying x) hx s) :
    ∃ t ∈ O.sections (push i x), t (push i x) = O.reg _ a ∧
      ∀ᶠ y in 𝓝 x, ∃ hy : underlying y ∈ U,
        project O i y (t (push i y)) = reg O i y (X.left.presheaf.germ U _ hy s) := by
  obtain ⟨V,hv,b,rfl⟩ := Y.left.presheaf.exists_germ_eq (x := underlying (push i x)) a
  obtain ⟨t,ht,et⟩ := O.regular (push i x) V hv b
  refine ⟨t,ht,et.self_of_nhds.choose_spec,?_⟩
  have e (y : Points X) (h : underlying y ∈ i.left ⁻¹ᵁ V) :
      algebraic i y (Y.left.presheaf.germ V _ h b) =
      X.left.presheaf.germ (i.left ⁻¹ᵁ V) _ h (i.left.app V b) :=
    i.left.germ_stalkMap_apply V (underlying y) h b
  have he := germ_equal x (i.left ⁻¹ᵁ V) U hv hx (i.left.app V b) s ((e x hv).symm.trans ha)
  filter_upwards [he,(continuousMaps i).continuousAt.eventually et] with y hy ey
  obtain ⟨h,h',eq⟩ := hy
  obtain ⟨_,ey⟩ := ey
  refine ⟨h',?_⟩
  rw [ey,← eq,← e y h]
  exact (reg_apply O i y _).symm

lemma vanish : equations O i x ≤ vanishing O i x := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  have he : algebraic i x a = X.left.presheaf.germ ⊤ (underlying x) trivial 0 := by
    rw [map_zero]; exact ha
  obtain ⟨t,ht,et,h⟩ := reg_section O i x a ⊤ trivial 0 he
  refine ⟨t,ht,et,?_⟩
  filter_upwards [h] with y hy
  rw [hy.choose_spec,map_zero,map_zero]

def sections : Subring (∀ y, ring O i y) where
  carrier := {s | ∃ t ∈ O.sections (push i x),
    ∀ᶠ y in 𝓝 x, s y = project O i y (t (push i y))}
  zero_mem' := ⟨0,zero_mem _,Eventually.of_forall fun y => (map_zero _).symm⟩
  one_mem' := ⟨1,one_mem _,Eventually.of_forall fun y => (map_one _).symm⟩
  add_mem' := by
    rintro s t ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    refine ⟨a+b,add_mem ha hb,?_⟩
    filter_upwards [ea,eb] with y hy hz
    rw [Pi.add_apply,Pi.add_apply,map_add,hy,hz]
  mul_mem' := by
    rintro s t ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    refine ⟨a*b,mul_mem ha hb,?_⟩
    filter_upwards [ea,eb] with y hy hz
    rw [Pi.mul_apply,Pi.mul_apply,map_mul,hy,hz]
  neg_mem' := by
    rintro s ⟨a,ha,ea⟩
    refine ⟨-a,neg_mem ha,?_⟩
    filter_upwards [ea] with y hy
    rw [Pi.neg_apply,Pi.neg_apply,map_neg,hy]

lemma detect (s : ∀ y, ring O i y) (hs : s ∈ sections O i x) (h : s x = 0) :
    ∀ᶠ y in 𝓝 x, s y = 0 := by
  obtain ⟨t,ht,e⟩ := hs
  have hz : t (push i x) ∈ equations O i x :=
    Ideal.Quotient.eq_zero_iff_mem.mp (e.self_of_nhds.symm.trans h)
  obtain ⟨u,hu,eu,he⟩ := vanish O i x hz
  have heq := O.detect (push i x) (u-t) (sub_mem hu ht) (by rw [Pi.sub_apply,eu,sub_self])
  filter_upwards [he,e,(continuousMaps i).continuousAt.eventually heq] with y hy ey eq
  rw [Pi.sub_apply,sub_eq_zero] at eq
  rw [ey,← eq,hy]

def model [IsAffine Y.left] : Germs X where
  ring x := CommRingCat.of (ring O i x)
  ev := ev O i
  unit := unit O i
  reg x := reg O i x
  localReg x := local_reg O i x
  sections := sections O i
  congr := by
    rintro x a b ⟨t,ht,e⟩ h
    refine ⟨t,ht,?_⟩
    filter_upwards [e,h] with y hy ey
    exact ey.symm.trans hy
  locality := by
    rintro x s ⟨t,ht,e⟩
    filter_upwards [(continuousMaps i).continuousAt.eventually (O.locality _ t ht),
      eventually_eventually_nhds.mpr e] with y hy ey
    exact ⟨t,hy,ey⟩
  realize := by
    intro x a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective (show ring O i x from a)
    obtain ⟨t,ht,rfl⟩ := O.realize _ b
    exact ⟨fun y => project O i y (t (push i y)),⟨t,ht,Eventually.of_forall fun _ => rfl⟩,rfl⟩
  detect x := detect O i x
  regular := by
    intro x U hx s
    obtain ⟨a,ha⟩ := i.left.stalkMap_surjective (underlying x)
      (X.left.presheaf.germ U (underlying x) hx s)
    obtain ⟨t,ht,_,e⟩ := reg_section O i x a U hx s ha
    exact ⟨fun y => project O i y (t (push i y)),⟨t,ht,Eventually.of_forall fun _ => rfl⟩,e⟩
  evaluates := by
    intro x s
    obtain ⟨t,rfl⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine i.left).2 s
    have he : X.left.presheaf.germ ⊤ (underlying x) trivial (i.left.appTop t) =
        algebraic i x (Y.left.presheaf.germ ⊤ (underlying (push i x)) trivial t) :=
      (i.left.germ_stalkMap_apply ⊤ (underlying x) trivial t).symm
    change ev O i x (reg O i x _) = _
    rw [he,reg_apply]
    exact O.evaluates (push i x) t

omit [IsClosedImmersion i.left] in
lemma quotient_kernel : RingHom.ker (project O i x) = equations O i x :=
  Ideal.mk_ker

end ClosedModel

namespace Holomorphic
variable {m n l : ℕ}

def coordinatesMap (f : A n ⟶ A m) (w : E n) := coords m (push f (point n w))

lemma coordinatesMap_apply (f : A n ⟶ A m) (x : Points (A n)) :
    coordinatesMap f (coords n x) = coords m (push f x) := by
  have e : point n (coords n x) = x := (affineHomeomorph n).symm_apply_apply x
  unfold coordinatesMap
  rw [e]

lemma analytic_map (f : A n ⟶ A m) (w : E n) : AnalyticAt ℂ (coordinatesMap f) w := by
  apply AnalyticAt.pi (f := fun k => function (n := n) (f.left.appTop (AffineSpace.coord base k)))
  exact fun k => analytic_function _ _

lemma map_tendsto (f : A n ⟶ A m) (x : Points (A n)) :
    Tendsto (coordinatesMap f) (𝓝 (coords n x)) (𝓝 (coords m (push f x))) := by
  rw [← coordinatesMap_apply]
  exact (analytic_map f _).continuousAt

def pull (f : A n ⟶ A m) (x : Points (A n)) :
    stalk (coords m (push f x)) →+* stalk (coords n x) where
  toFun a := ⟨a.val.compTendsto _ (map_tendsto f x), by
    obtain ⟨g,hg,he⟩ := a.property
    rw [he]
    rw [← coordinatesMap_apply] at hg
    exact ⟨_,hg.comp (analytic_map f _),rfl⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    rintro ⟨_,g,hg,rfl⟩ ⟨_,k,hk,rfl⟩
    rfl
  map_mul' := by
    rintro ⟨_,g,hg,rfl⟩ ⟨_,k,hk,rfl⟩
    rfl

lemma pull_val (f : A n ⟶ A m) (x : Points (A n)) (a) (g : E m → ℂ)
    (he : (a : stalk (coords m (push f x))).val = Germ.ofFun g) :
    (pull f x a).val = Germ.ofFun (g ∘ coordinatesMap f) := by
  change a.val.compTendsto _ (map_tendsto f x) = _
  rw [he]; rfl

lemma eval_pull (f : A n ⟶ A m) (x : Points (A n)) (a) :
    ev _ (pull f x a) = ev _ a := by
  obtain ⟨_,g,_,rfl⟩ := a
  exact congrArg g (coordinatesMap_apply f x)

lemma pull_sections (f : A n ⟶ A m) (x : Points (A n)) (s : Family m)
    (hs : s ∈ families (push f x)) :
    (fun y => pull f y (s (push f y))) ∈ families x := by
  obtain ⟨g,hg⟩ := hs
  exact ⟨g ∘ coordinatesMap f, ((continuousMaps f).continuousAt.eventually hg).mono
    fun y hy => pull_val f y _ g hy⟩

lemma pull_polynomial (f : A n ⟶ A m) (x : Points (A n)) (s : R m) :
    pull f x (polynomials (push f x) s) = polynomials x (f.left.appTop s) := by
  apply Subtype.ext
  rw [pull_val _ _ _ (function s) rfl]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro z
  exact congrArg (value (X := A m) s) ((affineHomeomorph m).symm_apply_apply (push f (point n z)))

lemma pull_reg (f : A n ⟶ A m) (x : Points (A n)) (a : AlgStalk (push f x)) :
    pull f x (reg (push f x) a) = reg x (ClosedModel.algebraic f x a) := by
  have e (s : R m) :
      pull f x (reg (push f x) (germ (push f x) s)) =
        reg x (ClosedModel.algebraic f x (germ (push f x) s)) := by
    rw [reg_germ,pull_polynomial,← reg_germ]
    exact congrArg (reg x) (f.left.germ_stalkMap_apply ⊤ (underlying x) trivial s).symm
  obtain ⟨s,t,ht,he⟩ := fraction (push f x) a
  apply ((ht.map (reg (push f x))).map (pull f x)).mul_left_inj.mp
  rw [← map_mul,← map_mul,he,e,e,← map_mul,← map_mul,he]

lemma pull_comp (f : A n ⟶ A m) (g : A m ⟶ A l) (x : Points (A n)) (a) :
    pull (f ≫ g) x a = pull f x (pull g (push f x) a) := by
  obtain ⟨_,k,_,rfl⟩ := a
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro z
  change k (coords l (push (f ≫ g) (point n z))) = k (coordinatesMap g (coordinatesMap f z))
  exact congrArg k ((congrArg (coords l) (push_comp f g (point n z))).trans
    (coordinatesMap_apply g (push f (point n z))).symm)

lemma pull_id (x : Points (A n)) (a : stalk (coords n x)) : pull (𝟙 (A n)) x a = a := by
  obtain ⟨_,k,_,rfl⟩ := a
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro z
  change k (coords n (push (𝟙 (A n)) (point n z))) = k z
  have e : push (𝟙 (A n)) (point n z) = point n z := Category.comp_id (point n z : origin ⟶ A n)
  rw [e]
  exact congrArg k ((affineHomeomorph n).apply_symm_apply z)

end Holomorphic

namespace Holomorphic
variable {m n : ℕ}

lemma analytic_inverse {g : E n → E m} {z : E n} (hg : AnalyticAt ℂ g z)
    (d : E n ≃L[ℂ] E m) (hd : fderiv ℂ g z = d) :
    ∃ e : OpenPartialHomeomorph (E n) (E m), z ∈ e.source ∧
      g = e ∧ AnalyticAt ℂ e.symm (g z) := by
  have h := hg.hasStrictFDerivAt
  rw [hd] at h
  let e := h.toOpenPartialHomeomorph g
  have he : z ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  exact ⟨e,he,rfl,e.analyticAt_symm' he hg hd⟩

lemma pull_bijective (f : A n ⟶ A m) (x : Points (A n))
    (d : E n ≃L[ℂ] E m) (hd : fderiv ℂ (coordinatesMap f) (coords n x) = d) :
    Function.Bijective (pull f x) := by
  obtain ⟨e,hx,he,hi⟩ := analytic_inverse (analytic_map f _) d hd
  have hz : coords m (push f x) = e (coords n x) :=
    (coordinatesMap_apply f x).symm.trans (congrFun he _)
  constructor
  · rintro ⟨_,a,ha,rfl⟩ ⟨_,b,hb,rfl⟩ h
    have hh : a ∘ coordinatesMap f =ᶠ[𝓝 (coords n x)] b ∘ coordinatesMap f :=
      Germ.coe_eq.mp (congrArg Subtype.val h)
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    rw [hz, ← e.map_nhds_eq hx]
    rw [he] at hh
    exact hh
  · rintro ⟨_,b,hb,rfl⟩
    rw [he] at hi
    have ha : AnalyticAt ℂ (b ∘ e.symm) (coords m (push f x)) := by
      rw [hz]
      apply AnalyticAt.comp _ hi
      rwa [e.left_inv hx]
    refine ⟨⟨Germ.ofFun (b ∘ e.symm),_,ha,rfl⟩,Subtype.ext ?_⟩
    apply (Germ.coe_eq (f := (b ∘ e.symm) ∘ coordinatesMap f) (g := b)).mpr
    rw [he]
    exact (e.eventually_left_inverse hx).mono fun y hy => congrArg b hy

lemma local_iso (f : A n ⟶ A m)
    (h : ∀ z, ∃ d : E n ≃L[ℂ] E m, fderiv ℂ (coordinatesMap f) z = d) :
    IsLocalHomeomorph (push f) ∧ ∀ x, Function.Bijective (pull f x) := by
  have hc : IsLocalHomeomorph (coordinatesMap f) := by
    intro z
    obtain ⟨d,hd⟩ := h z
    obtain ⟨e,hz,he,_⟩ := analytic_inverse (analytic_map f z) d hd
    exact ⟨e,hz,he⟩
  constructor
  · have e : push f = (affineHomeomorph m).symm ∘ coordinatesMap f ∘ (affineHomeomorph n) := by
      funext x
      exact ((affineHomeomorph m).symm_apply_apply (push f x)).symm.trans
        (congrArg (affineHomeomorph m).symm (coordinatesMap_apply f x).symm)
    rw [e]
    exact (affineHomeomorph m).symm.isLocalHomeomorph.comp
      (hc.comp (affineHomeomorph n).isLocalHomeomorph)
  · intro x
    obtain ⟨d,hd⟩ := h (coords n x)
    exact pull_bijective f x d hd
end Holomorphic
end GeoVolumeTwo.ComplexPoints
open Filter Topology
noncomputable section

namespace GeoVolumeTwo.ComplexPoints.DividedDifference
open scoped NNReal ENNReal
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {n : ℕ}

/-- Switch one argument at a time from the second tuple to the first. -/
def select (i : Fin (n+1)) (j : Fin n) : (B × B) →L[ℂ] B :=
  if i.succAbove j < i then ContinuousLinearMap.fst ℂ B B else ContinuousLinearMap.snd ℂ B B

def term (p : FormalMultilinearSeries ℂ B ℂ) (i : Fin (n+1)) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => B × B) (B →L[ℂ] ℂ) :=
  ((p (n+1)).curryMid i).flipMultilinear.compContinuousLinearMap (select i)

def series (p : FormalMultilinearSeries ℂ B ℂ) :
    FormalMultilinearSeries ℂ (B × B) (B →L[ℂ] ℂ) := fun n => ∑ i : Fin (n+1), term p i

lemma bound (p : FormalMultilinearSeries ℂ B ℂ) (i : Fin (n+1)) :
    ‖term p i‖ ≤ ‖p (n+1)‖ := by
  have h (j : Fin n) : ‖select (B := B) i j‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    unfold select
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ j, ‖select (B := B) i j‖ ≤ 1 := by
    generalize (Finset.univ : Finset (Fin n)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans (h a)
  refine (mul_le_of_le_one_right (norm_nonneg _) hp).trans ?_
  rw [← ContinuousMultilinearMap.norm_curryMid i (p (n+1))]
  apply MultilinearMap.mkContinuous_norm_le
  positivity

lemma radius_pos (p : FormalMultilinearSeries ℂ B ℂ) (hp : 0 < p.radius) :
    0 < (series p).radius := by
  rw [← p.radius_shift] at hp
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  obtain ⟨C,_,hC⟩ := p.shift.norm_mul_pow_le_of_lt_radius hr'
  have h : 0 < r := by exact_mod_cast hr
  refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < ↑(r / 2) by positivity)
    ((series p).le_radius_of_bound C fun k => ?_)
  have hk : ‖series p k‖ ≤ 2 ^ k * ‖p (k+1)‖ := by
    refine (norm_sum_le (Finset.univ : Finset (Fin (k+1))) (term p)).trans ((Finset.sum_le_sum (fun i _ => bound p i)).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k+1 ≤ 2^k from Nat.lt_two_pow_self))
      (norm_nonneg _)
  have he : ‖p.shift k‖ = ‖p (k+1)‖ := ContinuousMultilinearMap.curryRight_norm _
  refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
  rw [NNReal.coe_div,NNReal.coe_ofNat,div_pow,mul_comm (2 ^ k),mul_assoc, mul_div_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0),← he]
  exact hC k

def mixed (z : B × B) (k : ℕ) (j : Fin (n+1)) := if j.val < k then z.1 else z.2

lemma insert (z : B × B) (i : Fin (n+1)) (k : ℕ) (hk : i.val ≤ k) (hk' : k ≤ i.val+1) :
    i.insertNth (mixed z k i) (fun j => select i j z) = mixed z k := by
  funext l
  obtain rfl | ⟨j,rfl⟩ := i.eq_self_or_eq_succAbove l
  · rw [Fin.insertNth_apply_same]
  rw [Fin.insertNth_apply_succAbove]
  have h := i.succAbove_ne j
  have e : (i.succAbove j < i) ↔ (i.succAbove j).val < k := by omega
  simp [select,mixed,e]; split <;> rfl

lemma telescope (p : FormalMultilinearSeries ℂ B ℂ) (z : B × B) (k : ℕ) :
    series p k (fun _ => z) (z.1-z.2) =
      p (k+1) (fun _ => z.1) - p (k+1) (fun _ => z.2) := by
  let f (l : ℕ) := p (k+1) (mixed z l)
  have h (i : Fin (k+1)) : term p i (fun _ => z) (z.1-z.2) = f (i.val+1) - f i.val := by
    let m := fun j => select i j z
    change ((p (k+1)).curryMid i (z.1-z.2)) m = _
    rw [map_sub,sub_apply,ContinuousMultilinearMap.curryMid_apply,
      ContinuousMultilinearMap.curryMid_apply]
    have h₁ := insert z i (i.val+1) (by omega) le_rfl
    have h₂ := insert z i i.val le_rfl (by omega)
    simp only [mixed, Nat.lt_succ_self,ite_true,lt_self_iff_false,ite_false] at h₁ h₂
    exact congrArg₂ (· - ·) (congrArg (p (k+1)) h₁) (congrArg (p (k+1)) h₂)
  unfold series
  rw [sum_apply,sum_apply]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1)-f i), Finset.sum_range_sub]
  have h1 : mixed (n := k) z (k+1) = fun _ => z.1 := funext fun i => ite_eq_left i.isLt
  have h2 : mixed (n := k) z 0 = fun _ => z.2 := funext fun i => ite_eq_right (Nat.not_lt_zero _)
  unfold f; rw [h1,h2]

theorem difference {f : B → ℂ} {x : B} (hf : AnalyticAt ℂ f x) :
    ∃ g : B × B → (B →L[ℂ] ℂ), AnalyticAt ℂ g (x,x) ∧
      ∀ᶠ z in 𝓝 (x,x), f z.1 - f z.2 = g z (z.1 - z.2) := by
  obtain ⟨p,hp⟩ := hf
  have hq := (series p).hasFPowerSeriesOnBall (radius_pos p hp.radius_pos)
  have ha : AnalyticAt ℂ (fun z : B × B => z - (x,x)) (x,x) :=
    analyticAt_id.sub analyticAt_const
  refine ⟨fun z => (series p).sum (z-(x,x)),?_,?_⟩
  · have hj : AnalyticAt ℂ (series p).sum ((x,x)-(x,x)) := by
      rw [sub_self]; exact hq.analyticAt
    exact hj.comp (f := fun z : B × B => z - (x,x)) ha
  have ht : Tendsto (fun z : B × B => z-(x,x)) (𝓝 (x,x)) (𝓝 0) := by
    simpa only [sub_self] using ha.continuousAt.tendsto
  filter_upwards [continuousAt_fst.eventually hp.eventually_hasSum_sub,
    continuousAt_snd.eventually hp.eventually_hasSum_sub,ht.eventually hq.eventually_hasSum] with z h₁ h₂ h₃
  have h := (hasSum_nat_add_iff' 1).mpr (h₁.sub h₂)
  have h0 : p 0 (fun _ => z.1 - x) = p 0 (fun _ => z.2 - x) :=
    congrArg (p 0) (Subsingleton.elim _ _)
  simp only [Finset.range_one,Finset.sum_singleton,h0,sub_self,sub_zero] at h
  have hs := (ContinuousLinearMap.apply ℂ ℂ (z.1-z.2)).hasSum h₃
  rw [zero_add] at hs
  apply HasSum.unique h
  convert hs using 1
  funext k
  have e := telescope p (z-(x,x)) k
  simp only [Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right] at e
  exact e.symm
  rfl

end GeoVolumeTwo.ComplexPoints.DividedDifference

namespace GeoVolumeTwo.ComplexPoints.Holomorphic
variable {n m l : ℕ} {x : E n} {y : E m} {z : E l}

/-- A substitution need only be defined analytically at the center. -/
structure Substitution (x : E n) (y : E m) where
  fn : E n → E m
  analytic : AnalyticAt ℂ fn x
  center : fn x = y

namespace Substitution
variable (u : Substitution x y)

lemma tends : Tendsto u.fn (𝓝 x) (𝓝 y) := by
  simpa only [u.center] using u.analytic.continuousAt.tendsto

def hom : stalk y →+* stalk x where
  toFun a := ⟨a.val.compTendsto _ u.tends, by
    obtain ⟨g,hg,he⟩ := a.property
    rw [he]
    rw [← u.center] at hg
    exact ⟨_,hg.comp u.analytic,rfl⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' := by rintro ⟨_,g,_,rfl⟩ ⟨_,h,_,rfl⟩; rfl
  map_mul' := by rintro ⟨_,g,_,rfl⟩ ⟨_,h,_,rfl⟩; rfl

lemma eval (a : stalk y) : ev x (u.hom a) = ev y a := by
  obtain ⟨_,g,_,rfl⟩ := a
  exact congrArg g u.center

def refl (x : E n) : Substitution x x := ⟨id,analyticAt_id,rfl⟩
def comp (v : Substitution y z) : Substitution x z :=
  ⟨v.fn ∘ u.fn,AnalyticAt.comp (f := u.fn) (by rw [u.center]; exact v.analytic) u.analytic,
    (congrArg v.fn u.center).trans v.center⟩

lemma hom_comp (v : Substitution y z) (a : stalk z) :
    (u.comp v).hom a = u.hom (v.hom a) := by
  obtain ⟨_,g,_,rfl⟩ := a
  rfl

lemma hom_refl (a : stalk x) : (refl x).hom a = a := by
  obtain ⟨_,g,_,rfl⟩ := a
  rfl

def variableGerm (y : E m) (j : Fin m) : stalk y :=
  ⟨Germ.ofFun fun w => w j,fun w => w j,
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).analyticAt _,rfl⟩

/-- A holomorphic difference lies in the ideal generated by the coordinate differences. -/
theorem difference_mem (v : Substitution x y) (a : stalk y) (I : Ideal (stalk x))
    (h : ∀ j, u.hom (variableGerm y j) - v.hom (variableGerm y j) ∈ I) :
    u.hom a - v.hom a ∈ I := by
  obtain ⟨_,f,hf,rfl⟩ := a
  obtain ⟨g,hg,he⟩ := DividedDifference.difference hf
  let w (t : E n) := (u.fn t, v.fn t)
  have hw : AnalyticAt ℂ w x := u.analytic.prod v.analytic
  have ew : w x = (y,y) := Prod.ext u.center v.center
  have ha : AnalyticAt ℂ (g ∘ w) x := AnalyticAt.comp (f := w) (by rw [ew]; exact hg) hw
  let b (j : Fin m) : E m := Pi.single j 1
  let c (j : Fin m) : stalk x :=
    ⟨Germ.ofFun (fun t => g (w t) (b j)),_,((ContinuousLinearMap.apply ℂ ℂ (b j)).analyticAt _).comp ha,rfl⟩
  have decomp (r : E m) : ∑ j, r j • b j = r := by
    ext i
    simp [Finset.sum_apply, b, Pi.single_apply]
  suffices u.hom ⟨Germ.ofFun f,f,hf,rfl⟩ - v.hom ⟨Germ.ofFun f,f,hf,rfl⟩ =
      ∑ j, (u.hom (variableGerm y j) - v.hom (variableGerm y j)) * c j by
    rw [this]
    exact Ideal.sum_mem _ fun j _ => I.mul_mem_right _ (h j)
  apply Subtype.ext
  let d (j : Fin m) (t : E n) := (u.fn t j - v.fn t j) * g (w t) (b j)
  have es : ((∑ j, (u.hom (variableGerm y j) - v.hom (variableGerm y j)) * c j :
      stalk x) : Germ (𝓝 x) ℂ) = Germ.ofFun (∑ j, d j) := by
    change (stalk x).subtype (∑ j, _) = Germ.coeRingHom (𝓝 x) (∑ j, d j)
    rw [map_sum,map_sum]
    rfl
  rw [es]
  apply (Germ.coe_eq (f := fun t => f (u.fn t) - f (v.fn t))).mpr
  filter_upwards [hw.continuousAt.eventually (ew.symm ▸ he)] with t ht
  change f (u.fn t) - f (v.fn t) = (∑ j, d j) t
  rw [Finset.sum_apply]
  change f (w t).1 - f (w t).2 = _
  rw [ht,← decomp ((w t).1 - (w t).2), map_sum]
  simp only [map_smul,Pi.sub_apply,smul_eq_mul]
  rfl

lemma hom_ext_mod (v : Substitution x y) {R : Type} [CommRing R] (p : stalk x →+* R)
    (h : ∀ j, p (u.hom (variableGerm y j)) = p (v.hom (variableGerm y j))) (a : stalk y) :
    p (u.hom a) = p (v.hom a) := by
  rw [← sub_eq_zero,← map_sub]
  exact u.difference_mem v a (RingHom.ker p) (fun j => by rw [RingHom.mem_ker,map_sub,h,sub_self])
end Substitution

open AlgebraicGeometry CategoryTheory Analytification
variable {X Y Z : Variety}

abbrev coefficients := Γ(base,⊤)
def scalar (x : Points X) : coefficients →+* AlgStalk x :=
  (X.hom.appTop ≫ X.left.presheaf.germ ⊤ (underlying x) trivial).hom

def residue (x : Points X) : AlgStalk x →+* ℂ :=
  (Scheme.stalkClosedPointTo (R := CommRingCat.of ℂ) (x : origin ⟶ X).left).hom

lemma residue_germ (x : Points X) (s : Γ(X.left,⊤)) :
    residue x (X.left.presheaf.germ ⊤ _ trivial s) = value (X := X) s x := by
  let t := (x : origin ⟶ X).left
  have e := t.germ_stalkMap_apply ⊤ (IsLocalRing.closedPoint ℂ) trivial s
  have h := congrArg (fun f : Γ(base,⊤) ⟶ CommRingCat.of ℂ => f (t.appTop s))
    (germ_stalkClosedPointIso_hom (CommRingCat.of ℂ))
  exact (congrArg (fun a => (stalkClosedPointIso (CommRingCat.of ℂ)).hom a) e).trans h

structure LocalMap (x : Points X) (y : Points Y) where
  hom : AlgStalk y →+* AlgStalk x
  coeff (c : coefficients) : hom (scalar y c) = scalar x c
  eval (a : AlgStalk y) : residue x (hom a) = residue y a

namespace LocalMap
variable {x : Points X} {y : Points Y} {z : Points Z}

def id (x : Points X) : LocalMap x x := ⟨RingHom.id _,fun _ => rfl,fun _ => rfl⟩

def comp (u : LocalMap x y) (v : LocalMap y z) : LocalMap x z :=
  ⟨u.hom.comp v.hom, fun c => (congrArg u.hom (v.coeff c)).trans (u.coeff c),
    fun a => (u.eval _).trans (v.eval a)⟩

def induced (f : X ⟶ Y) (x : Points X) : LocalMap x (push f x) where
  hom := ClosedModel.algebraic f x
  coeff c := by
    have h := f.left.germ_stalkMap_apply ⊤ (underlying x) trivial (Y.hom.appTop c)
    exact h.trans (congrArg (fun g : X.left ⟶ base =>
      X.left.presheaf.germ ⊤ (underlying x) trivial (g.appTop c)) (Over.w f))
  eval a := by
    have h := Scheme.stalkClosedPointTo_comp (R := CommRingCat.of ℂ)
      (x : origin ⟶ X).left f.left
    exact congrArg (fun g : AlgStalk (push f x) ⟶ CommRingCat.of ℂ => g a) h.symm

def inverse (u : LocalMap x y) (h : Function.Bijective u.hom) : LocalMap y x where
  hom := (RingEquiv.ofBijective u.hom h).symm.toRingHom
  coeff c := (RingEquiv.ofBijective u.hom h).symm_apply_eq.mpr (u.coeff c).symm
  eval a := by
    obtain ⟨a,rfl⟩ := h.surjective a
    exact (congrArg (residue y) ((RingEquiv.ofBijective u.hom h).symm_apply_apply a)).trans
      (u.eval a).symm
end LocalMap

lemma residue_reg (x : Points (A n)) (a : AlgStalk x) :
    ev _ (reg x a) = residue x a := by
  have he (s : R n) : ev _ (reg x (germ x s)) = residue x (germ x s) := by
    rw [reg_germ,poly_value]
    exact (residue_germ x s).symm
  obtain ⟨s,t,ht,e⟩ := fraction x a
  apply ((ht.map (reg x)).map (ev _)).mul_left_inj.mp
  rw [← map_mul,← map_mul,e,he,he,← map_mul,e]

set_option backward.isDefEq.respectTransparency false in
lemma variable_reg (x : Points (A n)) (j : Fin n) :
    reg x (germ x (AffineSpace.coord base j)) = Substitution.variableGerm (coords n x) j := by
  rw [reg_germ]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z => congrFun ((affineHomeomorph n).apply_symm_apply z) j

lemma scalar_reg (x : Points (A n)) (c : coefficients) :
    (reg x (scalar x c)).val = Germ.ofFun (fun _ =>
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (origin.hom.appTop c)) := by
  change (reg x (germ x ((A n).hom.appTop c))).val = _
  rw [reg_germ]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z =>
    congrArg (fun g : origin.left ⟶ base =>
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (g.appTop c)) (Over.w (point n z : origin ⟶ A n))

abbrev coordinate (n : ℕ) (j : Fin n) : R n := AffineSpace.coord base j

set_option backward.isDefEq.respectTransparency false in
lemma affine_stalk_ext {T : Type} [CommRing T] (x : Points (A n)) (f g : AlgStalk x →+* T)
    (h₁ : ∀ c, f (scalar x c) = g (scalar x c))
    (h₂ : ∀ j, f (germ x (coordinate n j)) = g (germ x (coordinate n j))) :
    f = g := by
  have h (s : R n) : f (germ x s) = g (germ x s) := by
    obtain ⟨p,rfl⟩ := affine_polynomial (n := Fin n) s
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.eval₂Hom_C]; exact h₁ c
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p j hp =>
      simp only [map_mul,MvPolynomial.eval₂Hom_X',hp]
      exact congrArg (_ * ·) (h₂ j)
  apply RingHom.ext
  intro a
  obtain ⟨s,t,ht,e⟩ := fraction x a
  apply (ht.map f).mul_left_inj.mp
  rw [← map_mul,e,h,h,← map_mul,e]

structure Presentation (x : Points X) where
  dim : ℕ
  center : Points (A dim)
  quotient : LocalMap x center
  onto : Function.Surjective quotient.hom

namespace Presentation
variable {x : Points X} {y : Points Y} {z : Points Z}
variable (P : Presentation x) (Q : Presentation y) (S : Presentation z)

abbrev pos := coords P.dim P.center
def ideal := Ideal.map (reg P.center) (RingHom.ker P.quotient.hom)
abbrev Ring := stalk P.pos ⧸ P.ideal
abbrev proj := Ideal.Quotient.mk P.ideal

lemma ideal_le : P.ideal ≤ RingHom.ker (ev P.pos) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change ev _ (reg P.center a) = 0
  rw [residue_reg,← P.quotient.eval, RingHom.mem_ker.mp ha,map_zero]

def evaluation := Ideal.Quotient.lift _ (ev P.pos) P.ideal_le
def regular : AlgStalk x →+* P.Ring :=
  RingHom.liftOfSurjective P.quotient.hom P.onto
    ⟨P.proj.comp (reg P.center),fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem _ ha)⟩

lemma regular_apply (a : AlgStalk P.center) :
    P.regular (P.quotient.hom a) = P.proj (reg P.center a) :=
  RingHom.liftOfSurjective_comp_apply P.quotient.hom _ _ a

lemma eval_regular (a : AlgStalk x) : P.evaluation (P.regular a) = residue x a := by
  obtain ⟨b,rfl⟩ := P.onto a
  rw [regular_apply,P.quotient.eval]
  exact residue_reg _ _

lemma isUnit_iff (a : P.Ring) : IsUnit a ↔ P.evaluation a ≠ 0 := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨fun h => (h.map P.evaluation).ne_zero,fun h => ((unit _ b).mpr h).map P.proj⟩

lemma local_regular : IsLocalHom P.regular := by
  constructor
  intro a ha
  rw [isUnit_iff,eval_regular] at ha
  have h : IsLocalHom (residue x) :=
    Scheme.isLocalHom_stalkClosedPointTo' (R := ℂ) (x : origin ⟶ X).left
  exact (isUnit_map_iff (residue x) _).mp (isUnit_iff_ne_zero.mpr ha)

lemma substitution_scalar (u : Substitution P.pos Q.pos) (c : coefficients) :
    u.hom (reg Q.center (scalar Q.center c)) = reg P.center (scalar P.center c) := by
  apply Subtype.ext
  change (reg Q.center (scalar Q.center c)).val.compTendsto _ u.tends = _
  rw [scalar_reg,scalar_reg]
  rfl

def Lifts (f : LocalMap x y) (u : Substitution P.pos Q.pos) : Prop :=
  ∀ a, P.proj (u.hom (reg Q.center a)) = P.regular (f.hom (Q.quotient.hom a))

theorem exists_lift (f : LocalMap x y) : ∃ u, Lifts P Q f u := by
  let t (j : Fin Q.dim) := germ Q.center (coordinate Q.dim j)
  choose b hb using fun j => P.onto (f.hom (Q.quotient.hom (t j)))
  choose g hg eg using fun j => (reg P.center (b j)).property
  have hc (j : Fin Q.dim) : g j P.pos = Q.pos j := by
    have e : ev _ (reg P.center (b j)) = g j P.pos := congrArg (Holomorphic.evaluation P.pos) (eg j)
    rw [← e,residue_reg,← P.quotient.eval,hb,f.eval,Q.quotient.eval,← residue_reg]
    change ev _ (reg Q.center (germ Q.center (AffineSpace.coord base j))) = _
    rw [variable_reg]
    rfl
  let u : Substitution P.pos Q.pos := ⟨fun v j => g j v,AnalyticAt.pi hg,funext hc⟩
  refine ⟨u,?_⟩
  suffices (P.proj.comp u.hom).comp (reg Q.center) =
      (P.regular.comp f.hom).comp Q.quotient.hom from DFunLike.congr_fun this
  apply affine_stalk_ext
  · intro c
    simp only [RingHom.comp_apply,substitution_scalar,Q.quotient.coeff,f.coeff]
    rw [← P.quotient.coeff,regular_apply]
  · intro j
    change P.proj (u.hom (reg Q.center (germ Q.center (AffineSpace.coord base j)))) =
      P.regular (f.hom (Q.quotient.hom (t j)))
    rw [variable_reg,← hb,regular_apply]
    exact congrArg P.proj (Subtype.ext (eg j).symm)

variable (f : LocalMap x y)

def lift := (P.exists_lift Q f).choose

lemma lift_spec : P.Lifts Q f (P.lift Q f) := (P.exists_lift Q f).choose_spec

lemma unique (u v : Substitution P.pos Q.pos) (hu : P.Lifts Q f u) (hv : P.Lifts Q f v)
    (a : stalk Q.pos) : P.proj (u.hom a) = P.proj (v.hom a) := by
  apply Substitution.hom_ext_mod
  intro j
  rw [← variable_reg Q.center j,hu,hv]

def map : Q.Ring →+* P.Ring :=
  Ideal.Quotient.lift Q.ideal (P.proj.comp (P.lift Q f).hom) (by
    change Q.ideal ≤ RingHom.ker (P.proj.comp (P.lift Q f).hom)
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change P.proj ((P.lift Q f).hom (reg Q.center a)) = 0
    rw [P.lift_spec Q f a,RingHom.mem_ker.mp ha,map_zero,map_zero])

lemma map_proj (a : stalk Q.pos) :
    P.map Q f (Q.proj a) = P.proj ((P.lift Q f).hom a) := rfl

lemma map_regular (a : AlgStalk y) :
    P.map Q f (Q.regular a) = P.regular (f.hom a) := by
  obtain ⟨b,rfl⟩ := Q.onto a
  rw [regular_apply,map_proj,P.lift_spec Q f b]

lemma eval_map (a : Q.Ring) :
    P.evaluation (P.map Q f a) = Q.evaluation a := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact (P.lift Q f).eval b

lemma map_comp (g : LocalMap y z) (a : S.Ring) :
    P.map Q f (Q.map S g a) = P.map S (f.comp g) a := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  have h : P.Lifts S (f.comp g) ((P.lift Q f).comp (Q.lift S g)) := by
    intro c
    rw [Substitution.hom_comp,← map_proj,Q.lift_spec S g c,map_regular]
    rfl
  have e := P.unique S _ _ _ h (P.lift_spec S _) b
  rw [Substitution.hom_comp] at e
  exact e

lemma map_identity (a : P.Ring) : P.map P (.id x) a = a := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  have h : P.Lifts P (.id x) (.refl P.pos) := by
    intro c
    rw [Substitution.hom_refl]
    exact (P.regular_apply c).symm
  exact (P.unique P _ _ _ (P.lift_spec P _) h b).trans (congrArg P.proj (Substitution.hom_refl b))

lemma map_eq (g : LocalMap x y) (h : ∀ a, f.hom a = g.hom a) : P.map Q f = P.map Q g := by
  have : f = g := by
    cases f; cases g; congr 1; exact RingHom.ext h
  rw [this]

lemma map_bijective (h : Function.Bijective f.hom) : Function.Bijective (P.map Q f) := by
  let g := f.inverse h
  have h₁ : Function.LeftInverse (Q.map P g) (P.map Q f) := by
    intro a
    rw [map_comp, Q.map_eq Q _ (.id y) (fun b => (RingEquiv.ofBijective f.hom h).symm_apply_apply b),
      map_identity]
  have h₂ : Function.RightInverse (Q.map P g) (P.map Q f) := by
    intro a
    rw [map_comp, P.map_eq P _ (.id x) (fun b => (RingEquiv.ofBijective f.hom h).apply_symm_apply b),
      map_identity]
  exact ⟨h₁.injective,h₂.surjective⟩

def affine (x : Points (A n)) : Presentation x :=
  ⟨n,x,.id x,Function.surjective_id⟩

def closed (i : X ⟶ A n) [IsClosedImmersion i.left] (x : Points X) : Presentation x :=
  ⟨n,push i x,.induced i x,i.left.stalkMap_surjective _⟩

def alongIso (h : Function.Bijective f.hom) : Presentation y :=
  ⟨P.dim,P.center,(f.inverse h).comp P.quotient,
   (RingEquiv.ofBijective f.hom h).symm.surjective.comp P.onto⟩

lemma of_good (x : Points X) (hX : good X) : Nonempty (Presentation x) := by
  obtain ⟨U,j,n,i,_,hj,⟨u,rfl⟩,hi⟩ := (localModels X hX).2.2 x
  exact ⟨(closed i u).alongIso (.induced j u)
    (ConcreteCategory.bijective_of_isIso (j.left.stalkMap (underlying u)))⟩

def restrict (h : Function.Surjective f.hom) : Presentation x :=
  ⟨Q.dim,Q.center,f.comp Q.quotient,h.comp Q.onto⟩

set_option backward.isDefEq.respectTransparency false in
lemma restrict_proj (h : Function.Surjective f.hom) (b : stalk Q.pos) :
    (Q.restrict f h).map Q f (Q.proj b) = (Q.restrict f h).proj b := by
  let T := Q.restrict f h
  have e : T.Lifts Q f (.refl Q.pos) := by
    intro a
    exact (congrArg T.proj (Substitution.hom_refl (reg Q.center a))).trans (T.regular_apply a).symm
  exact (T.unique Q _ _ _ (T.lift_spec Q _) e b).trans
    (congrArg T.proj (Substitution.hom_refl b))

set_option backward.isDefEq.respectTransparency false in
lemma map_quotient (h : Function.Surjective f.hom) :
    Function.Surjective (P.map Q f) ∧
    RingHom.ker (P.map Q f) = Ideal.map Q.regular (RingHom.ker f.hom) := by
  let T := Q.restrict f h
  have e (a : Q.Ring) : P.map Q f a = P.map T (.id x) (T.map Q f a) := by
    rw [map_comp,P.map_eq Q ((LocalMap.id x).comp f) f (fun _ => rfl)]
  have bi := P.map_bijective T (.id x) Function.bijective_id
  constructor
  · intro a
    obtain ⟨b,rfl⟩ := bi.surjective a
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨Q.proj c,(e _).trans (congrArg (P.map T (.id x)) (Q.restrict_proj f h c))⟩
  apply le_antisymm
  · have inc : T.ideal ≤ Ideal.comap Q.proj (Ideal.map Q.regular (RingHom.ker f.hom)) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      change Q.proj (reg Q.center a) ∈ Ideal.map Q.regular (RingHom.ker f.hom)
      rw [← regular_apply]
      exact Ideal.mem_map_of_mem Q.regular (show Q.quotient.hom a ∈ RingHom.ker f.hom from ha)
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    change P.map Q f (Q.proj b) = 0 at ha
    rw [e,Q.restrict_proj f h b] at ha
    exact inc (Ideal.Quotient.eq_zero_iff_mem.mp (bi.injective (ha.trans (map_zero _).symm)))
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change P.map Q f (Q.regular a) = 0
    rw [map_regular,RingHom.mem_ker.mp ha,map_zero]

variable {w : E n}

lemma exists_tuple (a : Fin n → P.Ring) (ha : ∀ j, P.evaluation (a j) = w j) :
    ∃ u : Substitution P.pos w, ∀ j,
      P.proj (u.hom (Substitution.variableGerm w j)) = a j := by
  choose b hb using fun j => Ideal.Quotient.mk_surjective (a j)
  choose g hg eg using fun j => (b j).property
  have hc (j : Fin n) : g j P.pos = w j := by
    have e : ev _ (b j) = g j P.pos := congrArg (Holomorphic.evaluation P.pos) (eg j)
    rw [← e,← ha,← hb]
    rfl
  exact ⟨⟨fun v j => g j v,AnalyticAt.pi hg,funext hc⟩,fun j =>
    (congrArg P.proj (Subtype.ext (eg j).symm)).trans (hb j)⟩

def substitute (a : Fin n → P.Ring) (ha : ∀ j, P.evaluation (a j) = w j) :
    stalk w →+* P.Ring :=
  P.proj.comp (P.exists_tuple a ha).choose.hom

lemma substitute_eq (a : Fin n → P.Ring) (ha : ∀ j, P.evaluation (a j) = w j)
    (u : Substitution P.pos w)
    (hu : ∀ j, P.proj (u.hom (Substitution.variableGerm w j)) = a j) (b : stalk w) :
    P.substitute a ha b = P.proj (u.hom b) :=
  Substitution.hom_ext_mod (P.exists_tuple a ha).choose u P.proj
    (fun j => ((P.exists_tuple a ha).choose_spec j).trans (hu j).symm) b

lemma map_substitute (a : Fin n → Q.Ring) (ha : ∀ j, Q.evaluation (a j) = w j)
    (b : stalk w) :
    P.map Q f (Q.substitute a ha b) =
      P.substitute (fun j => P.map Q f (a j)) (w := w)
        (fun j => (P.eval_map Q f _).trans (ha j)) b := by
  obtain ⟨u,hu⟩ := Q.exists_tuple a ha
  rw [Q.substitute_eq a ha u hu,map_proj]
  symm
  apply Eq.trans (P.substitute_eq _ _ ((P.lift Q f).comp u) _ b)
  · rw [Substitution.hom_comp]
  · intro j
    rw [Substitution.hom_comp,← map_proj,hu]

open Classical in
def operate (a : Fin n → P.Ring) (g : E n → ℂ) : P.Ring :=
  if h : AnalyticAt ℂ g (fun j => P.evaluation (a j)) then
    P.substitute a (w := fun j => P.evaluation (a j)) (fun _ => rfl) ⟨Germ.ofFun g,g,h,rfl⟩
  else 0

lemma operate_at (a : Fin n → P.Ring) (g : E n → ℂ)
    (ha : ∀ j, P.evaluation (a j) = w j) (hg : AnalyticAt ℂ g w) :
    P.operate a g = P.substitute a ha ⟨Germ.ofFun g,g,hg,rfl⟩ := by
  have e : (fun j => P.evaluation (a j)) = w := funext ha
  subst w
  unfold operate
  rw [dite_eq_left hg]

lemma map_operate (a : Fin n → Q.Ring) (g : E n → ℂ) :
    P.map Q f (Q.operate a g) = P.operate (fun j => P.map Q f (a j)) g := by
  by_cases h : AnalyticAt ℂ g (fun j => Q.evaluation (a j))
  · rw [Q.operate_at a g (fun j => rfl) h,map_substitute,
      P.operate_at _ g (fun j => P.eval_map Q f (a j)) h]
  · have e : (fun j => P.evaluation (P.map Q f (a j))) = fun j => Q.evaluation (a j) :=
      funext fun j => P.eval_map Q f (a j)
    unfold operate
    rw [dite_eq_right h,dite_eq_right (by rw [e]; exact h),map_zero]

lemma generate (a : P.Ring) :
    ∃ (b : Fin P.dim → AlgStalk x) (g : E P.dim → ℂ),
      AnalyticAt ℂ g (fun j => residue x (b j)) ∧
        P.operate (fun j => P.regular (b j)) g = a := by
  obtain ⟨⟨_,g,hg,rfl⟩,rfl⟩ := Ideal.Quotient.mk_surjective a
  let b (j : Fin P.dim) := P.quotient.hom (germ P.center (coordinate P.dim j))
  have hb (j) : P.regular (b j) = P.proj (Substitution.variableGerm P.pos j) := by
    unfold b coordinate
    rw [regular_apply,variable_reg]
  have he (j) : P.evaluation (P.regular (b j)) = P.pos j := by rw [hb]; rfl
  refine ⟨b,g,?_,?_⟩
  · rwa [show (fun j => residue x (b j)) = P.pos from
      funext fun j => (P.eval_regular _).symm.trans (he j)]
  · rw [P.operate_at _ _ he hg,P.substitute_eq _ _ (.refl P.pos) (fun j => by
      rw [Substitution.hom_refl,hb]),Substitution.hom_refl]

end Presentation
end GeoVolumeTwo.ComplexPoints.Holomorphic
open Filter Topology AlgebraicGeometry CategoryTheory
noncomputable section
namespace GeoVolumeTwo.ComplexPoints.Holomorphic
open Analytification Presentation
variable {X Y Z : Variety} {m n : ℕ}
namespace Charts
variable (i : X ⟶ A m) [IsClosedImmersion i.left] (x : Points X)

local instance affineSpace (n : ℕ) : IsAffine (A n).left := inferInstanceAs (IsAffine (AffineSpace (Fin n) base))
abbrev model := ClosedModel.model (affineGerms m) i

lemma represent (s : ∀ y, (closed i y).Ring) (hs : s ∈ (model i).sections x) :
    ∃ g : E m → ℂ, ∀ᶠ y in 𝓝 x, ∃ h : AnalyticAt ℂ g (coords m (push i y)),
      (closed i y).proj ⟨Germ.ofFun g,g,h,rfl⟩ = s y := by
  obtain ⟨t,ht,et⟩ := hs
  obtain ⟨g,hg⟩ := (show t ∈ families (push i x) from ht)
  refine ⟨g,?_⟩
  filter_upwards [et,(continuousMaps i).continuousAt.eventually hg] with y ey hy
  obtain ⟨f,hf,ef⟩ := (show stalk (coords m (push i y)) from t (push i y)).property
  exact ⟨hf.congr (Germ.coe_eq.mp (ef.symm.trans hy)),
    (congrArg (closed i y).proj (Subtype.ext hy.symm)).trans ey.symm⟩

lemma cont (s : ∀ y, (closed i y).Ring) (hs : s ∈ (model i).sections x) :
    ContinuousAt (fun y => (closed i y).evaluation (s y)) x := by
  obtain ⟨g,hg⟩ := represent i x s hs
  have hc : Continuous (fun y => coords m (push i y)) := (affineHomeomorph m).continuous.comp (continuousMaps i)
  apply (ContinuousAt.comp (f := fun y => coords m (push i y)) hg.self_of_nhds.choose.continuousAt hc.continuousAt).congr
  filter_upwards [hg] with y hy
  rw [← hy.choose_spec]
  rfl

lemma closed_operate (s : Fin n → ∀ y, (closed i y).Ring)
    (hs : ∀ j, s j ∈ (model i).sections x) (f : E n → ℂ)
    (hf : AnalyticAt ℂ f (fun j => (closed i x).evaluation (s j x))) :
    (fun y => (closed i y).operate (fun j => s j y) f) ∈ (model i).sections x := by
  choose g hg using fun j => represent i x _ (hs j)
  let u (z : E m) : E n := fun j => g j z
  have h (y : Points X) (hy : ∀ j, ∃ a : AnalyticAt ℂ (g j) (coords m (push i y)),
      (closed i y).proj ⟨Germ.ofFun (g j),g j,a,rfl⟩ = s j y) :
      (fun j => (closed i y).evaluation (s j y)) = u (coords m (push i y)) := by
    funext j
    rw [← (hy j).choose_spec]; rfl
  rw [h x (fun j => (hg j).self_of_nhds)] at hf
  have hu : AnalyticAt ℂ u (coords m (push i x)) :=
    AnalyticAt.pi fun j => (hg j).self_of_nhds.choose
  obtain ⟨t,ht,et⟩ := family_realize (push i x) (f ∘ u) (hf.comp hu)
  refine ⟨t,ht,?_⟩
  have he := (coords_eventually (push i x) _).mp (hu.continuousAt.eventually hf.eventually_analyticAt)
  filter_upwards [eventually_all.mpr hg,(continuousMaps i).continuousAt.eventually et,
    (continuousMaps i).continuousAt.eventually he] with y hy ey fy
  let v : Substitution (closed i y).pos (u (coords m (push i y))) :=
    ⟨u,AnalyticAt.pi fun j => (hy j).choose,rfl⟩
  change (closed i y).operate _ _ = (closed i y).proj (t (push i y))
  rw [Presentation.operate_at _ _ _ (congrFun (h y hy)) fy,
    Presentation.substitute_eq _ _ _ v (fun j => (hy j).choose_spec)]
  exact congrArg (closed i y).proj (Subtype.ext ey.symm)
end Charts

namespace Descent
variable (P : ∀ x : Points X, Presentation x) (Q : ∀ y : Points Y, Presentation y)

abbrev Family := ∀ x, (P x).Ring

def pull (f : X ⟶ Y) : Family Q →+* Family P where
  toFun s x := (P x).map (Q (push f x)) (.induced f x) (s (push f x))
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

def Test (x : Points X) (s : Family P) :=
  ∀ {U : Variety} {n : ℕ} (i : U ⟶ A n) [IsClosedImmersion i.left]
    (j : U ⟶ X) (u : Points U), push j u = x →
      pull (closed i) P j s ∈ (Charts.model i).sections u

def sections (x : Points X) : Subring (Family P) where
  carrier := {s | ∀ᶠ y in 𝓝 x, Test P y s}
  zero_mem' := Eventually.of_forall fun _ _ _ i _ j u _ => by rw [map_zero]; exact zero_mem _
  one_mem' := Eventually.of_forall fun _ _ _ i _ j u _ => by rw [map_one]; exact one_mem _
  add_mem' := by
    intro s t hs ht
    filter_upwards [hs,ht] with y hy ey
    intro U n i hi j u e
    rw [map_add]
    exact add_mem (hy i j u e) (ey i j u e)
  mul_mem' := by
    intro s t hs ht
    filter_upwards [hs,ht] with y hy ey
    intro U n i hi j u e
    rw [map_mul]
    exact mul_mem (hy i j u e) (ey i j u e)
  neg_mem' := by
    intro s hs
    filter_upwards [hs] with y hy
    intro U n i hi j u e
    rw [map_neg]
    exact neg_mem (hy i j u e)

lemma tested {x : Points X} {s : Family P} (hs : s ∈ sections P x) : Test P x s :=
  (show ∀ᶠ y in 𝓝 x, Test P y s from hs).self_of_nhds

lemma congr (x : Points X) (a b : Family P) (ha : a ∈ sections P x)
    (he : ∀ᶠ y in 𝓝 x, a y = b y) : b ∈ sections P x := by
  change ∀ᶠ y in 𝓝 x, Test P y b
  filter_upwards [show ∀ᶠ y in 𝓝 x, Test P y a from ha,eventually_eventually_nhds.mpr he] with y hy ey
  rintro U n i hi j u rfl
  apply (Charts.model i).congr _ _ _ (hy i j u rfl)
  filter_upwards [(continuousMaps j).continuousAt.eventually ey] with v hv
  exact congrArg ((closed i v).map (P _) (.induced j v)) hv

lemma locality (x : Points X) (s : Family P) (hs : s ∈ sections P x) :
    ∀ᶠ y in 𝓝 x, s ∈ sections P y :=
  eventually_eventually_nhds.mpr (show ∀ᶠ y in 𝓝 x, Test P y s from hs)

lemma detect (hX : good X) (x : Points X) (s : Family P) (hs : s ∈ sections P x) (e : s x = 0) :
    ∀ᶠ y in 𝓝 x, s y = 0 := by
  obtain ⟨U,j,n,i,_,hj,⟨u,rfl⟩,hi⟩ := (localModels X hX).2.2 x
  rw [← (openMaps j hj).isLocalHomeomorph.map_nhds_eq u,eventually_map]
  have hz : pull (closed i) P j s u = 0 := by
    change (closed i u).map (P _) (.induced j u) (s (push j u)) = 0
    rw [e,map_zero]
  filter_upwards [(Charts.model i).detect u _ (tested P hs i j u rfl) hz] with v hv
  exact ((closed i v).map_bijective (P _) (.induced j v)
    (ConcreteCategory.bijective_of_isIso (j.left.stalkMap (underlying v)))).injective
      (hv.trans (map_zero _).symm)

lemma cont (hX : good X) (x : Points X) (s : Family P) (hs : s ∈ sections P x) :
    ContinuousAt (fun y => (P y).evaluation (s y)) x := by
  obtain ⟨U,j,n,i,_,hj,⟨u,rfl⟩,hi⟩ := (localModels X hX).2.2 x
  have h := Charts.cont i u _ (tested P hs i j u rfl)
  have e : (fun v => (closed i v).evaluation (pull (closed i) P j s v)) =
      (fun y => (P y).evaluation (s y)) ∘ push j :=
    funext fun v => (closed i v).eval_map (P _) (.induced j v) _
  rw [e] at h
  unfold ContinuousAt
  rw [← (openMaps j hj).isLocalHomeomorph.map_nhds_eq u,tendsto_map'_iff]
  exact h

lemma operate (hX : good X) (x : Points X) (s : Fin n → Family P)
    (hs : ∀ j, s j ∈ sections P x) (g : E n → ℂ)
    (hg : AnalyticAt ℂ g (fun j => (P x).evaluation (s j x))) :
    (fun y => (P y).operate (fun j => s j y) g) ∈ sections P x := by
  have hc : ContinuousAt (fun y j => (P y).evaluation (s j y)) x :=
    continuousAt_pi.mpr fun j => cont P hX x _ (hs j)
  change ∀ᶠ y in 𝓝 x, Test P y _
  filter_upwards [eventually_all.mpr (fun j => locality P x _ (hs j)),
    hc.eventually hg.eventually_analyticAt] with y hy ey
  rintro U m i hi k u rfl
  have he : (fun j => (closed i u).evaluation (pull (closed i) P k (s j) u)) =
      (fun j => (P (push k u)).evaluation (s j (push k u))) :=
    funext fun j => (closed i u).eval_map (P _) (.induced k u) _
  apply (Charts.model i).congr _ _ _ (Charts.closed_operate i u
    (fun j => pull (closed i) P k (s j)) (fun j => tested P (hy j) i k u rfl) g (he.symm ▸ ey))
  exact Eventually.of_forall fun v =>
    ((closed i v).map_operate (P _) (.induced k v) (fun j => s j (push k v)) g).symm

lemma regular (x : Points X) (V : X.left.Opens) (hx : underlying x ∈ V) (s : Γ(X.left,V)) :
    ∃ t ∈ sections P x, ∀ᶠ y in 𝓝 x, ∃ hy : underlying y ∈ V,
      t y = (P y).regular (X.left.presheaf.germ V _ hy s) := by
  classical
  let t : Family P := fun y => if h : underlying y ∈ V then
    (P y).regular (X.left.presheaf.germ V _ h s) else 0
  have he : ∀ᶠ y in 𝓝 x, ∃ hy : underlying y ∈ V,
      t y = (P y).regular (X.left.presheaf.germ V _ hy s) := by
    filter_upwards [(underlying_continuous X).continuousAt (V.isOpen.mem_nhds hx)] with y hy
    exact ⟨hy,dite_eq_left hy⟩
  refine ⟨t,?_,he⟩
  change ∀ᶠ y in 𝓝 x, Test P y t
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  rintro U n i hi j u rfl
  obtain ⟨a,ha,ea⟩ := (Charts.model i).regular u (j.left ⁻¹ᵁ V) hy.self_of_nhds.choose (j.left.app V s)
  apply (Charts.model i).congr _ _ _ ha
  filter_upwards [ea,(continuousMaps j).continuousAt.eventually hy] with v hv ev'
  obtain ⟨h,e⟩ := ev'
  rw [hv.choose_spec]
  change (closed i v).regular _ = (closed i v).map (P _) (.induced j v) (t (push j v))
  rw [e,Presentation.map_regular]
  exact congrArg (closed i v).regular (j.left.germ_stalkMap_apply V (underlying v) h s).symm

lemma realize_reg (x : Points X) (a : AlgStalk x) :
    ∃ s ∈ sections P x, s x = (P x).regular a := by
  obtain ⟨V,hv,b,rfl⟩ := X.left.presheaf.exists_germ_eq (x := underlying x) a
  obtain ⟨t,ht,et⟩ := regular P x V hv b
  exact ⟨t,ht,et.self_of_nhds.choose_spec⟩

lemma realize (hX : good X) (x : Points X) (a : (P x).Ring) :
    ∃ s ∈ sections P x, s x = a := by
  obtain ⟨b,g,hg,e⟩ := (P x).generate a
  choose t ht et using fun j => realize_reg P x (b j)
  have he : (fun j => t j x) = fun j => (P x).regular (b j) := funext et
  have h : AnalyticAt ℂ g (fun j => (P x).evaluation (t j x)) := by
    simp only [et,Presentation.eval_regular]
    exact hg
  exact ⟨_,operate P hX x t ht g h,(congrArg (fun c => (P x).operate c g) he).trans e⟩

def structureSheaf (hX : good X) : Germs X where
  ring x := CommRingCat.of (P x).Ring
  ev x := (P x).evaluation
  unit x := (P x).isUnit_iff
  reg x := (P x).regular
  localReg x := (P x).local_regular
  sections := sections P
  congr := congr P
  locality := locality P
  realize := realize P hX
  detect := detect P hX
  regular := regular P
  evaluates x s := ((P x).eval_regular _).trans (residue_germ x s)

lemma pull_comp (S : ∀ z : Points Z, Presentation z) (f : X ⟶ Y) (g : Y ⟶ Z) (s : Family S) :
    pull P S (f ≫ g) s = pull P Q f (pull Q S g s) := by
  funext x
  change (P x).map (S (push (f ≫ g) x)) (.induced (f ≫ g) x) _ =
    (P x).map (Q _) (.induced f x) ((Q _).map (S _) (.induced g (push f x)) _)
  rw [Presentation.map_comp]
  have e := (P x).map_eq (S (push (f ≫ g) x)) (.induced (f ≫ g) x)
    ((LocalMap.induced f x).comp (.induced g (push f x))) (fun a =>
      congrArg (fun k : AlgStalk (push (f ≫ g) x) ⟶ AlgStalk x => k a)
        (Scheme.Hom.stalkMap_comp f.left g.left (underlying x)))
  exact DFunLike.congr_fun e _

lemma pull_sections (f : X ⟶ Y) (x : Points X) (s : Family Q) (hs : s ∈ sections Q (push f x)) :
    pull P Q f s ∈ sections P x := by
  change ∀ᶠ y in 𝓝 x, Test P y _
  filter_upwards [(continuousMaps f).continuousAt.eventually (locality Q _ s hs)] with y hy
  rintro U n i hi j u rfl
  rw [← pull_comp]
  exact tested Q hy i (j ≫ f) u (push_comp j f u)

def chart (X : Variety) [h : Fact (good X)] (x : Points X) :=
  Classical.choice (of_good x h.out)

def functor : AnalyticFunctor where
  O X h := structureSheaf (chart X) h.out
  pull {X Y} _ _ f x := (chart X x).map (chart Y _) (.induced f x)
  eval_pull {X Y} _ _ f x := (chart X x).eval_map (chart Y _) (.induced f x)
  regular_pull {X Y} _ _ f x := (chart X x).map_regular (chart Y _) (.induced f x)
  sections_pull {X Y} _ _ f x s := pull_sections (chart X) (chart Y) f x s
  identity := by
    intro X h x a
    change (chart X x).map (chart X x) (.induced (𝟙 X) x) a = a
    exact (DFunLike.congr_fun ((chart X x).map_eq (chart X x) (.induced (𝟙 X) x) (.id x) (fun b =>
      congrArg (fun k : AlgStalk x ⟶ AlgStalk x => k b)
        (Scheme.Hom.stalkMap_id X.left (underlying x)))) a).trans ((chart X x).map_identity a)
  compose := by
    intro X Y Z hX hY hZ f g x a
    change (chart X x).map (chart Z _) (.induced (f ≫ g) x) a =
      (chart X x).map (chart Y _) (.induced f x)
        ((chart Y _).map (chart Z _) (.induced g (push f x)) a)
    refine Eq.trans ?_ ((chart X x).map_comp (chart Y _) (chart Z _) (.induced f x) (.induced g (push f x)) a).symm
    exact DFunLike.congr_fun ((chart X x).map_eq _ (.induced (f ≫ g) x)
      ((LocalMap.induced f x).comp (.induced g (push f x))) (fun b =>
        congrArg (fun k : AlgStalk (push (f ≫ g) x) ⟶ AlgStalk x => k b)
          (Scheme.Hom.stalkMap_comp f.left g.left (underlying x)))) a

theorem closed_comparison : closedSubspaces functor := by
  intro X Y f hX hY hi
  exact ⟨closed_embedding f,fun x =>
    (chart X x).map_quotient (chart Y _) (.induced f x) (f.left.stalkMap_surjective _)⟩

lemma restrict_affine (x : Points (A n)) (s : Family (chart (A n)))
    (hs : s ∈ sections (chart (A n)) x) :
    ∃ t ∈ (affineGerms n).sections x,
      (∀ᶠ y in 𝓝 x, (affineGerms n).ev y (t y) = (chart (A n) y).evaluation (s y)) ∧
      (t x = 0 → s x = 0) := by
  let i := 𝟙 (A n)
  let hi : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (𝟙 (A n).left))
  obtain ⟨t,ht,et⟩ := tested _ hs i i x (Category.comp_id (x : origin ⟶ A n))
  refine ⟨t,ht,?_,?_⟩
  · filter_upwards [et] with y hy
    exact (congrArg (closed i y).evaluation hy.symm).trans
      ((closed i y).eval_map (chart (A n) _) (.induced i y) (s _))
  · intro hz
    apply ((closed i x).map_bijective (chart (A n) _) (.induced i x)
      (ConcreteCategory.bijective_of_isIso (i.left.stalkMap (underlying x)))).injective
    have he : (closed i x).map (chart (A n) x) (.induced i x) (s x) =
        (closed i x).proj (t x) := et.self_of_nhds
    exact he.trans ((congrArg (closed i x).proj hz).trans ((map_zero _).trans (map_zero _).symm))

lemma eval_operate (x : Points X) (R : Presentation x) (a : Fin n → R.Ring) (g : E n → ℂ)
    (hg : AnalyticAt ℂ g (fun j => R.evaluation (a j))) :
    R.evaluation (R.operate a g) = g (fun j => R.evaluation (a j)) := by
  rw [R.operate_at a g (fun j => rfl) hg]
  exact (R.exists_tuple a (w := fun j => R.evaluation (a j)) (fun j => rfl)).choose.eval
    ⟨Germ.ofFun g,g,hg,rfl⟩

theorem affine_sheaf : affineSheaf functor := by
  intro n x
  let R := chart (A n)
  let hX : good (A n) := (goodAffine n).out
  constructor
  · intro s hs
    obtain ⟨t,ht,et,hz⟩ := restrict_affine x s hs
    constructor
    · intro h
      filter_upwards [detect R hX x s hs h] with y hy
      rw [hy]
      exact map_zero (R y).evaluation
    · intro he
      apply hz
      apply ((affine_comparison n x).1 t ht).mpr
      filter_upwards [et,he] with y hy ey
      exact hy.trans ey
  · intro g
    constructor
    · intro hg
      let s (j : Fin n) : Family R := fun y => (R y).regular (germ y (coordinate n j))
      have hs (j) : s j ∈ sections R x := by
        obtain ⟨a,ha,ea⟩ := regular R x ⊤ trivial (coordinate n j)
        exact congr R x a _ ha (ea.mono fun y hy => hy.choose_spec)
      have he (y) : (fun j => (R y).evaluation (s j y)) = coords n y :=
        funext fun j => ((R y).eval_regular _).trans (residue_germ y (coordinate n j))
      refine ⟨_,operate R hX x s hs g (by rwa [he]),?_⟩
      filter_upwards [(coords_eventually x _).mp hg.eventually_analyticAt] with y hy
      exact (eval_operate y (R y) (fun j => s j y) g (by rwa [he])).trans (congrArg g (he y))
    · rintro ⟨s,hs,es⟩
      obtain ⟨t,ht,et,_⟩ := restrict_affine x s hs
      apply ((affine_comparison n x).2 g).mpr
      refine ⟨t,ht,?_⟩
      filter_upwards [et,es] with y hy ey
      exact hy.trans ey

lemma open_comparison [Fact (good X)] [Fact (good Y)] (f : X ⟶ Y) [IsOpenImmersion f.left] :
    IsOpenEmbedding (push f) ∧ ∀ x, Function.Bijective (functor.pull f x) :=
  ⟨openMaps f inferInstance,fun x => (chart X x).map_bijective (chart Y _) (.induced f x)
    (ConcreteCategory.bijective_of_isIso (f.left.stalkMap (underlying x)))⟩

theorem analyticStructure_of_comparisons (he : etaleComparison functor)
    (hp : productGerms functor) : analyticStructure :=
  ⟨functor, affine_sheaf, closed_comparison, he, hp, Analytic.atlas functor affine_sheaf he⟩

end Descent
end GeoVolumeTwo.ComplexPoints.Holomorphic

namespace GeoVolumeTwo.ComplexPoints.Comparison
open Analytification

variable (F : AnalyticFunctor)
variable {X Y Z W V : Variety} [Fact (good X)] [Fact (good Y)] [Fact (good Z)]
  [Fact (good W)] [Fact (good V)]

/-- Identify the two source stalks of pullback maps in a commutative square. -/
def identify {x y : Points X} (e : x = y) : (F.O X).ring x →+* (F.O X).ring y := by
  subst y
  exact RingHom.id _

lemma identify_bijective {x y : Points X} (e : x = y) : Function.Bijective (identify F e) := by
  subst y
  exact Function.bijective_id

lemma identify_reg {x y : Points X} (e : x = y) :
    (identify F e).comp ((F.O X).reg x) =
    ((F.O X).reg y).comp (X.left.presheaf.stalkCongr (.of_eq (congrArg underlying e))).hom.hom := by
  subst y
  rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl]
  rfl

lemma compose (f : X ⟶ Y) (g : Y ⟶ Z) (x : Points X) :
    F.pull (f ≫ g) x = (F.pull f x).comp (F.pull g (push f x)) :=
  RingHom.ext (F.compose f g x)

lemma equal_pull {f g : X ⟶ Y} (h : f = g) (x : Points X) :
    F.pull f x = (F.pull g x).comp (identify F (congrArg (fun t => push t x) h)) := by
  subst g
  rfl

lemma reg_pull (f : X ⟶ Y) (x : Points X) :
    (F.pull f x).comp ((F.O Y).reg (push f x)) =
      ((F.O X).reg x).comp (f.left.stalkMap (underlying x)).hom :=
  RingHom.ext (F.regular_pull f x)

lemma kernel_pullback (hc : closedSubspaces F)
    (j : W ⟶ V) (p : W ⟶ X) (f : V ⟶ Y) (i : X ⟶ Y)
    [IsClosedImmersion i.left] (sq : IsPullback j.left p.left f.left i.left) (w : Points W)
    (e : push i (push p w) = push f (push j w)) :
    RingHom.ker (F.pull j w) =
      Ideal.map ((F.pull f (push j w)).comp (identify F e))
        (RingHom.ker (F.pull i (push p w))) := by
  have hj : IsClosedImmersion j.left := MorphismProperty.of_isPullback sq.flip inferInstance
  let t : AlgStalk (push i (push p w)) →+* AlgStalk (push f (push j w)) :=
    (Y.left.presheaf.stalkCongr (.of_eq (congrArg underlying e))).hom.hom
  let u : AlgStalk (push f (push j w)) →+* AlgStalk (push j w) :=
    (f.left.stalkMap (underlying (push j w))).hom
  let I : Ideal (AlgStalk (push i (push p w))) :=
    RingHom.ker (i.left.stalkMap (underlying (push p w))).hom
  have h : RingHom.ker (j.left.stalkMap (underlying w)).hom = Ideal.map (u.comp t) I :=
    ClosedPullbackKernel.kernel sq (underlying w)
  have he : ((F.pull f (push j w)).comp (identify F e)).comp ((F.O Y).reg (push i (push p w))) =
      ((F.O V).reg (push j w)).comp (u.comp t) := by
    rw [RingHom.comp_assoc, identify_reg, ← RingHom.comp_assoc, reg_pull]
    rfl
  rw [((hc j hj).2 w).2, h, ((hc i inferInstance).2 (push p w)).2]
  change Ideal.map ((F.O V).reg (push j w)) (Ideal.map (u.comp t) I) =
    Ideal.map ((F.pull f (push j w)).comp (identify F e))
      (Ideal.map ((F.O Y).reg (push i (push p w))) I)
  rw [Ideal.map_map, Ideal.map_map, he]

end GeoVolumeTwo.ComplexPoints.Comparison

namespace GeoVolumeTwo.ComplexPoints.Comparison
open Analytification

lemma quotient_bijective {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (i : A →+* B) (f : A →+* C) (j : C →+* D) (g : B →+* D)
    (hi : Function.Surjective i) (hf : Function.Bijective f) (hj : Function.Surjective j)
    (eq : g.comp i = j.comp f) (hk : RingHom.ker j = Ideal.map f (RingHom.ker i)) :
    Function.Bijective g := by
  have h : RingHom.ker (g.comp i) = RingHom.ker i := by
    rw [eq, ← RingHom.comap_ker,hk,Ideal.comap_map_of_bijective f hf]
  constructor
  · apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply Ideal.comap_injective_of_surjective i hi
    rw [RingHom.comap_ker,h]
    rfl
  · intro a
    obtain ⟨b,rfl⟩ := hj a
    obtain ⟨c,rfl⟩ := hf.surjective b
    exact ⟨i c,DFunLike.congr_fun eq c⟩

variable (F : AnalyticFunctor)
variable {X Y Z W V : Variety} [Fact (good X)] [Fact (good Y)] [Fact (good Z)]
  [Fact (good W)] [Fact (good V)]

lemma pullback_bijective (hc : closedSubspaces F)
    (j : W ⟶ V) (p : W ⟶ X) (f : V ⟶ Y) (i : X ⟶ Y)
    [IsClosedImmersion i.left] (sq : IsPullback j.left p.left f.left i.left) (w : Points W)
    (hf : Function.Bijective (F.pull f (push j w))) :
    Function.Bijective (F.pull p w) := by
  have hj : IsClosedImmersion j.left := MorphismProperty.of_isPullback sq.flip inferInstance
  have h : p ≫ i = j ≫ f := Over.OverMorphism.ext sq.w.symm
  have e : push i (push p w) = push f (push j w) := congrArg (fun t => push t w) h
  refine quotient_bijective (F.pull i (push p w)) _ (F.pull j w) _
    (((hc i inferInstance).2 _).1) (hf.comp (identify_bijective F e))
    (((hc j hj).2 _).1) ?_ (kernel_pullback F hc j p f i sq w e)
  exact (compose F p i w).symm.trans ((equal_pull F h w).trans
    (congrArg (fun t => RingHom.comp t (identify F e)) (compose F j f w)))

end GeoVolumeTwo.ComplexPoints.Comparison

namespace GeoVolumeTwo.ComplexPoints.Comparison
open Analytification

variable (F : AnalyticFunctor)
variable {X Y Z W V : Variety} [Fact (good X)] [Fact (good Y)] [Fact (good Z)]
  [Fact (good W)] [Fact (good V)]

omit [Fact (good X)] in
lemma transport_ideal {f g : X ⟶ Y} (h : f = g) (x : Points X)
    (I : Ideal ((F.O Y).ring (push g x))) :
    (show Ideal ((F.O Y).ring (push f x)) from by rw [h]; exact I) =
      Ideal.map (identify F (congrArg (fun t => push t x) h.symm)) I := by
  subst g
  exact (Ideal.map_id I).symm

lemma ker_composite (v : Z ⟶ W) (u : W ⟶ V) (z : Points Z)
    (hu : Function.Surjective (F.pull u (push v z)))
    (I : Ideal ((F.O V).ring (push u (push v z))))
    (hI : RingHom.ker (F.pull v z) = Ideal.map (F.pull u (push v z)) I) :
    RingHom.ker (F.pull (v ≫ u) z) = RingHom.ker (F.pull u (push v z)) ⊔ I := by
  rw [compose]
  change RingHom.ker ((F.pull v z).comp (F.pull u (push v z))) = RingHom.ker (F.pull u (push v z)) ⊔ I
  rw [← RingHom.comap_ker,hI,Ideal.comap_map_of_surjective _ hu,sup_comm]
  rfl

lemma joint_kernel (hc : closedSubspaces F)
    {L M : Variety} [Fact (good L)] [Fact (good M)]
    (v : Z ⟶ W) (u : W ⟶ V) (a : V ⟶ L) (b : V ⟶ M)
    (r : W ⟶ X) (q : Z ⟶ Y) (i : X ⟶ L) (j : Y ⟶ M)
    [IsClosedImmersion i.left] [IsClosedImmersion j.left]
    (h₁ : IsPullback u.left r.left a.left i.left)
    (h₂ : IsPullback v.left q.left (u ≫ b).left j.left)
    (z : Points Z)
    (ea : push i (push r (push v z)) = push a (push u (push v z)))
    (eb : push j (push q z) = push b (push u (push v z))) :
    RingHom.ker (F.pull (v ≫ u) z) =
      Ideal.map ((F.pull a (push u (push v z))).comp (identify F ea))
        (RingHom.ker (F.pull i (push r (push v z)))) ⊔
      Ideal.map ((F.pull b (push u (push v z))).comp (identify F eb))
        (RingHom.ker (F.pull j (push q z))) := by
  have hu : IsClosedImmersion u.left := MorphismProperty.of_isPullback h₁.flip inferInstance
  refine (ker_composite F v u z (((hc u hu).2 _).1) _ ?_).trans
    (congrArg (· ⊔ _) (kernel_pullback F hc u r a i h₁ (push v z) ea))
  rw [kernel_pullback F hc v q (u ≫ b) j h₂ z eb,compose,Ideal.map_map]
  rfl

end GeoVolumeTwo.ComplexPoints.Comparison

namespace GeoVolumeTwo.ComplexPoints.Comparison
open Analytification

theorem product_comparison (F : AnalyticFunctor) (hc : closedSubspaces F) : productGerms F := by
  intro X Y Z p q hX hY hpb
  have hZ : good Z := AffineJointProduct.productGood p q hX.out hY.out hpb
  refine ⟨hZ,?_⟩
  have : Fact (good Z) := ⟨hZ⟩
  intro m n i j hi hj
  obtain ⟨a,b,k,hab,hk,ha,hb,W,r,s,u,v,hW,_,hu,hv,_,_,_,hs,hp,_,he⟩ :=
    AffineJointProduct.jointEmbedding p q hX.out hY.out hpb m n i j hi hj
  have : Fact (good W) := ⟨hW⟩
  change A (m+n) ⟶ A m at a
  change A (m+n) ⟶ A n at b
  change W ⟶ A (m+n) at u
  subst k p s
  change (v ≫ u) ≫ a = (v ≫ r) ≫ i at ha
  change (v ≫ u) ≫ b = q ≫ j at hb
  refine ⟨a,b,v ≫ u,hab,ha,hb,?_⟩
  intro z
  refine ⟨((hc (v ≫ u) hk).2 z).1,?_⟩
  have ea : push i (push r (push v z)) = push a (push u (push v z)) :=
    congrArg (fun t => push t z) ha.symm
  have eb : push j (push q z) = push b (push u (push v z)) :=
    congrArg (fun t => push t z) hb.symm
  rw [transport_ideal F ha z (RingHom.ker (F.pull i (push (v ≫ r) z))),
    transport_ideal F hb z (RingHom.ker (F.pull j (push q z)))]
  exact (joint_kernel F hc v u a b r q i j hu hv z ea eb).trans
    (congrArg₂ (· ⊔ ·)
      (Ideal.map_map (I := RingHom.ker (F.pull i (push r (push v z)))) (identify F ea)
        (F.pull a (push u (push v z)))).symm
      (Ideal.map_map (I := RingHom.ker (F.pull j (push q z))) (identify F eb)
        (F.pull b (push u (push v z)))).symm)

end GeoVolumeTwo.ComplexPoints.Comparison

namespace GeoVolumeTwo.ComplexPoints.Holomorphic.Descent
open Analytification
variable {d : ℕ}

/-- The presentation using the affine space itself has no analytic equations. -/
lemma affine_proj_bijective (x : Points (A d)) :
    Function.Bijective (Presentation.affine x).proj := by
  refine ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ?_,Ideal.Quotient.mk_surjective⟩
  rw [Presentation.proj,Ideal.mk_ker,Presentation.ideal,
    (RingHom.injective_iff_ker_eq_bot _).mp (show Function.Injective
      (Presentation.affine x).quotient.hom from Function.injective_id),Ideal.map_bot]

def affineIn (x : Points (A d)) : stalk (coords d x) →+* (chart (A d) x).Ring :=
  ((chart (A d) x).map (Presentation.affine x) (.id x)).comp (Presentation.affine x).proj

lemma affineIn_bijective (x : Points (A d)) : Function.Bijective (affineIn x) :=
  ((chart (A d) x).map_bijective (Presentation.affine x) (.id x)
    Function.bijective_id).comp (affine_proj_bijective x)

lemma affineIn_natural (H : A d ⟶ A d) (x : Points (A d))
    (a : stalk (coords d (push H x))) :
    functor.pull H x (affineIn (push H x) a) = affineIn x (Holomorphic.pull H x a) := by
  let y := push H x
  let P := Presentation.affine x
  let Q := Presentation.affine y
  let f := LocalMap.induced H x
  let u : Substitution P.pos Q.pos :=
    ⟨coordinatesMap H,analytic_map H (coords d x),coordinatesMap_apply H x⟩
  have hu : P.Lifts Q f u := by
    intro b
    exact (congrArg P.proj (pull_reg H x b)).trans (P.regular_apply (f.hom b)).symm
  have he : P.map Q f (Q.proj a) = P.proj (Holomorphic.pull H x a) :=
    P.unique Q f _ u (P.lift_spec Q f) hu a
  change (chart (A d) x).map (chart (A d) y) f
      ((chart (A d) y).map Q (.id y) (Q.proj a)) =
    (chart (A d) x).map P (.id x) (P.proj (Holomorphic.pull H x a))
  rw [← he,Presentation.map_comp,Presentation.map_comp]
  exact DFunLike.congr_fun ((chart (A d) x).map_eq Q _ _ (fun _ => rfl)) _

lemma affine_bijective (H : A d ⟶ A d) (x : Points (A d)) (e : E d ≃L[ℂ] E d)
    (he : fderiv ℂ (coordinatesMap H) (coords d x) = e.toContinuousLinearMap) :
    Function.Bijective (functor.pull H x) := by
  apply (Function.Bijective.of_comp_iff _ (affineIn_bijective (push H x))).mp
  have h : (functor.pull H x) ∘ affineIn (push H x) =
      affineIn x ∘ Holomorphic.pull H x := funext (affineIn_natural H x)
  exact (congrArg Function.Bijective h).mpr ((affineIn_bijective x).comp (pull_bijective H x e he))
end GeoVolumeTwo.ComplexPoints.Holomorphic.Descent

namespace GeoVolumeTwo.ComplexPoints.Holomorphic.Descent
open Analytification
variable {U V W X Y : Variety}

/-- In an algebraic pullback along a closed immersion, the local homeomorphism
property passes to the restriction on complex points. -/
lemma closed_local_homeomorph {a : U ⟶ W} {g : U ⟶ V} {h : W ⟶ Y} {i : V ⟶ Y}
    (sq : IsPullback a.left g.left h.left i.left) (hi : IsClosedImmersion i.left)
    (hh : IsLocalHomeomorph (push h)) : IsLocalHomeomorph (push g) := by
  have : IsClosedImmersion a.left := MorphismProperty.of_isPullback sq.flip hi
  have ha := closed_embedding a
  have comm (u : Points U) : push h (push a u) = push i (push g u) := by
    rw [← push_comp, ← push_comp]
    exact congrArg (fun t : U ⟶ Y => push t u) (Over.OverMorphism.ext sq.w)
  have ho : IsOpenMap (push g) := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := ha.isEmbedding.isInducing.isOpen_iff.mp hS
    suffices push g '' (push a ⁻¹' T) = push i ⁻¹' (push h '' T) by
      rw [this]
      exact (hh.isOpenMap _ hT).preimage (continuousMaps i)
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨push a u,hu,comm u⟩
    · rintro ⟨w,hw,e⟩
      have E : (w : origin ⟶ W).left ≫ h.left = (v : origin ⟶ V).left ≫ i.left :=
        congrArg (fun t : origin ⟶ Y => t.left) e
      let u : Points U := Over.homMk (sq.lift _ _ E) (by
        rw [← Over.w a,← Category.assoc,sq.lift_fst]; exact Over.w (w : origin ⟶ W))
      have hu : push a u = w := Over.OverMorphism.ext (sq.lift_fst ..)
      exact ⟨u,show push a u ∈ T from hu.symm ▸ hw,Over.OverMorphism.ext (sq.lift_snd ..)⟩
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨T,hT,hx,hinj⟩ := hh.isLocallyInjective (push a x)
  have hU := hT.preimage (continuousMaps a)
  refine ⟨_,hU.mem_nhds hx, isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨(continuousMaps g).comp continuous_subtype_val,?_,ho.comp hU.isOpenMap_subtype_val⟩⟩
  intro u v he
  apply Subtype.ext
  apply ha.injective
  apply hinj u.property v.property
  exact (comm u.val).trans ((congrArg (push i) he).trans (comm v.val).symm)

lemma ambient_homeomorph {d : ℕ} (l : W ⟶ A d) (H : A d ⟶ A d)
    (hl : IsOpenImmersion l.left) (he : Etale (l ≫ H).left) :
    IsLocalHomeomorph (push (l ≫ H)) := by
  have hc : IsLocalHomeomorph (coordinatesMap H ∘ coords d ∘ push l) := by
    intro w
    obtain ⟨D,hD⟩ := EtalePolynomialDerivative.invertible l H hl he w
      (coordinatesMap H) (analytic_map H) (coordinatesMap_apply H)
    obtain ⟨e,hz,eh,_⟩ := analytic_inverse (analytic_map H _) D hD
    obtain ⟨j,hj,ej⟩ := ((affineHomeomorph d).isLocalHomeomorph.comp
      (openMaps l hl).isLocalHomeomorph) w
    refine ⟨j.trans e,⟨hj,?_⟩,?_⟩
    · change j w ∈ e.source
      rw [← ej]
      exact hz
    · exact congrArg₂ (fun (b : E d → E d) (c : Points W → E d) => b ∘ c) eh ej
  have e : push (l ≫ H) = (affineHomeomorph d).symm ∘ coordinatesMap H ∘ coords d ∘ push l := by
    funext w
    rw [push_comp]
    exact ((affineHomeomorph d).symm_apply_apply (push H (push l w))).symm.trans
      (congrArg (affineHomeomorph d).symm (coordinatesMap_apply H _).symm)
  rw [e]
  exact (affineHomeomorph d).symm.isLocalHomeomorph.comp hc

lemma etale_topology [hX : Fact (good X)] [hY : Fact (good Y)] (f : X ⟶ Y)
    (hf : Etale f.left) : IsLocalHomeomorph (push f) := by
  intro x
  obtain ⟨U,V,j,k,u,g,d,W,i,l,H,a,_,_,_,hj,hk,hu,eq,hi,hl,he,sq⟩ :=
    EtaleAmbientChart.existsChart f hX.out hY.out hf x
  have hg := closed_local_homeomorph (a := a) (g := g) (i := i) (h := l ≫ H)
    sq hi (ambient_homeomorph l H hl he)
  have hfj : IsLocalHomeomorph (push f ∘ push j) := by
    rw [show push f ∘ push j = push k ∘ push g from
      funext fun v => (push_comp j f v).symm.trans
        ((congrArg (fun t => push t v) eq).trans (push_comp g k v))]
    exact (openMaps k hk).isLocalHomeomorph.comp hg
  have hfj' : IsLocalHomeomorphOn (push f ∘ push j) Set.univ := hfj.isLocalHomeomorphOn
  exact (hfj'.of_comp_right (openMaps j hj).isLocalHomeomorph.isLocalHomeomorphOn)
    x ⟨u,trivial,hu⟩

end GeoVolumeTwo.ComplexPoints.Holomorphic.Descent

namespace GeoVolumeTwo.ComplexPoints.Holomorphic.Descent
open Analytification

lemma ambient_stalk {W : Variety} [Fact (good W)] {d : ℕ} (l : W ⟶ A d) (H : A d ⟶ A d)
    (hl : IsOpenImmersion l.left) (he : Etale (l ≫ H).left) (w : Points W) :
    Function.Bijective (functor.pull (l ≫ H) w) := by
  obtain ⟨e,he'⟩ := EtalePolynomialDerivative.invertible l H hl he w
    (coordinatesMap H) (analytic_map H) (coordinatesMap_apply H)
  rw [Comparison.compose]
  exact ((open_comparison l).2 w).comp (affine_bijective H (push l w) e he')

lemma etale_stalk {X Y : Variety} [hX : Fact (good X)] [hY : Fact (good Y)]
    (f : X ⟶ Y) (hf : Etale f.left) (x : Points X) :
    Function.Bijective (functor.pull f x) := by
  obtain ⟨U,V,j,k,u,g,d,W,i,l,H,a,hU,hV,hW,hj,hk,hu,eq,hi,hl,he,sq⟩ :=
    EtaleAmbientChart.existsChart f hX.out hY.out hf x
  have : Fact (good U) := ⟨hU⟩
  have : Fact (good V) := ⟨hV⟩
  have : Fact (good W) := ⟨hW⟩
  let u : Points U := u
  have hg : Function.Bijective (functor.pull g u) :=
    @Comparison.pullback_bijective functor V (A d) U W _ _ _ _ closed_comparison a g
      (show W ⟶ A d from l ≫ H) i (by exact hi) sq u (ambient_stalk l H hl he (push a u))
  have h : Function.Bijective (functor.pull (j ≫ f) u) := by
    rw [eq,Comparison.compose]
    exact hg.comp ((open_comparison k).2 (push g u))
  rw [Comparison.compose] at h
  have ex : push j u = x := hu
  rw [← ex]
  exact (Function.Bijective.of_comp_iff' ((open_comparison j).2 u) _).mp h

theorem etale_comparison : etaleComparison functor := by
  intro X Y f hX hY hf
  exact ⟨etale_topology f hf,etale_stalk f hf⟩

end GeoVolumeTwo.ComplexPoints.Holomorphic.Descent

namespace GeoVolumeTwo.ComplexPoints
open Holomorphic.Descent

theorem analyticStructure : Analytification.analyticStructure :=
  analyticStructure_of_comparisons etale_comparison
    (Comparison.product_comparison functor closed_comparison)

end GeoVolumeTwo.ComplexPoints
