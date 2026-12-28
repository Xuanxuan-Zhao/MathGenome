import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.SingularCell
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.SmallSimplices
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanTestLaws
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RealizationHomotopy

open CategoryTheory Limits Convexity
open Specs.JointFoundations.FND08 (cellDisk cellBoundary cellInclusion)
noncomputable section
namespace JointFoundations.FND08
universe u
namespace CellProof

variable {m : ℕ}
abbrev D (m : ℕ) := cellDisk.{u} m
def punct (m : ℕ) : Set (D.{u} m) :=
  {x | ∃ i j, x.down.weights i < x.down.weights j}

lemma coord (i : Fin (m+1)) : Continuous (fun x : D.{u} m => x.down.weights i) :=
  ((continuous_apply i).comp (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous).comp
    continuous_uliftDown

lemma punct_open (m : ℕ) : IsOpen (punct.{u} m) := by
  simp only [punct, Set.ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_lt (coord i) (coord j)

lemma bd_closed (m : ℕ) : IsClosed (cellBoundary.{u} m) := by
  simp only [cellBoundary, Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq (coord i) continuous_const

lemma bd_sub (m : ℕ) : cellBoundary.{u} m ⊆ punct m := by
  rintro x ⟨i,hi⟩
  by_contra! h
  change ¬ ∃ i j, x.down.weights i < x.down.weights j at h
  push Not at h
  have e (j) := le_antisymm ((h i j).trans_eq hi) (x.down.nonneg j)
  have ht : ∑ j, x.down.weights j = 1 := by simp
  simp [e] at ht

open scoped unitInterval
set_option maxHeartbeats 800000 in
lemma radial (m : ℕ) :
    ∃ H : C(I × punct.{u} m, punct.{u} m), (∀ x, H (0,x) = x) ∧
      (∀ x, (H (1,x)).val ∈ cellBoundary m) ∧
      ∀ s x, x.val ∈ cellBoundary m → H (s,x) = x := by
  let T := I × punct.{u} m
  let a (p : T) (i : Fin (m+1)) := p.2.val.down.weights i
  have ca (i) : Continuous (fun p => a p i) :=
    (coord i).comp (continuous_subtype_val.comp continuous_snd)
  let c (p : T) := Finset.univ.inf' Finset.univ_nonempty (a p)
  have cc : Continuous c :=
    Continuous.finset_inf'_apply (f := fun i p => a p i) Finset.univ_nonempty fun i _ => ca i
  have hc (p) : 0 ≤ c p :=
    Finset.le_inf' _ _ fun i _ => p.2.val.down.nonneg i
  have le (p i) : c p ≤ a p i := Finset.inf'_le _ (Finset.mem_univ i)
  let w (p : T) (i) := a p i - p.1.val * c p
  have hw (p i) : 0 ≤ w p i := sub_nonneg.mpr
    ((mul_le_of_le_one_left (hc p) p.1.property.2).trans (le p i))
  have cw (i) : Continuous (fun p => w p i) :=
    (ca i).sub ((continuous_subtype_val.comp continuous_fst).mul cc)
  let d (p : T) := ∑ i, w p i
  have hd (p : T) : 0 < d p := by
    obtain ⟨i,j,h⟩ := p.2.property
    exact Finset.sum_pos' (fun i _ => hw p i)
      ⟨j, Finset.mem_univ _, (hw p i).trans_lt (sub_lt_sub_right h _)⟩
  let r (p : T) : D m := .up {
    weights := Finsupp.equivFunOnFinite.symm (fun i => w p i / d p)
    nonneg := fun i => by simpa using div_nonneg (hw p i) (hd p).le
    total := by simp [Finsupp.sum_fintype, ← Finset.sum_div, show ∑ i, w p i = d p from rfl,
      (hd p).ne'] }
  have hr (p i) : (r p).down.weights i = w p i / d p := by simp [r]
  have cr : Continuous r := by
    apply continuous_uliftUp.comp (f := fun p => (r p).down)
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    apply continuous_pi
    intro i
    simp only [Function.comp_apply, hr]
    exact (cw i).div (continuous_finsetSum _ fun j _ => cw j) fun p => (hd p).ne'
  have rp (p) : r p ∈ punct m := by
    obtain ⟨i,j,h⟩ := p.2.property
    refine ⟨i,j,?_⟩
    rw [hr,hr]
    exact div_lt_div_of_pos_right (sub_lt_sub_right h _) (hd p)
  have fixed (p : T) (h : p.1.val * c p = 0) : r p = p.2.val := by
    ext i
    simp [hr,d,w,h,a]
  refine ⟨⟨fun p => ⟨r p,rp p⟩, cr.subtype_mk _⟩, fun x => Subtype.ext (fixed (0,x) (by simp)),
    fun x => ?_, fun s x hx => ?_⟩
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (a (1,x))
    refine ⟨i,?_⟩
    change (r (1,x)).down.weights i = 0
    simp [hr,w,c,hi]
  · obtain ⟨i,hi⟩ := hx
    exact Subtype.ext (fixed (s,x) (by rw [le_antisymm ((le (s,x) i).trans_eq hi) (hc _),mul_zero]))

section Attachment
variable {X Y : TopCat.{u}} {f : TopCat.of (cellBoundary m) ⟶ X}
  {l : X ⟶ Y} {r : TopCat.of (D m) ⟶ Y}
  (h : IsPushout f (cellInclusion m) l r)
include h

lemma finalOpen (s : Set Y) (hl : IsOpen (l ⁻¹' s)) (hr : IsOpen (r ⁻¹' s)) : IsOpen s := by
  apply (TopCat.isOpen_iff_of_isColimit _ h.isColimit s).2
  rintro (_|_|_)
  · exact hl.preimage f.hom.continuous
  · exact hl
  · exact hr

lemma normal :
    ∃ k : Y → X ⊕ D m, (∀ x, k (l x) = Sum.inl x) ∧
      ∀ d, d ∉ cellBoundary m → k (r d) = Sum.inr d := by
  classical
  let a : (forget TopCat).obj X ⟶ (X ⊕ D.{u} m) := ↾Sum.inl
  let b : (forget TopCat).obj (TopCat.of (D.{u} m)) ⟶ (X ⊕ D.{u} m) :=
    ↾fun d => if hd : d ∈ cellBoundary m then Sum.inl (f ⟨d,hd⟩) else Sum.inr d
  have e : (forget TopCat).map f ≫ a = (forget TopCat).map (cellInclusion m) ≫ b := by
    ext x
    change Sum.inl (f x) = if hd : x.val ∈ cellBoundary m then Sum.inl (f ⟨x.val,hd⟩) else Sum.inr x.val
    rw [dite_eq_left x.property]
  have H := h.map (forget TopCat)
  refine ⟨H.desc a b e, fun x => ConcreteCategory.congr_hom (H.inl_desc a b e) x, fun d hd => ?_⟩
  exact (ConcreteCategory.congr_hom (H.inr_desc a b e) d).trans (dite_eq_right hd)

lemma casesY (y : Y) : (∃ x, l x = y) ∨ ∃ d, r d = y ∧ d ∉ cellBoundary m := by
  rcases Types.eq_or_eq_of_isPushout' (h.map (forget TopCat)) y with a|⟨d,e,hd⟩
  · exact .inl a
  · exact .inr ⟨d,e,fun b => hd ⟨⟨d,b⟩,rfl⟩⟩

lemma separate (d : D m) (hd : d ∉ cellBoundary m) :
    (∀ x, l x ≠ r d) ∧ ∀ e, r e = r d → e = d := by
  obtain ⟨k,kl,kr⟩ := normal h
  have disj (x) (e : l x = r d) : False := by
    have := (kl x).symm.trans ((congrArg k e).trans (kr d hd))
    contradiction
  refine ⟨disj, fun e he => ?_⟩
  by_cases b : e ∈ cellBoundary m
  · exact (disj (f ⟨e,b⟩) ((ConcreteCategory.congr_hom h.w ⟨e,b⟩).trans he)).elim
  exact Sum.inr.inj ((kr e b).symm.trans ((congrArg k he).trans (kr d hd)))

lemma interior_image (s : Set (D m)) (hs : ∀ d ∈ s, d ∉ cellBoundary m) :
    l ⁻¹' (r '' s) = ∅ ∧ r ⁻¹' (r '' s) = s := by
  constructor
  · exact Set.eq_empty_of_forall_notMem fun x ⟨d,hd,e⟩ => (separate h d (hs d hd)).1 x e.symm
  · exact Set.Subset.antisymm (fun d ⟨e,he,w⟩ =>
      (separate h e (hs e he)).2 d w.symm ▸ he) (Set.subset_preimage_image _ _)

omit h in
abbrev V (m : ℕ) := (cellBoundary.{u} m)ᶜ
omit h in
abbrev U (r : TopCat.of (D m) ⟶ Y) : Set Y := (r '' (punct m)ᶜ)ᶜ

lemma intEmb : Topology.IsOpenEmbedding (fun d : V m => r d.val) := by
  refine .of_continuous_injective_isOpenMap (r.hom.continuous.comp continuous_subtype_val)
    (fun x y e => Subtype.ext ((separate h y.val y.property).2 x.val e)) ?_
  intro s hs
  rw [show (fun d : V m => r d.val) = r ∘ Subtype.val from rfl, Set.image_comp]
  obtain ⟨a,b⟩ := interior_image h (Subtype.val '' s) (by rintro _ ⟨d,_,rfl⟩; exact d.property)
  apply finalOpen h
  · rw [a]; exact isOpen_empty
  · rw [b]; exact (bd_closed m).isOpen_compl.isOpenMap_subtype_val s hs

lemma preU : l ⁻¹' U r = Set.univ ∧ r ⁻¹' U r = punct m := by
  obtain ⟨a,b⟩ := interior_image h (punct m)ᶜ (fun d hd b => hd (bd_sub m b))
  simp [U,Set.preimage_compl,a,b]

lemma openU : IsOpen (U r) :=
  finalOpen h _ (by rw [(preU h).1]; exact isOpen_univ)
    (by rw [(preU h).2]; exact punct_open m)

def lx : X ⟶ TopCat.of (U r) :=
  TopCat.ofHom ⟨fun x => ⟨l x, show x ∈ l ⁻¹' U r by rw [(preU h).1]; trivial⟩,
    l.hom.continuous.subtype_mk _⟩

def rd : TopCat.of (punct m) ⟶ TopCat.of (U r) :=
  TopCat.ofHom ⟨fun x => ⟨r x.val, show x.val ∈ r ⁻¹' U r by rw [(preU h).2]; exact x.property⟩,
    (r.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

omit h in
abbrev bd (m : ℕ) : TopCat.of (cellBoundary.{u} m) ⟶ TopCat.of (punct m) :=
  TopCat.ofHom ⟨Set.inclusion (bd_sub m), continuous_subtype_val.subtype_mk _⟩

lemma along (z : cellBoundary m) : lx h (f z) = rd h (bd m z) :=
  by apply Subtype.ext; exact ConcreteCategory.congr_hom h.w z

lemma casesU (y : U r) : (∃ x, lx h x = y) ∨ ∃ d : punct m, rd h d = y ∧ d.val ∉ cellBoundary m := by
  rcases casesY h y.val with ⟨x,e⟩|⟨d,e,b⟩
  · exact .inl ⟨x,Subtype.ext e⟩
  · have p : d ∈ r ⁻¹' U r := show r d ∈ U r from e.symm ▸ y.property
    rw [(preU h).2] at p
    exact .inr ⟨⟨d,p⟩,Subtype.ext e,b⟩

lemma glue {Z : Type u} [TopologicalSpace Z] (a : C(X,Z)) (b : C(punct m,Z))
    (e : ∀ z, a (f z) = b (bd m z)) :
    ∃ g : C(U r,Z), (∀ x, g (lx h x) = a x) ∧ ∀ d, g (rd h d) = b d := by
  obtain ⟨k,kl,kr⟩ := normal h
  have ex (y : U r) : ∃ z : Z, (∀ x, lx h x = y → z = a x) ∧
      ∀ d : punct m, rd h d = y → z = b d := by
    rcases casesU h y with ⟨x,rfl⟩|⟨d,rfl,hd⟩
    · have inj (x') (w : lx h x' = lx h x) : x' = x :=
        Sum.inl.inj ((kl x').symm.trans ((congrArg k (congrArg Subtype.val w)).trans (kl x)))
      refine ⟨a x, fun x' w => congrArg a (inj x' w).symm, fun d w => ?_⟩
      by_cases p : d.val ∈ cellBoundary m
      · exact (congrArg a (inj _ ((along h ⟨d.val,p⟩).trans w)).symm).trans (e ⟨d.val,p⟩)
      exact ((separate h d.val p).1 x (congrArg Subtype.val w.symm)).elim
    · exact ⟨b d, fun x w => ((separate h d.val hd).1 x (congrArg Subtype.val w)).elim,
        fun d' w => congrArg b (Subtype.ext ((separate h d.val hd).2 d'.val
          (congrArg Subtype.val w))).symm⟩
  choose g hg using ex
  have ga (x) := (hg (lx h x)).1 x rfl
  have gb (d) := (hg (rd h d)).2 d rfl
  refine ⟨⟨g, continuous_def.mpr ?_⟩,ga,gb⟩
  intro s hs
  let A := Subtype.val '' (g ⁻¹' s)
  have mem (y : U r) : y.val ∈ A ↔ g y ∈ s :=
    ⟨fun ⟨z,hz,w⟩ => (Subtype.ext w : z = y) ▸ hz,fun hy => ⟨y,hy,rfl⟩⟩
  have oa : IsOpen A := by
    apply finalOpen h
    · rw [show l ⁻¹' A = a ⁻¹' s from Set.ext fun x => (mem (lx h x)).trans (by rw [ga]; rfl)]
      exact hs.preimage a.continuous
    · rw [show r ⁻¹' A = Subtype.val '' (b ⁻¹' s) from ?_]
      · exact (punct_open m).isOpenMap_subtype_val _ (hs.preimage b.continuous)
      ext d
      constructor
      · intro w
        have p : d ∈ r ⁻¹' U r := by obtain ⟨z,_,hz⟩ := w; exact show r d ∈ U r from hz ▸ z.property
        rw [(preU h).2] at p
        exact ⟨⟨d,p⟩, show b ⟨d,p⟩ ∈ s from (gb ⟨d,p⟩) ▸ (mem (rd h ⟨d,p⟩)).mp w,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact (mem (rd h x)).mpr (by rw [gb]; exact hx)
  simpa only [A, Set.preimage_image_eq _ Subtype.val_injective] using
    oa.preimage (continuous_subtype_val (p := fun y => y ∈ U r))

end Attachment

lemma retractTest {X Y : TopCat.{u}} (i : X ⟶ Y) (p : Y ⟶ X)
    (e : i ≫ p = 𝟙 X) (H : TopCat.Homotopy (𝟙 Y) (p ≫ i)) :
    KanTest (Singular.map i) := by
  apply kanTestOfHomotopyEquivalence
  refine ⟨Singular.map p, ?_, ?_⟩
  · rw [← Functor.map_comp,e,Singular.map_id]
    exact .refl _
  · rw [← Functor.map_comp, ← Singular.map_id Y]
    exact .symm _ _ (.rel _ _ (singularHomotopy H))

lemma radialTest {X Y : TopCat.{u}} {f : TopCat.of (cellBoundary m) ⟶ X}
    {l : X ⟶ Y} {r : TopCat.of (D m) ⟶ Y} (h : IsPushout f (cellInclusion m) l r) :
    KanTest (Singular.map (bd.{u} m)) ∧ KanTest (Singular.map (lx h)) := by
  obtain ⟨H,h0,h1,hfix⟩ := radial.{u} m
  let p : TopCat.of (punct m) ⟶ TopCat.of (cellBoundary m) :=
    TopCat.ofHom ⟨fun d => ⟨(H (1,d)).val,h1 d⟩,
      (continuous_subtype_val.comp (H.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have ep : bd m ≫ p = 𝟙 _ := by
    ext x : 1
    exact Subtype.ext (congrArg (fun t : punct m => t.val) (hfix 1 (bd m x) x.property))
  refine ⟨retractTest _ p ep ⟨H,h0,fun _ => rfl⟩, ?_⟩
  obtain ⟨q,ql,qr⟩ := glue h (ContinuousMap.id X) (p ≫ f).hom
    (fun z => congrArg f (ConcreteCategory.congr_hom ep z).symm)
  let a : C(X,C(I,U r)) := (⟨fun t => lx h t.1, (lx h).hom.continuous.comp continuous_fst⟩ :
    C(X × I,U r)).curry
  let b : C(punct m,C(I,U r)) :=
    (⟨fun t => rd h (H t.swap), (rd h).hom.continuous.comp
      (H.continuous.comp continuous_swap)⟩ : C(punct m × I,U r)).curry
  have e (z) : a (f z) = b (bd m z) := by
    ext s : 1
    change lx h (f z) = rd h (H (s,bd m z))
    rw [hfix _ _ z.property,along]
  obtain ⟨g,gl,gr⟩ := glue h a b e
  refine retractTest _ (TopCat.ofHom q) (by ext x : 1; exact ql x)
    ⟨⟨fun t => g t.2 t.1, g.uncurry.continuous.comp continuous_swap⟩, ?_, ?_⟩
  · intro y
    change g y 0 = y
    rcases casesU h y with ⟨x,rfl⟩|⟨d,rfl,_⟩
    · rw [gl]; rfl
    · rw [gr]; exact congrArg (rd h) (h0 d)
  · intro y
    change g y 1 = lx h (q y)
    rcases casesU h y with ⟨x,rfl⟩|⟨d,rfl,_⟩
    · rw [gl,ql]; rfl
    · rw [gr,qr]; exact (along h (p d)).symm

section Cover
variable {A B : TopCat.{u}} {n : SimplexCategoryᵒᵖ}

lemma sinj (i : A ⟶ B) (hi : Function.Injective i) :
    Function.Injective ((Singular.map i).app n) := by
  intro x y e
  apply (A.toSSetObjEquiv n).injective
  ext t
  exact hi (congrArg (fun z => B.toSSetObjEquiv n z t) e)

lemma sLift (i : A ⟶ B) (hi : Topology.IsEmbedding i) (y : (Singular.obj B).obj n)
    (hy : ∀ t, B.toSSetObjEquiv n y t ∈ Set.range i) :
    ∃ x, (Singular.map i).app n x = y := by
  choose g hg using hy
  have cg : Continuous g := hi.isInducing.continuous_iff.mpr
    (by rw [show i ∘ g = B.toSSetObjEquiv n y from funext hg]
        exact (B.toSSetObjEquiv n y).continuous)
  refine ⟨(A.toSSetObjEquiv n).symm ⟨g,cg⟩, (B.toSSetObjEquiv n).injective ?_⟩
  ext t
  exact hg t

lemma sMono (i : A ⟶ B) (hi : Function.Injective i) : Mono (Singular.map i) :=
  (NatTrans.mono_iff_mono_app _).mpr fun _ => (mono_iff_injective _).mpr (sinj i hi)

set_option maxHeartbeats 800000 in
lemma cover {T W : TopCat.{u}} (i : A ⟶ T) (j : B ⟶ T) (a : W ⟶ A) (b : W ⟶ B)
    (hi : Topology.IsOpenEmbedding i) (hj : Topology.IsOpenEmbedding j)
    (hb : Topology.IsEmbedding b) (e : a ≫ i = b ≫ j)
    (inter : ∀ x, j x ∈ Set.range i → x ∈ Set.range b)
    (all : ∀ t, t ∈ Set.range i ∨ t ∈ Set.range j) :
    ∃ (S : SSet.{u}) (u : Singular.obj A ⟶ S) (v : Singular.obj B ⟶ S)
      (c : S ⟶ Singular.obj T), IsPushout (Singular.map a) (Singular.map b) u v ∧
      u ≫ c = Singular.map i ∧ v ≫ c = Singular.map j ∧ KanTest c := by
  let F : Set (Set T) := {Set.range i, Set.range j}
  let S := smallSimplices T F
  have ri : SSet.Subcomplex.range (Singular.map i) ≤ S := by
    rintro n _ ⟨x,rfl⟩
    exact ⟨Set.range i, by simp [F], fun t => ⟨A.toSSetObjEquiv n x t,rfl⟩⟩
  have rj : SSet.Subcomplex.range (Singular.map j) ≤ S := by
    rintro n _ ⟨x,rfl⟩
    exact ⟨Set.range j, by simp [F], fun t => ⟨B.toSSetObjEquiv n x t,rfl⟩⟩
  let u := SSet.Subcomplex.lift _ ri
  let v := SSet.Subcomplex.lift _ rj
  have eu : u ≫ S.ι = Singular.map i := SSet.Subcomplex.lift_ι _ _
  have ev : v ≫ S.ι = Singular.map j := SSet.Subcomplex.lift_ι _ _
  refine ⟨S.toSSet,u,v,S.ι,?_,eu,ev,smallSimplicesKanTest T F ?_ ?_⟩
  · have sq : Singular.map a ≫ u = Singular.map b ≫ v := by
      rw [← cancel_mono S.ι, Category.assoc,Category.assoc,eu,ev,← Singular.map_comp,
        ← Singular.map_comp,e]
    apply IsPushout.of_forall_isPushout_app
    intro n
    have iu : Function.Injective (u.app n) := fun x y h =>
      sinj i hi.injective (congrArg Subtype.val h)
    have iv : Function.Injective (v.app n) := fun x y h =>
      sinj j hj.injective (congrArg Subtype.val h)
    have := (mono_iff_injective _).mpr iu
    refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ (fun _ _ _ _ => @iv _ _)
    · rw [Types.isPullback_iff]
      refine ⟨NatTrans.congr_app sq n, fun _ _ h => sinj b hb.injective h.2, fun x y h => ?_⟩
      have hxy : (Singular.map i).app n x = (Singular.map j).app n y := congrArg Subtype.val h
      obtain ⟨w,hw⟩ := sLift b hb y (fun t => inter _ ⟨A.toSSetObjEquiv n x t,
        congrArg (fun z => T.toSSetObjEquiv n z t) hxy⟩)
      refine ⟨w,iu ?_,hw⟩
      rw [h,← hw]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq n) w
    · apply Set.eq_univ_of_forall
      intro z
      obtain ⟨s,hs,ht⟩ := z.property
      rcases (show s = Set.range i ∨ s = Set.range j from hs) with rfl|rfl
      · obtain ⟨x,hx⟩ := sLift i hi.toIsEmbedding z.val ht
        exact Or.inl ⟨x,Subtype.ext hx⟩
      · obtain ⟨x,hx⟩ := sLift j hj.toIsEmbedding z.val ht
        exact Or.inr ⟨x,Subtype.ext hx⟩
  · rintro s (rfl|h)
    · exact hi.isOpen_range
    · rw [Set.mem_singleton_iff.mp h]; exact hj.isOpen_range
  · intro t
    rcases all t with h|h
    · exact ⟨_,by simp [F],h⟩
    · exact ⟨_,by simp [F],h⟩
end Cover

lemma testId (X : SSet.{u}) : KanTest (𝟙 X) :=
  kanTestOfHomotopyEquivalence _ (TestProof.iso (Iso.refl X))

set_option maxHeartbeats 1000000 in
lemma compare {B X A W V D U Y S T P : SSet.{u}}
    (f : B ⟶ X) (i : B ⟶ A) (j : B ⟶ D) (w : W ⟶ A) (q : W ⟶ V)
    (x : X ⟶ U) (d : A ⟶ U) (r : D ⟶ Y)
    (a : A ⟶ S) (b : V ⟶ S) (c : S ⟶ D)
    (u : U ⟶ T) (v : V ⟶ T) (t : T ⟶ Y)
    (l : X ⟶ P) (k : D ⟶ P) (p : P ⟶ Y)
    [Mono i] [Mono j] [Mono q]
    (sS : IsPushout w q a b) (sT : IsPushout (w ≫ d) q u v)
    (sP : IsPushout f j l k)
    (ei : i ≫ a ≫ c = j) (ex : f ≫ x = i ≫ d)
    (el : l ≫ p = x ≫ u ≫ t) (ek : k ≫ p = r)
    (ea : a ≫ c ≫ r = d ≫ u ≫ t) (eb : b ≫ c ≫ r = v ≫ t)
    (hi : KanTest i) (hx : KanTest x) (hc : KanTest c) (ht : KanTest t) :
    KanTest p := by
  let L := pushout.inl f i
  let K := pushout.inr f i
  have H : IsPushout f i L K := .of_hasPushout _ _
  have hL : KanTest L := by
    have sq : IsPushout f (𝟙 B) (𝟙 X) f := IsPushout.of_id_fst.flip
    exact kanTestPushout sq H (𝟙 X) i (𝟙 B) L (by simp) rfl (by simp) H.w
      (testId _) hi (testId _)
  let g := H.desc x d ex
  have lg : L ≫ g = x := H.inl_desc _ _ _
  have kg : K ≫ g = d := H.inr_desc _ _ _
  have hg := (kanTestTwoOfThree L g).2.1 hL (by rw [lg]; exact hx)
  let M := pushout.inl (w ≫ K) q
  let N := pushout.inr (w ≫ K) q
  have R : IsPushout (w ≫ K) q M N := .of_hasPushout _ _
  have er : (w ≫ K) ≫ g ≫ u = q ≫ v := by rw [Category.assoc,← Category.assoc K,kg,← Category.assoc,sT.w]
  let z := R.desc (g ≫ u) v er
  have mz : M ≫ z = g ≫ u := R.inl_desc _ _ _
  have nz : N ≫ z = v := R.inr_desc _ _ _
  have hz : KanTest z := kanTestPushout R sT g (𝟙 V) (𝟙 W) z
    (by rw [Category.assoc,kg,Category.id_comp]) (by simp) mz (by simpa using nz)
    hg (testId _) (testId _)
  have er' : w ≫ K ≫ M = q ≫ N := by rw [← Category.assoc,R.w]
  let J := sS.desc (K ≫ M) N er'
  have aj : a ≫ J = K ≫ M := sS.inl_desc _ _ _
  have bj : b ≫ J = N := sS.inr_desc _ _ _
  have R' : IsPushout K a M J := R.of_left' sS
  have R'' := H.paste_vert R'
  have eic : (i ≫ a) ≫ c = j := by rw [Category.assoc,ei]
  have : Mono (i ≫ a) := mono_of_mono_fac eic
  have ec : f ≫ l = (i ≫ a) ≫ c ≫ k := by rw [← Category.assoc,eic,sP.w]
  let y := R''.desc l (c ≫ k) ec
  have ly : (L ≫ M) ≫ y = l := R''.inl_desc _ _ _
  have jy : J ≫ y = c ≫ k := R''.inr_desc _ _ _
  have hy : KanTest y := kanTestPushout R'' sP (𝟙 X) c (𝟙 B) y
    (by simp) (by simpa using eic) (by simpa using ly) jy (testId _) hc (testId _)
  apply (kanTestTwoOfThree y p).2.1 hy
  have eq : y ≫ p = z ≫ t := by
    apply R''.hom_ext
    · rw [← Category.assoc,ly,el,Category.assoc,← Category.assoc M,mz,
        Category.assoc,← Category.assoc L,lg]
    · rw [← Category.assoc,jy,Category.assoc,ek]
      apply sS.hom_ext
      · rw [ea,← Category.assoc a,aj,Category.assoc,← Category.assoc M,mz,
          Category.assoc,← Category.assoc K,kg]
      · rw [eb,← Category.assoc,bj,← Category.assoc,nz]
  rw [eq]
  exact (kanTestTwoOfThree z t).1 hz ht


abbrev incl {T : Type u} [TopologicalSpace T] (s : Set T) : TopCat.of s ⟶ TopCat.of T :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

end CellProof
open CellProof

set_option maxHeartbeats 1200000 in
theorem singularCell : Specs.JointFoundations.FND08.singularCellType.{u} := by
  intro m X Y f l r h P L K sP p hl hk
  let W : Set (V.{u} m) := {d | d.val ∈ punct m}
  let w : TopCat.of W ⟶ TopCat.of (punct m) :=
    TopCat.ofHom ⟨fun d => ⟨d.val.val,d.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let i := incl (punct.{u} m)
  let j := incl (V.{u} m)
  let o := incl (U r)
  have inter (x : V.{u} m) (hx : j x ∈ Set.range i) : x ∈ Set.range (incl W) := by
    obtain ⟨d,e⟩ := hx
    exact ⟨⟨x,show x.val ∈ punct m from (show d.val = x.val from e) ▸ d.property⟩,rfl⟩
  have all (x : D.{u} m) : x ∈ Set.range i ∨ x ∈ Set.range j := by
    by_cases b : x ∈ cellBoundary m
    · exact .inl ⟨⟨x,bd_sub m b⟩,rfl⟩
    · exact .inr ⟨⟨x,b⟩,rfl⟩
  obtain ⟨S,a,b,c,sS,ac,bc,hc⟩ := cover i j w (incl W)
    (punct_open m).isOpenEmbedding_subtypeVal (bd_closed m).isOpen_compl.isOpenEmbedding_subtypeVal
    .subtypeVal rfl inter all
  have inter' (x : V.{u} m) (hx : (j ≫ r) x ∈ Set.range o) : x ∈ Set.range (incl W) := by
    obtain ⟨d,e⟩ := hx
    have hmem : x.val ∈ r ⁻¹' U r := show r x.val ∈ U r from
      (show d.val = r x.val from e) ▸ d.property
    rw [(preU h).2] at hmem
    exact ⟨⟨x,hmem⟩,rfl⟩
  have all' (y : Y) : y ∈ Set.range o ∨ y ∈ Set.range (j ≫ r) := by
    rcases casesY h y with ⟨x,rfl⟩|⟨d,rfl,hd⟩
    · exact .inl ⟨lx h x,rfl⟩
    · exact .inr ⟨⟨d,hd⟩,rfl⟩
  obtain ⟨T,u,v,t,sT,ut,vt,ht⟩ := cover o (j ≫ r) (w ≫ rd h) (incl W)
    (openU h).isOpenEmbedding_subtypeVal (intEmb h) .subtypeVal rfl inter' all'
  rw [Singular.map_comp] at sT
  obtain ⟨hi,hx⟩ := radialTest h
  have mi : Mono (Singular.map (bd.{u} m)) :=
    sMono _ (fun _ _ e => Subtype.ext (congrArg (fun z : punct m => z.val) e))
  have mj : Mono (Singular.map (cellInclusion.{u} m)) := sMono _ Subtype.val_injective
  have mq : Mono (Singular.map (incl W)) := sMono _ Subtype.val_injective
  refine CellProof.compare (Singular.map f) (Singular.map (bd m)) (Singular.map (cellInclusion m))
    (Singular.map w) (Singular.map (incl W)) (Singular.map (lx h)) (Singular.map (rd h))
    (Singular.map r) a b c u v t L K p sS sT sP ?_ ?_ ?_ hk ?_ ?_ hi hx hc ht
  · rw [ac,← Singular.map_comp]; rfl
  · rw [← Singular.map_comp,← Singular.map_comp]
    exact congrArg Singular.map (by ext z : 1; exact along h z)
  · rw [hl,ut,← Singular.map_comp]; rfl
  · rw [← Category.assoc,ac,ut,← Singular.map_comp,← Singular.map_comp]; rfl
  · rw [← Category.assoc,bc,vt,Singular.map_comp]

end JointFoundations.FND08
