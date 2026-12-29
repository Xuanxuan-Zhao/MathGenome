import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_BOUNDED_EXTENSION
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CompareNormalization
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.IntegralWeak
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_SINGULAR
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_SINGULAR
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.IntegralWeak
noncomputable section
open CategoryTheory TopologicalSpace Opposite Filter Topology TopCat.Presheaf
universe u
namespace FourVolumes.AN05.NormalizationComparison
variable {X Y Z : TopCat.{u}} {A : ComplexSpace X} {B : ComplexSpace Y} {C : ComplexSpace Z}
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

def restrictRegular (A : ComplexSpace X) (U : Opens X) :=
  (A.ring.obj.map (homOfLE (show regPart A U ≤ U from inf_le_left)).op).hom

lemma boundedRestriction (iw : Expected.integralWeak.{u}) (ha : SpaceReduced A)
    (U : Opens X) (s : Scalars A.ring U) : WeakBound A U (restrictRegular A U s) := by
  intro x hx hs
  obtain ⟨i,_,r,-⟩ := iw A ha x
  obtain ⟨t,e,-⟩ := r U hx s
  exact e ▸ t.property x hx hs

def weakMap (iw : Expected.integralWeak.{u}) (ha : SpaceReduced A) :
    A.ring ⟶ weakSheaf A where
  hom := {
    app := fun U => RingCat.ofHom ((restrictRegular A U.unop).codRestrict
      (weakSections A U.unop) (boundedRestriction iw ha U.unop))
    naturality := by
      intro U V i
      apply RingCat.hom_ext
      apply RingHom.ext
      intro s
      apply Subtype.ext
      change A.ring.obj.map _ (A.ring.obj.map i s) =
        A.ring.obj.map (regIncl A i.unop).op (A.ring.obj.map _ s)
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl }

lemma weakMap_bijective (iw : Expected.integralWeak.{u}) (ha : AnalyticallyNormal A)
    (U : Opens X) : Function.Bijective ((weakMap iw ha.1).hom.app (op U)) := by
  apply app_bijective_of_stalkFunctor_map_bijective
  intro x _
  obtain ⟨i,_,r,inj,_,_,_,sur⟩ := iw A ha.1 x
  have e : (fun a => ((stalkFunctor RingCat x).map (weakMap iw ha.1).hom) a) =
      (fun a => i a) := by
    funext a
    obtain ⟨V,h,s,rfl⟩ := exists_germ_eq A.ring.obj a
    obtain ⟨t,ht,he⟩ := r V h s
    rw [stalkFunctor_map_germ_apply,he]
    exact congrArg (germ (weakSheaf A).obj V x h) (Subtype.ext ht.symm)
  exact (congrArg Function.Bijective e).mpr ⟨inj,sur.mpr (ha.2 x)⟩

lemma extendWeak (iw : Expected.integralWeak.{u}) (ha : AnalyticallyNormal A)
    (U : Opens X) (t : Scalars A.ring (regPart A U)) (ht : WeakBound A U t) :
    ∃! s : Scalars A.ring U, restrictRegular A U s = t := by
  obtain ⟨s,hs⟩ := (weakMap_bijective iw ha U).2 (⟨t,ht⟩ : weakSections A U)
  exact ⟨s,congrArg Subtype.val hs,fun a e =>
    (weakMap_bijective iw ha U).1 ((Subtype.ext e).trans hs.symm)⟩

variable {f : HolomorphicMorphism B A} {g : HolomorphicMorphism C A}

lemma fiber_unique (hg : IsNormalization g) {z w : Z} (hz : g.map z ∈ regularLocus A)
    (e : g.map z = g.map w) : z = w :=
  congrArg Subtype.val (hg.2.2.2.2.1.1.injective
    (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,e ▸ hz⟩) (Subtype.ext e))

lemma unique_map (hf : IsNormalization f) (hg : IsNormalization g)
    (h k : Y ⟶ Z) (p : ∀ y, g.map (h y) = f.map y) (q : ∀ y, g.map (k y) = f.map y) :
    h = k := by
  let := C.hausdorff
  apply TopCat.ext
  apply congrFun (hf.2.2.2.2.2.denseRange_val.equalizer h.hom.continuous k.hom.continuous ?_)
  funext y
  apply fiber_unique hg _ ((p y.val).trans (q y.val).symm)
  rw [p]
  exact y.property


abbrev ordinary (f : HolomorphicMorphism B A) : Set Y := f.map ⁻¹' (regularLocus A : Set X)

def liftRegular (f : HolomorphicMorphism B A) (hg : IsNormalization g) :
    ordinary f → Z := fun y =>
  (((hg.2.2.2.2.1.1.homeomorph _).symm (⟨f.map y.val,y.property⟩ : regularLocus A))).val

lemma lift_over (f : HolomorphicMorphism B A) (hg : IsNormalization g) (y : ordinary f) :
    g.map (liftRegular f hg y) = f.map y.val :=
  congrArg Subtype.val ((hg.2.2.2.2.1.1.homeomorph _).apply_symm_apply
    (⟨f.map y.val,y.property⟩ : regularLocus A))

lemma continuous_lift (f : HolomorphicMorphism B A) (hg : IsNormalization g) :
    Continuous (liftRegular f hg) :=
  continuous_subtype_val.comp ((hg.2.2.2.2.1.1.homeomorph _).symm.continuous.comp
    ((f.map.hom.continuous.comp continuous_subtype_val).subtype_mk fun y => y.property))

/-- No open partition of the regular preimage near a point can have
both sides accumulating at that point. -/
def NoSplit (f : HolomorphicMorphism B A) : Prop :=
  ∀ (y : Y) (U V : Set (ordinary f)), IsOpen U → IsOpen V → Disjoint U V →
    U ∪ V ∈ comap Subtype.val (𝓝 y) →
    U ∈ comap Subtype.val (𝓝 y) ∨ V ∈ comap Subtype.val (𝓝 y)

lemma limit_lift (hf : IsNormalization f) (hg : IsNormalization g)
    (ns : NoSplit f) (y : Y) :
    ∃ z : Z, Tendsto (liftRegular f hg) (comap Subtype.val (𝓝 y)) (𝓝 z) := by
  classical
  let := C.hausdorff
  let L := comap (Subtype.val : ordinary f → Y) (𝓝 y)
  let φ := liftRegular f hg
  have : L.NeBot := hf.2.2.2.2.2.isDenseInducing_val.comap_nhds_neBot y
  let S := {z : Z | g.map z = f.map y}
  have fin : S.Finite := hg.2.2.1.2 _
  have cover (U : Set Z) (ho : IsOpen U) (hc : S ⊆ U) : ∀ᶠ a in L, φ a ∈ U := by
    have ev := (SpaceCharts.properClosed C A g.map hg.2.2.1.1).2 _ U ho hc
    have t : Tendsto (fun a : ordinary f => f.map a.val) L (𝓝 (f.map y)) :=
      (f.map.hom.continuous.tendsto y).comp tendsto_comap
    filter_upwards [t.eventually ev] with a ha
    exact ha (lift_over f hg a)
  obtain ⟨D,hD,hd⟩ := fin.t2_separation
  have freq : ∃ z ∈ S, ∃ᶠ a in L, φ a ∈ D z := by
    by_contra! h
    have ev := cover (⋃ z ∈ S, D z) (isOpen_biUnion fun z _ => (hD z).2)
      (fun z hz => Set.mem_biUnion hz (hD z).1)
    obtain ⟨a,ha,hb⟩ := (ev.and ((eventually_all_finite fin).mpr h)).exists
    obtain ⟨w,hw,hm⟩ := Set.mem_iUnion₂.mp ha
    exact hb w hw hm
  obtain ⟨z,hz,hz'⟩ := freq
  let V := ⋃ w ∈ S \ {z}, D w
  have vo : IsOpen V := isOpen_biUnion fun w _ => (hD w).2
  have dis : Disjoint (D z) V := by
    apply Set.disjoint_left.mpr
    intro a ha hb
    obtain ⟨w,hw,hm⟩ := Set.mem_iUnion₂.mp hb
    exact Set.disjoint_left.mp (hd hz hw.1 (Ne.symm hw.2)) ha hm
  refine ⟨z, tendsto_def.mpr fun N hn => ?_⟩
  obtain ⟨W,sub,wo,zw⟩ := mem_nhds_iff.mp hn
  have ev := cover ((D z ∩ W) ∪ V) (((hD z).2.inter wo).union vo) (by
    intro w hw
    by_cases e : w = z
    · subst w
      exact Or.inl ⟨(hD z).1,zw⟩
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨w,⟨hw,e⟩,(hD w).1⟩))
  have ct := continuous_lift f hg
  rcases ns y (φ ⁻¹' (D z ∩ W)) (φ ⁻¹' V) (((hD z).2.inter wo).preimage ct)
      (vo.preimage ct) ((dis.mono_left Set.inter_subset_left).preimage φ) ev with h|h
  · exact mem_of_superset h fun _ ha => sub ha.2
  · exact (hz' (show ∀ᶠ a in L, φ a ∉ D z from
      mem_of_superset h fun _ ha hb => Set.disjoint_left.mp dis hb ha)).elim

lemma continuous_comparison (hf : IsNormalization f) (hg : IsNormalization g)
    (ns : NoSplit f) : ∃ h : Y ⟶ Z, ∀ y, g.map (h y) = f.map y := by
  let := A.hausdorff
  let := C.hausdorff
  let := SpaceCharts.compactCharts C
  have d : Dense (ordinary f) := hf.2.2.2.2.2
  have ct := d.continuous_extend (limit_lift hf hg ns)
  refine ⟨TopCat.ofHom ⟨_,ct⟩, ?_⟩
  apply congrFun (d.denseRange_val.equalizer (g.map.hom.continuous.comp ct)
    f.map.hom.continuous ?_)
  funext y
  change g.map (d.extend (liftRegular f hg) y.val) = f.map y.val
  rw [d.extend_eq (continuous_lift f hg)]
  exact lift_over f hg y

lemma homeomorph_of_comparisons (hf : IsNormalization f) (hg : IsNormalization g)
    (h : Y ⟶ Z) (k : Z ⟶ Y) (p : ∀ y, g.map (h y) = f.map y)
    (q : ∀ z, f.map (k z) = g.map z) : IsHomeomorph h := by
  have l := unique_map hf hf (h ≫ k) (𝟙 Y) (fun y => (q (h y)).trans (p y)) (fun _ => rfl)
  have r := unique_map hg hg (k ≫ h) (𝟙 Z) (fun z => (p (k z)).trans (q z)) (fun _ => rfl)
  let e : Y ≃ₜ Z := {
    toFun := h
    invFun := k
    left_inv := fun y => ConcreteCategory.congr_hom l y
    right_inv := fun z => ConcreteCategory.congr_hom r z
    continuous_toFun := h.hom.continuous
    continuous_invFun := k.hom.continuous }
  exact e.isHomeomorph

lemma value_exists (A : ComplexSpace X) (x : X) :
    ∃ v : analyticStalk A.ring x →+* ℂ,
      (∀ (U : Opens X) (hx : x ∈ U) (c : ℂ), v (germ A.ring.obj U x hx (A.scalar U c)) = c) ∧
      (∀ a, v a = 0 ↔ ¬ IsUnit a) := by
  obtain ⟨n,e,h⟩ := A.cover x
  obtain ⟨v,_,_,hc,ht,_⟩ := (SpaceCharts.chartAlgebra e ⟨x,h⟩).2
  refine ⟨v,?_,ht⟩
  intro U hx c
  refine Eq.trans (congrArg v ?_) (hc c)
  apply germ_ext A.ring.obj (U ⊓ e.domain) ⟨hx,h⟩ (Opens.infLELeft _ _) (Opens.infLERight _ _)
  rw [A.natural,A.natural]

def value (A : ComplexSpace X) (x : X) := (value_exists A x).choose

lemma value_scalar (A : ComplexSpace X) (U : Opens X) (x : X) (hx : x ∈ U) (c : ℂ) :
    value A x (germ A.ring.obj U x hx (A.scalar U c)) = c :=
  (value_exists A x).choose_spec.1 U hx c

lemma value_proj {n : ℕ} (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain)
    (b : germRing (e.coord x)) : value A x.val (e.proj x b) = germValue _ b := by
  obtain ⟨v,_,hv,hc,ht,_⟩ := (SpaceCharts.chartAlgebra e x).2
  let c := germValue (e.coord x) b
  let t := germ A.ring.obj e.domain x.val x.property (A.scalar e.domain c)
  have h : v (e.proj x b - t) = 0 := by rw [map_sub,hv,hc]; exact sub_self _
  have h' := ((value_exists A x.val).choose_spec.2 _).mpr ((ht _).mp h)
  change value A x.val (e.proj x b - t) = 0 at h'
  rw [map_sub,show value A x.val t = c from value_scalar ..] at h'
  exact sub_eq_zero.mp h'

def eval (A : ComplexSpace X) (U : Opens X) (x : U) :
    Scalars A.ring U →+* ℂ := (value A x.val).comp (germ A.ring.obj U x.val x.property).hom

lemma eval_pull (f : HolomorphicMorphism B A) (U : Opens X) (s : Scalars A.ring U)
    (y : (Opens.map f.map).obj U) :
    eval B _ y (f.pull.hom.app (op U) s) = eval A U ⟨f.map y.val,y.property⟩ s := by
  let x : U := ⟨f.map y.val,y.property⟩
  let c := eval A U x s
  let t := s - A.scalar U c
  have hv : value A x.val (germ A.ring.obj U x.val x.property t) = 0 := by
    dsimp only [t]
    rw [map_sub,map_sub,value_scalar]
    exact sub_self _
  have hn := ((value_exists A x.val).choose_spec.2 _).mp hv
  have hn' := mt (f.localMap y.val _) hn
  have h := ((value_exists B y.val).choose_spec.2 _).mpr hn'
  have eq : analyticPullback B A f.map f.pull y.val (germ A.ring.obj U x.val x.property t) =
      germ B.ring.obj _ y.val y.property (f.pull.hom.app (op U) t) := by
    unfold analyticPullback
    erw [ConcreteCategory.comp_apply,stalkFunctor_map_germ_apply]
    exact ConcreteCategory.congr_hom (stalkPushforward_germ RingCat f.map B.ring.obj U y.val y.property) _
  change value B y.val _ = 0 at h
  rw [eq] at h
  dsimp only [t] at h
  erw [map_sub,f.scalar,map_sub,map_sub,value_scalar] at h
  exact sub_eq_zero.mp h

lemma eval_res {U V : Opens X} (i : V ⟶ U) (x : V) (s : Scalars A.ring U) :
    eval A V x (A.ring.obj.map i.op s) = eval A U (i x) s :=
  congrArg (value A x.val) (germ_res_apply A.ring.obj i x.val x.property s)

lemma regular_germ_zero (U : Opens X) (s : Scalars A.ring U)
    (h : ∀ x : U, eval A U x s = 0) (x : U) (hx : RegularPoint A x.val) :
    germ A.ring.obj U x.val x.property s = 0 := by
  obtain ⟨n,e,he,h0⟩ := hx
  let a : e.domain := ⟨x.val,he⟩
  have oe : IsOpenEmbedding e.coord := by
    refine ⟨e.embedding,?_⟩
    rw [e.image]
    have H : IsEmpty (Fin e.count) := h0.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
    simpa using e.ambient.isOpen
  obtain ⟨V,F,hF,W,i,j,hw,hw'⟩ := SpaceCharts.sectionExtension e a U x.property s
  obtain ⟨ha,ea⟩ := hw' ⟨a.val,hw⟩
  have zero : ambientGerm F V.isOpen hF (e.coord a) ha = 0 := by
    apply Subtype.ext
    change (F : Germ (𝓝 (e.coord a)) ℂ) = ((fun _ : Cn n => (0 : ℂ)) : Germ (𝓝 (e.coord a)) ℂ)
    apply Germ.coe_eq.mpr
    rw [← oe.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (W.isOpen.mem_nhds hw)] with b hb
    obtain ⟨hb',eb⟩ := hw' ⟨b.val,hb⟩
    have z := h ⟨b.val,j hb⟩
    change value A b.val (germ A.ring.obj U b.val (j hb) s) = 0 at z
    rw [eb,value_proj] at z
    exact z
  exact ea.trans ((congrArg (e.proj a) zero).trans (map_zero _))

lemma eval_ext (iw : Expected.integralWeak.{u}) (ha : AnalyticallyNormal A)
    (U : Opens X) (s t : Scalars A.ring U) (h : ∀ x : U, eval A U x s = eval A U x t) :
    s = t := by
  apply (weakMap_bijective iw ha U).1
  apply Subtype.ext
  change restrictRegular A U s = restrictRegular A U t
  rw [← sub_eq_zero,← map_sub]
  apply section_ext A.ring
  intro x hx
  rw [map_zero]
  let i := homOfLE (show regPart A U ≤ U from inf_le_left)
  exact (germ_res_apply A.ring.obj i x hx (s-t)).trans
    (regular_germ_zero U (s-t) (fun y => by rw [map_sub,h,sub_self]) ⟨x,hx.1⟩ hx.2)

lemma morphism_ext (iw : Expected.integralWeak.{u}) (hb : AnalyticallyNormal B)
    (h k : HolomorphicMorphism B C) (e : h.map = k.map) : h = k := by
  cases h with
  | mk a p s l r =>
    cases k with
    | mk b q t m u =>
      change a = b at e
      subst b
      have eq : p = q := by
        ext U v
        apply eval_ext iw hb
        intro y
        exact (eval_pull (B := B) (A := C) ⟨a,p,s,l,r⟩ U.unop v y).trans
          (eval_pull (B := B) (A := C) ⟨a,q,t,m,u⟩ U.unop v y).symm
      subst q
      rfl

lemma comparison_unique (iw : Expected.integralWeak.{u}) (hf : IsNormalization f)
    (hg : IsNormalization g) (h k : HolomorphicMorphism B C)
    (p : NormalizationTriangle f g h) (q : NormalizationTriangle f g k) : h = k := by
  obtain ⟨w,_⟩ := p
  obtain ⟨v,_⟩ := q
  exact morphism_ext iw hf.2.1 h k (unique_map hf hg h.map k.map w v)

lemma triangle_of_points (iw : Expected.integralWeak.{u}) (hb : AnalyticallyNormal B)
    (h : HolomorphicMorphism B C) (p : ∀ y, g.map (h.map y) = f.map y) :
    NormalizationTriangle f g h := by
  refine ⟨p,fun U s => ?_⟩
  apply eval_ext iw hb
  intro y
  rw [eval_pull,eval_pull,eval_res,eval_pull]
  exact congrArg (fun x : U => eval A U x s) (Subtype.ext (p y.val))

lemma pull_bijective (iw : Expected.integralWeak.{u}) (hb : AnalyticallyNormal B)
    (hc : AnalyticallyNormal C) (h : HolomorphicMorphism B C) (k : HolomorphicMorphism C B)
    (l : ∀ y, k.map (h.map y) = y) (r : ∀ z, h.map (k.map z) = z)
    (U : Opens Z) : Function.Bijective (h.pull.hom.app (op U)) := by
  let V := (Opens.map h.map).obj U
  let i : U ⟶ (Opens.map k.map).obj V := homOfLE (by
    intro z hz
    change h.map (k.map z) ∈ U
    rwa [r])
  let inv := fun t : Scalars B.ring V => C.ring.obj.map i.op (k.pull.hom.app (op V) t)
  have hi (t : Scalars B.ring V) (z : U) :
      eval C U z (inv t) = eval B V ⟨k.map z.val,(i z).property⟩ t :=
    (eval_res i z _).trans (eval_pull k V t (i z))
  constructor
  · apply Function.LeftInverse.injective (g := inv)
    intro s
    apply eval_ext iw hc
    intro z
    rw [hi,eval_pull]
    exact congrArg (fun x : U => eval C U x s) (Subtype.ext (r z.val))
  · intro t
    refine ⟨inv t,eval_ext iw hb V _ _ ?_⟩
    intro y
    rw [eval_pull,hi]
    exact congrArg (fun x : V => eval B V x t) (Subtype.ext (l y.val))

open Set
def LocalSection (A : ComplexSpace X) (p : X → ℂ) (x : X) : Prop :=
  ∃ (U : Opens X) (s : Scalars A.ring U), x ∈ U ∧ ∀ y : U, eval A U y s = p y.val

lemma glue (iw : Expected.integralWeak.{u}) (ha : AnalyticallyNormal A)
    (p : X → ℂ) (U : Opens X) (h : ∀ x ∈ U, LocalSection A p x) :
    ∃ s : Scalars A.ring U, ∀ x : U, eval A U x s = p x.val := by
  choose W s m e using fun x : U => h x.val x.property
  let V := fun x : U => W x ⊓ U
  let i := fun x : U => Opens.infLELeft (W x) U
  let j := fun x : U => Opens.infLERight (W x) U
  let t := fun x : U => A.ring.obj.map (i x).op (s x)
  have ht (x : U) (y : V x) : eval A _ y (t x) = p y.val :=
    (eval_res (i x) y _).trans (e x _)
  have comp : IsCompatible A.ring.obj V t := by
    intro x y
    apply eval_ext iw ha
    intro z
    rw [eval_res,ht,eval_res,ht]
    rfl
  obtain ⟨a,eq,_⟩ := TopCat.Sheaf.existsUnique_gluing' A.ring V U j
    (fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,m _,hx⟩) t comp
  refine ⟨a,fun x => ?_⟩
  let y : V x := ⟨x.val,m x,x.property⟩
  exact (eval_res (j x) y a).symm.trans ((congrArg (eval A _ y) (eq x)).trans (ht x y))

lemma local_chart {n : ℕ} (e : AnalyticChart A.toLocalComplexSheaf n)
    (a : e.domain) {p : X → ℂ} (hp : LocalSection A p a.val) :
    ∃ F : Cn n → ℂ, DifferentiableAt ℂ F (e.coord a) ∧
      ∀ᶠ b in 𝓝 a, F (e.coord b) = p b.val := by
  obtain ⟨U,s,h,hs⟩ := hp
  obtain ⟨V,F,hF,W,i,j,hw,hw'⟩ := SpaceCharts.sectionExtension e a U h s
  obtain ⟨ha,_⟩ := hw' ⟨a.val,hw⟩
  refine ⟨F,(powerDifferentiable hF).differentiableAt (V.isOpen.mem_nhds ha),?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (W.isOpen.mem_nhds hw)] with b hb
  obtain ⟨hbV,eb⟩ := hw' ⟨b.val,hb⟩
  exact (value_proj e b (ambientGerm F V.isOpen hF _ hbV)).symm.trans
    ((congrArg (value A b.val) eb.symm).trans (hs ⟨b.val,j hb⟩))

lemma LocalSection.continuousAt {p : X → ℂ} {x : X} (hp : LocalSection A p x) :
    ContinuousAt p x := by
  obtain ⟨n,e,h⟩ := A.cover x
  let a : e.domain := ⟨x,h⟩
  obtain ⟨F,d,eq⟩ := local_chart e a hp
  change Tendsto p (𝓝 a.val) (𝓝 (p a.val))
  rw [← e.domain.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq a,tendsto_map'_iff]
  exact (d.continuousAt.comp e.embedding.continuous.continuousAt).congr eq

lemma eval_residue (A : ComplexSpace X) (U : Opens X) (x : U) (s : Scalars A.ring U) :
    sectionResidue A U x.val x.property s = constantResidue A x.val (eval A U x s) := by
  let t := germ A.ring.obj ⊤ x.val trivial (A.scalar ⊤ (eval A U x s))
  let b := germ A.ring.obj U x.val x.property s
  have hn : ¬ IsUnit (b-t) := ((value_exists A x.val).choose_spec.2 _).mp (by
    change value A x.val (b-t) = 0
    rw [map_sub,show value A x.val t = _ from value_scalar A ⊤ _ trivial (eval A U x s)]
    exact sub_self _)
  change IsLocalRing.residue (LocalAnalyticRing A x.val) b =
    IsLocalRing.residue (LocalAnalyticRing A x.val) t
  rw [← sub_eq_zero,← map_sub]
  exact not_ne_iff.mp (mt (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn)

def asFunction (A : ComplexSpace X) (U : Opens X) (s : Scalars A.ring U) (x : X) : ℂ := by
  classical
  exact if h : x ∈ U then eval A U ⟨x,h⟩ s else 0

lemma asFunction_eq (A : ComplexSpace X) (U : Opens X) (s : Scalars A.ring U)
    {x : X} (h : x ∈ U) : asFunction A U s x = eval A U ⟨x,h⟩ s := dite_eq_left h

lemma local_of_eventually {p q : X → ℂ} {x : X} (hp : LocalSection A p x)
    (e : p =ᶠ[𝓝 x] q) : LocalSection A q x := by
  obtain ⟨U,s,h,hs⟩ := hp
  obtain ⟨W,w,wo,m⟩ := mem_nhds_iff.mp e
  let V : Opens X := ⟨W,wo⟩
  let i := Opens.infLELeft U V
  exact ⟨U ⊓ V,A.ring.obj.map i.op s,⟨h,m⟩,fun y =>
    (eval_res i y s).trans ((hs _).trans (w y.property.2))⟩

lemma local_function (A : ComplexSpace X) (U : Opens X) (s : Scalars A.ring U)
    {x : X} (hx : x ∈ U) : LocalSection A (asFunction A U s) x :=
  ⟨U,s,hx,fun y => (asFunction_eq A U s y.property).symm⟩

lemma chart_diff {n : ℕ} (e : AnalyticChart A.toLocalComplexSheaf n)
    (oe : IsOpenEmbedding e.coord) (a : e.domain) {p : X → ℂ} (hp : LocalSection A p a.val)
    (d : Cn n → e.domain) (hd : Function.LeftInverse d e.coord) :
    DifferentiableAt ℂ (fun z => p (d z).val) (e.coord a) := by
  obtain ⟨F,df,h⟩ := local_chart e a hp
  apply df.congr_of_eventuallyEq
  rw [← oe.map_nhds_eq]
  apply eventually_map.mpr
  filter_upwards [h] with b hb
  rw [hd,hb]

lemma chart_local {n : ℕ} (e : AnalyticChart A.toLocalComplexSheaf n)
    (a : e.domain) {p : X → ℂ} {V : Opens (Cn n)} {F : Cn n → ℂ}
    (hF : HolomorphicOn F V) (ha : e.coord a ∈ V)
    (hp : ∀ᶠ b in 𝓝 a, F (e.coord b) = p b.val) : LocalSection A p a.val := by
  obtain ⟨W,i,s,h,hs⟩ := e.sections V F hF a ha
  apply local_of_eventually (local_function A W s h)
  rw [← e.domain.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq a]
  apply eventually_map.mpr
  filter_upwards [hp,continuous_subtype_val.continuousAt.preimage_mem_nhds
    (W.isOpen.mem_nhds h)] with b hb hw
  obtain ⟨hv,eq⟩ := hs ⟨b.val,hw⟩
  rw [asFunction_eq _ _ _ hw]
  exact (congrArg (value A b.val) eq).trans ((value_proj e b (ambientGerm F V.isOpen hF _ hv)).trans hb)

lemma exceptional_equations (sl : Expected.spaceSingularLocus.{u}) (hf : IsNormalization f)
    (y : Y) : ∃ (W : Opens Y) (k : ℕ) (q : Fin k → Y → ℂ), y ∈ W ∧
      (∀ i z, z ∈ W → LocalSection B (q i) z) ∧
      ∀ z ∈ W, z ∉ ordinary f ↔ ∀ i, q i z = 0 := by
  obtain ⟨V,h,k,s,e⟩ := (sl A hf.1).1 (f.map y)
  let W := (Opens.map f.map).obj V
  let t := fun i => f.pull.hom.app (op V) (s i)
  refine ⟨W,k,fun i => asFunction B W (t i),h,fun i z hz => local_function _ _ _ hz,?_⟩
  intro z hz
  refine (e ⟨f.map z,hz⟩).trans (forall_congr' fun i => ?_)
  exact ((value_exists A (f.map z)).choose_spec.2 _).symm.trans
    (Iff.of_eq <| congrArg (· = (0 : ℂ)) ((eval_pull f V (s i) ⟨z,hz⟩).symm.trans
      (asFunction_eq B W (t i) hz).symm))

lemma regular_extension (sl : Expected.spaceSingularLocus.{u}) (hf : IsNormalization f)
    {U : Opens Y} {p : Y → ℂ} {M : ℝ}
    (hp : ∀ y ∈ U, y ∈ ordinary f → LocalSection B p y)
    (hb : ∀ y ∈ U, y ∈ ordinary f → ‖p y‖ ≤ M)
    (x : Y) (hx : x ∈ U) (hr : RegularPoint B x) :
    ∃ q : Y → ℂ, LocalSection B q x ∧ q =ᶠ[𝓝[ordinary f] x] p := by
  obtain ⟨n,e,he,h0⟩ := hr
  let a : e.domain := ⟨x,he⟩
  have oe : IsOpenEmbedding e.coord := by
    refine ⟨e.embedding,?_⟩
    rw [e.image]
    have : IsEmpty (Fin e.count) := h0.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
    simpa using e.ambient.isOpen
  let : Nonempty e.domain := ⟨a⟩
  let d := Function.invFun e.coord
  have hd : Function.LeftInverse d e.coord := Function.leftInverse_invFun e.embedding.injective
  obtain ⟨W,k,q,hw,hq,eq⟩ := exceptional_equations sl hf x
  let T : Set e.domain := {b | b.val ∈ U ⊓ W}
  let V := e.coord '' T
  have vo : IsOpen V := oe.isOpenMap T ((U ⊓ W).isOpen.preimage continuous_subtype_val)
  let E := {z ∈ V | (d z).val ∉ ordinary f}
  have an : IsAnalyticSubset V E := by
    refine ⟨vo,fun _ h => h.1,fun z hz => ⟨V,vo,hz,Subset.rfl,k,
      fun i w => q i (d w).val,fun i => (holomorphicIff vo).mpr ?_,?_⟩⟩
    · rintro _ ⟨b,hb,rfl⟩
      exact (chart_diff e oe b (hq i b.val hb.2) d hd).differentiableWithinAt
    · rintro _ h
      obtain ⟨b,hb,rfl⟩ := h
      exact (and_iff_right (show e.coord b ∈ V from ⟨b,hb,rfl⟩)).trans
        (eq _ (by rw [hd]; exact hb.2))
  have dense := hf.2.2.2.2.2
  have comp : ∀ z ∈ V, ¬ connectedComponentIn V z ⊆ E := by
    rintro _ ⟨b,hb,rfl⟩ h
    have ev := e.embedding.continuous.continuousAt.preimage_mem_nhds
      (connectedComponentIn_mem_nhds (vo.mem_nhds (show e.coord b ∈ V from ⟨b,hb,rfl⟩)))
    have em : (ordinary f)ᶜ ∈ 𝓝 b.val := by
      rw [← e.domain.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq b]
      apply mem_map.mpr
      exact mem_of_superset ev fun c hc => by
        have m := (h hc).2
        rwa [hd] at m
    exact (mem_closure_iff.mp (dense b.val) _ isOpen_interior
      (mem_interior_iff_mem_nhds.mpr em)).elim fun _ hz => interior_subset hz.1 hz.2
  have diff : IsOpen (V \ E) := by
    have od : IsOpen (ordinary f) := (regularLocus A).isOpen.preimage f.map.hom.continuous
    have seteq : V \ E = e.coord '' (T ∩ Subtype.val ⁻¹' ordinary f) := by
      ext z
      constructor
      · rintro ⟨⟨b,hb,rfl⟩,h⟩
        exact ⟨b,⟨hb,by_contra fun hn => h ⟨⟨b,hb,rfl⟩,by rwa [hd]⟩⟩,rfl⟩
      · rintro ⟨b,⟨hb,h⟩,rfl⟩
        exact ⟨⟨b,hb,rfl⟩,fun hn => hn.2 (by rw [hd]; exact h)⟩
    rw [seteq]
    exact oe.isOpenMap _ (((U ⊓ W).isOpen.preimage continuous_subtype_val).inter
      (od.preimage continuous_subtype_val))
  have data (z : Cn n) (h : z ∈ V \ E) : (d z).val ∈ U ∧ (d z).val ∈ ordinary f := by
    refine ⟨?_,by_contra fun hn => h.2 ⟨h.1,hn⟩⟩
    obtain ⟨b,hb,rfl⟩ := h.1
    rw [hd]
    exact hb.1
  have hol : HolomorphicOn (fun z => p (d z).val) (V \ E) := by
    apply (holomorphicIff diff).mpr
    intro z hz
    obtain ⟨b,hb,rfl⟩ := hz.1
    have m := (data _ hz).2
    rw [hd] at m
    exact (chart_diff e oe b (hp _ hb.1 m) d hd).differentiableWithinAt
  obtain ⟨F,hF,agr,_⟩ := boundedExtension an comp hol fun z _ =>
    ⟨M,mem_of_superset self_mem_nhdsWithin fun w h => hb _ (data w h).1 (data w h).2⟩
  let L : Opens (Cn n) := ⟨V,vo⟩
  obtain ⟨R,i,s,r,hs⟩ := e.sections L F hF a ⟨a,⟨hx,hw⟩,rfl⟩
  refine ⟨asFunction B R s,local_function _ _ _ r,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (R.isOpen.mem_nhds r)]
    with y hy m
  let b : e.domain := ⟨y,i m⟩
  obtain ⟨v,hv⟩ := hs ⟨y,m⟩
  have h := agr (show e.coord b ∈ V \ E from ⟨v,fun h => h.2 (by rw [hd]; exact hy)⟩)
  dsimp only at h
  rw [hd] at h
  rw [asFunction_eq _ _ _ m]
  exact (congrArg (value B y) hv).trans ((value_proj e b (ambientGerm F vo hF _ v)).trans h)

lemma bounded_extend (sl : Expected.spaceSingularLocus.{u}) (iw : Expected.integralWeak.{u})
    (hf : IsNormalization f) {U : Opens Y} {p : Y → ℂ} {M : ℝ}
    (hp : ∀ y ∈ U, y ∈ ordinary f → LocalSection B p y)
    (hb : ∀ y ∈ U, y ∈ ordinary f → ‖p y‖ ≤ M) :
    ∃ s : Scalars B.ring U, ∀ y : U, y.val ∈ ordinary f → eval B U y s = p y.val := by
  let D := ordinary f
  let P := fun y => limUnder (𝓝[D] y) p
  have dense : Dense D := hf.2.2.2.2.2
  have localP : ∀ y ∈ regPart B U, LocalSection B P y := by
    intro y hy
    obtain ⟨q,⟨W,s,m,hs⟩,eq⟩ := regular_extension sl hf hp hb y hy.1 hy.2
    apply local_of_eventually (show LocalSection B q y from ⟨W,s,m,hs⟩)
    obtain ⟨T,ht,to',ty⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp eq)
    filter_upwards [W.isOpen.mem_nhds m,to'.mem_nhds ty] with z hz zt
    have := mem_closure_iff_nhdsWithin_neBot.mp (dense z)
    have cq := (show LocalSection B q z from ⟨W,s,hz,hs⟩).continuousAt
    exact (Tendsto.limUnder_eq ((cq.continuousWithinAt (s := D)).tendsto.congr'
      (eventually_nhdsWithin_iff.mpr (mem_of_superset (to'.mem_nhds zt) ht)))).symm
  obtain ⟨s,hs⟩ := glue iw hf.2.1 P (regPart B U) localP
  have weak : WeakBound B U s := by
    intro x hx _
    refine ⟨U,M,hx,fun y hy yr => ⟨_,eval_residue B _ ⟨y,yr⟩ s,?_⟩⟩
    rw [hs]
    have := mem_closure_iff_nhdsWithin_neBot.mp (dense y)
    obtain ⟨q,hq,eq⟩ := regular_extension sl hf hp hb y hy yr.2
    have t : Tendsto p (𝓝[D] y) (𝓝 (q y)) := hq.continuousAt.continuousWithinAt.tendsto.congr' eq
    change ‖limUnder (𝓝[D] y) p‖ ≤ M
    rw [t.limUnder_eq]
    apply le_of_tendsto t.norm
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hy)]
      with z hz h
    exact hb z h hz
  obtain ⟨a,ha,_⟩ := extendWeak iw hf.2.1 U s weak
  refine ⟨a,fun y hy => ?_⟩
  have dr : Dense (regularLocus B : Set Y) := by
    have h : interior (regularLocus B : Set Y)ᶜ = ∅ := (sl B hf.2.1.1).2.1
    rw [interior_compl] at h
    intro z
    exact by_contra fun hn => Set.notMem_empty z (h ▸ (show z ∈ (closure (regularLocus B : Set Y))ᶜ from hn))
  have := mem_closure_iff_nhdsWithin_neBot.mp (dr y.val)
  have ca := (local_function B U a y.property).continuousAt
  have cp := (hp _ y.property hy).continuousAt
  rw [← asFunction_eq B U a y.property]
  apply tendsto_nhds_unique_of_eventuallyEq ca.continuousWithinAt cp.continuousWithinAt
    (l := 𝓝[(regularLocus B : Set Y)] y.val)
  have od : IsOpen D := (regularLocus A).isOpen.preimage f.map.hom.continuous
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds y.property),
    mem_nhdsWithin_of_mem_nhds (od.mem_nhds hy)] with z hz zu zd
  let b : regPart B U := ⟨z,zu,hz⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp (dense z)
  have eq : P z = p z := (hp z zu zd).continuousAt.continuousWithinAt.tendsto.limUnder_eq
  rw [asFunction_eq _ _ _ zu]
  exact (eval_res (homOfLE (show regPart B U ≤ U from inf_le_left)) b a).symm.trans
    ((congrArg (eval B _ b) ha).trans ((hs b).trans eq))

lemma noSplit (sl : Expected.spaceSingularLocus.{u}) (iw : Expected.integralWeak.{u})
    (hf : IsNormalization f) : NoSplit f := by
  classical
  intro y U V u v dis cov
  let D := ordinary f
  have od : IsOpen D := (regularLocus A).isOpen.preimage f.map.hom.continuous
  let S := Subtype.val '' U
  let T := Subtype.val '' V
  have so := od.isOpenEmbedding_subtypeVal.isOpenMap _ u
  have to' := od.isOpenEmbedding_subtypeVal.isOpenMap _ v
  have st : Disjoint S T := dis.image Subtype.val_injective.injOn (subset_univ _) (subset_univ _)
  let p := fun z : Y => if z ∈ S then (0 : ℂ) else 1
  obtain ⟨L,l,sub⟩ := mem_comap.mp cov
  obtain ⟨W,w,wo,m⟩ := mem_nhds_iff.mp l
  have hp (z : Y) (hz : z ∈ W) (hd : z ∈ D) : LocalSection B p z := by
    have lc (R : Set Y) (o : IsOpen R) (r : z ∈ R) (c : ℂ) (e : ∀ x ∈ R, p x = c) :
        LocalSection B p z :=
      ⟨⟨R,o⟩,B.scalar _ c,r,fun x => (value_scalar B _ _ _ c).trans (e _ x.property).symm⟩
    rcases sub (show (⟨z,hd⟩ : D) ∈ Subtype.val ⁻¹' L from w hz) with h|h
    · exact lc S so ⟨⟨z,hd⟩,h,rfl⟩ 0 fun _ a => ite_eq_left a
    · exact lc T to' ⟨⟨z,hd⟩,h,rfl⟩ 1 fun _ a => ite_eq_right (fun b => disjoint_left.mp st b a)
  obtain ⟨s,hs⟩ := bounded_extend sl iw hf (U := ⟨W,wo⟩) (M := 1) hp
    (fun z _ _ => by dsimp [p]; split <;> simp)
  let q := asFunction B ⟨W,wo⟩ s
  have ct : Tendsto (fun a : D => q a.val) (comap Subtype.val (𝓝 y)) (𝓝 (q y)) :=
    (local_function B ⟨W,wo⟩ s m).continuousAt.tendsto.comp tendsto_comap
  have ev : ∀ᶠ a : D in comap Subtype.val (𝓝 y), q a.val = p a.val := by
    filter_upwards [preimage_mem_comap (wo.mem_nhds m)] with a ha
    exact (asFunction_eq B ⟨W,wo⟩ s ha).trans (hs ⟨a.val,ha⟩ a.property)
  by_contra! h
  have e0 : q y = 0 := by
    apply tendsto_nhds_unique_of_frequently_eq ct tendsto_const_nhds
    intro hn
    apply h.2
    filter_upwards [hn,ev,cov] with a ha he hab
    exact hab.resolve_left fun hu => ha (he.trans (ite_eq_left ⟨a,hu,rfl⟩))
  have e1 : q y = 1 := by
    apply tendsto_nhds_unique_of_frequently_eq ct tendsto_const_nhds
    intro hn
    apply h.1
    filter_upwards [hn,ev,cov] with a ha he hab
    exact hab.resolve_right fun hv => ha (he.trans (ite_eq_right fun b =>
      disjoint_left.mp st b ⟨a,hv,rfl⟩))
  exact zero_ne_one (e0.symm.trans e1)

lemma local_pull_regular (hg : IsNormalization g) (h : Y ⟶ Z)
    (w : ∀ y, g.map (h y) = f.map y) (U : Opens Z) (s : Scalars C.ring U)
    (y : Y) (hy : h y ∈ U) (hr : y ∈ ordinary f) :
    LocalSection B (asFunction C U s ∘ h) y := by
  have ev := (SpaceCharts.properClosed C A g.map hg.2.2.1.1).2 (f.map y) U U.isOpen
    (fun z hz => by
      have e : z = h y := fiber_unique hg (by rw [show g.map z = f.map y from hz]; exact hr)
        (hz.trans (w y).symm)
      exact e.symm ▸ hy)
  obtain ⟨W,sub,o,m⟩ := mem_nhds_iff.mp ev
  let V := (⟨W,o⟩ : Opens X) ⊓ regularLocus A
  let i : (Opens.map g.map).obj V ⟶ U := homOfLE (fun z hz => sub hz.1 (show g.map z = g.map z from rfl))
  obtain ⟨t,ht⟩ := (hg.2.2.2.2.1.2 V inf_le_right).2 (C.ring.obj.map i.op s)
  refine ⟨(Opens.map f.map).obj V,f.pull.hom.app (op V) t,⟨m,hr⟩,fun z => ?_⟩
  let b : (Opens.map g.map).obj V := ⟨h z.val,by
    change g.map (h z.val) ∈ V
    rw [w]
    exact z.property⟩
  have e := eval_pull g V t b
  rw [ht] at e
  have r : (⟨g.map b.val,b.property⟩ : V) = ⟨f.map z.val,z.property⟩ := Subtype.ext (w _)
  rw [r] at e
  exact (eval_pull f V t z).trans (e.symm.trans ((eval_res i b s).trans
    (asFunction_eq C U s (i b).property).symm))

lemma pull_exists (sl : Expected.spaceSingularLocus.{u}) (iw : Expected.integralWeak.{u})
    (hf : IsNormalization f) (hg : IsNormalization g) (h : Y ⟶ Z)
    (w : ∀ y, g.map (h y) = f.map y) (U : Opens Z) (s : Scalars C.ring U) :
    ∃ t : Scalars B.ring ((Opens.map h).obj U), ∀ y : (Opens.map h).obj U,
      eval B _ y t = eval C U ⟨h y.val,y.property⟩ s := by
  let p := asFunction C U s ∘ h
  let V := (Opens.map h).obj U
  have cp (y : Y) (hy : y ∈ V) : ContinuousAt p y :=
    (local_function C U s hy).continuousAt.comp h.hom.continuous.continuousAt
  have loc (y : Y) (hy : y ∈ V) : LocalSection B p y := by
    obtain ⟨W,sub,wo,m⟩ := mem_nhds_iff.mp
      ((cp y hy).norm.eventually (gt_mem_nhds (lt_add_one ‖p y‖)))
    let R : Opens Y := V ⊓ ⟨W,wo⟩
    obtain ⟨a,ha⟩ := bounded_extend sl iw hf (U := R) (p := p) (M := ‖p y‖+1)
      (fun z hz => local_pull_regular hg h w U s z hz.1)
      (fun _ hz _ => le_of_lt (sub hz.2))
    refine ⟨R,a,⟨hy,m⟩,fun z => ?_⟩
    have := mem_closure_iff_nhdsWithin_neBot.mp (hf.2.2.2.2.2 z.val)
    rw [← asFunction_eq B R a z.property]
    apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[ordinary f] z.val)
      (local_function B R a z.property).continuousAt.continuousWithinAt
      (cp z.val z.property.1).continuousWithinAt
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (R.isOpen.mem_nhds z.property)]
      with b hb br
    exact (asFunction_eq B R a br).trans (ha ⟨b,br⟩ hb)
  obtain ⟨t,ht⟩ := glue iw hf.2.1 p V loc
  exact ⟨t,fun y => (ht y).trans (asFunction_eq C U s y.property)⟩

def Respects (B : ComplexSpace Y) (C : ComplexSpace Z) (h : Y ⟶ Z)
    (q : C.ring ⟶ directImage h B.ring) : Prop :=
  ∀ (U : Opens Z) (s : Scalars C.ring U) (y : (Opens.map h).obj U),
    eval B _ y (q.hom.app (op U) s) = eval C U ⟨h y.val,y.property⟩ s

lemma sheaf_pull (sl : Expected.spaceSingularLocus.{u}) (iw : Expected.integralWeak.{u})
    (hf : IsNormalization f) (hg : IsNormalization g) (h : Y ⟶ Z)
    (w : ∀ y, g.map (h y) = f.map y) :
    ∃ q : C.ring ⟶ directImage h B.ring, Respects B C h q := by
  choose t ht using pull_exists sl iw hf hg h w
  let r (U : Opens Z) : Scalars C.ring U →+* Scalars B.ring ((Opens.map h).obj U) := {
    toFun := t U
    map_one' := eval_ext iw hf.2.1 _ _ _ fun y => by rw [ht,map_one,map_one]
    map_mul' := fun a b => eval_ext iw hf.2.1 _ _ _ fun y => by rw [ht,map_mul,map_mul,ht,ht]
    map_zero' := eval_ext iw hf.2.1 _ _ _ fun y => by rw [ht,map_zero,map_zero]
    map_add' := fun a b => eval_ext iw hf.2.1 _ _ _ fun y => by rw [ht,map_add,map_add,ht,ht] }
  refine ⟨⟨⟨fun U => RingCat.ofHom (r U.unop),?_⟩⟩,ht⟩
  intro U V i
  apply RingCat.hom_ext
  apply RingHom.ext
  intro s
  change t V.unop (C.ring.obj.map i s) =
    B.ring.obj.map ((Opens.map h).map i.unop).op (t U.unop s)
  apply eval_ext iw hf.2.1
  intro y
  rw [ht,eval_res ((Opens.map h).map i.unop),ht]
  exact eval_res i.unop _ s

variable {h : Y ⟶ Z} {q : C.ring ⟶ directImage h B.ring}

lemma pull_germ (B : ComplexSpace Y) (C : ComplexSpace Z) (h : Y ⟶ Z)
    (q : C.ring ⟶ directImage h B.ring) (U : Opens Z) (s : Scalars C.ring U)
    (y : Y) (hy : h y ∈ U) :
    analyticPullback B C h q y (germ C.ring.obj U (h y) hy s) =
      germ B.ring.obj ((Opens.map h).obj U) y hy (q.hom.app (op U) s) := by
  unfold analyticPullback
  erw [ConcreteCategory.comp_apply,stalkFunctor_map_germ_apply]
  exact ConcreteCategory.congr_hom (stalkPushforward_germ RingCat h B.ring.obj U y hy) _

lemma respects_local (r : Respects B C h q) (y : Y) (b : analyticStalk C.ring (h y))
    (hu : IsUnit (analyticPullback B C h q y b)) : IsUnit b := by
  obtain ⟨U,m,s,rfl⟩ := exists_germ_eq C.ring.obj b
  rw [pull_germ] at hu
  by_contra hn
  have e := ((value_exists C (h y)).choose_spec.2 _).mpr hn
  exact (hu.map (value B y)).ne_zero ((r U s ⟨y,m⟩).trans e)

lemma respects_scalar (iw : Expected.integralWeak.{u}) (hb : AnalyticallyNormal B)
    (r : Respects B C h q) (U : Opens Z) (c : ℂ) :
    q.hom.app (op U) (C.scalar U c) = B.scalar ((Opens.map h).obj U) c := by
  apply eval_ext iw hb
  intro y
  rw [r U]
  exact (value_scalar C U _ _ c).trans (value_scalar B _ _ _ c).symm


variable {n m : ℕ}

lemma coordinate_lift (r : Respects B C h q)
    (e : AnalyticChart B.toLocalComplexSheaf n) (d : AnalyticChart C.toLocalComplexSheaf m)
    (a : e.domain) (ha : h a.val ∈ d.domain) (j : Fin m) :
    ∃ F : Cn n → ℂ, (∀ᶠ z in 𝓝 (e.coord a), DifferentiableAt ℂ F z) ∧
      ∀ᶠ b in 𝓝 a, ∀ hb : h b.val ∈ d.domain,
        F (e.coord b) = d.coord ⟨h b.val,hb⟩ j := by
  have hol : HolomorphicOn (fun z : Cn m => z j) univ :=
    (holomorphicIff isOpen_univ).mpr (differentiable_apply j).differentiableOn
  obtain ⟨U,i,s,u,hs⟩ := d.sections ⊤ _ hol ⟨h a.val,ha⟩ trivial
  obtain ⟨V,F,hF,W,k,l,w,hw⟩ := SpaceCharts.sectionExtension e a ((Opens.map h).obj U) u
    (q.hom.app (op U) s)
  obtain ⟨v,_⟩ := hw ⟨a.val,w⟩
  refine ⟨F,?_,?_⟩
  · filter_upwards [V.isOpen.mem_nhds (show e.coord a ∈ V from v)] with z hz
    exact (powerDifferentiable hF).differentiableAt (V.isOpen.mem_nhds hz)
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (W.isOpen.mem_nhds w)] with b hb
  intro hd
  obtain ⟨vb,eb⟩ := hw ⟨b.val,hb⟩
  obtain ⟨vc,ec⟩ := hs ⟨h b.val,l hb⟩
  exact (value_proj e b (ambientGerm F V.isOpen hF _ vb)).symm.trans
    ((congrArg (value B b.val) eb.symm).trans ((r U s ⟨b.val,l hb⟩).trans
    ((congrArg (value C (h b.val)) ec).trans
      (value_proj d ⟨h b.val,hd⟩ (ambientGerm _ isOpen_univ hol _ vc)))))

lemma ambient_lift (r : Respects B C h q)
    (e : AnalyticChart B.toLocalComplexSheaf n) (d : AnalyticChart C.toLocalComplexSheaf m)
    (a : e.domain) (ha : h a.val ∈ d.domain) :
    ∃ (V : Set (Cn n)) (F : Cn n → Cn m), e.coord a ∈ V ∧ V ⊆ e.ambient ∧
      HolomorphicMapOn F V ∧ MapsTo F V d.ambient ∧
      ∀ b : e.domain, e.coord b ∈ V → ∃ hb : h b.val ∈ d.domain,
        F (e.coord b) = d.coord ⟨h b.val,hb⟩ := by
  choose f df eq using coordinate_lift r e d a ha
  let F := fun z j => f j z
  have diff : ∀ᶠ z in 𝓝 (e.coord a), DifferentiableAt ℂ F z :=
    (eventually_all.mpr df).mono fun _ hz => differentiableAt_pi.mpr hz
  have agr : ∀ᶠ b in 𝓝 a, ∃ hb : h b.val ∈ d.domain,
      F (e.coord b) = d.coord ⟨h b.val,hb⟩ := by
    filter_upwards [eventually_all.mpr eq,
      (h.hom.continuous.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
        (d.domain.isOpen.mem_nhds ha)] with b he hb
    exact ⟨hb,funext fun j => he j hb⟩
  have hm : F (e.coord a) ∈ d.ambient := by
    obtain ⟨h',he⟩ := agr.self_of_nhds
    rw [he]
    exact d.inside _
  rw [e.embedding.isInducing.nhds_eq_comap,eventually_comap] at agr
  obtain ⟨V,sub,o,mV⟩ := mem_nhds_iff.mp
    (inter_mem (e.ambient.isOpen.mem_nhds (e.inside a))
      (inter_mem (diff.self_of_nhds.continuousAt.preimage_mem_nhds
        (d.ambient.isOpen.mem_nhds hm)) (diff.and agr)))
  refine ⟨V,F,mV,fun _ hz => (sub hz).1,⟨o,fun j => (holomorphicIff o).mpr ?_⟩,
    fun _ hz => (sub hz).2.1,fun b hb => (sub hb).2.2.2 b rfl⟩
  exact fun z hz => (differentiableAt_pi.mp (sub hz).2.2.1 j).differentiableWithinAt

lemma germs_equal (iw : Expected.integralWeak.{u}) (hb : AnalyticallyNormal B)
    (U V : Opens Y) (s : Scalars B.ring U) (t : Scalars B.ring V)
    (y : Y) (hu : y ∈ U) (hv : y ∈ V)
    (eq : asFunction B U s =ᶠ[𝓝 y] asFunction B V t) :
    germ B.ring.obj U y hu s = germ B.ring.obj V y hv t := by
  obtain ⟨W,sub,o,m⟩ := mem_nhds_iff.mp eq
  let R := U ⊓ V ⊓ (⟨W,o⟩ : Opens Y)
  let i : R ⟶ U := homOfLE (le_trans inf_le_left inf_le_left)
  let j : R ⟶ V := homOfLE (le_trans inf_le_left inf_le_right)
  apply germ_ext B.ring.obj R ⟨⟨hu,hv⟩,m⟩ i j
  apply eval_ext iw hb
  intro x
  rw [eval_res,eval_res]
  exact (asFunction_eq B U s (i x).property).symm.trans
    ((sub x.property.2).trans (asFunction_eq B V t (j x).property))

lemma chart_section (e : AnalyticChart B.toLocalComplexSheaf n) (a : e.domain)
    (V : Opens (Cn n)) (F : Cn n → ℂ) (hf : HolomorphicOn F V) (ha : e.coord a ∈ V) :
    ∃ (U : Opens Y) (s : Scalars B.ring U) (hu : a.val ∈ U),
      germ B.ring.obj U a.val hu s = e.proj a (ambientGerm F V.isOpen hf _ ha) ∧
      ∀ y ∈ U, ∃ m : y ∈ e.domain, asFunction B U s y = F (e.coord ⟨y,m⟩) := by
  obtain ⟨U,i,s,u,hs⟩ := e.sections V F hf a ha
  refine ⟨U,s,u,(hs ⟨a.val,u⟩).choose_spec,fun y hy => ⟨i hy,?_⟩⟩
  obtain ⟨v,eq⟩ := hs ⟨y,hy⟩
  exact (asFunction_eq B U s hy).trans ((congrArg (value B y) eq).trans
    (value_proj e ⟨y,i hy⟩ (ambientGerm F V.isOpen hf _ v)))

lemma represented (iw : Expected.integralWeak.{u}) (hb : AnalyticallyNormal B)
    (r : Respects B C h q)
    (e : AnalyticChart B.toLocalComplexSheaf n) (d : AnalyticChart C.toLocalComplexSheaf m)
    (a : e.domain) (ha : h a.val ∈ d.domain) : LocallyRepresented B C h q e d a := by
  obtain ⟨V,F,v,sub,hF,inside,agr⟩ := ambient_lift r e d a ha
  refine ⟨V,F,v,sub,hF,inside,fun y hy => ?_⟩
  obtain ⟨mY,eq⟩ := agr y hy
  refine ⟨mY,eq,?_⟩
  intro g b bg
  let z : d.domain := ⟨h y.val,mY⟩
  obtain ⟨_,G,⟨T,o,t,hG⟩,rfl⟩ := b
  have bg' : G =ᶠ[𝓝 (d.coord z)] g := Germ.coe_eq.mp bg
  have df (x : Cn n) (hx : x ∈ V) : DifferentiableAt ℂ F x :=
    differentiableAt_pi.mpr fun j => (powerDifferentiable (hF.2 j)).differentiableAt
      (hF.1.mem_nhds hx)
  have ct : Tendsto F (𝓝 (e.coord y)) (𝓝 (d.coord z)) := by
    rw [← show F (e.coord y) = d.coord z from eq]
    exact (df _ hy).continuousAt
  let R : Opens (Cn n) := ⟨V ∩ F ⁻¹' T,isOpen_iff_mem_nhds.mpr fun x hx =>
    inter_mem (hF.1.mem_nhds hx.1) ((df x hx.1).continuousAt.preimage_mem_nhds
      (o.mem_nhds hx.2))⟩
  have ry : e.coord y ∈ R := ⟨hy,show F (e.coord y) ∈ T by rw [eq]; exact t⟩
  have hol : HolomorphicOn (G ∘ F) R := (holomorphicIff R.isOpen).mpr fun x hx =>
    (((powerDifferentiable hG).differentiableAt (o.mem_nhds hx.2)).comp x
      (df _ hx.1)).differentiableWithinAt
  refine ⟨ambientGerm _ R.isOpen hol _ ry,Germ.coe_eq.mpr (bg'.comp_tendsto ct),?_⟩
  obtain ⟨U,s,hu,es,hs⟩ := chart_section d z ⟨T,o⟩ G hG t
  obtain ⟨W,l,hw,el,hl⟩ := chart_section e y R _ hol ry
  refine el.symm.trans (Eq.trans ?_ (congrArg (analyticPullback B C h q y.val) es))
  rw [pull_germ]
  apply germs_equal iw hb
  rw [← e.domain.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq y]
  apply eventually_map.mpr
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (W.isOpen.mem_nhds hw), (h.hom.continuous.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
      (U.isOpen.mem_nhds hu),e.embedding.continuous.continuousAt.preimage_mem_nhds
        (hF.1.mem_nhds hy)] with b bw bu bv
  obtain ⟨_,eb⟩ := hl b.val bw
  obtain ⟨m',ec⟩ := hs (h b.val) bu
  have ee : F (e.coord b) = d.coord ⟨h b.val,m'⟩ := (agr b bv).choose_spec
  exact eb.trans ((congrArg G ee).trans (ec.symm.trans
    ((asFunction_eq C U s bu).trans ((r U s ⟨b.val,bu⟩).symm.trans
      (asFunction_eq B ((Opens.map h).obj U) _ (x := b.val) bu).symm))))

lemma comparison_exists (sl : Expected.spaceSingularLocus.{u}) (iw : Expected.integralWeak.{u})
    (hf : IsNormalization f) (hg : IsNormalization g) :
    ∃ H : HolomorphicMorphism B C, ∀ y, g.map (H.map y) = f.map y := by
  obtain ⟨h,w⟩ := continuous_comparison hf hg (noSplit sl iw hf)
  obtain ⟨q,r⟩ := sheaf_pull sl iw hf hg h w
  refine ⟨⟨h,q,respects_scalar iw hf.2.1 r,respects_local r,?_⟩,w⟩
  intro y
  obtain ⟨n,e,m⟩ := B.cover y
  obtain ⟨k,d,l⟩ := C.cover (h y)
  exact ⟨n,k,e,d,m,represented iw hf.2.1 r e d ⟨y,m⟩ l⟩

end FourVolumes.AN05.NormalizationComparison

namespace FourVolumes.AN05
open NormalizationComparison

theorem compareNormalization_conditional (sl : Expected.spaceSingularLocus.{u})
    (iw : Expected.integralWeak.{u}) : Expected.compareNormalization.{u} := by
  intro X Y Z A B C f g hf hg
  obtain ⟨h,p⟩ := comparison_exists sl iw hf hg
  obtain ⟨k,q⟩ := comparison_exists sl iw hg hf
  have tri := triangle_of_points iw hf.2.1 h p
  have l := unique_map hf hf (h.map ≫ k.map) (𝟙 Y) (fun y => (q (h.map y)).trans (p y))
    (fun _ => rfl)
  have r := unique_map hg hg (k.map ≫ h.map) (𝟙 Z) (fun z => (p (k.map z)).trans (q z))
    (fun _ => rfl)
  refine ⟨h,⟨tri,homeomorph_of_comparisons hf hg h.map k.map p q,
    pull_bijective iw hf.2.1 hg.2.1 h k (fun y => ConcreteCategory.congr_hom l y)
      (fun z => ConcreteCategory.congr_hom r z)⟩,?_⟩
  exact fun t ht => comparison_unique iw hf hg t h ht.1 tri

end FourVolumes.AN05

universe v8_closure_a2632377ad334dd9_u0
theorem _root_.«FourVolumes».«AN05».«compareNormalization» : _root_.«FourVolumes».«AN05».«Expected».«compareNormalization».{v8_closure_a2632377ad334dd9_u0} :=
  @_root_.«FourVolumes».«AN05».«compareNormalization_conditional».{v8_closure_a2632377ad334dd9_u0} (@_root_.«FourVolumes».«AN05».«spaceSingularLocus».{v8_closure_a2632377ad334dd9_u0}) (@_root_.«FourVolumes».«AN05».«integralWeak».{v8_closure_a2632377ad334dd9_u0})
