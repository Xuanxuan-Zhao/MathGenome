import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.AnnulusCylinder
open Cap Cap.Polar HandleData GlueData SmoothManifolds ModelData Set Filter Topology DGlue
open scoped ContDiff
open private recoverPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
universe u v
abbrev I := unitInterval
abbrev Ends := Fin 2 × U
abbrev circlePlots : Plots U := ambient (fun z : U => plane z)
abbrev cylPlots : Plots (U × I) := pair circlePlots (ambient (Subtype.val : I → ℝ))

def sphere : U ≃ₜ HandleData.Sphere 2 where
  toFun z := ⟨plane z, (plane.norm_map _).trans z.norm_coe⟩
  invFun z := ⟨plane.symm z, by
    change dist (plane.symm z) 0 = 1
    rw [dist_zero_right,plane.symm.norm_map,z.property]⟩
  left_inv z := Subtype.ext (plane.symm_apply_apply _)
  right_inv z := Subtype.ext (plane.apply_symm_apply _)
  continuous_toFun := (plane.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := IsInducing.subtypeVal.continuous_iff.mpr (plane.symm.continuous.comp continuous_subtype_val)

structure Band (N : Body.{u} 2) where
  d : (U × I) ≃ₜ N.X
  plots : ∀ p, matchesAt cylPlots (charts N.smooth) d p
  bd : ∀ p, d p ∈ boundary N.smooth ↔ p.2 = 0 ∨ p.2 = 1

variable {N : Body.{u} 2} {A : Closed.{u} 1}

theorem band (h : Annular N) : Nonempty (Band N) := by
  obtain ⟨a,p,b⟩ := h
  let e := sphere.prodCongr (Homeomorph.refl I)
  exact ⟨⟨e.trans a,fun _ k s f x _ => p _ k s (e ∘ f) x rfl,fun z => b (e z)⟩⟩

def rev (i : Fin 2) : I ≃ₜ I := if i = 0 then Homeomorph.refl _ else unitInterval.symmHomeomorph
@[simp] lemma rev0 (t : I) : rev 0 t = t := rfl
@[simp] lemma rev1 (t : I) : rev 1 t = unitInterval.symm t := rfl

lemma end_inj : Function.Injective (fun i : Fin 2 => rev i 0) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rev,unitInterval.symmHomeomorph]

lemma endOpen (w : Ends ≃ₜ A.X) (i : Fin 2) :
    IsOpenEmbedding (fun z : U => w (i,z)) := by
  apply w.isOpenEmbedding.comp (f := Prod.mk i)
  refine ⟨isEmbedding_prodMkRight i,?_⟩
  rw [show range (Prod.mk i : U → Ends) = Prod.fst ⁻¹' {i} by
    ext ⟨j,z⟩; simp [eq_comm]]
  exact (isOpen_discrete _).preimage continuous_fst

lemma rims (B : Band N) (G : Face N A) (full : range G.map = boundary N.smooth) :
    ∃ w : Ends ≃ₜ A.X, SmoothRims A w ∧ ∀ i z, G.map (w (i,z)) = B.d (z,rev i 0) := by
  have b (x : Ends) : B.d (x.2,rev x.1 0) ∈ range G.map := by
    rw [full,B.bd]
    rcases x with ⟨i,z⟩
    fin_cases i <;> simp [rev,unitInterval.symmHomeomorph]
  choose w hw using b
  have p := C3_1.faceParam G
  have := A.closed.1
  have := N.smooth.topologicalManifold.hausdorff
  have := A.smooth.topologicalManifold.hausdorff
  have emb := (continuous_iff_continuousAt.mpr fun x => (p.sm x).1).isClosedEmbedding p.inj
  have cw : Continuous w := by
    apply emb.isEmbedding.isInducing.continuous_iff.mpr
    rw [show G.map ∘ w = fun x => B.d (x.2,rev x.1 0) from funext hw]
    exact B.d.continuous.comp (continuous_snd.prodMk
      ((continuous_of_discreteTopology (f := fun i => rev i 0)).comp continuous_fst))
  have inj : Function.Injective w := by
    intro x y e
    have t := B.d.injective ((hw x).symm.trans ((congrArg G.map e).trans (hw y)))
    exact Prod.ext (end_inj (congrArg Prod.snd t)) (congrArg Prod.fst t)
  have sur : Function.Surjective w := by
    intro x
    obtain ⟨⟨z,t⟩,h⟩ := B.d.surjective (G.map x)
    have hb : B.d (z,t) ∈ boundary N.smooth := by rw [h,← full]; exact mem_range_self _
    have : ∃ i, rev i 0 = t := by
      rcases (B.bd _).mp hb with e|e
      · exact ⟨0,e.symm⟩
      · exact ⟨1,unitInterval.symm_zero.trans e.symm⟩
    obtain ⟨i,rfl⟩ := this
    exact ⟨(i,z),p.inj ((hw _).trans h)⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective w ⟨inj,sur⟩) cw,
    ?_,fun i z => hw (i,z)⟩
  intro i z k s f x _
  let g := fun a => w (i,f a)
  let l := fun a => (f a,rev i 0)
  have E : G.map ∘ g = B.d ∘ l := funext fun a => hw (i,f a)
  have R : charts A.smooth s g x ↔ charts N.smooth s (G.map ∘ g) x :=
    ⟨smoothPlots p.sm,recoverPlot emb.isEmbedding p.embedding⟩
  rw [E] at R
  refine Iff.trans ?_ ((B.plots _ k s l x rfl).trans R.symm)
  exact ⟨fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => (rev i 0).val,
    contDiffOn_const,.rfl⟩,fun h => h.1⟩

abbrev Half := Ico (0:ℝ) (1/2)
def short (t : Half) : I := ⟨t.val,t.property.1,by linarith [t.property.2]⟩
lemma shortOpen : IsOpenEmbedding short := by
  apply IsOpenEmbedding.inclusion (s := Half) (t := unitInterval)
    (fun t ht => ⟨ht.1,by linarith [ht.2]⟩)
  change IsOpen {t : I | t.val ∈ Half}
  rw [show {t : I | t.val ∈ Half} = {t : I | t.val < 1/2} by
    ext t; exact and_iff_right t.property.1]
  exact isOpen_lt continuous_subtype_val continuous_const

lemma revPlot {d : ℕ} {s : Set (ModelData.Euclidean d)} (i : Fin 2) (f : s → I) (x : s) :
    ambient Subtype.val s f x ↔ ambient Subtype.val s (rev i ∘ f) x := by
  unfold rev
  split
  · exact Iff.rfl
  constructor
  · rintro ⟨V,o,m,g,c,e⟩
    exact ⟨V,o,m,fun y => 1-g y,contDiffOn_const.sub c,e.fun_comp (fun t => 1-t)⟩
  · rintro ⟨V,o,m,g,c,e⟩
    refine ⟨V,o,m,fun y => 1-g y,contDiffOn_const.sub c,?_⟩
    filter_upwards [e] with y hy
    change g y.val = 1 - (f y).val at hy
    exact (congrArg (fun t => 1-t) hy).trans (sub_sub_cancel _ _)

def enter (w : Ends ≃ₜ A.X) (p : A.X × Half) : U × I :=
  ((w.symm p.1).2,rev (w.symm p.1).1 (short p.2))

lemma enter_eq (w : Ends ≃ₜ A.X) (i : Fin 2) (z : U) (t : Half) :
    enter w (w (i,z),t) = (z,rev i (short t)) := by simp [enter]

lemma enterOpen (w : Ends ≃ₜ A.X) : IsOpenEmbedding (enter w) := by
  have E (i : Fin 2) : IsOpenEmbedding
      (enter w ∘ Prod.map (fun z => w (i,z)) (id : Half → Half)) := by
    rw [show enter w ∘ Prod.map (fun z => w (i,z)) (id : Half → Half) =
        Prod.map (id : U → U) (rev i ∘ short) from funext fun p => enter_eq w i p.1 p.2]
    exact IsOpenEmbedding.id.prodMap ((rev i).isOpenEmbedding.comp shortOpen)
  have H (p) : map (enter w) (𝓝 p) = 𝓝 (enter w p) := by
    rcases p with ⟨a,t⟩
    obtain ⟨⟨i,z⟩,rfl⟩ := w.surjective a
    have h := (E i).map_nhds_eq (z,t)
    rw [← map_map,((endOpen w i).prodMap (IsOpenEmbedding.id (X := Half))).map_nhds_eq] at h
    exact h
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun x => (H x).le) ?_
    (isOpenMap_iff_nhds_le.mpr fun x => (H x).ge)
  rintro ⟨a,t⟩ ⟨b,s⟩
  obtain ⟨⟨i,z⟩,rfl⟩ := w.surjective a
  obtain ⟨⟨j,y⟩,rfl⟩ := w.surjective b
  rw [enter_eq,enter_eq,Prod.mk.injEq]
  rintro ⟨rfl,h⟩
  have ij : i = j := by
    have e := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> first | rfl | (change t.val = 1-s.val at e; linarith [t.property.2,s.property.2]) | (change 1-t.val = s.val at e; linarith [t.property.2,s.property.2])
  subst j
  rw [shortOpen.injective ((rev i).injective h)]

/-- Use disjoint half-open strips at both ends, with the face itself as base. -/
def productCollar (B : Band N) (G : Face N A) (w : Ends ≃ₜ A.X)
    (hw : SmoothRims A w) (base : ∀ i z, G.map (w (i,z)) = B.d (z,rev i 0)) :
    Collar A.smooth N G.map where
  width := 1/2
  pos := by norm_num
  j := B.d ∘ enter w
  base a := by
    obtain ⟨⟨i,z⟩,rfl⟩ := w.surjective a
    rw [Function.comp_apply,enter_eq,base]
    rfl
  inward := by
    rintro ⟨a,t⟩
    obtain ⟨⟨i,z⟩,rfl⟩ := w.surjective a
    rw [Function.comp_apply,enter_eq,B.bd]
    have n : short t ≠ 1 := fun e => by
      have h : t.val = 1 := congrArg Subtype.val e
      linarith [t.property.2]
    have h : short t = 0 ↔ t.val = 0 := Subtype.ext_iff
    fin_cases i <;> simp [rev,unitInterval.symmHomeomorph,n,h]
  product := by
    refine ⟨B.d.isOpenEmbedding.comp (enterOpen w),?_⟩
    intro _ k s f x _
    have step (c : ContinuousAt (Prod.fst ∘ f) x) :
        pair (charts A.smooth) (ambient Subtype.val) s f x ↔
          charts N.smooth s ((B.d ∘ enter w) ∘ f) x := by
      let q := w.symm ∘ Prod.fst ∘ f
      let i := (q x).1
      let v := fun y => (q y).2
      let t := short ∘ Prod.snd ∘ f
      let l := fun y => (v y,rev i (t y))
      have cq : ContinuousAt q x := w.symm.continuous.continuousAt.comp c
      have ev : (fun y => (i,v y)) =ᶠ[𝓝 x] q := by
        filter_upwards [cq.fst.eventually ((isOpen_discrete {i}).mem_nhds
          (show (q x).1 ∈ {i} from rfl))] with y hy
        exact Prod.ext (show i = (q y).1 from Eq.symm hy) rfl
      have e : (fun y => w (i,v y)) =ᶠ[𝓝 x] Prod.fst ∘ f :=
        (ev.fun_comp w).trans (Eventually.of_forall fun y => w.apply_symm_apply _)
      have E : l =ᶠ[𝓝 x] enter w ∘ f := by
        filter_upwards [e] with y hy
        change (v y,rev i (short (f y).2)) = enter w ((f y).1,(f y).2)
        rw [← show w (i,v y) = (f y).1 from hy,enter_eq]
      exact (and_congr (((hw i _ k s v x rfl).trans (chartsCongr A.smooth e)).symm)
        (revPlot i t x)).trans ((B.plots _ k s l x rfl).trans (chartsCongr N.smooth (E.fun_comp B.d)))
    exact ⟨fun h => (step h.1.1).mp h,fun h => (step
      (((B.d.isOpenEmbedding.comp (enterOpen w)).isInducing.continuousAt_iff.mpr h.1).fst)).mpr h⟩

structure Aligned (G : Face N A) (C : Collar A.smooth N G.map) extends Band N where
  w : Ends ≃ₜ A.X
  sm : SmoothRims A w
  base : ∀ i z, G.map (w (i,z)) = d (z,rev i 0)
  r : ℝ
  pos : 0 < r
  eq : ∀ i z (t : I) (s : Ico (0:ℝ) C.width), t.val = s.val → t.val < r →
    d (z,rev i t) = C.j (w (i,z),s)

lemma align (G : Face N A) (C : Collar A.smooth N G.map)
    (full : range G.map = boundary N.smooth) (h : Annular N) : Nonempty (Aligned G C) := by
  obtain ⟨B⟩ := band h
  obtain ⟨w,hw,b⟩ := rims B G full
  let c := productCollar B G w hw b
  have := A.closed.1
  obtain ⟨F,r,hF,_,fix,pos,small,_,eq⟩ := CollarComparison.compareCollars c C univ
    isCompact_univ univ isOpen_univ (subset_univ _)
  obtain ⟨g,hg,l,j⟩ := hF.2
  let e : N.X ≃ₜ N.X := ⟨⟨F,g,l,j⟩,continuous_iff_continuousAt.mpr fun x => (hF.1 x).1,
    continuous_iff_continuousAt.mpr fun x => (hg x).1⟩
  have fixed (a) : e (G.map a) = G.map a := fix ⟨a,mem_univ _,rfl⟩
  refine ⟨⟨⟨B.d.trans e,fun _ k s f x _ =>
    (B.plots _ k s f x rfl).trans (diffeoPlots hF (B.d ∘ f) x),?_⟩,
    w,hw,?_,r,pos,?_⟩⟩
  · intro p
    change e (B.d p) ∈ boundary N.smooth ↔ _
    rw [← B.bd,← full]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,e.injective ((fixed a).trans ha)⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,by rw [← ha,fixed]⟩
  · intro i z
    exact ((fixed _).symm.trans (congrArg e (b i z)))
  · intro i z t s et ht
    let a : Half := ⟨t.val,t.property.1,ht.trans_le small⟩
    have H := eq (w (i,z)) (mem_univ _) a s et ht
    change F (B.d (enter w (w (i,z),a))) = _ at H
    rw [enter_eq] at H
    exact H


/-- A circle diffeomorphism in the induced plot structure. Both orientations are allowed. -/
structure Rotation where
  e : U ≃ₜ U
  plots : ∀ p, matchesAt circlePlots circlePlots e p

namespace Rotation
def symm (a : Rotation) : Rotation where
  e := a.e.symm
  plots := by
    intro _ k s f x _
    have h := a.plots _ k s (a.e.symm ∘ f) x rfl
    rw [show a.e ∘ a.e.symm ∘ f = f from funext fun y => a.e.apply_symm_apply _] at h
    exact h.symm

def trans (a b : Rotation) : Rotation :=
  ⟨a.e.trans b.e,fun _ k s f x _ =>
    (a.plots _ k s f x rfl).trans (b.plots _ k s (a.e ∘ f) x rfl)⟩

def same : Rotation := ⟨Homeomorph.refl _,fun _ _ _ _ _ _ => Iff.rfl⟩

lemma regular (a : Rotation) {w : Ends ≃ₜ A.X} (hw : SmoothRims A w) : Regular a.e := by
  let b := ((Homeomorph.refl (Fin 2)).prodCongr a.e).trans w
  have hb : SmoothRims A b := fun i _ k s f x _ =>
    (a.plots _ k s f x rfl).trans (hw i _ k s (a.e ∘ f) x rfl)
  apply regularOfSmooth hw (Rims.rimSmooth hw hb) (i := 0) (j := 0)
  intro z
  rw [Function.comp_apply,w.symm_apply_apply]
  rfl
end Rotation

variable {D : Input.{u} 1}
abbrev LeftBand (D : Input.{u} 1) := Aligned D.F D.L
abbrev RightBand (D : Input.{u} 1) := Aligned D.G D.R

lemma identify (L : LeftBand D) (R : RightBand D) :
    ∃ (σ : Equiv.Perm (Fin 2)) (a : Fin 2 → Rotation),
      ∀ i z, D.h (L.w (i,z)) = R.w (σ i,(a i).e z) := by
  obtain ⟨g,hg,l,r⟩ := D.diffeo.2
  let H : D.A.X ≃ₜ D.B.X := ⟨⟨D.h,g,l,r⟩,
    continuous_iff_continuousAt.mpr fun x => (D.diffeo.1 x).1,
    continuous_iff_continuousAt.mpr fun x => (hg x).1⟩
  let F := (L.w.trans H).trans R.w.symm
  obtain ⟨σ,b,hb⟩ := decompose F
  have E (i z) : D.h (L.w (i,z)) = R.w (σ i,b i z) := by
    rw [← hb]; exact (R.w.apply_symm_apply _).symm
  have C (i) : Continuous (b i) := by
    have e : (b i : U → U) = fun z => (F (i,z)).2 := funext fun z => by rw [hb]
    rw [e]
    exact (F.continuous.comp (continuous_const.prodMk continuous_id)).snd
  let a (i) := Continuous.homeoOfEquivCompactToT2 (f := b i) (C i)
  have p (i) : ∀ z, matchesAt circlePlots circlePlots (a i) z := by
    intro z k s f x _
    have h := (L.sm i _ k s f x rfl).trans (diffeoPlots D.diffeo ((fun z => L.w (i,z)) ∘ f) x)
    rw [show D.h ∘ (fun z => L.w (i,z)) ∘ f =
      (fun z => R.w (σ i,z)) ∘ (a i ∘ f) from funext fun y => E _ _] at h
    exact h.trans (R.sm (σ i) _ k s (a i ∘ f) x rfl).symm
  exact ⟨σ,fun i => ⟨a i,p i⟩,E⟩

lemma pointPlot {d : ℕ} {s : Set (ModelData.Euclidean d)} (f : s → ℝ) (x : s)
    (c : ContinuousAt f x) : ambient id s f x ↔ circlePlots s (point ∘ f) x := by
  constructor
  · rintro ⟨W,o,m,F,k,e⟩
    exact ⟨W,o,m,_,(plane.contDiff.comp ray_smooth).comp_contDiffOn k,
      e.fun_comp (plane ∘ ray)⟩
  · intro h
    let b := f x
    let W : Set (V 2) := {v | plane.symm v / ray b ∈ Complex.slitPlane}
    have o : IsOpen W := Complex.isOpen_slitPlane.preimage (plane.symm.continuous.div_const _)
    have m : plane (point (f x)) ∈ W := by
      change plane.symm (plane (ray b)) / ray b ∈ Complex.slitPlane
      rw [plane.symm_apply_apply,div_self (ray_ne _)]
      exact Complex.one_mem_slitPlane
    change ambient (fun z => plane (point z)) s f x at h
    apply DiskAtlas.post h (T := Polar.angle b ∘ plane.symm) o m
    · exact fun v hv => ((angle_smooth (a := b) (z := plane.symm v) hv).comp v
        plane.symm.contDiff.contDiffAt).contDiffWithinAt
    filter_upwards [c.eventually (angle_ray b)] with y hy
    change Polar.angle b (plane.symm (plane (ray (f y)))) = f y
    rw [plane.symm_apply_apply]
    exact hy

section Charts
variable {X : Type u} [TopologicalSpace X] {k : ModelKind} {S : Manifold 2 k X}

def Param (S : Manifold 2 k X) (q : U → ℝ → X) (z : ℝ × ℝ) :=
  ∃ W : Set (ℝ × ℝ), IsOpen W ∧ z ∈ W ∧
    openProduct (ambient Subtype.val) (charts S)
      (fun w : W => q (point w.val.1) w.val.2)

lemma pushOpen {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {i : Y → X} {j : Z → Y} (hi : IsEmbedding i) (hj : IsOpenEmbedding j)
    (h : ∀ z, range i ∈ 𝓝 (i (j z))) : IsOpenEmbedding (i ∘ j) := by
  refine isOpenEmbedding_iff_isEmbedding_isOpenMap.mpr
    ⟨hi.comp hj.isEmbedding,isOpenMap_iff_nhds_le.mpr fun z => ?_⟩
  rw [← map_map,hj.map_nhds_eq,hi.map_nhds_of_mem _ (h z)]
  exact le_rfl

lemma liftOpen {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {i : Y → X} (hi : IsEmbedding i) (j : Z → Y) (h : IsOpenEmbedding (i ∘ j)) :
    IsOpenEmbedding j := by
  refine ⟨IsEmbedding.of_comp (hi.isInducing.continuous_iff.mpr h.continuous)
    hi.continuous h.isEmbedding,?_⟩
  have e : range j = i ⁻¹' range (i ∘ j) := by
    ext y
    simp [Function.comp_def,hi.injective.eq_iff]
  rw [e]
  exact h.isOpen_range.preimage hi.continuous

lemma coordPlot {T : Set ℝ} {P : Set (ℝ × ℝ)} (u b : ℝ) (hu : u ≠ 0)
    (m : ∀ p : P, u*p.val.2+b ∈ T) (a : Rotation)
    (j : P → U × T) (hj : IsOpenEmbedding j)
    (e : ∀ p, j p = (a.e (point p.val.1),⟨u*p.val.2+b,m p⟩)) :
    ∀ p, matchesAt (ambient Subtype.val) (pair circlePlots (ambient Subtype.val)) j p := by
  intro _ d s f x _
  have step (c : ContinuousAt f x) :
      ambient Subtype.val s f x ↔ pair circlePlots (ambient Subtype.val) s (j ∘ f) x := by
    let g := fun y => (f y).val.1
    have h := (pointPlot g x (continuousAt_subtype_val.comp c).fst).trans
      (a.plots _ d s (point ∘ g) x rfl)
    rw [show a.e ∘ point ∘ g = Prod.fst ∘ j ∘ f from funext fun y =>
      congrArg Prod.fst (e (f y)).symm] at h
    constructor
    · rintro ⟨V,o,mv,F,k,E⟩
      refine ⟨h.mp ⟨V,o,mv,_,k.fst,E.fun_comp Prod.fst⟩,V,o,mv,
        fun z => u*(F z).2+b,(contDiffOn_const.mul k.snd).add contDiffOn_const,?_⟩
      filter_upwards [E] with y hy
      change u*(F y.val).2+b = (j (f y)).2.val
      rw [e,show F y.val = (f y).val from hy]
    · rintro ⟨a1,V,o,mv,F,k,E⟩
      obtain ⟨Z,oZ,mZ,G,kG,eG⟩ := h.mpr a1
      refine ⟨Z ∩ V,oZ.inter o,⟨mZ,mv⟩,fun z => (G z,(F z-b)/u),
        (kG.mono inter_subset_left).prodMk
          (((k.mono inter_subset_right).sub contDiffOn_const).div_const _),?_⟩
      filter_upwards [E,eG] with y hy ey
      change F y.val = (j (f y)).2.val at hy
      rw [e] at hy
      exact Prod.ext ey (show (F y.val-b)/u = (f y).val.2 by
        rw [hy]; dsimp; rw [add_sub_cancel_right]; field_simp)
  constructor
  · intro h
    apply (step _).mp h
    obtain ⟨V,o,mv,F,k,E⟩ := h
    exact IsInducing.subtypeVal.continuousAt_iff.mpr
      (((k.contDiffAt (o.mem_nhds mv)).continuousAt.comp continuousAt_subtype_val).congr E)
  · intro h
    apply (step _).mpr h
    apply hj.isInducing.continuousAt_iff.mpr
    obtain ⟨⟨V,o,mv,F,k,E⟩,Z,oZ,mZ,G,kG,eG⟩ := h
    exact Tendsto.prodMk_nhds
      ((plane.isometry.isEmbedding.comp IsEmbedding.subtypeVal).isInducing.continuousAt_iff.mpr
      (((k.contDiffAt (o.mem_nhds mv)).continuousAt.comp continuousAt_subtype_val).congr E))
      (IsInducing.subtypeVal.continuousAt_iff.mpr
      (((kG.contDiffAt (oZ.mem_nhds mZ)).continuousAt.comp continuousAt_subtype_val).congr eG))

lemma patch {T : Set ℝ} (q : U → ℝ → X) (j : U × T → X)
    (hj : IsEmbedding j)
    (p : ∀ z, matchesAt (pair circlePlots (ambient Subtype.val)) (charts S) j z)
    (z : ℝ × ℝ) (a : Rotation) (u b : ℝ) (hu : u ≠ 0)
    (h : ∀ᶠ t in 𝓝 z.2, ∃ ht : u*t+b ∈ T, ∀ y,
      q y t = j (a.e y,⟨u*t+b,ht⟩) ∧ range j ∈ 𝓝 (q y t)) :
    Param S q z := by
  obtain ⟨e,m,he⟩ := _root_.Circle.isCoveringMap_exp.isLocalHomeomorph z.1
  obtain ⟨W,sub,o,hz⟩ := mem_nhds_iff.mp (inter_mem
    (continuousAt_fst  (p := z) |>.preimage_mem_nhds (e.open_source.mem_nhds m))
    (continuousAt_snd  (p := z) |>.preimage_mem_nhds h))
  have M (w : W) := (sub w.property).2
  let l : W → U × T := fun w => (a.e (point w.val.1),⟨u*w.val.2+b,(M w).choose⟩)
  have E (w : W) (y) := (M w).choose_spec y
  have lo : IsOpenEmbedding l := by
    let r : W → e.source × ℝ := fun w => (⟨w.val.1,(sub w.property).1⟩,w.val.2)
    have ro : IsOpenEmbedding r := (e.open_source.isOpenEmbedding_subtypeVal.prodMap
      IsOpenEmbedding.id).of_comp r o.isOpenEmbedding_subtypeVal
    have po : IsOpenEmbedding (fun t : e.source => point t.val) := by
      change IsOpenEmbedding (fun t : e.source => _root_.Circle.exp t.val)
      rw [he]
      exact e.isOpenEmbedding_restrict
    let H := (Homeomorph.mulLeft₀ u hu).trans (Homeomorph.addRight b)
    exact liftOpen (IsEmbedding.id.prodMap IsEmbedding.subtypeVal) l
      (((a.e.isOpenEmbedding.comp po).prodMap H.isOpenEmbedding).comp ro)
  refine ⟨W,o,hz,?_⟩
  rw [show (fun w : W => q (point w.val.1) w.val.2) = j ∘ l from
    funext fun w => (E w _).1]
  refine ⟨pushOpen hj lo (fun w => ?_),fun w d s f x _ =>
    (coordPlot u b hu (fun w => (M w).choose) a l lo (fun _ => rfl) _ d s f x rfl).trans
      (p _ d s (l ∘ f) x rfl)⟩
  exact (E w (point w.val.1)).1 ▸ (E w (point w.val.1)).2
end Charts

section Traverse
variable {X : Type u}
def clip : ℝ → I := Set.projIcc 0 1 zero_le_one
lemma clip_eq {s : ℝ} (h : s ∈ I) : clip s = ⟨s,h⟩ := Set.projIcc_of_mem _ h

/-- Traverse each band in half a unit of time. The branches outside the fundamental
interval supply the two-sided germ required for the return identity. -/
def path (l r : U × I → X) (e : Rotation) (a : U) (t : ℝ) : X :=
  if t < 0 then r (e.e.symm a,clip (2*t+1))
  else if t < 1/2 then l (a,clip (2*t))
  else if t < 1 then r (a,clip (2*t-1))
  else l (e.e a,clip (2*(t-1)))

variable (l r : U × I → X) (e : Rotation)

lemma periodic : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a, path l r e a (t+1) = path l r e (e.e a) t := by
  filter_upwards [Ioo_mem_nhds (show -(1/2:ℝ) < 0 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num)] with t ht a
  obtain ⟨lo,hi⟩ := ht
  unfold path
  rw [ite_eq_right (by linarith : ¬t+1 < 0),ite_eq_right (by linarith : ¬t+1 < 1/2)]
  by_cases h : t < 0
  · rw [ite_eq_left h,ite_eq_left (by linarith : t+1 < 1),Homeomorph.symm_apply_apply,
      show 2*(t+1)-1 = 2*t+1 by ring]
  · rw [ite_eq_right h,ite_eq_right (by linarith : ¬ t+1 < 1),ite_eq_left hi,add_sub_cancel_right]

lemma first (a : U) {t : ℝ} (lo : 0 ≤ t) (hi : t < 1/2) :
    path l r e a t = l (a,⟨2*t,by constructor <;> linarith⟩) := by
  rw [path,ite_eq_right lo.not_gt,ite_eq_left hi,clip_eq (by constructor <;> linarith : 2*t ∈ I)]

lemma second (a : U) {t : ℝ} (lo : 1/2 ≤ t) (hi : t < 1) :
    path l r e a t = r (a,⟨2*t-1,by constructor <;> linarith⟩) := by
  rw [path,ite_eq_right (by linarith : ¬t < 0),ite_eq_right lo.not_gt,ite_eq_left hi,
    clip_eq (by constructor <;> linarith : 2*t-1 ∈ I)]

lemma onto (cov : ∀ y, y ∈ range l ∨ y ∈ range r)
    (mid : ∀ a, l (a,1) = r (a,0)) (endpt : ∀ a, r (a,1) = l (e.e a,0)) :
    ∀ y, ∃ a t, t ∈ Ico (0:ℝ) 1 ∧ path l r e a t = y := by
  have L (a) (t : I) (ht : t.val < 1) :
      ∃ b s, s ∈ Ico (0:ℝ) 1 ∧ path l r e b s = l (a,t) := by
    have h := t.property.1
    refine ⟨a,t.val/2,⟨by linarith,by linarith⟩,?_⟩
    rw [first _ _ _ _ (by linarith) (by linarith)]
    exact congrArg l (Prod.ext rfl (Subtype.ext (by dsimp; ring)))
  have R (a) (t : I) (ht : t.val < 1) :
      ∃ b s, s ∈ Ico (0:ℝ) 1 ∧ path l r e b s = r (a,t) := by
    have h := t.property.1
    refine ⟨a,(t.val+1)/2,⟨by linarith,by linarith⟩,?_⟩
    rw [second _ _ _ _ (by linarith) (by linarith)]
    exact congrArg r (Prod.ext rfl (Subtype.ext (by dsimp; ring)))
  intro y
  rcases cov y with ⟨⟨a,t⟩,rfl⟩|⟨⟨a,t⟩,rfl⟩
  · rcases t.property.2.eq_or_lt with ht|ht
    · rw [show t = 1 from Subtype.ext ht,mid]; exact R _ _ zero_lt_one
    exact L _ _ ht
  · rcases t.property.2.eq_or_lt with ht|ht
    · rw [show t = 1 from Subtype.ext ht,endpt]; exact L _ _ zero_lt_one
    exact R _ _ ht

lemma fibers (il : Function.Injective l) (ir : Function.Injective r)
    (sep : ∀ x y : U × I, x.2.val < 1 → y.2.val < 1 → l x ≠ r y) :
    ∀ a b t s, t ∈ Ico (0:ℝ) 1 → s ∈ Ico (0:ℝ) 1 →
      (path l r e a t = path l r e b s ↔ t = s ∧ a = b) := by
  rintro a b t s ⟨ht,ht'⟩ ⟨hs,hs'⟩
  refine ⟨?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  rcases lt_or_ge t (1/2) with t1|t1 <;> rcases lt_or_ge s (1/2) with s1|s1
  · rw [first _ _ _ _ ht t1,first _ _ _ _ hs s1,il.eq_iff,Prod.mk.injEq,Subtype.ext_iff]
    rintro ⟨h,k⟩
    exact ⟨by dsimp at k; linarith,h⟩
  · rw [first _ _ _ _ ht t1,second _ _ _ _ s1 hs']
    exact fun h => (sep _ _ (by dsimp; linarith) (by dsimp; linarith) h).elim
  · rw [second _ _ _ _ t1 ht',first _ _ _ _ hs s1]
    exact fun h => (sep _ _ (by dsimp; linarith) (by dsimp; linarith) h.symm).elim
  · rw [second _ _ _ _ t1 ht',second _ _ _ _ s1 hs',ir.eq_iff,Prod.mk.injEq,Subtype.ext_iff]
    rintro ⟨h,k⟩
    exact ⟨by dsimp at k; linarith,h⟩
end Traverse

lemma opposite (σ : Equiv.Perm (Fin 2)) (t : I) :
    rev (σ 1) t = rev (σ 0) (unitInterval.symm t) := by
  have h : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
  generalize σ 1 = i, σ 0 = j at *
  fin_cases i <;> fin_cases j <;> simp_all [rev,unitInterval.symmHomeomorph]

structure Assembly (D : Input.{u} 1) where
  V : Joined D
  L : LeftBand D
  R : RightBand D
  σ : Equiv.Perm (Fin 2)
  a : Fin 2 → Rotation
  matchEnds : ∀ i z, D.h (L.w (i,z)) = R.w (σ i,(a i).e z)

namespace Assembly
variable (P : Assembly D)

/-- Enter the second band using the identification at end 1 and leave it
using the inverse identification at end 0. -/
def ret := (P.a 1).trans (P.a 0).symm
def rightCoord := ((P.a 1).e.prodCongr (rev (P.σ 1))).trans P.R.d
def l : U × I → P.V.space.Y := P.V.space.i ∘ P.L.d
def r : U × I → P.V.space.Y := P.V.space.j ∘ P.rightCoord
def q := path P.l P.r P.ret

lemma lEmb : IsEmbedding P.l := P.V.space.left.comp P.L.d.isEmbedding
lemma rEmb : IsEmbedding P.r := P.V.space.right.comp P.rightCoord.isEmbedding

lemma cover (y) : y ∈ range P.l ∨ y ∈ range P.r := by
  rcases allSides P.V.space y with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact Or.inl ⟨P.L.d.symm x,congrArg P.V.space.i (P.L.d.apply_symm_apply _)⟩
  · exact Or.inr ⟨P.rightCoord.symm x,congrArg P.V.space.j (P.rightCoord.apply_symm_apply _)⟩

lemma meet {x y : U × I} (h : P.l x = P.r y) :
    (x.2 = 0 ∧ y.2 = 1) ∨ (x.2 = 1 ∧ y.2 = 0) := by
  obtain ⟨a,hx,hy⟩ := (P.V.space.meet (P.L.d x) (P.rightCoord y)).mp h
  obtain ⟨⟨i,z⟩,rfl⟩ := P.L.w.surjective a
  rw [P.L.base] at hx
  rw [P.matchEnds,P.R.base] at hy
  have t : rev i 0 = x.2 := congrArg Prod.snd (P.L.d.injective hx)
  have s : rev (P.σ i) 0 = rev (P.σ 1) y.2 := congrArg Prod.snd (P.R.d.injective hy)
  fin_cases i
  · left
    rw [opposite] at s
    exact ⟨t.symm,unitInterval.symm_eq_zero.mp ((rev (P.σ 0)).injective s.symm)⟩
  · exact Or.inr ⟨t.symm.trans unitInterval.symm_zero,(rev (P.σ 1)).injective s.symm⟩

lemma mid (a) : P.l (a,1) = P.r (a,0) := by
  apply (P.V.space.meet _ _).mpr
  refine ⟨P.L.w (1,a),?_,?_⟩
  · rw [P.L.base,rev1,unitInterval.symm_zero]
  · rw [P.matchEnds,P.R.base]; rfl

lemma endpoint (a) : P.r (a,1) = P.l (P.ret.e a,0) := by
  symm
  apply (P.V.space.meet _ _).mpr
  refine ⟨P.L.w (0,P.ret.e a),P.L.base _ _,?_⟩
  rw [P.matchEnds,P.R.base]
  change P.R.d ((P.a 0).e ((P.a 0).e.symm ((P.a 1).e a)),_) =
    P.R.d ((P.a 1).e a,rev (P.σ 1) 1)
  rw [Homeomorph.apply_symm_apply,opposite,unitInterval.symm_one]

lemma leftNhds (x : U × I) (h : x.2 ≠ 0) (k : x.2 ≠ 1) :
    range P.l ∈ 𝓝 (P.l x) := by
  have n : P.l x ∉ range P.V.space.j := by
    rintro ⟨y,e⟩
    obtain ⟨v,rfl⟩ := P.rightCoord.surjective y
    exact (P.meet (y := v) e.symm).elim (fun a => h a.1) (fun a => k a.1)
  apply mem_of_superset ((openLeft P.V.space).mem_nhds n)
  intro y hy
  exact (P.cover y).resolve_right (by rintro ⟨z,rfl⟩; exact hy ⟨_,rfl⟩)

lemma rightNhds (x : U × I) (h : x.2 ≠ 0) (k : x.2 ≠ 1) :
    range P.r ∈ 𝓝 (P.r x) := by
  have n : P.r x ∉ range P.V.space.i := by
    rintro ⟨y,e⟩
    obtain ⟨v,rfl⟩ := P.L.d.surjective y
    exact (P.meet (x := v) e).elim (fun a => k a.2) (fun a => h a.2)
  apply mem_of_superset ((openRight P.V.space).mem_nhds n)
  intro y hy
  exact (P.cover y).resolve_left (by rintro ⟨z,rfl⟩; exact hy ⟨_,rfl⟩)

lemma lPlots (z) : matchesAt cylPlots (charts P.V.smooth) P.l z := by
  intro d s f x _
  exact (P.L.plots _ d s f x rfl).trans
    ⟨smoothPlots P.V.left.1,recoverPlot P.V.space.left P.V.left⟩

lemma rPlots (z) : matchesAt cylPlots (charts P.V.smooth) P.r z := by
  intro d s f x _
  let g := (P.a 1).e.prodCongr (rev (P.σ 1))
  exact (and_congr ((P.a 1).plots _ d s (Prod.fst ∘ f) x rfl)
    (revPlot (P.σ 1) (Prod.snd ∘ f) x)).trans
      ((P.R.plots _ d s (g ∘ f) x rfl).trans
      ⟨smoothPlots P.V.right.1,recoverPlot P.V.space.right P.V.right⟩)

lemma interiorL (z : ℝ × ℝ) (lo : 0 < z.2) (hi : z.2 < 1/2) : Param P.V.smooth P.q z := by
  apply patch P.q P.l P.lEmb P.lPlots z Rotation.same 2 0 (by norm_num)
  filter_upwards [Ioo_mem_nhds lo hi] with t ht
  obtain ⟨a,b⟩ := ht
  refine ⟨⟨by linarith,by linarith⟩,fun y => ?_⟩
  have e : P.q y t = P.l (y,⟨2*t,by constructor <;> linarith⟩) :=
    first _ _ _ _ a.le b
  rw [e]
  exact ⟨congrArg P.l (Prod.ext rfl (Subtype.ext (add_zero _).symm)),P.leftNhds _ (fun h => by
    have : 2*t = 0 := congrArg Subtype.val h
    linarith) (fun h => by
    have : 2*t = 1 := congrArg Subtype.val h
    linarith)⟩

lemma interiorR (z : ℝ × ℝ) (lo : 1/2 < z.2) (hi : z.2 < 1) : Param P.V.smooth P.q z := by
  apply patch P.q P.r P.rEmb P.rPlots z Rotation.same 2 (-1) (by norm_num)
  filter_upwards [Ioo_mem_nhds lo hi] with t ht
  obtain ⟨a,b⟩ := ht
  refine ⟨⟨by linarith,by linarith⟩,fun y => ?_⟩
  have e : P.q y t = P.r (y,⟨2*t-1,by constructor <;> linarith⟩) :=
    second _ _ _ _ a.le b
  rw [e]
  exact ⟨rfl,P.rightNhds _ (fun h => by
    have : 2*t-1 = 0 := congrArg Subtype.val h
    linarith) (fun h => by
    have : 2*t-1 = 1 := congrArg Subtype.val h
    linarith)⟩

abbrev Times (D : Input.{u} 1) := Ioo (-D.L.width) D.R.width
def cross (i : Fin 2) : U × Times D → P.V.space.Y :=
  P.V.space.seam ∘ Prod.map (fun z => P.L.w (i,z)) id
lemma crossOpen (i) : IsOpenEmbedding (P.cross i) :=
  P.V.seam.1.comp ((endOpen P.L.w i).prodMap IsOpenEmbedding.id)

lemma crossPlots (i) (z) : matchesAt (pair circlePlots (ambient Subtype.val))
    (charts P.V.smooth) (P.cross i) z := by
  intro d s f x _
  exact (and_congr (P.L.sm i _ d s (Prod.fst ∘ f) x rfl) Iff.rfl).trans
    (P.V.seam.2 _ d s (Prod.map (fun z => P.L.w (i,z)) id ∘ f) x rfl)

lemma minus (i) (y : U) (s : Times D) (t : I) (e : t.val = -s.val) (ht : t.val < P.L.r) :
    P.cross i (y,s) = P.l (y,rev i t) := by
  have h : s.val ≤ 0 := neg_nonneg.mp (e ▸ t.property.1)
  unfold cross l
  rw [Function.comp_apply,P.V.space.minus _ h]
  exact congrArg P.V.space.i (P.L.eq i y t _ e ht).symm

lemma plus (i) (y : U) (s : Times D) (t : I) (e : t.val = s.val) (ht : t.val < P.R.r) :
    P.cross i (y,s) = P.V.space.j (P.R.d ((P.a i).e y,rev (P.σ i) t)) := by
  have h : 0 ≤ s.val := e ▸ t.property.1
  change P.V.space.seam (P.L.w (i,y),s) = _
  rw [P.V.space.plus _ h]
  dsimp only
  rw [P.matchEnds]
  exact congrArg P.V.space.j (P.R.eq _ _ t _ e ht).symm

lemma small {f : ℝ → ℝ} {x : ℝ} (c : Continuous f) (h : f x = 0) :
    ∀ᶠ t in 𝓝 x, f t ∈ Times D ∧ -f t < P.L.r ∧ f t < P.R.r := by
  have a := D.L.pos
  have b := D.R.pos
  exact c.continuousAt.eventually (show ∀ᶠ s in 𝓝 (f x),
    s ∈ Times D ∧ -s < P.L.r ∧ s < P.R.r by
    rw [h]
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos a) b,
      Ioo_mem_nhds (neg_neg_of_pos P.L.pos) P.R.pos] with s hs ht
    exact ⟨hs,by linarith [ht.1],ht.2⟩)

lemma atMid (z : ℝ × ℝ) (hz : z.2 = 1/2) : Param P.V.smooth P.q z := by
  apply patch P.q (P.cross 1) (P.crossOpen 1).isEmbedding (P.crossPlots 1) z
    Rotation.same 2 (-1) (by norm_num)
  filter_upwards [P.small (f := fun t => 2*t + -1) (by fun_prop) (x := z.2) (by linarith),
    Ioo_mem_nhds (show 0 < z.2 by linarith) (show z.2 < 1 by linarith)] with t ht h
  obtain ⟨m,hl,hr⟩ := ht
  obtain ⟨lo,hi⟩ := h
  let s : Times D := ⟨2*t + -1,m⟩
  refine ⟨m,fun y => ?_⟩
  suffices E : P.q y t = P.cross 1 (y,s) by
    exact ⟨E,E.symm ▸ (P.crossOpen 1).isOpen_range.mem_nhds (mem_range_self _)⟩
  rcases lt_or_ge t (1/2) with h|h
  · let a : I := ⟨1-2*t,by constructor <;> linarith⟩
    rw [P.minus 1 y s a (by dsimp [a,s]; ring) (by dsimp [a]; linarith),
      q,first _ _ _ _ lo.le h]
    exact congrArg P.l (Prod.ext rfl (Subtype.ext (by
      change 2*t = 1-(1-2*t); ring)))
  · let a : I := ⟨2*t-1,by constructor <;> linarith⟩
    rw [P.plus 1 y s a rfl hr,q,second _ _ _ _ h hi]
    rfl

/-- The signed seam parameter decreases at the initial endpoint because
the traversal goes from the right band back to the left band. -/
lemma atZero (z : ℝ × ℝ) (hz : z.2 = 0) : Param P.V.smooth P.q z := by
  apply patch P.q (P.cross 0) (P.crossOpen 0).isEmbedding (P.crossPlots 0) z
    Rotation.same (-2) 0 (by norm_num)
  filter_upwards [P.small (f := fun t => -2*t + 0) (by fun_prop) (x := z.2) (by linarith),
    Ioo_mem_nhds (show -(1/2) < z.2 by linarith) (show z.2 < 1/2 by linarith)] with t ht h
  obtain ⟨m,hl,hr⟩ := ht
  obtain ⟨lo,hi⟩ := h
  let s : Times D := ⟨-2*t+0,m⟩
  refine ⟨m,fun y => ?_⟩
  suffices E : P.q y t = P.cross 0 (y,s) by
    exact ⟨E,E.symm ▸ (P.crossOpen 0).isOpen_range.mem_nhds (mem_range_self _)⟩
  rcases lt_or_ge t 0 with h|h
  · let a : I := ⟨-2*t,by constructor <;> linarith⟩
    let v : I := ⟨2*t+1,by constructor <;> linarith⟩
    have e : unitInterval.symm v = a := Subtype.ext (by
      change 1-(2*t+1) = -2*t; ring)
    rw [P.plus 0 y s a (by dsimp [s,a]; ring) (by dsimp [a]; linarith),
      q,path,ite_eq_left h,clip_eq v.property]
    change P.V.space.j (P.R.d ((P.a 1).e ((P.a 1).e.symm ((P.a 0).e y)),rev (P.σ 1) v)) = _
    rw [Homeomorph.apply_symm_apply,opposite,e]
  · let a : I := ⟨2*t,by constructor <;> linarith⟩
    rw [P.minus 0 y s a (by dsimp [s,a]; ring) (by dsimp [a]; linarith),
      q,first _ _ _ _ h hi]
    rfl

theorem presentation : Presentation P.V.smooth := by
  refine ⟨P.q,P.ret.e.toEquiv,P.ret.regular P.L.sm,P.ret.symm.regular P.L.sm,
    onto _ _ _ P.cover P.mid P.endpoint,?_,
    fibers _ _ _ P.lEmb.injective P.rEmb.injective ?_,periodic _ _ _⟩
  · rintro z ⟨lo,hi⟩
    rcases lo.eq_or_lt with h|h
    · exact P.atZero z h.symm
    rcases lt_trichotomy z.2 (1/2) with k|k|k
    · exact P.interiorL z h k
    · exact P.atMid z k
    · exact P.interiorR z k hi
  · intro x y hx hy h
    rcases P.meet h with h|h
    · rw [h.2] at hy; exact lt_irrefl _ hy
    · rw [h.1] at hx; exact lt_irrefl _ hx
end Assembly

section Transfer
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {a b : ModelKind} {S : Manifold 2 a X} {T : Manifold 2 b Y} {f : X → Y}

/-- Chart plots are preserved even when the target lives in another universe. -/
lemma mapChart {d : ℕ} {s : Set (ModelData.Euclidean d)} {g : s → X} {x : s}
    (hf : IsSmooth S T f) (h : charts S s g x) : charts T s (f ∘ g) x := by
  refine ⟨(hf _).1.comp h.1,fun c hc hx => ?_⟩
  obtain ⟨w,hw,m⟩ := S.smoothStructure.property.1.1 (g x)
  obtain ⟨V,o,mv,F,k,e⟩ := (hf _).2 w hw c hc m hx
  change ambient (fun z => (c (f z)).val) s g x
  exact DiskAtlas.post (h.2 w hw m) (T := F) o mv k (h.1.eventually e)

lemma transfer (hf : IsDiffeomorphism S T f) (h : Presentation S) : Presentation T := by
  obtain ⟨q,e,de,di,sur,loc,fib,per⟩ := h
  obtain ⟨k,g,hg,l,r⟩ := hf
  let H : X ≃ₜ Y := ⟨⟨f,g,l,r⟩,continuous_iff_continuousAt.mpr fun x => (k x).1,
    continuous_iff_continuousAt.mpr fun y => (hg y).1⟩
  refine ⟨fun y t => f (q y t),e,de,di,?_,?_,?_,?_⟩
  · intro y
    obtain ⟨a,t,ht,eq⟩ := sur (g y)
    exact ⟨a,t,ht,(congrArg f eq).trans (r y)⟩
  · intro z hz
    obtain ⟨W,o,m,j,p⟩ := loc z hz
    refine ⟨W,o,m,H.isOpenEmbedding.comp j,?_⟩
    intro _ d s u x _
    let v := fun y => q (point (u y).val.1) (u y).val.2
    refine (p _ d s u x rfl).trans ⟨fun h => mapChart (g := v) k h,fun h => ?_⟩
    have eq : g ∘ f ∘ v = v := funext fun y => l (v y)
    exact (chartsCongr S (Eventually.of_forall fun y => congrFun eq y)).mp
      (mapChart hg (g := f ∘ v) h)
  · intro a b t s ht hs
    exact H.injective.eq_iff.trans (fib a b t s ht hs)
  · exact per.mono fun t ht a => congrArg f (ht a)
end Transfer

theorem present : presentType.{u,v} := by
  intro D V full left right X top k S f hf
  obtain ⟨L⟩ := align D.F D.L full.1 left
  obtain ⟨R⟩ := align D.G D.R full.2 right
  obtain ⟨σ,a,h⟩ := identify (D := D) L R
  exact transfer hf (Assembly.presentation ⟨V,L,R,σ,a,h⟩)

end JointTopology.AnnulusCylinder
