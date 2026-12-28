import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_15
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_14
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPunctured
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels
import Mathlib.Topology.LocalAtTarget
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STubeShrink
namespace JointTopology.Whitney.Conical
open SmoothManifolds Control Topology Filter Set
noncomputable section
universe u v
set_option maxHeartbeats 1000000
section
variable {L B Y : Type u} [TopologicalSpace L] [TopologicalSpace B] [TopologicalSpace Y]
  {ε : ℝ}

theorem rayOpen : IsOpenEmbedding (Cone.ray : L × Ioo 0 ε → Cone L ε) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_def.mpr fun _ hs => hs.1) (fun _ _ h => Cone.ray.inj h) ?_
  intro s hs
  exact ⟨by rwa [Set.preimage_image_eq _ (fun _ _ h => Cone.ray.inj h)],by rintro ⟨_,_,h⟩; cases h⟩

theorem radiusCont : Continuous (radius : Cone L ε → ℝ) := by
  apply continuous_def.mpr
  intro s hs
  refine ⟨hs.preimage (continuous_subtype_val.comp continuous_snd),fun h => ?_⟩
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds (show (0:ℝ) ∈ s from h))
  refine ⟨δ,hδ,fun z hz => sub ?_⟩
  have hn : 0 ≤ radius z := by
    cases z with
    | vertex => exact le_rfl
    | ray x => exact x.2.property.1.le
  rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hn]

theorem glue (b : Y → B) (r : Y → ℝ) (v : B → Y)
    (i : B × (L × Ioo 0 ε) → Y) (hi : IsOpenEmbedding i)
    (hb : Continuous b) (hr : Continuous r)
    (bv : ∀ x, b (v x) = x) (rv : ∀ x, r (v x) = 0)
    (bi : ∀ x, b (i x) = x.1) (ri : ∀ x, r (i x) = x.2.2.val)
    (cover : ∀ y, y ∈ range v ∨ y ∈ range i)
    (test : ∀ x, ∀ (F : Filter (B × Cone L ε)) (g : B × Cone L ε → Y),
      Tendsto (b ∘ g) F (𝓝 x) → Tendsto (r ∘ g) F (𝓝 0) → Tendsto g F (𝓝 (v x))) :
    ∃ H : B × Cone L ε ≃ₜ Y, (∀ x, H (x,.vertex) = v x) ∧
      (∀ x, H (x.1,.ray x.2) = i x) ∧ ∀ z, b (H z) = z.1 ∧ r (H z) = radius z.2 := by
  let j := Prod.map (id : B → B) (Cone.ray : L × Ioo 0 ε → Cone L ε)
  have oj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap rayOpen
  let h : B × Cone L ε → Y := fun z => match z.2 with
    | .vertex => v z.1
    | .ray w => i (z.1,w)
  have eq (z) : b (h z) = z.1 ∧ r (h z) = radius z.2 := by
    rcases z with ⟨x,_|w⟩
    · exact ⟨bv x,rv x⟩
    · exact ⟨bi _,ri _⟩
  have ne (x w) (e : v x = i w) : False :=
    w.2.2.property.1.ne ((rv x).symm.trans ((congrArg r e).trans (ri w)))
  have bij : Function.Bijective h := by
    constructor
    · rintro ⟨x,_|w⟩ ⟨y,_|z⟩ e
      · exact Prod.ext ((bv x).symm.trans ((congrArg b e).trans (bv y))) rfl
      · exact (ne _ _ e).elim
      · exact (ne _ _ e.symm).elim
      · exact congrArg j (hi.injective (show i (x,w) = i (y,z) from e))
    · intro y
      rcases cover y with ⟨x,rfl⟩|⟨x,rfl⟩
      · exact ⟨(x,.vertex),rfl⟩
      · exact ⟨j x,rfl⟩
  let e := Equiv.ofBijective h bij
  have ei (x) : e.symm (i x) = j x := e.symm_apply_apply (j x)
  have ev (x) : e.symm (v x) = (x,.vertex) := e.symm_apply_apply (x,.vertex)
  have ch : Continuous h := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x,_|w⟩
    · apply test x
      · exact (continuous_fst.tendsto (x,(Cone.vertex : Cone L ε))).congr' (Eventually.of_forall fun z => (eq z).1.symm)
      · exact ((radiusCont.comp continuous_snd).tendsto (x,(Cone.vertex : Cone L ε))).congr' (Eventually.of_forall fun z => (eq z).2.symm)
    · exact (oj.continuousAt_iff (g := h) (x := (x,w))).mp hi.continuous.continuousAt
  have ce : Continuous e.symm := by
    apply continuous_iff_continuousAt.mpr
    intro y
    rcases cover y with ⟨x,rfl⟩|⟨z,rfl⟩
    · have ex (y) : b y = (e.symm y).1 ∧ r y = radius (e.symm y).2 := by
        simpa only [show h (e.symm y) = y from e.apply_symm_apply _] using eq (e.symm y)
      rw [ContinuousAt,ev]
      apply Tendsto.prodMk_nhds
      · have t := hb.tendsto (v x)
        rw [bv] at t
        exact t.congr' (Eventually.of_forall fun y => (ex y).1)
      · intro s hs
        obtain ⟨t,ht,ot,hm⟩ := mem_nhds_iff.mp hs
        obtain ⟨δ,hδ,sub⟩ := ot.2 hm
        change ∀ᶠ y in 𝓝 (v x), (e.symm y).2 ∈ s
        filter_upwards [hr.continuousAt.eventually (gt_mem_nhds (show r (v x) < δ by rwa [rv]))] with y hy
        exact ht (sub _ (by rw [← (ex y).2]; exact hy))
    · exact (hi.continuousAt_iff (g := e.symm) (x := z)).mp
        (oj.continuous.congr fun x => (ei x).symm).continuousAt
  exact ⟨⟨e,ch,ce⟩,fun _ => rfl,fun _ => rfl,eq⟩
end

variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}
  {A : Stratum S} (q : StratumTube.{u,u,u} A) (U : Set A.carrier) (ε : ℝ)
abbrev f (X : Set M) (x : points (X := X) q U ε) := baseMap q U ε x.val

theorem openRegion (ho : IsOpen U) (hc : Continuous fun y => (q.tube.pi y,q.tube.rho y)) :
    IsOpenEmbedding (fun y : region q U ε X => (⟨y.val.val,y.property.1⟩ : X)) := by
  let V := {y : q.tube.domain | q.tube.pi y ∈ U ∧ q.tube.rho y < ε}
  have hv : IsOpen V := (ho.prod isOpen_Iio).preimage hc
  let i := (Subtype.val : q.tube.domain → M) ∘ (Subtype.val : V → q.tube.domain)
  have hi := q.tube.open_domain.isOpenEmbedding_subtypeVal.comp hv.isOpenEmbedding_subtypeVal
  let e : region q U ε X ≃ₜ (i ⁻¹' X) := {
    toFun := fun y => ⟨⟨y.val,y.property.2⟩,y.property.1⟩
    invFun := fun y => ⟨y.val.val,y.property,y.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact (Set.restrictPreimage_isOpenEmbedding X hi).comp e.isOpenEmbedding

theorem positiveOpen (hc : Continuous fun y => (q.tube.pi y,q.tube.rho y)) :
    IsOpenEmbedding (fun y : points (X := X) q U ε =>
      (⟨y.val.val,y.property,y.val.property.1,y.val.property.2.2⟩ : region q U ε X)) := by
  let V := {y : region q U ε X | 0 < q.tube.rho y.val}
  have hv : IsOpen V := isOpen_Ioi.preimage (hc.snd.comp continuous_subtype_val)
  let e : points (X := X) q U ε ≃ₜ V := {
    toFun := fun y => ⟨⟨y.val.val,y.property,y.val.property.1,y.val.property.2.2⟩,y.val.property.2.1⟩
    invFun := fun y => ⟨⟨y.val.val,y.val.property.2.1,y.property,y.val.property.2.2⟩,y.val.property.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact hv.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

theorem extend (sub : A.carrier ⊆ X) (he : 0 < ε)
    (hc : Continuous fun y => (q.tube.pi y,q.tube.rho y))
    (p : U × Ioo 0 ε) (e : ProductHomeo (f q U ε X) p univ)
    (over : ∀ z, f q U ε X (e z).val = z.2.val) :
    ∃ H : U × Cone (FiberAt (f q U ε X) p) ε ≃ₜ region q U ε X,
      (∀ b, (H (b,.vertex)).val.val = b.val.val) ∧
      (∀ b l t, (H (b,.ray (l,t))).val = (e (l,⟨(b,t),trivial⟩)).val.val.val) ∧
      ∀ z, q.tube.pi (H z).val = z.1.val ∧ q.tube.rho (H z).val = radius z.2 := by
  let Y := region q U ε X
  let L := FiberAt (f q U ε X) p
  let b : Y → U := fun y => ⟨_,y.property.2.1⟩
  let r : Y → ℝ := fun y => q.tube.rho y.val
  have hc0 := STube.containsCenter q.tube
  have hd (x : U) := hc0.1 (show x.val.val ∈ range (Subtype.val : A.carrier → M) from ⟨x.val,rfl⟩)
  have hv (x : U) := hc0.2 x.val (hd x)
  let v : U → Y := fun x => ⟨⟨x.val.val,hd x⟩,sub x.val.property,
    (hv x).1.symm ▸ x.property,(hv x).2.symm ▸ he⟩
  let a : U × (L × Ioo 0 ε) ≃ₜ L × (univ : Set (U × Ioo 0 ε)) := {
    toFun := fun z => (z.2.1,⟨(z.1,z.2.2),trivial⟩)
    invFun := fun z => (z.2.val.1,z.1,z.2.val.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let d := (a.trans e).trans (Homeomorph.Set.univ _)
  let i : U × (L × Ioo 0 ε) → Y := fun x =>
    ⟨(d x).val.val,(d x).property,(d x).val.property.1,(d x).val.property.2.2⟩
  have oi : IsOpenEmbedding i := (positiveOpen q U ε hc).comp d.isOpenEmbedding
  have cb : Continuous b := (hc.fst.comp continuous_subtype_val).subtype_mk _
  have cr : Continuous r := hc.snd.comp continuous_subtype_val
  have cov (y : Y) : y ∈ range v ∨ y ∈ range i := by
    by_cases h : 0 < r y
    · right
      let z : points (X := X) q U ε :=
        ⟨⟨y.val,y.property.2.1,h,y.property.2.2⟩,y.property.1⟩
      obtain ⟨w,hw⟩ := d.surjective z
      exact ⟨w,Subtype.ext (congrArg (fun x : points (X := X) q U ε => x.val.val) hw)⟩
    left
    refine ⟨b y,Subtype.ext (Subtype.ext ?_)⟩
    change (q.tube.pi y.val).val = y.val.val
    have aux (w : TubeData.disk q.metric q.tube.radius)
        (hw : ¬ 0 < TubeData.normSq q.metric w.val) :
        w.val.proj.val = (q.tube.chart w).val := by
      rcases w with ⟨⟨x,z⟩,hz⟩
      have ez : z = 0 := by_contra fun hn => hw (q.metric.positive x z hn)
      subst z
      exact (q.tube.zero x hz).symm
    have hh := aux (q.tube.chart.symm y.val) h
    rw [Homeomorph.apply_symm_apply] at hh
    exact hh
  have test (x : U) (F : Filter (U × Cone L ε)) (g : U × Cone L ε → Y)
      (hb : Tendsto (b ∘ g) F (𝓝 x)) (hr : Tendsto (r ∘ g) F (𝓝 0)) :
      Tendsto g F (𝓝 (v x)) := by
    apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
    apply q.tube.chart.symm.isInducing.tendsto_nhds_iff.mpr
    apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
    have h0 := (STubeShrink.convergence q.metric F
      (fun z => (q.tube.chart.symm (g z).val).val) x.val).mpr
      ⟨(continuous_subtype_val.tendsto x).comp hb,hr⟩
    have hz : (⟨x.val,0⟩ : Bundle.TotalSpace (ModelData.Euclidean q.rank) q.E) ∈
        TubeData.disk q.metric q.tube.radius := by
      change q.metric.form x.val 0 0 < _
      rw [map_zero]
      exact pow_pos (q.tube.positive _) _
    have ev : (v x).val = q.tube.chart ⟨⟨x.val,0⟩,hz⟩ := Subtype.ext (q.tube.zero _ hz).symm
    simp only [ev,Homeomorph.symm_apply_apply]
    exact h0
  obtain ⟨H,hv',hi',eq⟩ := glue b r v i oi cb cr (fun x => Subtype.ext (hv x).1)
    (fun x => (hv x).2) (fun x => congrArg Prod.fst (over (a x)))
    (fun x => congrArg (fun t => t.2.val) (over (a x))) cov test
  exact ⟨H,fun x => by rw [hv'],fun x l t => by rw [hi' (x,l,t)]; rfl,
    fun z => ⟨congrArg Subtype.val (eq z).1,(eq z).2⟩⟩

theorem proper (hp : ∀ C : Set (A.carrier × ℝ), IsCompact C → C ⊆ U ×ˢ Ioo 0 ε →
    IsCompact {y : q.tube.domain | y.val ∈ X ∧ (q.tube.pi y,q.tube.rho y) ∈ C}) :
    RestrictContracts.proper (f q U ε X) := by
  intro K hK
  let j : U × Ioo 0 ε → A.carrier × ℝ := Prod.map Subtype.val Subtype.val
  have hj : Continuous j := continuous_subtype_val.prodMap continuous_subtype_val
  have h := hp (j '' K) (hK.image hj) (by rintro _ ⟨z,_,rfl⟩; exact ⟨z.1.property,z.2.property⟩)
  apply (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).isCompact_iff.mpr
  convert h using 1
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.property,_,hz,rfl⟩
  rintro ⟨hy,⟨a,r⟩,hk,he⟩
  have ha : a.val = q.tube.pi y := congrArg Prod.fst he
  have hr : r.val = q.tube.rho y := congrArg Prod.snd he
  let z : points (X := X) q U ε :=
    ⟨⟨y,ha ▸ a.property,hr ▸ r.property⟩,hy⟩
  have ez : (a,r) = f q U ε X z := Prod.ext (Subtype.ext ha) (Subtype.ext hr)
  exact ⟨z,show f q U ε X z ∈ K from ez ▸ hk,rfl⟩

variable {c : ModelChart A.dim A.kind A.carrier}
def coord (c : ModelChart A.dim A.kind A.carrier) (z : U × Ioo 0 ε) :=
  pack A.dim ((c z.1.val).val,z.2.val)

theorem rectangle (a : A.carrier) {δ : ℝ} (hδ : 0 < δ)
    (eq : (fun x => (c x).val) '' U = Metric.ball (c a).val δ) :
    ∃ I : Fin (A.dim+1) → Set ℝ, (∀ j, IsOpen (I j) ∧ OrdConnected (I j)) ∧
      range (coord U ε c) = {z | ∀ j, z j ∈ I j} := by
  let I : Fin (A.dim+1) → Set ℝ := Fin.cons (Ioo 0 ε) fun j => Metric.ball ((c a).val j) δ
  have zero : I 0 = Ioo 0 ε := rfl
  have succ (j : Fin A.dim) : I j.succ = Metric.ball ((c a).val j) δ := by simp [I]
  refine ⟨I,?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => rw [zero]; exact ⟨isOpen_Ioo,inferInstance⟩
    | succ i => rw [succ,Real.ball_eq_Ioo]; exact ⟨isOpen_Ioo,inferInstance⟩
  rw [ball_pi _ hδ] at eq
  ext z
  constructor
  · rintro ⟨⟨x,r⟩,rfl⟩ j
    cases j using Fin.cases with
    | zero => exact r.property
    | succ i =>
      have h := eq.le (mem_image_of_mem (fun x => (c x).val) x.property)
      rw [succ]
      change Fin.cons (α := fun _ : Fin (A.dim+1) => ℝ) r.val (c x.val).val i.succ ∈ _
      rw [Fin.cons_succ]
      exact h i trivial
  intro hz
  have hm : (fun j : Fin A.dim => z j.succ) ∈ (fun x => (c x).val) '' U := by
    rw [eq]
    intro j _
    dsimp only
    rw [← succ]
    exact hz _
  obtain ⟨x,hx,ex⟩ := hm
  refine ⟨(⟨x,hx⟩,⟨z 0,hz 0⟩),?_⟩
  change Fin.cons (z 0) (c x).val = z
  dsimp only at ex
  rw [ex]
  ext j
  cases j using Fin.cases <;> simp


open RegularLevels InteriorInverse FiniteRegularity
theorem coordOpen (ho : IsOpen U) (hc : c ∈ A.smooth.smoothStructure.val)
    (hs : U ⊆ c.source) : IsOpenEmbedding (coord U ε c) := by
  have h : U ⊆ (ambientChart c).source := by
    intro x hx
    refine ⟨hs hx,?_⟩
    by_contra hn
    have hb : x ∈ boundary A.smooth :=
      ⟨c,hc,hs hx,(mem_modelFace_iff_not_mem_interior (c x)).mpr hn⟩
    rw [A.noBoundary] at hb
    exact hb
  have e := (ambientChart c).isOpenEmbedding_restrict.comp
    (IsOpenEmbedding.inclusion h (ho.preimage continuous_subtype_val))
  exact (pack A.dim).toHomeomorph.isOpenEmbedding.comp (e.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)


abbrev incl (y : puncture q U ε) := y.val.val

theorem inclOpen (ho : IsOpen U) (hc : Continuous fun y => (q.tube.pi y,q.tube.rho y)) :
    IsOpenEmbedding (incl q U ε) :=
  q.tube.open_domain.isOpenEmbedding_subtypeVal.comp
    ((ho.prod isOpen_Ioo).preimage hc).isOpenEmbedding_subtypeVal

theorem baseContinuous (hc : Continuous fun y => (q.tube.pi y,q.tube.rho y)) :
    Continuous (baseMap q U ε) :=
  ((hc.fst.comp continuous_subtype_val).subtype_mk _).prodMk
    ((hc.snd.comp continuous_subtype_val).subtype_mk _)

variable {q U ε}
  {R : Manifold n k (puncture q U ε)}
  {T : Manifold (A.dim+1) .euclidean (U × Ioo 0 ε)}
  {d : ModelChart (A.dim+1) .euclidean (U × Ioo 0 ε)}

structure BaseChart (T : Manifold (A.dim+1) .euclidean (U × Ioo 0 ε))
    (c : ModelChart A.dim A.kind A.carrier)
    (d : ModelChart (A.dim+1) .euclidean (U × Ioo 0 ε)) : Prop where
  chart : c ∈ A.smooth.smoothStructure.val
  sub : U ⊆ c.source
  mem : d ∈ T.smoothStructure.val
  src : d.source = univ
  eq : ∀ z, (d z).val = coord U ε c z

theorem baseExists (ho : IsOpen U) (hc : c ∈ A.smooth.smoothStructure.val)
    (hs : U ⊆ c.source) (p : U × Ioo 0 ε) (a : A.carrier) {δ : ℝ} (hδ : 0 < δ)
    (eq : (fun x => (c x).val) '' U = Metric.ball (c a).val δ) :
    ∃ (T : Manifold (A.dim+1) .euclidean (U × Ioo 0 ε)), ∃ d,
      BaseChart T c d ∧ CoordinateBox T p univ := by
  let := A.smooth.topologicalManifold.hausdorff
  let := A.smooth.topologicalManifold.secondCountable
  let e := (Homeomorph.Set.univ (Euclidean (A.dim+1))).symm
  have o := e.isOpenEmbedding.comp (coordOpen U ε ho hc hs)
  let : Nonempty (U × Ioo 0 ε) := ⟨p⟩
  let d : ModelChart (A.dim+1) .euclidean (U × Ioo 0 ε) := o.toOpenPartialHomeomorph _
  have hd : d.source = univ := rfl
  let T := singleChartManifold d hd
  have hm : d ∈ T.smoothStructure.val := singleChartManifold_chart_mem _ _
  obtain ⟨I,hi,he⟩ := rectangle U ε a hδ eq
  exact ⟨T,d,⟨hc,hs,hm,hd,fun _ => rfl⟩,intrinsicBoundary_euclidean T,trivial,isOpen_univ,
    d,hm,hd.ge,I,hi,image_univ.trans he⟩

theorem inactiveSmooth {N : Type u} [TopologicalSpace N] {W : Set N}
    {R' : Manifold n k N} {g : W → U × Ioo 0 ε} {p V} (e : ProductHomeo g p V)
    (C : Set N) (h : ¬ C.Nonempty) : SmoothOnPiece R' T e C := by
  exact ⟨fun z => ⟨fun hz => (h ⟨_,hz⟩).elim,fun hz => (h ⟨_,hz⟩).elim⟩,
    fun z => (h ⟨_,z.property⟩).elim,fun y => (h ⟨_,y.property⟩).elim⟩

open TargetStage
open private reps chartSmooth rankChange localSub from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STargetStage

theorem smoothBase (b : BaseChart T c d)
    (hc : Continuous fun y => (q.tube.pi y,q.tube.rho y))
    (lift : ∀ y : puncture q U ε, ∀ e ∈ S.smoothStructure.val, y.val.val ∈ e.source →
      ∃ a ∈ R.smoothStructure.val, y ∈ a.source ∧ ∀ z, a z = e z.val.val) :
    IsSmooth R T (baseMap q U ε) := by
  intro x
  obtain ⟨p,r,hp,hr,eq⟩ := reps q x.val
  obtain ⟨e,he,hx⟩ := S.smoothStructure.property.1.1 x.val.val
  obtain ⟨a,ha,ax,ea⟩ := lift x e he hx
  have hpc := chartSmooth hp b.chart ((eq x.val).1.symm ▸ b.sub x.property.1)
  have hs := (hpc.prod hr).postcomp (pack A.dim).contDiff
  obtain ⟨V,ho,hv,F,hF,ef⟩ := hs.2 e he hx
  apply (manifoldContDiffAt_iff_oneChart _ _ _ R.smoothStructure.property.1
    T.smoothStructure.property.1 _ _).mpr
  refine ⟨(baseContinuous q U ε hc).continuousAt,a,ha,d,b.mem,ax,b.src.symm ▸ mem_univ _,
    V,ho,by simpa only [ea] using hv,F,hF,?_⟩
  have ci : Continuous (incl q U ε) := continuous_subtype_val.comp continuous_subtype_val
  filter_upwards [(ci.tendsto x).eventually ef] with y hy
  rw [ea,b.eq]
  exact hy.trans (congrArg (pack A.dim)
    (Prod.ext (congrArg (fun z => (c z).val) (eq y.val).1) (eq y.val).2))

theorem rankBase (b : BaseChart T c d) (B : Stratum S)
    (hr : ∀ y : puncture q U ε, ∀ h : y.val.val ∈ B.carrier,
      TubeSubmersionAt A B q.tube ⟨_,h⟩ y.val.property)
    (W : Manifold B.dim B.kind (incl q U ε ⁻¹' B.carrier))
    (lift : ∀ x : (incl q U ε ⁻¹' B.carrier), ∀ e ∈ B.smooth.smoothStructure.val,
      B.carrier.restrictPreimage (incl q U ε) x ∈ e.source →
      ∃ a ∈ W.smoothStructure.val, x ∈ a.source ∧
        ∀ z, a z = e (B.carrier.restrictPreimage (incl q U ε) z))
    (hs : IsSmooth W T (fun x => baseMap q U ε x.val)) :
    MapClassData.IsSubmersion W T (fun x => baseMap q U ε x.val) := by
  intro x
  let j := B.carrier.restrictPreimage (incl q U ε)
  obtain ⟨e,he,hx⟩ := B.smooth.smoothStructure.property.1.1 (j x)
  obtain ⟨a,ha,ax,ea⟩ := lift x e he hx
  obtain ⟨_,_,_,F,_,ef,L,hL,hl⟩ :=
    rankChange q (B := B) (j x) x.val.val.property (hr x.val x.property)
      e he c b.chart hx (b.sub x.val.property.1)
  apply localSub (hs x) ha b.mem ax (b.src.symm ▸ mem_univ _)
  have ed : chartDerivative a d (fun y => baseMap q U ε y.val) x =
      (pack A.dim).toContinuousLinearMap.comp L := by
    refine coordinateDerivative_eq a _ x ax _ ⟨pack A.dim ∘ F,?_,?_⟩
    · rw [ea]
      exact (pack A.dim).hasFDerivAt.comp _ hL
    have cj : Continuous j := by
      unfold j Set.restrictPreimage incl
      fun_prop
    filter_upwards [(cj.tendsto x).eventually ef] with y hy
    rw [ea,Function.comp_apply]
    obtain ⟨_,_,ey⟩ := hy
    exact (congrArg (pack A.dim) ey).trans (b.eq (baseMap q U ε y.val)).symm
  rw [ed]
  exact (pack A.dim).surjective.comp hl

theorem quotientCone {L : Type u} [TopologicalSpace L] [CompactSpace L]
    (he : 0 < ε) (hn : Nonempty L) :
    IsQuotientMap (collapse (L := L) (ε := ε)) := by
  let z : Ico 0 ε := ⟨0,le_rfl,he⟩
  let j : L × Ioo 0 ε → L × Ico 0 ε :=
    Prod.map id (Set.inclusion Ioo_subset_Ico_self)
  have oj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap
    (IsOpenEmbedding.inclusion _ (isOpen_Ioo.preimage continuous_subtype_val))
  have ej (x) : collapse (j x) = Cone.ray x := dite_eq_left x.2.property.1
  have ez (l : L) : collapse (l,z) = Cone.vertex := dite_eq_right (lt_irrefl _)
  refine ⟨isCoinducing_iff.mpr ?_,?_⟩
  · intro s
    constructor
    · intro hs
      refine ⟨(show Cone.ray ⁻¹' s = j ⁻¹' (collapse ⁻¹' s) by
        ext x; simp only [mem_preimage,ej]) ▸ ?_,?_⟩
      · exact hs.preimage oj.continuous
      intro hv
      obtain ⟨u,v,_,ov,hu,hv',sub⟩ := generalized_tube_lemma
        (isCompact_univ (X := L)) (isCompact_singleton (x := z)) hs (by
          rintro ⟨l,t⟩ ⟨_,ht⟩
          have : t = z := ht
          subst t
          exact show collapse (l,z) ∈ s by rwa [ez])
      obtain ⟨δ,hδ,hvδ⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (hv' (mem_singleton z)))
      refine ⟨δ,hδ,?_⟩
      rintro (_|x) hx
      · exact hv
      rw [← ej]
      refine sub ⟨hu trivial,hvδ ?_⟩
      change dist x.2.val (0:ℝ) < δ
      rwa [Real.dist_eq,sub_zero,abs_of_pos x.2.property.1]
    intro hs
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨l,t⟩ hm
    rcases t.property.1.eq_or_lt with ht|ht
    · have et : t = z := Subtype.ext ht.symm
      subst t
      have hv : Cone.vertex ∈ s := ez l ▸ (show collapse (l,z) ∈ s from hm)
      obtain ⟨δ,hδ,hsub⟩ := hs.2 hv
      have cont : Continuous (fun w : L × Ico 0 ε => w.2.val) :=
        continuous_subtype_val.comp continuous_snd
      filter_upwards [(cont.tendsto (l,z)).eventually (gt_mem_nhds hδ)] with w hw
      exact hsub _ (by unfold collapse; split; exact hw; exact hδ)
    let x : L × Ioo 0 ε := (l,⟨t.val,ht,t.property.2⟩)
    have hx : x ∈ Cone.ray ⁻¹' s := show Cone.ray x ∈ s by rw [← ej]; exact hm
    exact mem_of_superset ((oj.isOpenMap _ hs.1).mem_nhds (mem_image_of_mem j hx))
      (by rintro _ ⟨y,hy,rfl⟩; change collapse (j y) ∈ s; rw [ej]; exact hy)
  · rintro (_|x)
    · exact ⟨(hn.some,z),ez _⟩
    · exact ⟨j x,ej _⟩

open JointTopology.Whitney.Localization

/-- Restrict a single stratum and use the tube rank in its inherited
coordinates. The pair need only be defined in the punctured tube. -/
theorem cutPiece (b : BaseChart T c d) (a : Patch R S (incl q U ε))
    (hs : IsSmooth R T (baseMap q U ε)) (B : Stratum S)
    (hne : (incl q U ε ⁻¹' B.carrier).Nonempty)
    (hr : ∀ y : puncture q U ε, ∀ h : y.val.val ∈ B.carrier,
      TubeSubmersionAt A B q.tube ⟨_,h⟩ y.val.property) :
    ∃ C : Stratum R, Piece B C (incl q U ε) ∧
      MapClassData.IsSubmersion C.smooth T (fun x => baseMap q U ε x.val) := by
  let j := B.carrier.restrictPreimage (incl q U ε)
  obtain ⟨W,w⟩ := patch B.smooth (show IsOpenEmbedding j from
    Set.restrictPreimage_isOpenEmbedding B.carrier a.emb)
  have emb : IsSmoothEmbedding W R Subtype.val :=
    ⟨w.smooth a B.embedded.1 (fun _ => rfl),Subtype.val_injective,
     w.imm a B.embedded.1 B.embedded.2.2.1 (fun _ => rfl),
     IsEmbedding.subtypeVal.toHomeomorph,fun _ => rfl⟩
  let C : Stratum R := ⟨_,hne,B.locallyClosed.preimage a.emb.continuous,B.dim,B.kind,W,
    w.free B.noBoundary,emb⟩
  have lift (x) (e) (he : e ∈ B.smooth.smoothStructure.val) (hx : j x ∈ e.source) :=
    w.lift x e he hx
  refine ⟨C,⟨rfl,rfl,?_⟩,rankBase b B hr W ?_ ?_⟩
  · intro x y h u hu v hv hy hx eq
    obtain ⟨e,he,ex⟩ := B.smooth.smoothStructure.property.1.1 y
    have ey : j x = y := Subtype.ext h
    subst y
    obtain ⟨s,hs',sx,es,_⟩ := lift x e he ex
    have de := deriv (g := (Subtype.val : C.carrier → puncture q U ε))
      he hu ex hy sx es eq w.emb.continuous B.embedded.1 (fun _ => rfl)
    rw [plane_chart C x hv hx hs' sx,plane_chart B (j x) hu hy he ex]
    exact congrArg (fun L : Euclidean B.dim →L[ℝ] Euclidean n =>
      (LinearMap.range L.toLinearMap).map
        (WithLp.linearEquiv 2 ℝ (Euclidean n)).symm.toLinearMap) de
  · intro x e he hx
    obtain ⟨s,h,hm,eq,_⟩ := lift x e he hx
    exact ⟨s,h,hm,eq⟩
  · exact fun x => manifoldContDiffAt_comp (f := Subtype.val)
      R.smoothStructure.property.1.1 (emb.1 x) (hs x.val)

theorem product (D : Stratification S X ι) (hX : IsClosed X) (hw : IsWhitney D)
    (b : BaseChart T c d) (a : Patch R S (incl q U ε))
    (hs : IsSmooth R T (baseMap q U ε))
    (hr : ∀ j, ∀ y : puncture q U ε, ∀ h : y.val.val ∈ (D.piece j).carrier,
      TubeSubmersionAt A (D.piece j) q.tube ⟨_,h⟩ y.val.property)
    [Finite (Active D (incl q U ε))]
    (hp : RestrictContracts.proper (f q U ε X))
    (p : U × Ioo 0 ε) (box : CoordinateBox T p univ) :
    ∃ e : ProductHomeo (f q U ε X) p univ, (∀ z, f q U ε X (e z).val = z.2.val) ∧
      ∀ j, SmoothOnPiece R T e {y | y.val.val ∈ (D.piece j).carrier} := by
  let J := Active D (incl q U ε)
  let m := incl q U ε
  choose C hC using fun j : J => cutPiece b a hs (D.piece j.val) j.property (hr j.val)
  have carr (j : J) : (C j).carrier = m ⁻¹' (D.piece j.val).carrier := (hC j).1.carrier
  have closureEq (j : J) : closure (C j).carrier = m ⁻¹' closure (D.piece j.val).carrier := by
    rw [carr]
    exact Subset.antisymm (a.emb.continuous.closure_preimage_subset _)
      a.emb.isOpenMap.preimage_closure_subset_closure_preimage
  have incident (i j : J) (h : Incident (points (X := X) q U ε) (C i) (C j)) :
      Incident X (D.piece i.val) (D.piece j.val) := by
    obtain ⟨ne,y,hy,hx,hcl⟩ := h
    rw [closureEq] at hcl
    rw [carr] at hy
    exact ⟨fun eq => ne (by rw [carr,carr,eq]),m y,hy,hx,hcl⟩
  let E : Stratification R (points (X := X) q U ε) J := {
    noBoundary := a.free D.noBoundary
    locallyClosed := hX.isLocallyClosed.preimage a.emb.continuous
    piece := C
    cover := by
      apply Subset.antisymm
      · apply iUnion_subset
        intro j
        rw [carr]
        exact preimage_mono ((subset_iUnion (fun i => (D.piece i).carrier) j.val).trans D.cover.le)
      intro y hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp (D.cover.ge (show m y ∈ X from hy))
      let j : J := ⟨i,y,hi⟩
      exact mem_iUnion.mpr ⟨j,by rw [carr]; exact hi⟩
    locallyFinite := locallyFinite_of_finite _
    disjoint := by
      intro i j h
      rw [carr,carr]
      exact (D.disjoint (Subtype.val_injective.ne h)).preimage m
    frontier := by
      intro i j h
      have H := D.frontier _ _ (incident i j h)
      refine ⟨?_,(hC i).1.dim.trans_lt (H.2.trans_eq (hC j).1.dim.symm)⟩
      unfold relativeClosure
      rw [closureEq,carr,carr]
      exact fun _ hy => H.1 hy }
  have w : IsWhitney E := fun i j h =>
    transfer a E.noBoundary (hC i).1 (hC j).1 (hw _ _ (incident i j h))
  obtain ⟨e,he,_⟩ := finiteProduct E (hX.preimage a.emb.continuous) w box.1 hs
    (fun j => (hC j).2) hp p box
  refine ⟨e,he.2.2.1,fun j => ?_⟩
  by_cases h : (m ⁻¹' (D.piece j).carrier).Nonempty
  · let i : J := ⟨j,h⟩
    have sm : SmoothOnPiece R T e (C i).carrier := he.2.2.2 i
    rw [carr] at sm
    exact sm
  exact inactiveSmooth e _ h

theorem chartOfBox (D : Stratification S X ι) (hX : IsClosed X) (hw : IsWhitney D)
    (i : ι) (sub : A.carrier ⊆ X) (x : A.carrier)
    (h : PuncturedBox D i A x q.tube) : ∃ U ε, Chart q U ε D x := by
  obtain ⟨U,ε,ho,hx,_,_,⟨c,hc,hsub,δ,hδ,rect⟩,he,_,cont,_,W,_,rank,pro⟩ := h
  obtain ⟨t,ht,ht'⟩ := exists_between he
  let r : Ioo 0 ε := ⟨t,ht,ht'⟩
  let p : U × Ioo 0 ε := (⟨x,hx⟩,r)
  obtain ⟨T,d,b,box⟩ := baseExists ho hc (subset_closure.trans hsub) p x hδ rect
  obtain ⟨R,a⟩ := patch S (inclOpen q U ε ho cont)
  have lift (y : puncture q U ε) (e) (h : e ∈ S.smoothStructure.val) (hy : y.val.val ∈ e.source) :
      ∃ u ∈ R.smoothStructure.val, y ∈ u.source ∧ ∀ z, u z = e z.val.val := by
    obtain ⟨u,hu,hy',eq,_⟩ := a.lift y e h hy
    exact ⟨u,hu,hy',eq⟩
  have fin : {j | (incl q U ε ⁻¹' (D.piece j).carrier).Nonempty}.Finite := by
    apply W.2.2.1.subset
    rintro j ⟨y,hy⟩
    exact ⟨y.val.val,⟨y.val,y.property,rfl⟩,hy⟩
  let : Finite (Active D (incl q U ε)) := fin.to_subtype
  have hp := proper q U ε (X := X) pro
  obtain ⟨e,over,sm⟩ := product D hX hw b a (smoothBase b cont lift)
    (fun j y h => rank j ⟨_,h⟩ y.val.property ⟨y.val,y.property,rfl⟩) hp p box
  obtain ⟨H,hv,hi,eq⟩ := extend q U ε sub he cont p e over
  have compact := hp {p} isCompact_singleton
  let : CompactSpace (FiberAt (f q U ε X) p) := isCompact_iff_compactSpace.mp compact
  exact ⟨U,ε,ho,hx,he,openRegion q U ε ho cont,r,R,T,lift,
    ⟨c,hc,b.sub,d,b.mem,b.src,b.eq⟩,compact,quotientCone he,e,H,over,sm,hv,hi,eq⟩

/-- TOP02-8.15. A conical neighborhood with the tube's squared radius. -/
theorem conicalChart : conicalChartType.{u,v} := by
  intro n k M _ S X ι D hX hw i x
  obtain ⟨T,hT,hT',free,emb,E,ag,mod,top,B,g,t,h⟩ := punctured D hX hw i x
  let A : Stratum S := ⟨(D.piece i).carrier,(D.piece i).nonempty,(D.piece i).locallyClosed,
    (D.piece i).dim,.euclidean,T,free,emb⟩
  let q : StratumTube.{u,u,u} A := {
    rank := n - A.dim, index := A.carrier, E := E, group := ag, moduleFiber := mod,
    topology := top, bundle := B, metric := g, tube := t }
  have sub : A.carrier ⊆ X := (subset_iUnion (fun j => (D.piece j).carrier) i).trans D.cover.le
  exact ⟨T,hT,hT',free,emb,q,chartOfBox (q := q) D hX hw i sub x h⟩

end
end JointTopology.Whitney.Conical
