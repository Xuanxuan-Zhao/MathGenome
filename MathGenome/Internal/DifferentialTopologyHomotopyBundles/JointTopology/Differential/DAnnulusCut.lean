import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.InnerProductSpace.Calculus
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusCut
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularDomains

noncomputable section
namespace JointTopology.AnnulusCut
open Cap HandleData GlueData SmoothManifolds ModelData Set Filter Topology
open scoped ContDiff
universe u
open private recoverPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

open SliceData RegularDomains BoundaryData
set_option maxHeartbeats 500000
section Exterior
variable {Y : Type u} [TopologicalSpace Y] {b : ModelKind} {T : Manifold 2 b Y}

lemma reflectSlice {K : Set Y} {c : ModelData.ModelChart 2 .euclidean Y}
    (hc : CompatibleChart T c) (hs : IsSliceChart K 2 .halfSpace c)
    {x : Y} (hx : x ∈ c.source) :
    ∃ d : ModelData.ModelChart 2 .euclidean Y, CompatibleChart T d ∧ x ∈ d.source ∧
      IsSliceChart (interior K)ᶜ 2 .halfSpace d := by
  let e := Homeomorph.Set.univ (ModelData.Euclidean 2)
  let d : ModelData.ModelChart 2 .euclidean Y := c.transHomeomorph
    ((e.trans (Homeomorph.neg _)).trans e.symm)
  have hd : CompatibleChart T d := by
    intro a ha p hp hpa
    have cd : MapData.ChartContDiffAt ⊤ c d id p :=
      ⟨univ,isOpen_univ,mem_univ _,Neg.neg,contDiff_id.neg.contDiffOn,
        Eventually.of_forall fun _ => rfl⟩
    have dc : MapData.ChartContDiffAt ⊤ d c id p :=
      ⟨univ,isOpen_univ,mem_univ _,Neg.neg,contDiff_id.neg.contDiffOn,
        Eventually.of_forall fun y => neg_neg (c y).val⟩
    exact ⟨LocalCoordinateExtension.comp (hc a ha p hp hpa).1 dc,
      LocalCoordinateExtension.comp cd (hc a ha p hp hpa).2⟩
  refine ⟨d,hd,hx,isSliceChart_of_mem_iff d le_rfl (by decide) ?_⟩
  intro y hy
  rw [SliceStructures.coordinateSlice_full]
  change y ∉ interior K ↔ 0 ≤ -(c y).val (Fin.last 1)
  have iffK (z : Y) (hz : z ∈ c.source) : z ∈ K ↔ 0 ≤ (c z).val (Fin.last 1) := by
    rw [mem_iff_slice hs hz,SliceStructures.coordinateSlice_full]
    rfl
  rw [neg_nonneg]
  constructor
  · intro h
    by_contra! pos
    apply h
    apply mem_interior_iff_mem_nhds.mpr
    have ct := (continuous_apply (Fin.last 1)).continuousAt.comp
      (continuous_subtype_val.continuousAt.comp (c.continuousAt hy))
    filter_upwards [c.open_source.mem_nhds hy,ct.eventually (lt_mem_nhds pos)] with z hz hz'
    exact (iffK z hz).mpr (le_of_lt hz')
  · intro h hi
    have eq := le_antisymm h ((iffK y hy).mp (interior_subset hi))
    apply half_slice_face_not_interior SliceStructures.coordinateSlice_full
      SliceStructures.sliceProjection_embedding hs hy _ hi
    refine ⟨le_rfl,?_⟩
    rw [full_sliceProjection SliceStructures.sliceProjection_embedding]
    exact eq

lemma exterior (hT : IsBoundaryless T) (N : Body.{u} 2) (j : N.X → Y)
    (reg : closure (interior (range j)) = range j) (cl : IsClosed (range j)) (hj : IsSmoothEmbedding N.smooth T j) :
    ∃ S : Manifold 2 .halfSpace (↥((interior (range j))ᶜ)),
      IsSmoothEmbedding S T Subtype.val ∧
      Subtype.val '' boundary S = j '' boundary N.smooth := by
  let K := range j
  let U := (interior K)ᶜ
  have eq := (regular_domain_topology N.smooth T j hT cl hj).2
  have chartsU : HasSliceCharts T U 2 .halfSpace := by
    refine ⟨le_rfl,fun x hx => ?_⟩
    by_cases h : x ∈ K
    · have hx' : x ∈ frontier K := ⟨subset_closure h,hx⟩
      obtain ⟨p,hp,rfl⟩ :
        x ∈ j '' boundary N.smooth := eq.symm ▸ hx'
      obtain ⟨c,hc,hm,hs,_⟩ := SliceStructures.boundary_slice N.smooth T j hT hj p hp
      exact ⟨.halfSpace,.inr rfl,reflectSlice hc hs hm⟩
    · obtain ⟨c,hc,hm,_⟩ := negative_sublevel_chart SliceStructures.coordinateSlice_full
        T (fun _ => -1) continuous_const hT x (by norm_num)
      let d := c.restrOpen Kᶜ cl.isOpen_compl
      refine ⟨.euclidean,.inl rfl,d,compatibleChart_restrOpen T c hc _ _,⟨hm,h⟩,
        isSliceChart_of_mem_iff d le_rfl (by simp) ?_⟩
      intro y hy
      rw [SliceStructures.coordinateSlice_full]
      exact ⟨fun _ => mem_univ _,fun _ hi => hy.2 (interior_subset hi)⟩
  obtain ⟨S,emb,_⟩ := SliceStructures.slice_structure T U hT chartsU
  have hu : IsClosed U := isOpen_interior.isClosed_compl
  have ht := (regular_domain_inclusion_topology regular_domain_topology T U S hT ⟨hu,emb⟩).2
  refine ⟨S,emb,ht.trans ?_⟩
  rw [eq,show U = (interior (range j))ᶜ from rfl,frontier_compl]
  rw [frontier,frontier,reg,cl.closure_eq,interior_interior]
end Exterior

section Radial
variable {X : Type u} [TopologicalSpace X] {v : X → V 2} {w r : ℝ}

def radial (a : V 2) (r : ℝ) (v : X → V 2) (z : X × Ioo (-w) w) :=
  a + (r - z.2.val) • v z.1

lemma radialOpen (a : V 2) (hw : w < r) (hv : IsEmbedding v)
    (unit : ∀ x, ‖v x‖ = 1) (onto : ∀ z, ‖z‖ = 1 → ∃ x, v x = z) :
    IsOpenEmbedding (radial (w := w) a r v) := by
  let b : X → Metric.sphere (0 : V 2) 1 := fun x =>
    ⟨v x,mem_sphere_zero_iff_norm.mpr (unit _)⟩
  have hb : IsOpenEmbedding b := by
    apply IsEmbedding.isOpenEmbedding_of_surjective
    · exact IsEmbedding.subtypeVal.of_comp_iff.mp hv
    · intro y
      obtain ⟨x,h⟩ := onto y (mem_sphere_zero_iff_norm.mp y.property)
      exact ⟨x,Subtype.ext h⟩
  let t : Ioo (-w) w → Ioi (0 : ℝ) := fun z =>
    ⟨r - z.val,sub_pos.mpr (z.property.2.trans hw)⟩
  have ht : IsOpenEmbedding t :=
    IsOpenEmbedding.of_comp t isOpen_Ioi.isOpenEmbedding_subtypeVal
      ((Homeomorph.subLeft r).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal)
  exact (Homeomorph.addLeft a).isOpenEmbedding.comp
    ((isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal).comp
      ((homeomorphUnitSphereProd (V 2)).symm.isOpenEmbedding.comp (hb.prodMap ht)))

lemma radialWidth [CompactSpace X] (a : V 2) (hr : 0 < r) (hv : Continuous v)
    (unit : ∀ x, ‖v x‖ = 1) {W : Set (V 2)} (o : IsOpen W) (sub : Metric.closedBall a r ⊆ W) :
    ∃ w : ℝ, 0 < w ∧ w < r ∧ ∀ z : X × Ioo (-w) w, radial a r v z ∈ W := by
  let f : X × ℝ → V 2 := fun z => a + (r-z.2) • v z.1
  have cf : Continuous f := continuous_const.add
    ((continuous_const.sub continuous_snd).smul (hv.comp continuous_fst))
  have cl : IsClosed (Prod.snd '' (f ⁻¹' Wᶜ)) :=
    isClosedMap_snd_of_compactSpace _ (o.isClosed_compl.preimage cf)
  have nz : (0 : ℝ) ∉ Prod.snd '' (f ⁻¹' Wᶜ) := by
    rintro ⟨⟨x,t⟩,h,e⟩
    change t = 0 at e
    apply h
    apply sub
    simp [f,e,Metric.mem_closedBall,dist_eq_norm,norm_smul,unit,abs_of_pos hr]
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp cl.isOpen_compl 0 nz
  refine ⟨min δ (r/2),lt_min hδ (by positivity),min_lt_of_right_lt (by linarith),?_⟩
  intro z
  have hm : z.2.val ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨(neg_le_neg (min_le_left _ _)).trans_lt z.2.property.1,
      z.2.property.2.trans_le (min_le_left _ _)⟩
  by_contra hn
  exact h hm ⟨(z.1,z.2.val),hn,rfl⟩

omit [TopologicalSpace X] in
lemma radialNorm (a : V 2) (hw : w < r) (unit : ∀ x, ‖v x‖ = 1)
    (z : X × Ioo (-w) w) : ‖radial a r v z - a‖ = r-z.2.val := by
  rw [radial,add_sub_cancel_left,norm_smul,unit,mul_one,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr (z.2.property.2.trans hw))]

omit [TopologicalSpace X] in
lemma radialPlots (a : V 2) (hw : w < r) (unit : ∀ x, ‖v x‖ = 1)
    (z : X × Ioo (-w) w) :
    matchesAt (pair (ambient v) (ambient Subtype.val)) (ambient id) (radial a r v) z := by
  intro d s f x _
  constructor
  · rintro ⟨⟨U,o,m,F,c,e⟩,V',p,n,G,k,h⟩
    refine ⟨U ∩ V',o.inter p,⟨m,n⟩,fun y => a + (r-G y) • F y,
      contDiffOn_const.add ((contDiffOn_const.sub (k.mono inter_subset_right)).smul
        (c.mono inter_subset_left)),?_⟩
    filter_upwards [e,h] with y ey hy
    exact congrArg₂ (fun t u => a + (r-t) • u) hy ey
  · rintro ⟨U,o,m,F,c,e⟩
    let H := fun y => F y - a
    have ch : ContDiffOn ℝ ∞ H U := c.sub contDiffOn_const
    let Z := U ∩ H ⁻¹' {0}ᶜ
    have oz : IsOpen Z := ch.continuousOn.isOpen_inter_preimage o isClosed_singleton.isOpen_compl
    have ep : ∀ᶠ y in 𝓝 x, H y.val = (r-(f y).2.val) • v (f y).1 ∧
        ‖H y.val‖ = r-(f y).2.val := by
      filter_upwards [e] with y ey
      change F y.val = radial a r v (f y) at ey
      unfold H
      rw [ey,radialNorm a hw unit,radial,add_sub_cancel_left]
      exact ⟨rfl,rfl⟩
    have mz : x.val ∈ Z := ⟨m,norm_pos_iff.mp (ep.self_of_nhds.2.symm ▸
      sub_pos.mpr ((f x).2.property.2.trans hw))⟩
    have ch' : ContDiffOn ℝ ∞ H Z := ch.mono inter_subset_left
    have cn : ContDiffOn ℝ ∞ (fun y => ‖H y‖) Z := ch'.norm ℝ fun _ h => h.2
    refine ⟨⟨Z,oz,mz,fun y => ‖H y‖⁻¹ • H y,
      (cn.inv fun _ h => norm_ne_zero_iff.mpr h.2).smul ch',?_⟩,
      Z,oz,mz,fun y => r - ‖H y‖,contDiffOn_const.sub cn,?_⟩
    · filter_upwards [ep] with y hy
      exact (congrArg₂ (fun t u => t⁻¹ • u) hy.2 hy.1).trans
        (inv_smul_smul₀ (sub_pos.mpr ((f y).2.property.2.trans hw)).ne' _)
    · filter_upwards [ep] with y hy
      exact (congrArg (r - ·) hy.2).trans (sub_sub_cancel _ _)
end Radial

section Images
variable {Y : Type u} [TopologicalSpace Y] {W : Set (V 2)} {p : W → Y}

lemma roundSets (o : IsOpen W) (hp : IsOpenEmbedding p) (a : V 2) {r : ℝ} (hr : 0 < r)
    (cl : IsClosed (p '' (Subtype.val ⁻¹' Metric.closedBall a r))) :
    let K := p '' (Subtype.val ⁻¹' Metric.closedBall a r)
    interior K = p '' (Subtype.val ⁻¹' Metric.ball a r) ∧ closure (interior K) = K := by
  intro K
  have pi : p ⁻¹' interior K = Subtype.val ⁻¹' Metric.ball a r := by
    rw [hp.isOpenMap.preimage_interior_eq_interior_preimage hp.continuous]
    unfold K
    rw [preimage_image_eq _ hp.injective,
      ← o.isOpenMap_subtype_val.preimage_interior_eq_interior_preimage continuous_subtype_val,
      interior_closedBall a hr.ne']
  have eq : interior K = p '' (Subtype.val ⁻¹' Metric.ball a r) := by
    rw [← pi,image_preimage_eq_of_subset (interior_subset.trans (image_subset_range _ _))]
  refine ⟨eq,Subset.antisymm (closure_minimal interior_subset cl) ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change x ∈ p ⁻¹' closure (interior K)
  rw [hp.isOpenMap.preimage_closure_eq_closure_preimage hp.continuous,pi,
    ← o.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage continuous_subtype_val,
    closure_ball a hr.ne']
  exact hx

lemma affineDisk (a : V 2) {r : ℝ} (hr : 0 < r) (sub : Metric.closedBall a r ⊆ W) :
    ∃ q : Disk 2 → W, IsEmbedding q ∧
      (∀ z, (q z).val = a + r • z.val) ∧ range q = Subtype.val ⁻¹' Metric.closedBall a r ∧
      ∀ z, matchesAt (ambient Subtype.val) (ambient Subtype.val) q z := by
  let q : Disk 2 → W := fun z => ⟨a + r • z.val,sub (by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le z.property)⟩
  have cq : Continuous q := by unfold q; fun_prop
  have inj : Function.Injective q := by
    intro x y e
    have h : a + r • x.val = a + r • y.val := congrArg Subtype.val e
    exact Subtype.ext (smul_right_injective _ hr.ne' (add_left_cancel h))
  have : CompactSpace (Disk 2) := isCompact_iff_compactSpace.mp (by
    have k := isCompact_closedBall (0 : V 2) 1
    simp only [Metric.closedBall,dist_zero_right] at k
    exact k)
  refine ⟨q,(cq.isClosedEmbedding inj).isEmbedding,fun _ => rfl,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      change a + r • y.val ∈ Metric.closedBall a r
      rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le y.property
    · intro hx
      have h : ‖x.val - a‖ ≤ r := by rw [← dist_eq_norm]; exact hx
      refine ⟨⟨r⁻¹ • (x.val-a),?_⟩,Subtype.ext ?_⟩
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
        exact h
      · change a + r • r⁻¹ • (x.val-a) = x.val
        rw [smul_inv_smul₀ hr.ne',add_sub_cancel]
  · intro z d s f x _
    constructor
    · rintro ⟨U,o,m,F,c,e⟩
      exact ⟨U,o,m,fun y => a + r • F y,contDiffOn_const.add ((contDiffOn_const (c := r)).smul c),
        e.fun_comp (fun z => a + r • z)⟩
    · rintro ⟨U,o,m,F,c,e⟩
      refine ⟨U,o,m,fun y => r⁻¹ • (F y-a),(contDiffOn_const (c := r⁻¹)).smul (c.sub (contDiffOn_const (c := a))),?_⟩
      filter_upwards [e] with y hy
      change F y.val = a + r • (f y).val at hy
      change r⁻¹ • (F y.val-a) = (f y).val
      rw [hy,add_sub_cancel_left,inv_smul_smul₀ hr.ne']
end Images

open DGlue C3_1
open private negPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
section Pieces
variable {Y : Type u} [TopologicalSpace Y] {b : ModelKind} {T : Manifold 2 b Y}
    {M : Body.{u} 2} {A : Closed.{u} 1} {i : M.X → Y} {w : ℝ}

lemma makeFace (hi : IsEmbedding i)
    (si : IsSmoothEmbedding M.smooth T i) {g : A.X → Y}
    (sg : Param A.smooth T g) (eq : i '' boundary M.smooth = range g) :
    ∃ F : Face M A, range F.map = boundary M.smooth ∧ ∀ x, i (F.map x) = g x := by
  obtain ⟨B,hB,_⟩ := DCollar.full M
  let j : boundary M.smooth → Y := i ∘ Subtype.val
  have he : IsEmbedding j := hi.comp IsEmbedding.subtypeVal
  have rj : range j = range g := by rw [show j = i ∘ Subtype.val from rfl,range_comp,
    Subtype.range_val,eq]
  have ex (x : A.X) : g x ∈ range j := rj.symm ▸ (mem_range_self x : g x ∈ range g)
  choose l hl using ex
  have el : j ∘ l = g := funext hl
  have cl : Continuous l := he.isInducing.continuous_iff.mpr
    (el.symm ▸ (continuous_iff_continuousAt.mpr fun x => (sg.sm x).1 : Continuous g))
  have sl : Function.Surjective l := by
    intro y
    have hy : j y ∈ range g := rj ▸ (mem_range_self y : j y ∈ range j)
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,he.injective ((hl x).trans hx)⟩
  have sj := (boundaryParam (W := M) hB).comp (paramEmb si)
  have := A.closed.1
  have sm : Param A.smooth B l := sj.lift (f := l) (by rw [show i ∘ Subtype.val = j from rfl,el]; exact sg) cl
  let F : Face M A := ⟨l,B,hB,sm.embedding,by rw [sl.range_eq]; exact isClopen_univ⟩
  refine ⟨F,?_,hl⟩
  change range (Subtype.val ∘ l) = _
  rw [range_comp,sl.range_eq,image_univ,Subtype.range_val]

abbrev Times (w : ℝ) := Ioo (-w) w
abbrev Half (w : ℝ) := Ico (0:ℝ) w

lemma halfCollar (hi : IsEmbedding i) (si : IsSmoothEmbedding M.smooth T i)
    (F : Face M A) (full : range F.map = boundary M.smooth)
    (hw : 0 < w) (q : A.X × Times w → Y)
    (hq : openProduct (pair (charts A.smooth) (ambient Subtype.val)) (charts T) q)
    (base : ∀ x, i (F.map x) = q (x,⟨0,neg_lt_zero.mpr hw,hw⟩))
    (t : Half w → Times w) (et : IsEmbedding t)
    (zt : ∀ x, (t x).val = 0 ↔ x.val = 0)
    (st : ∀ x, matchesAt (ambient Subtype.val) (ambient Subtype.val) t x)
    (side : ∀ z, q z ∈ range i ↔ z.2 ∈ range t) :
    ∃ f : A.X × Half w → M.X, (∀ z, i (f z) = q (z.1,t z.2)) ∧
      (∀ x, f (x,⟨0,le_rfl,hw⟩) = F.map x) ∧
      (∀ z, f z ∈ boundary M.smooth ↔ z.2.val = 0) ∧
      openProduct (pair (charts A.smooth) (ambient Subtype.val)) (charts M.smooth) f := by
  let k := Prod.map (id : A.X → A.X) t
  have ex (z : A.X × Half w) : ∃ y, i y = q (k z) := (side _).mpr ⟨z.2,rfl⟩
  choose f ef using ex
  have eq : i ∘ f = q ∘ k := funext ef
  have ef' : IsEmbedding f := hi.of_comp_iff.mp (by
    rw [eq]; exact hq.1.isEmbedding.comp (IsEmbedding.id.prodMap et))
  have b0 (z : A.X × Half w) (h : z.2.val = 0) : f z = F.map z.1 := by
    apply hi.injective
    rw [ef,base]
    exact congrArg q (Prod.ext rfl (Subtype.ext ((zt _).mpr h)))
  refine ⟨f,ef,fun x => b0 _ rfl,?_,⟨⟨ef',?_⟩,?_⟩⟩
  · intro z
    rw [← full]
    constructor
    · rintro ⟨a,ha⟩
      have e := hq.1.injective ((ef z).symm.trans ((congrArg i ha.symm).trans (base a)))
      exact (zt _).mp (congrArg (fun y : A.X × Times w => y.2.val) e)
    · exact fun h => ⟨_,(b0 z h).symm⟩
  · have er : range f = i ⁻¹' range q := by
      ext x
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨_,(ef z).symm⟩
      · rintro ⟨⟨a,s⟩,h⟩
        obtain ⟨u,hu⟩ := (side (a,s)).mp ⟨x,h.symm⟩
        change t u = s at hu
        subst s
        exact ⟨(a,u),hi.injective ((ef _).trans h)⟩
    rw [er]
    exact hq.1.isOpen_range.preimage hi.continuous
  · intro z d s g x _
    have e : i ∘ f ∘ g = q ∘ k ∘ g := funext fun y => ef (g y)
    have m := hq.2 _ d s (k ∘ g) x rfl
    rw [← e] at m
    have a := st _ d s (Prod.snd ∘ g) x rfl
    exact (and_congr_right fun _ => a).trans (m.trans ⟨recoverPlot hi si,smoothPlots si.1⟩)
end Pieces

section Assembly
variable {Y : Type u} [TopologicalSpace Y] {b : ModelKind} {T : Manifold 2 b Y}

def Realizes (T : Manifold 2 b Y) (K : Set Y) : Prop :=
  ∃ (E : Input.{u} 1) (A : Joined E) (e : A.space.Y → Y),
    Full E ∧ Disks E.N 1 ∧ IsDiffeomorphism A.smooth T e ∧
      range (e ∘ A.space.j) = K ∧ range (e ∘ A.space.i) = (interior K)ᶜ

lemma glueBack (closed : IsClosedManifold T) (M N : Body.{u} 2)
    (cm : CompactSpace M.X) (cn : CompactSpace N.X) (disks : Disks N 1)
    (i : M.X → Y) (j : N.X → Y) (hi : IsEmbedding i) (hj : IsEmbedding j)
    (si : IsSmoothEmbedding M.smooth T i) (sj : IsSmoothEmbedding N.smooth T j)
    (ri : range i = (interior (range j))ᶜ)
    (A : Closed.{u} 1) (F : Face M A) (G : Face N A)
    (fm : range F.map = boundary M.smooth) (gn : range G.map = boundary N.smooth)
    {w : ℝ} (hw : 0 < w) (q : A.X × Times w → Y)
    (hq : openProduct (pair (charts A.smooth) (ambient Subtype.val)) (charts T) q)
    (bf : ∀ x, i (F.map x) = q (x,⟨0,neg_lt_zero.mpr hw,hw⟩))
    (bg : ∀ x, j (G.map x) = q (x,⟨0,neg_lt_zero.mpr hw,hw⟩))
    (neg : ∀ z, q z ∈ range i ↔ z.2.val ≤ 0)
    (pos : ∀ z, q z ∈ range j ↔ 0 ≤ z.2.val) :
    Realizes T (range j) := by
  let l : Half w → Times w := fun t =>
    ⟨-t.val,neg_lt_neg t.property.2,(neg_nonpos.mpr t.property.1).trans_lt hw⟩
  let r : Half w → Times w := fun t =>
    ⟨t.val,(neg_lt_zero.mpr hw).trans_le t.property.1,t.property.2⟩
  have el : IsEmbedding l := IsEmbedding.subtypeVal.of_comp_iff.mp
    ((Homeomorph.neg ℝ).isEmbedding.comp IsEmbedding.subtypeVal)
  have er : IsEmbedding r := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  obtain ⟨L,eL,bL,zL,pL⟩ := halfCollar hi si F fm hw q hq bf l el
    (fun _ => neg_eq_zero) (fun _ _ _ g x _ => negPlot Subtype.val g x) (by
      intro z
      rw [neg]
      constructor
      · intro h
        exact ⟨⟨-z.2.val,neg_nonneg.mpr h,by simpa using neg_lt_neg z.2.property.1⟩,
          Subtype.ext (neg_neg _)⟩
      · rintro ⟨t,ht⟩
        rw [← ht]
        exact neg_nonpos.mpr t.property.1)
  obtain ⟨R,eR,bR,zR,pR⟩ := halfCollar hj sj G gn hw q hq bg r er
    (fun _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl) (by
      intro z
      rw [pos]
      constructor
      · exact fun h => ⟨⟨_,h,z.2.property.2⟩,rfl⟩
      · rintro ⟨t,ht⟩
        rw [← ht]
        exact t.property.1)
  have did : IsDiffeomorphism A.smooth A.smooth id :=
    ⟨identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩
  let E : Input.{u} 1 := ⟨M,N,cm,cn,A,A,F,G,⟨w,hw,L,bL,zL,pL⟩,⟨w,hw,R,bR,zR,pR⟩,id,did⟩
  have := T.topologicalManifold.hausdorff
  have cl := (isCompact_range hj.continuous).isClosed
  have meet (x : M.X) (y : N.X) : i x = j y ↔ ∃ a, F.map a = x ∧ G.map a = y := by
    constructor
    · intro h
      have hy : j y ∈ (interior (range j))ᶜ := ri ▸ (show j y ∈ range i from ⟨x,h⟩)
      have fr : j y ∈ frontier (range j) := ⟨subset_closure (mem_range_self y),hy⟩
      rw [← (regular_domain_topology N.smooth T j closed.2 cl sj).2] at fr
      change j y ∈ j '' boundary N.smooth at fr
      rw [← gn] at fr
      obtain ⟨_,⟨a,rfl⟩,e⟩ := fr
      exact ⟨a,hi.injective ((bf a).trans ((bg a).symm.trans (e.trans h.symm))),hj.injective e⟩
    · rintro ⟨a,rfl,rfl⟩
      exact (bf a).trans (bg a).symm
  have c := hi.continuous.sumElim hj.continuous
  have quot : IsQuotientMap (Sum.elim i j) := by
    apply c.isClosedMap.isQuotientMap c
    intro y
    by_cases h : y ∈ range j
    · obtain ⟨z,rfl⟩ := h
      exact ⟨.inr z,rfl⟩
    · obtain ⟨x,rfl⟩ : y ∈ range i := by rw [ri]; exact fun t => h (interior_subset t)
      exact ⟨.inl x,rfl⟩
  let S : Space E := ⟨Y,closed.1,inferInstance,T.topologicalManifold.secondCountable,
    i,j,hi,hj,meet,quot,q,hq.1,by
      intro z hz
      refine Eq.trans ?_ (eL (z.1,⟨-z.2.val,neg_nonneg.mpr hz,by simpa using neg_lt_neg z.2.property.1⟩)).symm
      exact congrArg q (Prod.ext rfl (Subtype.ext (neg_neg _).symm)),by
      intro z hz
      exact (eR (z.1,⟨_,hz,z.2.property.2⟩)).symm⟩
  exact ⟨E,⟨S,b,T,closed,si,sj,hq⟩,id,⟨fm,gn⟩,disks,
    ⟨identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩,rfl,ri⟩

lemma assembleCut (closed : IsClosedManifold T) (N : Body.{u} 2)
    (cn : CompactSpace N.X) (disks : Disks N 1)
    (j : N.X → Y) (hj : IsEmbedding j) (sj : IsSmoothEmbedding N.smooth T j)
    (reg : closure (interior (range j)) = range j)
    (B : Manifold 1 .euclidean (boundary N.smooth))
    (nb : BoundaryOrientationData.IsNaturalBoundary N.smooth B)
    {w : ℝ} (hw : 0 < w) (q : boundary N.smooth × Times w → Y)
    (hq : openProduct (pair (charts B) (ambient Subtype.val)) (charts T) q)
    (base : ∀ x : boundary N.smooth, j x.val = q (x,⟨0,neg_lt_zero.mpr hw,hw⟩))
    (neg : ∀ z, q z ∈ (interior (range j))ᶜ ↔ z.2.val ≤ 0)
    (pos : ∀ z, q z ∈ range j ↔ 0 ≤ z.2.val) :
    Realizes T (range j) := by
  have := T.topologicalManifold.hausdorff
  have := closed.1
  have cl := (isCompact_range hj.continuous).isClosed
  obtain ⟨S,si,bd⟩ := exterior closed.2 N j reg cl sj
  let U := (interior (range j))ᶜ
  let M : Body.{u} 2 := ⟨U,.halfSpace,S⟩
  let i : M.X → Y := Subtype.val
  have hi : IsEmbedding i := IsEmbedding.subtypeVal
  have ri : range i = U := Subtype.range_val
  have cm : CompactSpace M.X := isCompact_iff_compactSpace.mp
    (show IsCompact U from isOpen_interior.isClosed_compl.isCompact)
  have := N.smooth.topologicalManifold.hausdorff
  have cb : CompactSpace (boundary N.smooth) :=
    isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary N.smooth).isCompact
  let A : Closed.{u} 1 := ⟨⟨_,.euclidean,B⟩,cb,intrinsicBoundary_euclidean B⟩
  have pb := boundaryParam (W := N) nb
  let G : Face N A := ⟨id,B,nb,(pb.lift (f := id) pb continuous_id).embedding,
    by simpa using (isClopen_univ (X := boundary N.smooth))⟩
  have sg : Param A.smooth T (j ∘ Subtype.val) := pb.comp (paramEmb sj)
  have eq : i '' boundary M.smooth = range (j ∘ (Subtype.val : boundary N.smooth → N.X)) := by
    rw [range_comp,Subtype.range_val]
    exact bd
  obtain ⟨F,fm,ef⟩ := makeFace (M := M) (A := A) hi si sg eq
  exact glueBack closed M N cm cn disks i j hi hj si sj ri A F G fm Subtype.range_val
    hw q hq (fun x => (ef x).trans (base x)) base (by rw [ri]; exact neg) pos

lemma singleDisk :
    ∃ N : Body.{u} 2, CompactSpace N.X ∧ Disks N 1 ∧
      ∃ d : N.X ≃ₜ Disk 2, (∀ z, matchesAt (charts N.smooth) (ambient Subtype.val) d z) ∧
      ∀ x, x ∈ boundary N.smooth ↔ ‖(d x).val‖ = 1 := by
  obtain ⟨N,cn,⟨M⟩⟩ := DiskAtlas.diskBody.{u} 1
  let d := M.d.symm.trans (Homeomorph.uniqueProd (Fin 1) (Disk 2))
  have e (x : N.X) : M.d (0,d x) = x := by
    have h : (0,d x) = M.d.symm x := Prod.ext (Subsingleton.elim _ _) rfl
    rw [h,M.d.apply_symm_apply]
  refine ⟨N,cn,⟨M.d,M.plots,M.bd⟩,d,?_,?_⟩
  · intro z k s f x _
    have h := (M.plots 0 _ k s (d ∘ f) x rfl).symm
    rw [show (fun t : Disk 2 => M.d (0,t)) ∘ d ∘ f = f from funext fun y => e (f y)] at h
    exact h
  · intro x
    exact (iff_of_eq (congrArg (· ∈ boundary N.smooth) (e x).symm)).trans (M.bd 0 _)

lemma rimCoordinates (N : Body.{u} 2) (d : N.X ≃ₜ Disk 2)
    (plots : ∀ z, matchesAt (charts N.smooth) (ambient Subtype.val) d z)
    (bd : ∀ x, x ∈ boundary N.smooth ↔ ‖(d x).val‖ = 1)
    (B : Manifold 1 .euclidean (boundary N.smooth))
    (nb : BoundaryOrientationData.IsNaturalBoundary N.smooth B) :
    let v := fun x : boundary N.smooth => (d x.val).val
    IsEmbedding v ∧ (∀ x, ‖v x‖ = 1) ∧ (∀ z, ‖z‖ = 1 → ∃ x, v x = z) ∧
      ∀ z, matchesAt (charts B) (ambient id) v z := by
  intro v
  refine ⟨IsEmbedding.subtypeVal.comp (d.isEmbedding.comp IsEmbedding.subtypeVal),
    fun x => (bd _).mp x.property,?_,?_⟩
  · intro z hz
    let y : Disk 2 := ⟨z,hz.le⟩
    have h : (d (d.symm y)).val = z := congrArg Subtype.val (d.apply_symm_apply y)
    exact ⟨⟨d.symm y,(bd _).mpr (by rw [h,hz])⟩,h⟩
  · intro z k s f x _
    have emb := TransversePreimage.natural_boundary_embedding N.smooth B nb
    have h : charts B s f x ↔ charts N.smooth s (Subtype.val ∘ f) x :=
      ⟨smoothPlots emb.1,recoverPlot IsEmbedding.subtypeVal emb⟩
    exact h.trans (plots _ k s (Subtype.val ∘ f) x rfl)
end Assembly

theorem cutRound : cutRoundType.{u} := by
  intro C P W p a r o hr sub hp B K
  have := P.space.hausdorff
  obtain ⟨N,cn,disks,d,plots,bd⟩ := singleDisk.{u}
  obtain ⟨f,hf,ef,rf,pf⟩ := affineDisk a hr sub
  let j := p ∘ f ∘ d
  have hj : IsEmbedding j := hp.1.isEmbedding.comp (hf.comp d.isEmbedding)
  have mj : ∀ z, matchesAt (charts N.smooth) (charts P.smooth) j z := by
    intro z k s g x _
    exact (plots _ k s g x rfl).trans ((pf _ k s (d ∘ g) x rfl).trans
      (hp.2 _ k s (f ∘ d ∘ g) x rfl))
  have sj := embeddingOfMatches hj (smoothOfMatches hj.continuous mj) mj
  have rj : range j = K := by
    unfold j
    rw [range_comp,range_comp,d.surjective.range_eq,image_univ,rf]
  have cl : IsClosed K := rj ▸ (isCompact_range hj.continuous).isClosed
  obtain ⟨inside,reg⟩ := roundSets o hp.1 a hr cl
  change interior K = B at inside
  change closure (interior K) = K at reg
  obtain ⟨S,ns,_⟩ := DCollar.full N
  let v := fun x : boundary N.smooth => (d x.val).val
  obtain ⟨hv,unit,onto,mv⟩ := rimCoordinates N d plots bd S ns
  have : CompactSpace (boundary N.smooth) :=
    isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary N.smooth).isCompact
  obtain ⟨w,hw,small,mem⟩ := radialWidth a hr (v := v) hv.continuous unit o sub
  let t : boundary N.smooth × Times w → W := fun z => ⟨radial a r v z,mem z⟩
  let q := p ∘ t
  have ht : IsOpenEmbedding t := IsOpenEmbedding.of_comp t o.isOpenEmbedding_subtypeVal
    (radialOpen a small hv unit onto)
  have hq : openProduct (pair (charts S) (ambient Subtype.val)) (charts P.smooth) q := by
    refine ⟨hp.1.comp ht,?_⟩
    intro z k s g x _
    have h := mv _ k s (Prod.fst ∘ g) x rfl
    exact (and_congr_left fun _ => h).trans
      ((radialPlots a small unit _ k s g x rfl).trans (hp.2 _ k s (t ∘ g) x rfl))
  have base (x : boundary N.smooth) :
      j x.val = q (x,⟨0,neg_lt_zero.mpr hw,hw⟩) := by
    apply congrArg p
    apply Subtype.ext
    change (f (d x.val)).val = a + (r-0) • (d x.val).val
    rw [ef,sub_zero]
  have neg (z : boundary N.smooth × Times w) :
      q z ∈ (interior (range j))ᶜ ↔ z.2.val ≤ 0 := by
    rw [rj,inside,mem_compl_iff]
    unfold q B
    rw [Function.comp_apply,hp.1.injective.mem_set_image,mem_preimage,Metric.mem_ball,dist_eq_norm]
    change ¬ ‖radial a r v z - a‖ < r ↔ _
    rw [radialNorm a small unit]
    constructor <;> intro h <;> linarith
  have pos (z : boundary N.smooth × Times w) :
      q z ∈ range j ↔ 0 ≤ z.2.val := by
    rw [rj]
    unfold q K
    rw [Function.comp_apply,hp.1.injective.mem_set_image,mem_preimage,Metric.mem_closedBall,dist_eq_norm]
    change ‖radial a r v z - a‖ ≤ r ↔ _
    rw [radialNorm a small unit]
    constructor <;> intro h <;> linarith
  have real := assembleCut P.closed N cn disks j hj sj (by rw [rj]; exact reg)
    S ns hw q hq base neg pos
  rw [rj] at real
  obtain ⟨E,A,e,full,one,iso,right,left⟩ := real
  exact ⟨E,A,e,full,one,iso,right,inside,inside ▸ left⟩

end JointTopology.AnnulusCut
