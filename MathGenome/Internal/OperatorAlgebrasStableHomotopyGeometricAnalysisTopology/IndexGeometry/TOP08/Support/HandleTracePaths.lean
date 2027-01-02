import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleTraceAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleTracePaths

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Filter Structures Classical JointTopology HandleData
open SmoothManifolds.CornerData SmoothManifolds.ModelData
open scoped unitInterval
open scoped ContDiff

namespace PathCharts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Transfer a cone through a chart change on a possibly smaller filter.
The full model determines the derivative, even at a corner. The smaller
filter records the actual subset whose image needs a path bound. -/
theorem transport {u : X → E} {v : X → F} {x : X} {M P : Set E} {Q : Set F}
    {D : Filter X} (dim : Module.finrank ℝ E = Module.finrank ℝ F)
    (change : Extends u v x ∧ Extends v u x)
    (full : map u (𝓝 x) = 𝓝[M] (u x)) (uniq : UniqueDiffWithinAt ℝ M (u x))
    (src : map u D = 𝓝[P] (u x)) (dst : map v D = 𝓝[Q] (v x))
    (le : D ≤ 𝓝 x) (cone : ∃ w, Inward P (u x) w) : ∃ w, Inward Q (v x) w := by
  obtain ⟨⟨U,o,m,f,hf,ef⟩,⟨V,p,n,g,hg,eg⟩⟩ := change
  have df := (hf.contDiffAt (o.mem_nhds m)).hasStrictFDerivAt (by simp)
  have dg := (hg.contDiffAt (p.mem_nhds n)).hasStrictFDerivAt (by simp)
  have fx := ef.self_of_nhds
  have eq : g ∘ f =ᶠ[𝓝[M] u x] id := by
    rw [← full,EventuallyEq,eventually_map]
    filter_upwards [ef,eg] with y a b
    simp only [Function.comp_apply,a,b,id_eq]
  rw [← fx] at dg
  have lin := uniq.eq ((dg.hasFDerivAt.comp (u x) df.hasFDerivAt).hasFDerivWithinAt)
    ((hasFDerivAt_id (𝕜 := ℝ) (u x)).hasFDerivWithinAt.congr_of_eventuallyEq eq
      (by simp [fx,eg.self_of_nhds]))
  have inj : Function.Injective (fderiv ℝ f (u x)) := by
    intro a b h
    have la := DFunLike.congr_fun lin a
    have lb := DFunLike.congr_fun lin b
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,h] at la lb
    exact la.symm.trans lb
  let L := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f (u x)).toLinearMap inj dim).toContinuousLinearEquiv
  have dl : HasStrictFDerivAt f (L : E →L[ℝ] F) (u x) := df
  let k := dl.localInverse f L (u x)
  obtain ⟨w,hw⟩ := cone
  have hi : Inward (k ⁻¹' P) (f (u x)) (L w) :=
    Inward.preimage (by simpa [k,dl.localInverse_apply_image] using hw) dl.to_localInverse
  rw [fx] at hi
  refine ⟨_,hi.congr ?_⟩
  have push : map f (𝓝[P] u x) = 𝓝[Q] v x := by
    rw [← src,← dst,map_map]
    exact Filter.map_congr (ef.filter_mono le)
  have e₁ : ∀ᶠ y in 𝓝[P] u x, f y ∈ Q := by
    rw [← eventually_map,push]
    exact self_mem_nhdsWithin
  have e₂ : ∀ᶠ y in 𝓝[Q] v x, k y ∈ P := by
    rw [← push,eventually_map]
    filter_upwards [self_mem_nhdsWithin,dl.eventually_left_inverse.filter_mono nhdsWithin_le_nhds]
      with y hy ey
    change k (f y) = y at ey
    rwa [ey]
  have tk : Tendsto k (𝓝 (v x)) (𝓝 (u x)) := fx ▸ dl.localInverse_tendsto
  have er : ∀ᶠ y in 𝓝 (v x), f (k y) = y := fx ▸ dl.eventually_right_inverse
  filter_upwards [tk.eventually (eventually_nhdsWithin_iff.mp e₁),er,
    eventually_nhdsWithin_iff.mp e₂] with y a b c
  exact propext ⟨fun h => b ▸ a h,c⟩


omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem chartMap {a : Patch X E} {x : X} (ha : IsOpen a.dom ∧
    IsEmbedding (a.dom.domRestrict a.coord)) (hx : x ∈ a.dom) (Z : Set X) :
    map a.coord (𝓝[Z] x) = 𝓝[a.coord '' (Z ∩ a.dom)] (a.coord x) := by
  let y : ↥a.dom := ⟨x,hx⟩
  have h := IsEmbedding.subtypeVal.map_nhdsWithin_eq (Subtype.val ⁻¹' Z) y
  rw [image_preimage_eq_inter_range,Subtype.range_val,nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
    (ha.1.mem_nhds hx))] at h
  change map _ _ = 𝓝[Z] x at h
  rw [← h,map_map]
  have e := ha.2.map_nhdsWithin_eq (Subtype.val ⁻¹' Z) y
  change map (a.coord ∘ Subtype.val) _ = 𝓝[(a.coord ∘ Subtype.val) '' _] (a.coord x) at e
  rw [Set.image_comp,image_preimage_eq_inter_range,Subtype.range_val] at e
  exact e

variable {d : ℕ} {B : Atlas X (d+1)} {W : CornerManifold (d+1) X}
theorem modelCone (d) (k : SmoothManifolds.ModelKind) (x : Euclidean d) :
    ∃ w, Inward (modelSet d k) x w := by
  cases k with
  | euclidean => exact ⟨0,inwardUniv _ _⟩
  | halfSpace =>
    cases d with
    | zero => exact ⟨0,inwardUniv _ _⟩
    | succ n =>
      let L : Euclidean (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last n)
      exact ⟨fun _ => 1,inwardNonneg (f := L) L.hasStrictFDerivAt zero_lt_one⟩

theorem bodyMap {N : Body.{0} d} {a : Patch N.X (Euclidean d)}
    (ha : a ∈ patches N.smooth.smoothStructure.val) {x} (hx : x ∈ a.dom) :
    map a.coord (𝓝 x) = 𝓝[modelSet d N.kind] (a.coord x) := by
  obtain ⟨c,hc,rfl⟩ := ha
  change map (Subtype.val ∘ c) _ = _
  rw [← map_map,c.map_nhds_eq hx,map_nhds_subtype_val]

theorem productMap {N : Body.{0} d} {a : Patch N.X (Euclidean d)}
    {x : N.X} {t : I} {A : Set N.X} {R : Set I} {M : Set (Euclidean d)} {V : Set ℝ}
    (base : map a.coord (𝓝[A] x) = 𝓝[M] (a.coord x))
    (time : map Subtype.val (𝓝[R] t) = 𝓝[V] t.val) :
    map (Panels.productPatch a).coord (𝓝[A ×ˢ R] (x,t)) =
      𝓝[M ×ˢ V] ((Panels.productPatch a).coord (x,t)) := by
  change map (Prod.map a.coord (Subtype.val : I → ℝ)) _ = 𝓝[M ×ˢ V] (a.coord x,t.val)
  rw [nhdsWithin_prod_eq,nhdsWithin_prod_eq,← prod_map_map_eq',base,time]


def Good (W : CornerManifold (d+1) X) (Z : Set X) (y : X) : Prop :=
  ∀ b ∈ cornerAtlas W, y ∈ b.dom →
    ∃ w, Inward (b.coord '' (Z ∩ b.dom)) (b.coord y) w

theorem productGood {N : Body.{0} d} {j : N.X × I → X} (emb : IsEmbedding j)
    {x : N.X} {t : I} {Z : Set X} {D : Filter (N.X × I)}
    (test : matchesAt (pair (charts N.smooth) (ambient Subtype.val))
      (tests (cornerAtlas W)) j (x,t))
    (le : D ≤ 𝓝 (x,t)) (dst : map j D = 𝓝[Z] (j (x,t)))
    (src : ∀ a ∈ patches N.smooth.smoothStructure.val, x ∈ a.dom →
      ∃ P w, map (Panels.productPatch a).coord D =
        𝓝[P] (a.coord x,t.val) ∧ Inward P (a.coord x,t.val) w) :
    Good W Z (j (x,t)) := by
  intro b hb hy
  obtain ⟨a,ha,hx⟩ := (describes_body N).cover x
  obtain ⟨P,w,hm,hw⟩ := src a ha hx
  have ch := (describes_body N).product.changes (describes_corner W) emb test
    (a := Panels.productPatch a) ⟨a,ha,rfl⟩ hx hb hy
  have full : map (Panels.productPatch a).coord (𝓝 (x,t)) =
      𝓝[modelSet d N.kind ×ˢ Icc (0:ℝ) 1] (a.coord x,t.val) := by
    change map (Prod.map a.coord (Subtype.val : I → ℝ)) _ = _
    rw [nhds_prod_eq,← prod_map_map_eq',bodyMap ha hx,map_nhds_subtype_val,nhdsWithin_prod_eq]
  have m : a.coord x ∈ modelSet d N.kind := by obtain ⟨c,_,rfl⟩ := ha; exact (c x).property
  apply transport (by simp [Euclidean,Module.finrank_prod]) ch full
    ((SmoothManifolds.uniqueDiffOn_modelSet d _ _ m).prod
      (uniqueDiffOn_Icc zero_lt_one _ t.property)) hm _ le ⟨w,hw⟩
  rw [← map_map,dst]
  exact chartMap ((describes_corner W).chart b hb) hy Z

theorem endGood {S Y V : Set X} {R : ProductRegion X}
    (plots : ∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x)
    (reg : IsEnd B S Y V R) (level : Trace.smoothLevel (A := B) (S := S) Y)
    {y} (hy : y ∈ range R.map) : Good W (range R.map) y := by
  obtain ⟨N,i,cp,ei,im,sm,side⟩ := level
  have e := im.trans reg.1.symm
  let u : N.X → ↥R.base := fun x => ⟨i x,e.subset (mem_range_self x)⟩
  have eu : IsEmbedding u := ei.codRestrict _ _
  let j := R.map ∘ Prod.map u (id : I → I)
  have ej : IsEmbedding j := R.emb.comp (eu.prodMap IsEmbedding.id)
  have ran : range j = range R.map := by
    refine Subset.antisymm (range_comp_subset_range _ _) ?_
    rintro _ ⟨⟨z,t⟩,rfl⟩
    obtain ⟨x,hx⟩ := e.symm.subset z.property
    exact ⟨(x,t),congrArg R.map (Prod.ext (Subtype.ext hx) rfl)⟩
  obtain ⟨⟨x,t⟩,rfl⟩ := ran.symm.subset hy
  apply productGood (N := N) (D := 𝓝 (x,t)) ej
  · intro n s f z hz
    refine Iff.trans ?_ (plots n s (j ∘ f) z)
    exact (and_congr_left' (sm x n s (Prod.fst ∘ f) z (congrArg Prod.fst hz))).trans
      (reg.2.1 _ n s (Prod.map u id ∘ f) z rfl)
  · exact le_rfl
  · rw [ej.map_nhds_eq,ran]
  intro a ha hx
  obtain ⟨v,hv⟩ := modelCone d N.kind (a.coord x)
  obtain ⟨w,hw⟩ := inwardInterval zero_lt_one t.val
  refine ⟨_,_,?_,hv.prod hw⟩
  change map (Prod.map a.coord (Subtype.val : I → ℝ)) _ = _
  rw [nhds_prod_eq,← prod_map_map_eq',bodyMap ha hx,
    map_nhds_subtype_val,nhdsWithin_prod_eq]


abbrev Rad := Ico (0:ℝ) 1
variable {k q m : ℕ} {S : Set X} {T : Trace B S k q m} {C : AttachmentCharts T}

/-- On a tube away from the feet, recover the radius in body coordinates.
Its restriction to a fixed rim line is the identity, giving a strictly
positive directional derivative for the defining inequality. -/
theorem radialCone {N : Body.{0} d} {a : Patch N.X (Euclidean d)}
    (ha : a ∈ patches N.smooth.smoothStructure.val)
    {f : Rim k q × Rad → N.X} (emb : IsEmbedding f)
    (sm : ∀ z, matchesAt (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
      (charts N.smooth) f z)
    {z : Rim k q × Rad} (hz : f z ∈ a.dom) (pos : 0 < z.2.val)
    {A : Set N.X} (cut : ∀ᶠ p in 𝓝 z, f p ∈ A ↔ z.2.val ≤ p.2.val)
    (room : range f ∈ 𝓝 (f z)) (int : modelSet d N.kind ∈ 𝓝 (a.coord (f z))) :
    ∃ P w, map a.coord (𝓝[A] (f z)) = 𝓝[P] (a.coord (f z)) ∧
      Inward P (a.coord (f z)) w ∧ Inward (modelSet d N.kind) (a.coord (f z)) w := by
  obtain ⟨o,e⟩ := (describes_body N).chart a ha
  have ec : IsEmbedding ((f ⁻¹' a.dom).domRestrict (a.coord ∘ f)) :=
    e.comp ((emb.comp (IsEmbedding.subtypeVal (p := fun p => p ∈ f ⁻¹' a.dom))).codRestrict a.dom (fun p => p.property))
  have rev : Extends (a.coord ∘ f) (fun p => p.2.val) z := by
    apply test_extension (o.preimage emb.continuous) hz ec
    intro n s h y eq co test
    have b := ((sm z n s h y eq).mpr (((describes_body N).test a ha n s (f ∘ h) y
      (by rw [Function.comp_apply,eq]; exact hz) (emb.continuous.continuousAt.comp co)).mpr test))
    exact Surgery.Radial.ambient_comp b isOpen_univ (mem_univ _)
      (show ContDiffOn ℝ ∞ (fun p : V k × V q × ℝ => p.2.2) univ by fun_prop)
  let l : Rad → Rim k q × Rad := fun t => (z.1,t)
  have fw : Extends Subtype.val (a.coord ∘ f ∘ l) z.2 := by
    apply test_extension isOpen_univ (mem_univ _) (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
    intro n s h y eq co test
    have cl : Continuous l := continuous_const.prodMk continuous_id
    apply ((describes_body N).test a ha n s (f ∘ l ∘ h) y
      (by simp only [Function.comp_apply,eq]; exact hz)
      ((emb.continuous.comp cl).continuousAt.comp co)).mp
    apply (sm z n s (l ∘ h) y (by rw [Function.comp_apply,eq])).mp
    exact Surgery.Radial.ambient_comp test isOpen_univ (mem_univ _)
      (show ContDiffOn ℝ ∞ (fun t : ℝ => (z.1.1.val,z.1.2.val,t)) univ by fun_prop)
  obtain ⟨U,ou,mu,g,dg,eg⟩ := rev
  obtain ⟨D,od,md,h,dh,eh⟩ := fw
  have mt : map Subtype.val (𝓝 z.2) = 𝓝 z.2.val := by
    rw [map_nhds_subtype_val,nhdsWithin_eq_nhds]
    exact Ico_mem_nhds pos z.2.property.2
  have eq : g ∘ h =ᶠ[𝓝 z.2.val] id := by
    rw [← mt,EventuallyEq,eventually_map]
    have cl : Tendsto l (𝓝 z.2) (𝓝 z) := (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [eh,cl.eventually eg] with y hy gy
    rw [Function.comp_apply,hy]
    exact gy
  have gh : h z.2.val = a.coord (f z) := eh.self_of_nhds
  have dg' := (dg.contDiffAt (ou.mem_nhds mu)).hasStrictFDerivAt (by simp)
  change HasStrictFDerivAt g (fderiv ℝ g (a.coord (f z))) (a.coord (f z)) at dg'
  have chain := (show HasFDerivAt g (fderiv ℝ g (a.coord (f z))) (h z.2.val) by
    rw [gh]; exact dg'.hasFDerivAt).comp z.2.val
      ((dh.contDiffAt (od.mem_nhds md)).differentiableAt (by simp)).hasFDerivAt
  have lin := (chain.congr_of_eventuallyEq eq.symm).unique (hasFDerivAt_id _)
  refine ⟨{u | 0 ≤ g u - z.2.val},fderiv ℝ h z.2.val 1,?_,
    inwardNonneg (dg'.sub_const _) ?_,inwardNeighborhood _ int⟩
  · have mf : map f (𝓝 z) = 𝓝 (f z) := emb.map_nhds_eq z |>.trans (nhdsWithin_eq_nhds.mpr room)
    have ma : map a.coord (𝓝 (f z)) = 𝓝 (a.coord (f z)) :=
      (bodyMap ha hz).trans (nhdsWithin_eq_nhds.mpr int)
    have sets : A =ᶠ[𝓝 (f z)] a.coord ⁻¹' {u | 0 ≤ g u - z.2.val} := by
      change ∀ᶠ y in 𝓝 (f z), (y ∈ A) = (0 ≤ g (a.coord y) - z.2.val)
      rw [← mf,eventually_map]
      filter_upwards [eg,cut] with y ey cy
      change g (a.coord (f y)) = y.2.val at ey
      exact propext (cy.trans (show y.2.val ≥ z.2.val ↔ 0 ≤ g (a.coord (f y)) - z.2.val by
        rw [ey,sub_nonneg]))
    rw [nhdsWithin_eq_iff_eventuallyEqSet.mpr sets,nhdsWithin,map_inf_principal_preimage,ma]
    rfl
  · exact (DFunLike.congr_fun lin 1).symm ▸ (zero_lt_one : (0:ℝ) < 1)


theorem openModel {n} {b : SmoothManifolds.ModelKind} {x : Euclidean n}
    (m : x ∈ modelSet n b) (h : x ∉ SmoothManifolds.BoundaryData.modelFace n b) :
    modelSet n b ∈ 𝓝 x := by
  cases b with
  | euclidean => exact univ_mem
  | halfSpace =>
    cases n with
    | zero => exact univ_mem
    | succ n =>
      have p : 0 < x (Fin.last n) := lt_of_le_of_ne m (Ne.symm h)
      filter_upwards [(continuous_apply (Fin.last n)).continuousAt.eventually
        (lt_mem_nhds p)] with y hy using le_of_lt hy

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

/-- At a footprint frontier use the radial inequality. Away from every
footprint the exterior has the whole body germ, including at side points. -/
theorem outsideCone (J : TraceCollars C) {x : T.N.X} (hx : x ∈ J.F.outside)
    {a : Patch T.N.X (Euclidean d)} (ha : a ∈ patches T.N.smooth.smoothStructure.val)
    (mx : x ∈ a.dom) :
    ∃ P w, map a.coord (𝓝[J.F.outside] x) = 𝓝[P] (a.coord x) ∧
      Inward P (a.coord x) w ∧ Inward (modelSet d T.N.kind) (a.coord x) w := by
  let := T.N.smooth.topologicalManifold.hausdorff
  by_cases h : ∃ i, x ∈ J.F.footprint i
  · obtain ⟨i,hi⟩ := h
    have edge : x ∈ frontier (J.F.footprint i) :=
      ⟨subset_closure hi,fun h => hx (mem_iUnion.mpr ⟨i,h⟩)⟩
    rw [Trace.Enlargement.footprint,J.F.frontier_eq] at edge
    obtain ⟨p,rfl⟩ := edge
    obtain ⟨f,ef,sm,st,meet,tube,r,s,hr,hrs,hs,band,_⟩ := J.bands i
    let z : Rim k q × Rad := (p,⟨r,hr.le,hrs.trans hs⟩)
    have ez : J.F.band i (p,1) = f z := (band _).trans (congrArg f
      (Prod.ext rfl (Subtype.ext (mul_one r))))
    dsimp only at hx mx ⊢
    rw [ez] at hx mx ⊢
    have ti (y) : f y ∈ C.tube i := by rw [tube]; exact Or.inr (mem_range_self _)
    have sub (j) : J.F.footprint j ⊆ C.tube j :=
      (J.nested j).trans (interior_subset.trans (J.tube j))
    have cut (y) : f y ∈ J.F.footprint i ↔ y.2.val ≤ r := by
      constructor
      · rintro (h|⟨u,e⟩)
        · exact ((meet _).mp h).le.trans hr.le
        rw [band] at e
        rw [← ef.injective e]
        exact mul_le_of_le_one_right hr.le u.2.property.2
      intro h
      refine Or.inr ⟨(y.1,⟨y.2.val/r,div_nonneg y.2.property.1 hr.le,
        (div_le_one hr).mpr h⟩),?_⟩
      rw [band]
      exact congrArg f (Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hr.ne')))
    apply radialCone ha ef sm mx hr
    · apply Eventually.of_forall
      intro y
      change f y ∈ J.F.outside ↔ r ≤ y.2.val
      constructor
      · intro ho
        by_contra! lt
        have ed : f y ∈ frontier (J.F.footprint i) :=
          ⟨subset_closure ((cut y).mpr lt.le),fun h => ho (mem_iUnion.mpr ⟨i,h⟩)⟩
        rw [Trace.Enlargement.footprint,J.F.frontier_eq] at ed
        obtain ⟨u,e⟩ := ed
        dsimp only at e
        rw [band] at e
        rw [← ef.injective e] at lt
        exact lt.ne (mul_one r)
      intro le h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      have ij : i = j := by
        by_contra ne
        exact disjoint_left.mp (C.apart ne) (subset_closure (ti y))
          (subset_closure (sub j (interior_subset hj)))
      subst j
      have eq := le.antisymm ((cut y).mp (interior_subset hj))
      have ed : f y ∈ frontier (J.F.footprint i) := by
        rw [Trace.Enlargement.footprint,J.F.frontier_eq]
        exact ⟨y.1,(band _).trans (congrArg f (Prod.ext rfl (Subtype.ext ((mul_one r).trans eq))))⟩
      exact ed.2 hj
    · have off := disjoint_left.mp (J.off i) (J.buffer hx)
      filter_upwards [(C.room i).1.mem_nhds (ti z),
        (isCompact_range (T.framed i).1.continuous).isClosed.isOpen_compl.mem_nhds off] with y hy ny
      rw [tube] at hy
      exact hy.resolve_left ny
    obtain ⟨c,hc,rfl⟩ := ha
    exact openModel (c (f z)).property (fun h => disjoint_left.mp (C.inside i)
      (subset_closure (ti z)) ⟨c,hc,mx,h⟩)
  obtain ⟨w,hw⟩ := modelCone d T.N.kind (a.coord x)
  have n : J.F.outside ∈ 𝓝 x := by
    have cl : IsClosed (⋃ i, J.F.footprint i) := isClosed_iUnion_of_finite fun i =>
      (isCompact_range (T.framed i).1.continuous).isClosed.union
        (isCompact_range (J.F.emb i).continuous).isClosed
    filter_upwards [cl.isOpen_compl.mem_nhds (show x ∉ ⋃ i, J.F.footprint i from
      fun h' => h (mem_iUnion.mp h'))] with y hy
    intro he
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact hy (mem_iUnion.mpr ⟨i,interior_subset hi⟩)
  exact ⟨_,w,by rw [nhdsWithin_eq_nhds.mpr n,bodyMap ha mx],hw,hw⟩


theorem timeCone (g : I → I) (eg : IsEmbedding g) (t : I) :
    ∃ w, Inward (range (Subtype.val ∘ g)) (g t).val w ∧
      Inward (Icc (0:ℝ) 1) (g t).val w := by
  let H := range (Subtype.val ∘ g)
  have co := continuous_subtype_val.comp eg.continuous
  have cp : IsCompact H := isCompact_range co
  obtain ⟨a,ha,low⟩ := cp.exists_isMinOn (range_nonempty _) continuous_id.continuousOn
  obtain ⟨b,hb,up⟩ := cp.exists_isMaxOn (range_nonempty _) continuous_id.continuousOn
  have eq : H = Icc a b := Subset.antisymm (fun y hy => ⟨low hy,up hy⟩)
    ((isPreconnected_range co).Icc_subset ha hb)
  have lt : a < b := by
    refine lt_of_le_of_ne (low hb) ?_
    intro e
    have only (s : I) : (g s).val = a := le_antisymm
      ((show (g s).val ≤ b from up (mem_range_self s)).trans e.ge) (low (mem_range_self s))
    exact zero_ne_one (eg.injective (Subtype.ext ((only 0).trans (only 1).symm)))
  have ab : 0 ≤ a ∧ b ≤ 1 := by
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    exact ⟨(g u).property.1,(g v).property.2⟩
  obtain ⟨w,hw⟩ := inwardInterval lt (g t).val
  have m : (g t).val ∈ Icc a b := eq.subset (mem_range_self t)
  refine ⟨w,by change Inward H _ _; rw [eq]; exact hw,?_⟩
  by_cases h : (g t).val = 0
  · have e : a = 0 := ab.1.antisymm' (m.1.trans h.le)
    subst a
    apply hw.congr
    filter_upwards [gt_mem_nhds (h.trans_lt lt),gt_mem_nhds (h.trans_lt zero_lt_one)] with y p q
    exact propext (by simp [p.le,q.le])
  by_cases k : (g t).val = 1
  · have e : b = 1 := ab.2.antisymm (k.ge.trans m.2)
    subst b
    apply hw.congr
    filter_upwards [lt_mem_nhds (lt.trans_eq k.symm),lt_mem_nhds (zero_lt_one.trans_eq k.symm)] with y p q
    exact propext (by simp [p.le,q.le])
  exact inwardNeighborhood _ (Icc_mem_nhds (lt_of_le_of_ne (g t).property.1 (Ne.symm h))
    (lt_of_le_of_ne (g t).property.2 k))

theorem cylinderTest (J : TraceCollars C)
    (plots : ∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x)
    {x : T.N.X} (hx : x ∈ J.F.outside) (t : I) :
    matchesAt (pair (charts T.N.smooth) (ambient Subtype.val)) (tests (cornerAtlas W)) T.cyl (x,t) := by
  have off : x ∉ ⋃ i, range (T.foot i) := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (J.off i) (J.buffer hx) hi
  intro n s f z e
  exact (T.product (x,t) off n s f z e).trans (plots _ _ _ _)

theorem exteriorGood (J : TraceCollars C)
    (plots : ∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x)
    {y} (hy : y ∈ J.F.exterior) : Good W J.F.exterior y := by
  obtain ⟨⟨x,t⟩,hx,rfl⟩ := hy
  apply productGood T.cylinder (cylinderTest J plots hx t)
    (D := 𝓝[J.F.outside ×ˢ univ] (x,t)) nhdsWithin_le_nhds
  · rw [T.cylinder.map_nhdsWithin_eq]
    rw [show J.F.outside ×ˢ (univ : Set I) = {z : T.N.X × I | z.1 ∈ J.F.outside} by ext; simp]; rfl
  intro a ha mx
  obtain ⟨P,v,hp,hv,_⟩ := outsideCone J hx ha mx
  obtain ⟨w,hw⟩ := inwardInterval zero_lt_one t.val
  exact ⟨_,_,productMap hp (by rw [nhdsWithin_univ,map_nhds_subtype_val]),hv.prod hw⟩


theorem exteriorMap (F : T.Enlargement) (x : T.N.X) (t : I) :
    map T.cyl (𝓝[F.outside ×ˢ univ] (x,t)) = 𝓝[F.exterior] (T.cyl (x,t)) := by
  rw [T.cylinder.map_nhdsWithin_eq,
    show F.outside ×ˢ (univ : Set I) = {z : T.N.X × I | z.1 ∈ F.outside} by ext; simp]
  rfl

/-- Take the supremum of the two neighborhood filters in cylinder coordinates.
The exterior restricts the base and the shortened collar restricts time. -/
theorem unionGood (J : TraceCollars C)
    (plots : ∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x)
    {x : T.N.X} (hx : x ∈ J.F.outside) {g : I → I} (eg : IsEmbedding g)
    (t : I) {Z : Set X}
    (endmap : map T.cyl (𝓝 x ×ˢ map g (𝓝 t)) = 𝓝[Z] (T.cyl (x,g t))) :
    Good W (J.F.exterior ∪ Z) (T.cyl (x,g t)) := by
  let D := 𝓝[J.F.outside ×ˢ univ] (x,g t) ⊔ (𝓝 x ×ˢ map g (𝓝 t))
  apply productGood (D := D) T.cylinder (cylinderTest J plots hx (g t))
  · apply sup_le nhdsWithin_le_nhds
    rw [nhds_prod_eq]
    exact Filter.prod_mono le_rfl eg.continuous.continuousAt
  · unfold D
    rw [Filter.map_sup,exteriorMap,endmap,nhdsWithin_union]
  intro a ha mx
  obtain ⟨P,v,hp,hv,hm⟩ := outsideCone J hx ha mx
  obtain ⟨w,hw,hi⟩ := timeCone g eg t
  refine ⟨_,_,?_,(hv.prod hi).union (hm.prod hw)⟩
  unfold D
  rw [Filter.map_sup,nhdsWithin_union]
  congr 1
  · exact productMap hp (by rw [nhdsWithin_univ,map_nhds_subtype_val])
  change map (Prod.map a.coord (Subtype.val : I → ℝ)) _ = _
  rw [← prod_map_map_eq',bodyMap ha mx,map_map,
    (IsEmbedding.subtypeVal.comp eg).map_nhds_eq,nhdsWithin_prod_eq]
  rfl

variable [T2Space X]
/-- The collar over the open buffer gives the entire collar germ.
Compactness excludes images of disks and of cylinder points outside the buffer. -/
theorem collarMap (J : TraceCollars C) {R : ProductRegion X} {b : I}
    (inc : R.base ⊆ T.region) (time : ∀ z, T.cyl z ∈ R.base → z.2 = b)
    {g : I → I} (agree : ∀ y ∈ J.O, ∀ t : I, ∃ p : ↥R.base,
      p.val = T.cyl (y,b) ∧ R.map (p,t) = T.cyl (y,g t))
    {x : T.N.X} (hx : x ∈ J.O) (t : I) :
    map T.cyl (𝓝 x ×ˢ map g (𝓝 t)) = 𝓝[range R.map] (T.cyl (x,g t)) := by
  let i : ↥J.O → X := fun y => T.cyl (y.val,b)
  have ei : IsEmbedding i := T.cylinder.comp ((isEmbedding_graph continuous_const).comp
    IsEmbedding.subtypeVal)
  have base (y : ↥J.O) : i y ∈ R.base := by
    obtain ⟨p,e,_⟩ := agree y.val y.property 0
    exact Eq.mp (congrArg (· ∈ R.base) e) p.property
  let u : ↥J.O → ↥R.base := fun y => ⟨i y,base y⟩
  have eu : IsEmbedding u := ei.codRestrict _ _
  let z : ↥J.O := ⟨x,hx⟩
  have room : range u ∈ 𝓝 (u z) := by
    let : CompactSpace T.N.X := T.compact
    have bad : IsClosed (T.cyl '' {p | p.1 ∉ J.O}) :=
      ((J.op.isClosed_compl.preimage continuous_fst).isCompact.image T.cylinder.continuous).isClosed
    have disk : IsClosed (⋃ j, range (T.disk j)) :=
      isClosed_iUnion_of_finite fun j => (isCompact_range (T.disks j).continuous).isClosed
    have a : i z ∉ T.cyl '' {p | p.1 ∉ J.O} := by
      rintro ⟨p,h,e⟩
      exact h (show p.1 ∈ J.O by rw [T.cylinder.injective e]; exact hx)
    have c : i z ∉ ⋃ j, range (T.disk j) := by
      intro h
      obtain ⟨j,p,e⟩ := mem_iUnion.mp h
      obtain ⟨w,ew,_⟩ := (T.glue j (x,b) p).mp e.symm
      exact disjoint_left.mp (J.off j) hx ⟨w,congrArg Prod.fst ew.symm⟩
    have co : Tendsto (Subtype.val : ↥R.base → X) (𝓝 (u z)) (𝓝 (i z)) :=
      continuous_subtype_val.continuousAt
    filter_upwards [co (bad.isOpen_compl.mem_nhds a),co (disk.isOpen_compl.mem_nhds c)] with y hy cy
    obtain ⟨p,e⟩ := (inc y.property).resolve_right cy
    have hp : p.1 ∈ J.O := by_contra fun hn => hy ⟨p,hn,e⟩
    have et := time p (e.symm ▸ y.property)
    exact ⟨⟨p.1,hp⟩,Subtype.ext ((congrArg T.cyl (show (p.1,b) = p from Prod.ext rfl et.symm)).trans e)⟩
  have eq : T.cyl ∘ Prod.map (Subtype.val : ↥J.O → T.N.X) g = R.map ∘ Prod.map u id := by
    funext y
    obtain ⟨p,e,h⟩ := agree _ y.1.property y.2
    have pe : p = u y.1 := Subtype.ext e
    subst p
    exact h.symm
  have e := congrFun eq (z,t)
  change T.cyl (x,g t) = R.map (u z,t) at e
  have nz : map Subtype.val (𝓝 z) = 𝓝 x := J.op.isOpenMap_subtype_val.map_nhds_eq continuousAt_subtype_val
  have nu : map u (𝓝 z) = 𝓝 (u z) := (eu.map_nhds_eq z).trans (nhdsWithin_eq_nhds.mpr room)
  rw [e,← nz,prod_map_map_eq',map_map,eq,← map_map,← prod_map_map_eq',nu,map_id,
    ← nhds_prod_eq,R.emb.map_nhds_eq]


theorem fixedLine {Y : Type} [TopologicalSpace Y] (p : Y) :
    IsEmbedding (fun t : I => (p,t)) :=
  (Homeomorph.prodComm I Y).isEmbedding.comp (isEmbedding_graph continuous_const)

/-- Exact overlap and collar injectivity locate the shortened time at the
junction. Agreement on the buffer then identifies the two product germs. -/
theorem junction (J : TraceCollars C)
    (plots : ∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x)
    {V : ProductRegion X} {b : I} {r : ℝ} (hr : r ∈ Ioo 0 1)
    (p : EndAgreement (exteriorProduct J.F) V)
    (inc : range V.map ⊆ T.region) (time : ∀ z, T.cyl z ∈ V.base → z.2 = b)
    (agree : ∀ y ∈ J.O, ∀ t : I, ∃ q : ↥V.base,
      q.val = T.cyl (y,b) ∧ V.map (q,t) = T.cyl (y,p.time t))
    (overlap : range (exteriorProduct J.F).map ∩ range V.map =
      range (fun z : ↥(exteriorProduct J.F).base × I => V.map (p.u z.1,z.2)))
    {y} (h : y ∈ J.F.exterior) (hy : y ∈ range (shortened V hr).map) :
    Good W (J.F.exterior ∪ range (shortened V hr).map) y := by
  obtain ⟨⟨q,t⟩,rfl⟩ := hy
  change V.map (q,scaleTime hr t) ∈ J.F.exterior at h
  rw [← exterior_range] at h
  obtain ⟨⟨u,s⟩,e⟩ := overlap.subset ⟨h,mem_range_self _⟩
  have eq : p.u u = q := congrArg Prod.fst (V.emb.injective e)
  subst q
  obtain ⟨x,rfl⟩ := (floorCoord J.F).surjective u
  let g := p.time ∘ scaleTime hr
  let R := shortened V hr
  have line (s) : R.map (p.u (floorCoord J.F x),s) = T.cyl (x.val,g s) :=
    (p.agree _ _).trans (exterior_at J.F x _)
  have eg : IsEmbedding g := by
    apply (T.cylinder.comp (fixedLine x.val)).of_comp_iff.mp
    change IsEmbedding (fun s => T.cyl (x.val,g s))
    rw [← funext line]
    exact R.emb.comp (fixedLine _)
  rw [show (shortened V hr).map (p.u (floorCoord J.F x),t) = _ from line t]
  apply unionGood J plots x.property eg
  apply collarMap J (R := R) (b := b) _ time _ (J.buffer x.property)
  · intro v hv
    exact inc ⟨(⟨v,hv⟩,0),V.zero _⟩
  exact fun y hy s => agree y hy (scaleTime hr s)

omit [T2Space X] in
theorem Good.add {Z H : Set X} {x} (h : Good W Z x) (cl : IsClosed H) (off : x ∉ H) :
    Good W (Z ∪ H) x := by
  intro b hb hx
  obtain ⟨w,hw⟩ := h b hb hx
  refine ⟨w,hw.congr (nhdsWithin_eq_iff_eventuallyEqSet.mp ?_)⟩
  have germ : Z =ᶠ[𝓝 x] Z ∪ H := by
    filter_upwards [cl.isOpen_compl.mem_nhds off] with y hy
    exact propext ⟨Or.inl,fun m => m.resolve_right hy⟩
  rw [← chartMap ((describes_corner W).chart b hb) hx,
    ← chartMap ((describes_corner W).chart b hb) hx,nhdsWithin_eq_iff_eventuallyEqSet.mpr germ]

omit [T2Space X] in
theorem localOfGood {Z H : Set X} (sub : Z ⊆ H) (good : ∀ x ∈ Z, Good W Z x) :
    LocalPaths (windows (traceAtlas (cornerAtlas W) H)) (Subtype.val ⁻¹' Z) := by
  intro x hx
  obtain ⟨b,hb,h⟩ := (describes_corner W).cover x.val
  obtain ⟨w,hw⟩ := good x.val hx b hb h
  let a : Patch ↥H (Euclidean (d+1)) := ⟨Subtype.val ⁻¹' b.dom,b.coord ∘ Subtype.val⟩
  refine ⟨a,⟨((describes_corner W).chart b hb).1.preimage continuous_subtype_val,
    a,⟨b,hb,rfl⟩,Subset.rfl,rfl⟩,h,?_⟩
  have eq : a.coord '' ((Subtype.val ⁻¹' Z) ∩ a.dom) = b.coord '' (Z ∩ b.dom) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,hz,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,sub hz.1⟩,hz,rfl⟩
  rw [eq]
  exact hw.paths


theorem closedEnd {Y V : Set X} {R : ProductRegion X} (reg : IsEnd B S Y V R)
    (level : Trace.smoothLevel (A := B) (S := S) Y) : IsClosed (range R.map) := by
  obtain ⟨N,j,cp,ej,im,_⟩ := level
  have base : IsCompact R.base := by rw [reg.1,← im]; exact isCompact_range ej.continuous
  let : CompactSpace ↥R.base := isCompact_iff_compactSpace.mp base
  exact (isCompact_range R.emb.continuous).isClosed

omit [T2Space X] in
theorem threeGood {A L U : Set X} (ca : IsClosed A) (cl : IsClosed L) (cu : IsClosed U)
    (dis : Disjoint L U)
    (ga : ∀ x ∈ A, Good W A x) (gl : ∀ x ∈ L, Good W L x) (gu : ∀ x ∈ U, Good W U x)
    (lo : ∀ x ∈ A, x ∈ L → Good W (A ∪ L) x)
    (hi : ∀ x ∈ A, x ∈ U → Good W (A ∪ U) x) :
    ∀ x ∈ A ∪ L ∪ U, Good W (A ∪ L ∪ U) x := by
  intro x hx
  by_cases u : x ∈ U
  · have l := disjoint_left.mp dis.symm u
    rw [union_right_comm]
    by_cases a : x ∈ A
    · exact (hi x a u).add cl l
    rw [union_comm A U]
    exact ((gu x u).add ca a).add cl l
  apply Good.add _ cu u
  by_cases l : x ∈ L
  · by_cases a : x ∈ A
    · exact lo x a l
    rw [union_comm]
    exact (gl x l).add ca a
  exact (ga x ((hx.resolve_right u).resolve_right l)).add cl l

/-- Local bounds for every pair of disjoint shortenings, with no restriction
on the handle index or nonemptiness of any of the pieces. -/
theorem allPaths (J : TraceCollars C)
    (plots : ∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x) :
    TracePaths W J := by
  intro r s hr hs dis
  have lo := shortEnd J.lo hr
  have hi := shortEnd J.hi hs
  have low : Trace.smoothLevel (A := B) (S := S) T.low :=
    ⟨T.N,fun y => T.cyl (y,0),T.compact,T.cylinder.comp
      (isEmbedding_graph continuous_const),rfl,T.bottom,Set.ext fun y => T.fixed (y,0)⟩
  have high : Trace.smoothLevel (A := B) (S := S) T.high :=
    ⟨C.H.M,C.H.upper,C.H.compact,C.H.emb,C.H.image,C.H.smooth,C.H.side⟩
  have sub : J.F.exterior ⊆ T.region := by
    rintro _ ⟨z,_,rfl⟩
    exact Or.inl (mem_range_self _)
  have cl : IsClosed J.F.exterior := by
    let : CompactSpace T.N.X := T.compact
    have c : IsClosed J.F.outside := (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl
    exact ((c.preimage continuous_fst).isCompact.image T.cylinder.continuous).isClosed
  apply localOfGood (union_subset (union_subset sub lo.2.2.1) hi.2.2.1)
  apply threeGood cl (closedEnd lo low) (closedEnd hi high) dis
    (fun _ h => exteriorGood J plots h) (fun _ h => endGood plots lo low h)
    (fun _ h => endGood plots hi high h)
  · intro y h hy
    apply junction J plots (b := 0) hr J.p J.lo.2.2.1 _ _ J.lowerOverlap h hy
    · intro z hz
      rw [J.lo.1] at hz
      obtain ⟨x,e⟩ := hz
      exact congrArg Prod.snd (T.cylinder.injective e.symm)
    intro x hx t
    obtain ⟨p,e,hp⟩ := (J.exterior x hx t).1
    exact ⟨p,e,hp _ (J.below t)⟩
  intro y h hy
  apply junction J plots (b := 1) hs J.h J.hi.2.2.1 _ _ J.upperOverlap h hy
  · intro z hz
    rw [J.hi.1] at hz
    exact highTime hz
  intro x hx t
  obtain ⟨p,e,hp⟩ := (J.exterior x hx t).2
  exact ⟨p,e,hp _ (J.above t)⟩

end PathCharts

theorem localTracePaths :
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {d : ℕ} {B : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ},
    Describes (tests B) B → ∀ D : Schedule B L U S c, SmoothSchedule D →
    ∀ (W : CornerManifold (d+1) X),
      (∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x) →
      (∀ a ∈ W.atlas, ∀ x ∈ a.2.source,
        modelDepth (a.2 x) = (if x ∈ L ∪ U then 1 else 0) + (if x ∈ S then 1 else 0)) →
      ∀ i : Fin (d+2), c i.val ≠ 0 → ∀ C : AttachmentCharts (D.trace i),
        JointCut B S (D.trace i).low (range (Before D.initial D.after i).map) (D.trace i).region →
        JointCut B S (D.trace i).high (D.trace i).region (range (D.after i).map) →
        ∀ J : TraceCollars C, TracePaths W J := by
  intro X top haus comp d B L U S c da D smooth W plots depth i pos C low high J
  exact PathCharts.allPaths J plots

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing

