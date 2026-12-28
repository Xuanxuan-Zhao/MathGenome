import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSeparate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.Handles

namespace JointTopology.Differential
open SmoothManifolds MorseData MorseOpen Separation HandleData Filter Topology Set MeasureTheory
open private perturb uniform regularAway supportPerturb tendstoPerturb from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSeparate
open private nearby from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
open private jetContinuous regular from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMorseOpen
noncomputable section
universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M}

/-- The order-zero charts control values uniformly on a compact set. -/
private lemma rangeOpen [CompactSpace M] (f : Functions S) {K : Set M}
    (hk : IsCompact K) (hr : MapsTo f.val K (Ioo 0 1)) :
    letI := scalarSmoothTopology S
    ∀ᶠ g in 𝓝 f, MapsTo g.val K (Ioo 0 1) := by
  let := scalarSmoothTopology S
  let := S.topologicalManifold.hausdorff
  refine (uniform (p := f) hk (fun (g : Functions S) x => g.val x ∈ Ioo (0 : ℝ) 1) ?_).mono (fun _ h _ hx => h _ hx)
  intro x hx
  obtain ⟨c,G,hG⟩ := extension f x
  obtain ⟨U,hu,ho,hm⟩ := mem_nhds_iff.mp ((nearby hG).and
    ((jetContinuous hG).snd.fst.eventually (isOpen_Ioo.mem_nhds (hr hx))))
  obtain ⟨L,hl,hxL,hlu⟩ := exists_compact_subset ho hm
  let V : Set (M × (Euclidean n [×0]→L[ℝ] ℝ)) := {z | z.2 0 ∈ Ioo 0 1}
  have hv : IsOpen V := isOpen_Ioo.preimage (show Continuous
    (fun z : M × (Euclidean n [×0]→L[ℝ] ℝ) => z.2 0) by fun_prop)
  let B := {g : Functions S | ∀ y ∈ L, ∃ H, IsChartExtension S g.val y c H ∧
    (y, iteratedFDeriv ℝ 0 H (c y).val) ∈ V}
  have hb : IsOpen B := TopologicalSpace.GenerateOpen.basic _
    ⟨c,hG.1,L,hl,fun _ h => (hu (hlu h)).1.2.1,0,V,hv,rfl⟩
  have hf : f ∈ B := by
    intro y hy
    obtain ⟨he,hr'⟩ := hu (hlu hy)
    refine ⟨G,he,?_⟩
    change iteratedFDeriv ℝ 0 G (c y).val 0 ∈ Ioo 0 1
    rw [iteratedFDeriv_zero_apply,he.2.2.choose_spec.2.2.2.eq_of_nhds]
    exact hr'
  filter_upwards [continuousAt_fst (p := (f,x)) (hb.mem_nhds hf),
    continuousAt_snd (p := (f,x)) (mem_interior_iff_mem_nhds.mp hxL)] with z hz hy
  obtain ⟨H,he,hh⟩ := hz _ hy
  change iteratedFDeriv ℝ 0 H (c z.2).val 0 ∈ Ioo 0 1 at hh
  rwa [iteratedFDeriv_zero_apply,he.2.2.choose_spec.2.2.2.eq_of_nhds] at hh

/-- Perturb in the interior, then separate values on disjoint compact neighborhoods. -/
private lemma improve [CompactSpace M] (f : Functions S)
    (hr : MapsTo f.val (boundary S)ᶜ (Ioo 0 1))
    (hb : ∀ x ∈ boundary S, ¬ IsCritical S f.val x) :
    ∃ g : Functions S, IsMorse S g.val ∧ MapsTo g.val (boundary S)ᶜ (Ioo 0 1) ∧
      (∀ x ∈ boundary S, g.val =ᶠ[𝓝 x] f.val) ∧
      InjOn g.val {x | IsCritical S g.val x} := by
  classical
  let := S.topologicalManifold.hausdorff
  let U := (boundary S)ᶜ
  have ho : IsOpen U := (isClosed_intrinsicBoundary S).isOpen_compl
  let K := {x | IsCritical S f.val x}
  have hk : IsClosed K := by
    rw [← isOpen_compl_iff,isOpen_iff_eventually]
    intro x hx
    obtain ⟨c,G,hG⟩ := extension f x
    have hd : fderiv ℝ G (c x).val ≠ 0 := fun h => hx ⟨c,G,hG,h⟩
    filter_upwards [nearby hG,(jetContinuous hG).snd.snd.fst.eventually
      (isOpen_ne.mem_nhds hd)] with y he hn
    exact regular he hn
  obtain ⟨l,h,V,_,hs,hv,hkv,hvu,_,ha⟩ := finitePerturbations S K U hk.isCompact ho
    (fun x hx h' => hb x h' hx) Subset.rfl
  let b : Fin l → Functions S := fun i => ⟨h i,(hs i).1⟩
  let L := ⋃ i, tsupport (h i)
  have hl : IsCompact L := isCompact_iUnion fun i => (hs i).2.1
  have hlu : L ⊆ U := iUnion_subset fun i => (hs i).2.2
  have ht := (tendstoPerturb f b).eventually (rangeOpen f hl (hr.mono_left hlu))
  have hd := regularAway f b hv.isClosed_compl.isCompact
    (fun _ hx he => hx (hkv he))
  obtain ⟨t,⟨ht',hd'⟩,htg⟩ := mem_closure_iff_nhds.mp
    (Measure.dense_of_ae (ha f.val f.property) 0) _ (ht.and hd)
  let g := perturb f b t
  have gm : IsMorse S g.val := ⟨g.property, fun x hx => by
    by_cases h' : x ∈ V
    · exact htg x h' hx
    · exact (hd' x h' hx).elim⟩
  have eq (x) (hx : x ∉ L) : g.val x = f.val x := by
    apply sub_eq_zero.mp
    by_contra hn
    exact hx (supportPerturb f b t _ (fun i => Subset.rfl) (subset_closure hn))
  have gr : MapsTo g.val U (Ioo 0 1) := by
    intro x hx
    by_cases h' : x ∈ L
    · exact ht' h'
    · rw [eq x h']; exact hr hx
  have gi : {x | IsCritical S g.val x} ⊆ U :=
    fun x hx h' => hd' x (fun hv' => hvu hv' h') hx
  have gf := finiteCritical S g.val gm
  obtain ⟨D,hD,hdis⟩ := gf.t2_separation
  let : Fintype (Points S g) := gf.fintype
  choose A hac ham has using fun i : Points S g =>
    exists_compact_subset (ho.inter (hD i.val).2) ⟨gi i.property,(hD i.val).1⟩
  let T := ⋃ i, A i
  have htu : T ⊆ U := iUnion_subset fun i _ h' => (has i h').1
  have htc : IsCompact T := isCompact_iUnion hac
  obtain ⟨_,q,hq,sh,inj⟩ := (separate S g gm (fun _ h' => gi h') A
    (fun i => mem_interior_iff_mem_nhds.mp (ham i))
    (fun i j hn => (hdis i.property j.property (mt Subtype.ext hn)).mono
      (fun _ h' => (has i h').2) (fun _ h' => (has j h').2)) _
    (rangeOpen g htc (gr.mono_left htu))).2
  have eq' (x) (hx : x ∉ T) : q.val x = g.val x := by
    apply sub_eq_zero.mp
    by_contra hn
    exact hx (sh.2.1 (subset_closure hn))
  refine ⟨q,sh.1,?_,?_,inj⟩
  · intro x hx
    by_cases h' : x ∈ T
    · exact hq h'
    · rw [eq' x h']; exact gr hx
  · intro x hx
    filter_upwards [hl.isClosed.isOpen_compl.mem_nhds (show x ∉ L from fun h' => hlu h' hx),
      htc.isClosed.isOpen_compl.mem_nhds (show x ∉ T from fun h' => htu h' hx)] with y hy hz
    exact (eq' y hz).trans (eq y hy)

theorem closedZeroMorse : Contracts.closedZeroMorseType.{u} := by
  intro W inst hem
  let f : Functions W.smooth := ⟨fun _ => 1/2,scalarContDiff_const _ _ _⟩
  obtain ⟨g,gm,gr,_,gi⟩ := improve f (fun _ _ => by change (1/2:ℝ) ∈ Ioo 0 1; norm_num)
    (by simp)
  rw [hem,compl_empty] at gr
  refine ⟨g.val,gr,?_,?_,gm,finiteCritical _ _ gm,gi⟩
  · exact eq_empty_iff_forall_notMem.mpr fun x => (gr (mem_univ x)).1.ne'
  · exact eq_empty_iff_forall_notMem.mpr fun x => (gr (mem_univ x)).2.ne


variable {A B : HandleData.Closed.{u} n} {W : Body.{u} (n+1)} {i : A.X → W.X}
  (P : Collar A.smooth W i)

private def timeFn : W.X → ℝ :=
  Function.extend P.j (fun p => p.2.val) (fun _ => 0)

private lemma time_j (p) : timeFn P (P.j p) = p.2.val :=
  P.product.1.injective.extend_apply _ _ _

/-- Test the inverse collar map on the inverse of a chart, locally on its target. -/
private lemma smoothTime (p) :
    ScalarContDiffAt ⊤ W.smooth.smoothStructure.val (timeFn P) (P.j p) := by
  classical
  let x := P.j p
  obtain ⟨c,hc,hx⟩ := W.smooth.smoothStructure.property.1.1 x
  apply scalarContDiffAt_of_chart W.smooth.smoothStructure.property.1 hc hx
  let : Nonempty (A.X × Ico (0 : ℝ) P.width) := ⟨p⟩
  let F := Function.invFun P.j ∘ c.symm
  have eq : P.j ∘ F =ᶠ[𝓝 (c x)] c.symm := by
    filter_upwards [(c.continuousAt_symm (c.map_source hx)).eventually
      (P.product.1.isOpen_range.mem_nhds (show c.symm (c x) ∈ range P.j by
        rw [c.left_inv hx]; exact mem_range_self p))] with y hy
    exact Function.invFun_eq hy
  have plot : charts W.smooth _ (P.j ∘ F) (c x) := by
    refine ⟨(c.continuousAt_symm (c.map_source hx)).congr eq.symm,?_⟩
    intro d hd hy
    rw [eq.eq_of_nhds,c.left_inv hx] at hy
    obtain ⟨U,ho,hm,G,hG,he⟩ := chartContDiffAt_of_compatible
      (W.smooth.smoothStructure.property.1.2 c hc d hd) hx hy
    refine ⟨U,ho,hm,G,hG,?_⟩
    have ht := c.continuousAt_symm (c.map_source hx)
    have ht' : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by simpa [ContinuousAt,c.left_inv hx] using ht
    filter_upwards [eq,ht'.eventually he,
      c.open_target.mem_nhds (c.map_source hx)] with z hz h htz
    change G (c (c.symm z)).val = (d (c.symm z)).val at h
    rw [c.right_inv htz] at h
    change G z.val = (d ((P.j ∘ F) z)).val
    rwa [hz]
  obtain ⟨U,ho,hm,G,hG,he⟩ := ((P.product.2 (F (c x)) _ _ F (c x) rfl).mpr plot).2
  refine ⟨U,ho,hm,G,hG,?_⟩
  filter_upwards [(c.continuousAt hx).eventually he,(c.continuousAt hx).eventually eq,
    c.open_source.mem_nhds hx] with y hy h hys
  change P.j (F (c y)) = c.symm (c y) at h
  rw [c.left_inv hys] at h
  exact hy.trans ((time_j P (F (c y))).symm.trans (congrArg (timeFn P) h))

/-- A vertical plot detects a nonzero one-sided derivative even at the boundary. -/
private lemma collarRegular (x : A.X) {f : W.X → ℝ} {φ : ℝ → ℝ} {v : ℝ}
    (hd : HasDerivAt φ v 0) (hn : v ≠ 0)
    (he : f =ᶠ[𝓝 (i x)] φ ∘ timeFn P) : ¬ IsCritical W.smooth f (i x) := by
  rintro ⟨c,g,⟨hc,hx,U,ho,hm,hg,h⟩,hz⟩
  let s := {z : Euclidean 1 | z 0 ∈ Ico (0 : ℝ) P.width}
  let z : s := ⟨0,le_rfl,P.pos⟩
  let F : s → A.X × Ico (0 : ℝ) P.width := fun y => (x,⟨y.val 0,y.property⟩)
  have hp : pair (charts A.smooth) (ambient Subtype.val) s F z := by
    refine ⟨⟨continuousAt_const,fun d _ _ =>
      ⟨univ,isOpen_univ,mem_univ _,fun _ => (d x).val,contDiffOn_const,EventuallyEq.rfl⟩⟩,
      univ,isOpen_univ,mem_univ _,fun y => y 0,contDiff_apply ℝ _ (0 : Fin 1) |>.contDiffOn,
      EventuallyEq.rfl⟩
  have H := (P.product.2 _ _ _ F z rfl).mp hp
  have e : (P.j ∘ F) z = i x := P.base x
  obtain ⟨V,hv,hzv,G,hG,hE⟩ := H.2 c hc (e.symm ▸ hx)
  have h0 : G 0 = (c (i x)).val := hE.eq_of_nhds.trans (congrArg (fun y => (c y).val) e)
  let L : ℝ → Euclidean 1 := fun t _ => t
  have hl : DifferentiableAt ℝ L 0 := by unfold L; fun_prop
  have hGL := (hG.differentiableOn (by simp) _ hzv).differentiableAt
    (hv.mem_nhds hzv) |>.comp 0 hl
  have hgl : (G ∘ L) 0 = (c (i x)).val := h0
  have d := (hg.differentiableOn (by simp) _ hm).differentiableAt (ho.mem_nhds hm)
  rw [← hgl] at d hz
  have dg := d.hasFDerivAt.comp_hasDerivAt 0 hGL.hasDerivAt
  rw [hz,zero_apply] at dg
  have ev : ∀ᶠ y in 𝓝 z, g (G y.val) = φ (y.val 0) := by
    rw [← e] at he h
    filter_upwards [hE,H.1.eventually h,H.1.eventually he] with y hy h1 h2
    rw [hy]
    exact h1.trans (h2.trans (congrArg φ (time_j P (F y))))
  obtain ⟨D,hD,hdo,hdz⟩ := mem_nhds_iff.mp ev
  obtain ⟨E,hEo,rfl⟩ := isOpen_induced_iff.mp hdo
  have ee : (g ∘ G ∘ L) =ᶠ[𝓝[≥] (0 : ℝ)] φ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds P.pos),
      mem_nhdsWithin_of_mem_nhds (hl.continuousAt (hEo.mem_nhds hdz))] with t ht ht' htE
    exact hD (show (⟨L t,ht,ht'⟩ : s) ∈ Subtype.val ⁻¹' E from htE)
  exact hn ((uniqueDiffWithinAt_Ici 0).eq_deriv _ hd.hasDerivWithinAt
    (dg.hasDerivWithinAt.congr_of_eventuallyEq ee.symm ev.self_of_nhds.symm))

/-- A supported correction to the constant midpoint, subtracted at the outgoing end. -/
private lemma endTerm :
    ∃ b : W.X → ℝ, IsSmoothReal W.smooth b ∧ tsupport b ⊆ range P.j ∧
      (∀ x, b =ᶠ[𝓝 (i x)] fun y => timeFn P y + -(1/2)) ∧
      ∀ y ∉ boundary W.smooth, b y ∈ Ioo (-(1/2)) (1/2) := by
  let := A.closed.1
  let D := {p : A.X × Ico (0 : ℝ) P.width | p.2.val < 1/2}
  have hd : IsOpen D := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have hi : Continuous i := by
    rw [show i = fun x => P.j (x,⟨0,le_rfl,P.pos⟩) from funext fun x => (P.base x).symm]
    exact P.product.1.continuous.comp (continuous_id.prodMk continuous_const)
  have hsub : range i ⊆ P.j '' D := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,⟨0,le_rfl,P.pos⟩),show (0:ℝ) < 1/2 by norm_num,P.base x⟩
  obtain ⟨χ,hχ,hr,⟨V,ho,hv,he⟩,hs,_⟩ :=
    Partition.compactSmoothCutoff W.smooth _ _ (isCompact_range hi)
      (P.product.1.isOpenMap _ hd) hsub
  let b := fun y => χ y * (timeFn P y + -(1/2))
  have hb : tsupport b ⊆ tsupport χ := by
    apply closure_mono
    intro y hy
    exact fun e => hy (by simp [b,show χ y = 0 from e])
  refine ⟨b,?_,hb.trans (hs.trans (image_subset_range _ _)),?_,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport b
    · obtain ⟨p,_,rfl⟩ := hs (hb hy)
      exact ScalarContDiffAt.mul (hχ _) (ScalarContDiffAt.add (smoothTime P p)
        (ScalarContDiffAt.const _ _ _ _))
    · exact ScalarContDiffAt.congr (ScalarContDiffAt.const _ _ 0 _)
        (notMem_tsupport_iff_eventuallyEq.mp hy).symm
  · intro x
    filter_upwards [ho.mem_nhds (hv (mem_range_self x))] with y hy
    simp [b,he hy]
  · intro y hy
    by_cases h : y ∈ tsupport χ
    · obtain ⟨p,hp,rfl⟩ := hs h
      have ht := lt_of_le_of_ne p.2.property.1 (Ne.symm (mt (P.inward p).mpr hy))
      change p.2.val < 1/2 at hp
      obtain ⟨hl,hu⟩ := hr (P.j p)
      unfold b
      rw [time_j]
      constructor <;> nlinarith
    · rw [show b y = 0 from (notMem_tsupport_iff_eventuallyEq.mp (mt (@hb y) h)).eq_of_nhds]
      norm_num

private lemma shrink {f : W.X → ℝ} {φ : ℝ → ℝ}
    (he : ∀ x, f =ᶠ[𝓝 (i x)] φ ∘ timeFn P) :
    ∃ r : ℝ, 0 < r ∧ r < P.width ∧
      ∀ p : A.X × Ico (0 : ℝ) P.width, p.2.val < r → f (P.j p) = φ p.2.val := by
  let := A.closed.1
  let z : Ico (0 : ℝ) P.width := ⟨0,le_rfl,P.pos⟩
  have ht : ∀ᶠ t in 𝓝 z, ∀ x ∈ (univ : Set A.X), f (P.j (x,t)) = φ t.val := by
    apply uniform isCompact_univ (fun t x => f (P.j (x,t)) = φ t.val)
    intro x _
    have hc : Continuous (fun q : Ico (0 : ℝ) P.width × A.X => P.j (q.2,q.1)) :=
      P.product.1.continuous.comp continuous_swap
    have h := he x
    rw [← P.base x] at h
    filter_upwards [(hc.continuousAt (x := (z,x))).eventually h] with q hq
    exact hq.trans (congrArg φ (time_j P (q.2,q.1)))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min r (P.width/2),lt_min hr (half_pos P.pos),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self P.pos),?_⟩
  intro p hp
  apply h _ _ (mem_univ p.1)
  rw [Subtype.dist_eq,Real.dist_eq,show z.val = 0 from rfl,sub_zero,abs_of_nonneg p.2.property.1]
  exact (lt_min_iff.mp hp).1

private lemma boundaryCases (C : Cobordism A B) (y : C.W.X) (hy : y ∈ boundary C.W.smooth) :
    y ∈ range C.incoming.map ∨ y ∈ range C.outgoing.map := by
  have h : (⟨y,hy⟩ : boundary C.W.smooth) ∈ range C.incoming.incl ∪ range C.outgoing.incl :=
    C.cover.symm ▸ mem_univ _
  rcases h with ⟨x,hx⟩ | ⟨x,hx⟩
  · exact Or.inl ⟨x,congrArg Subtype.val hx⟩
  · exact Or.inr ⟨x,congrArg Subtype.val hx⟩

/-- TOP02-3.6 for a cobordism with prescribed disjoint end collars. -/
theorem relativeMorse : Contracts.relativeMorseType.{u} := by
  intro n A B C P hd
  let := C.compact
  obtain ⟨a,ha,sa,ea,ra⟩ := endTerm P.left
  obtain ⟨b,hb,sb,eb,rb⟩ := endTerm P.right
  let f : Functions C.W.smooth := ⟨fun y => 1/2 + a y + -b y,fun y =>
    ScalarContDiffAt.add (ScalarContDiffAt.add (ScalarContDiffAt.const _ _ _ _) (ha y))
      (ScalarContDiffAt.neg (hb y))⟩
  have el (x : A.X) : f.val =ᶠ[𝓝 (C.incoming.map x)] id ∘ timeFn P.left := by
    have hz : C.incoming.map x ∉ tsupport b := by
      intro h
      exact disjoint_left.mp hd ⟨_,P.left.base x⟩ (sb h)
    filter_upwards [ea x,notMem_tsupport_iff_eventuallyEq.mp hz] with y h1 h2
    change 1/2 + a y + -b y = timeFn P.left y
    rw [h1,show b y = 0 from h2]
    ring
  have er (x : B.X) : f.val =ᶠ[𝓝 (C.outgoing.map x)] (fun t => 1-t) ∘ timeFn P.right := by
    have hz : C.outgoing.map x ∉ tsupport a := by
      intro h
      exact disjoint_left.mp hd (sa h) ⟨_,P.right.base x⟩
    filter_upwards [eb x,notMem_tsupport_iff_eventuallyEq.mp hz] with y h1 h2
    change 1/2 + a y + -b y = 1 - timeFn P.right y
    rw [h1,show a y = 0 from h2]
    ring
  have hr : MapsTo f.val (boundary C.W.smooth)ᶜ (Ioo 0 1) := by
    intro y hy
    change 1/2 + a y + -b y ∈ Ioo (0:ℝ) 1
    by_cases h : y ∈ tsupport a
    · have hz : y ∉ tsupport b := fun h' => disjoint_left.mp hd (sa h) (sb h')
      rw [show b y = 0 from (notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds]
      obtain ⟨hl,hu⟩ := ra y hy
      constructor <;> linarith
    · rw [show a y = 0 from (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds]
      obtain ⟨hl,hu⟩ := rb y hy
      constructor <;> linarith
  have reg : ∀ y ∈ boundary C.W.smooth, ¬ IsCritical C.W.smooth f.val y := by
    intro y hy
    rcases boundaryCases C y hy with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact collarRegular P.left x (hasDerivAt_id 0) one_ne_zero (el x)
    · exact collarRegular P.right x ((hasDerivAt_id' (0:ℝ)).const_sub 1)
        (by norm_num) (er x)
  obtain ⟨g,gm,gr,ge,gi⟩ := improve f hr reg
  obtain ⟨r,hr0,hrw,hrl⟩ := shrink P.left (φ := id) (f := g.val)
    (fun x => (ge _ (C.incoming.incl x).property).trans (el x))
  obtain ⟨s,hs0,hsw,hsr⟩ := shrink P.right (φ := fun t => 1-t) (f := g.val)
    (fun x => (ge _ (C.outgoing.incl x).property).trans (er x))
  have l (x) : g.val (C.incoming.map x) = 0 := by
    rw [← P.left.base x]
    exact hrl _ hr0
  have r' (x) : g.val (C.outgoing.map x) = 1 := by
    rw [← P.right.base x]
    exact (hsr _ hs0).trans (sub_zero _)
  refine ⟨g.val,min r s,lt_min hr0 hs0,lt_of_le_of_lt (min_le_left _ _) hrw,
    lt_of_le_of_lt (min_le_right _ _) hsw,fun p h => hrl p (lt_min_iff.mp h).1,
    fun p h => hsr p (lt_min_iff.mp h).2,?_,gr,?_,?_,gm,finiteCritical _ _ gm,gi⟩
  · intro y _
    by_cases hy : y ∈ boundary C.W.smooth
    · rcases boundaryCases C y hy with ⟨x,rfl⟩ | ⟨x,rfl⟩
      · rw [l]; norm_num
      · rw [r']; norm_num
    · exact Ioo_subset_Icc_self (gr hy)
  · apply Subset.antisymm _ (range_subset_iff.mpr l)
    intro y hy
    by_cases h : y ∈ boundary C.W.smooth
    · rcases boundaryCases C y h with h' | ⟨x,rfl⟩
      · exact h'
      · exact (one_ne_zero ((r' x).symm.trans hy)).elim
    · exact ((gr h).1.ne' hy).elim
  · apply Subset.antisymm _ (range_subset_iff.mpr r')
    intro y hy
    by_cases h : y ∈ boundary C.W.smooth
    · rcases boundaryCases C y h with ⟨x,rfl⟩ | h'
      · exact (zero_ne_one ((l x).symm.trans hy)).elim
      · exact h'
    · exact ((gr h).2.ne hy).elim

end
end JointTopology.Differential
