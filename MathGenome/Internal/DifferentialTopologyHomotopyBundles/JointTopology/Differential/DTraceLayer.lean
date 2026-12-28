import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.TraceLayer
open SmoothManifolds ModelData HandleData RegularSlab MorseData Set Filter Topology
open private push from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
universe u
variable {d : ℕ} {W Y : Body.{u} (d+1)} {L : Closed.{u} d} (S : Layer W Y L)

lemma oldEmbedding : IsEmbedding S.old := by
  obtain ⟨e,he⟩ := S.oldEmb.2.2.2
  rw [show S.old = Subtype.val ∘ e from (funext he).symm]
  exact IsEmbedding.subtypeVal.comp e.isEmbedding

lemma oldPlots (p : W.X) : matchesAt (charts W.smooth) (charts Y.smooth) S.old p := by
  intro n s g x _
  refine ⟨fun h => DGlue.smoothPlots S.oldEmb.1 h,fun h => ?_⟩
  have hc : ContinuousAt g x := (oldEmbedding S).isInducing.continuousAt_iff.mpr h.1
  refine ⟨hc,fun c h₁ h₂ => ?_⟩
  obtain ⟨b,hb,hy⟩ := Y.smooth.smoothStructure.property.1.1 (S.old (g x))
  apply push hc (i := fun y => (b (S.old y)).val) (h.2 b hb hy)
  exact SubmanifoldRestrictions.immersion_coordinate_recovery W.smooth Y.smooth S.old
    S.oldEmb.1 S.oldEmb.2.2.1 (g x) c b h₁ hb h₂ hy


section Height
variable {M : Type u} [TopologicalSpace M] {R : Manifold (d+1) .halfSpace M}
  {j : L.X × unitInterval → M}
  (hj : IsEmbedding j)
  (hp : ∀ z, matchesAt (pair (charts L.smooth) (ambient Subtype.val)) (charts R) j z)
include hj hp

/-- Test the inverse strip coordinate on the Euclidean subset given by the
chart image of the strip. The resulting extension is smooth on an open set. -/
lemma localHeight (x : L.X × unitInterval) :
    ∃ U : Set M, IsOpen U ∧ j x ∈ U ∧ ∃ H : M → ModelData.Euclidean 1,
      (∀ y ∈ U, ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) R.smoothStructure.val H y) ∧
      ∀ z, j z ∈ U → H (j z) = fun _ => z.2.val := by
  obtain ⟨c,hc,hx⟩ := R.smoothStructure.property.1.1 (j x)
  let i (t : L.X × unitInterval) := (c (j t)).val
  let s := i '' (j ⁻¹' c.source)
  let z : s := ⟨i x,x,hx,rfl⟩
  have ex (p : s) : ∃ t, j t ∈ c.source ∧ i t = p.val := p.property
  choose g hg using ex
  have inv (t) (ht : j t ∈ c.source) (p : s) (e : i t = p.val) : g p = t :=
    hj.injective (c.injOn (hg p).1 ht (Subtype.ext ((hg p).2.trans e.symm)))
  have gc : ContinuousAt (j ∘ g) z := by
    let k := c ∘ j ∘ g
    have hk : Continuous k := IsInducing.subtypeVal.continuous_iff.mpr
      (continuous_subtype_val.congr fun p => (hg p).2.symm)
    rw [show j ∘ g = c.symm ∘ k from funext fun p => (c.left_inv (hg p).1).symm]
    exact (c.symm.continuousAt (c.map_source (hg z).1)).comp (f := k) hk.continuousAt
  have gt : charts R s (j ∘ g) z :=
    (DGlue.testChart R hc s _ z (hg z).1).mpr ⟨gc,univ,isOpen_univ,mem_univ _,id,
      contDiff_id.contDiffOn,Eventually.of_forall fun p => (hg p).2.symm⟩
  obtain ⟨V,hV,hv,F,hF,ef⟩ := ((hp x _ s g z (inv x hx z rfl)).mpr gt).2
  obtain ⟨A,hA,oA,hz⟩ := mem_nhds_iff.mp ef
  obtain ⟨B,oB,eB⟩ := isOpen_induced_iff.mp oA
  let U := c.source ∩ (fun y => (c y).val) ⁻¹' (V ∩ B)
  have oU : IsOpen U :=
    (continuous_subtype_val.comp_continuousOn c.continuousOn).isOpen_inter_preimage
      c.open_source (hV.inter oB)
  refine ⟨U,oU,⟨hx,hv,show z ∈ Subtype.val ⁻¹' B by rwa [eB]⟩,
    fun y _ => F (c y).val,fun y hy => ?_,fun t ht => ?_⟩
  · exact SubmanifoldExtension.euclidean_smooth_of_chart R.smoothStructure.property.1 hc hy.1
      ⟨V,hV,hy.2.1,fun v _ => F v,contDiffOn_pi.mpr fun _ => hF,Eventually.of_forall fun _ => rfl⟩
  · let p : s := ⟨i t,t,ht.1,rfl⟩
    have h : p ∈ A := eB ▸ (show p ∈ Subtype.val ⁻¹' B from ht.2.2)
    have eq : F p.val = (g p).2.val := hA h
    rw [inv t ht.1 p rfl] at eq
    exact funext fun _ => eq

lemma height : ∃ G : M → ℝ, IsSmoothReal R G ∧ ∀ z, G (j z) = z.2.val := by
  let _ := L.closed.1
  let _ := R.topologicalManifold.hausdorff
  have loc (y : M) :
      ∃ U : Set M, IsOpen U ∧ y ∈ U ∧ ∃ H : M → ModelData.Euclidean 1,
      (∀ q ∈ U, ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) R.smoothStructure.val H q) ∧
      ∀ z, j z ∈ U → H (j z) = fun _ => z.2.val := by
    by_cases h : y ∈ range j
    · obtain ⟨x,rfl⟩ := h
      exact localHeight hj hp x
    refine ⟨_,(isCompact_range hj.continuous).isClosed.isOpen_compl,h,fun _ => 0,?_,
      fun z hz => (hz ⟨z,rfl⟩).elim⟩
    exact fun _ _ => ⟨continuousAt_const,fun _ _ _ =>
      ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,Eventually.of_forall fun _ => rfl⟩⟩
  choose U oU hU H hH eq using loc
  obtain ⟨G,hG,e⟩ := SubmanifoldExtension.patch_extensions R U oU (fun y => ⟨y,hU y⟩) H hH
  refine ⟨fun y => G y 0,fun y => ?_,fun z => congrFun (e _ (fun _ => z.2.val)
    (fun y hy => eq y z hy)) 0⟩
  exact (manifoldContDiffToEuclideanAt_iff_coordinates _ _ _ _).mp (hG y) 0


omit hj in
lemma regular {G : M → ℝ} (eq : ∀ z, G (j z) = z.2.val) (z : L.X × unitInterval) :
    ¬ IsCritical R G (j z) := by
  rintro ⟨c,H,⟨hc,hx,U,hU,hu,hH,eH⟩,hz⟩
  let s : Set (ModelData.Euclidean 1) := {v | v 0 ∈ unitInterval}
  let v (t : ℝ) : ModelData.Euclidean 1 := fun _ => t
  let w (t : unitInterval) : s := ⟨v t.val,t.property⟩
  let g (p : s) := (z.1,(⟨p.val 0,p.property⟩ : unitInterval))
  have pg : charts R s (j ∘ g) (w z.2) := by
    apply (hp z 1 s g (w z.2) rfl).mp
    exact ⟨⟨continuousAt_const,fun b _ _ => ⟨univ,isOpen_univ,mem_univ _,
      fun _ => (b z.1).val,contDiffOn_const,Eventually.of_forall fun _ => rfl⟩⟩,
      univ,isOpen_univ,mem_univ _,fun x => x 0, (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn,
      Eventually.of_forall fun _ => rfl⟩
  obtain ⟨V,hV,hv,F,hF,eF⟩ := pg.2 c hc hx
  have cv : ContDiff ℝ (⊤ : ℕ∞) v := contDiff_pi.mpr fun _ => contDiff_id
  have cw : Continuous w := (cv.continuous.comp continuous_subtype_val).subtype_mk _
  have e : F (v z.2.val) = (c (j z)).val := eF.eq_of_nhds
  have df : DifferentiableAt ℝ (F ∘ v) z.2.val :=
    ((hF.contDiffAt (hV.mem_nhds hv)).differentiableAt (by simp)).comp (f := v) z.2.val
      (cv.differentiable (by simp) _)
  have dh : HasFDerivAt H (0 : ModelData.Euclidean (d+1) →L[ℝ] ℝ) ((F ∘ v) z.2.val) := by
    rw [Function.comp_apply,e,← hz]
    exact ((hH.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have he : id =ᶠ[𝓝[unitInterval] z.2.val] H ∘ F ∘ v := by
    rw [← map_nhds_subtype_val z.2]
    apply eventually_map.mpr
    filter_upwards [cw.continuousAt.eventually eF,
      cw.continuousAt.eventually (pg.1.eventually eH)] with t ht ht'
    exact (eq (g (w t))).symm.trans (ht'.symm.trans (congrArg H ht.symm))
  have h0 : HasDerivWithinAt id (0 : ℝ) unitInterval z.2.val :=
    (dh.comp_hasDerivAt _ df.hasDerivAt).hasDerivWithinAt.congr_of_eventuallyEq he
      (he.self_of_nhdsWithin z.2.property)
  exact zero_ne_one ((uniqueDiffOn_Icc zero_lt_one _ z.2.property).eq_deriv _ h0
    (hasDerivAt_id _).hasDerivWithinAt)

end Height


/-- At either end, the regular coordinate detects which side of the cut
belongs to the strip. Only the strip supplies the transverse derivative. -/
lemma sides {M : Type u} [TopologicalSpace M] {R : Manifold (d+1) .halfSpace M}
    {j : L.X × unitInterval → M} {B : Set M} {G : M → ℝ}
    (cj : Continuous j) (ca : IsClosed (range j)) (cb : IsClosed B)
    (cover : ∀ y, y ∈ range j ∨ y ∈ B) (ends : ∀ z, j z ∈ B → z.2 = 0 ∨ z.2 = 1)
    (hr : boundary R = ∅) (hs : IsSmoothReal R G) (eq : ∀ z, G (j z) = z.2.val)
    (reg : ∀ z, ¬ IsCritical R G (j z)) (z : L.X × unitInterval) :
    ∀ᶠ y in 𝓝 (j z), G y ∈ Icc (0:ℝ) 1 → y ∈ range j := by
  have cg := scalarContinuous hs
  have ct : ContinuousAt (fun t => j (z.1,t)) z.2 :=
    (cj.comp (continuous_const.prodMk continuous_id)).continuousAt
  by_cases hb : j z ∈ B
  case neg =>
    filter_upwards [cb.isOpen_compl.eventually_mem hb] with y hy
    exact fun _ => (cover y).resolve_right hy
  rcases ends z hb with h|h
  · have e : G (j z) = 0 := by rw [eq,h]; rfl
    have seam : ∀ᶠ y in 𝓝 (j z), y ∈ range j → y ∈ B → G y = G (j z) := by
      filter_upwards [cg.continuousAt.eventually (gt_mem_nhds (e.trans_lt zero_lt_one))] with y hy
      rintro ⟨w,rfl⟩ hw
      rw [eq,e]
      rcases ends w hw with a|a
      · rw [a]; rfl
      · rw [eq,a] at hy
        exact (lt_irrefl (1:ℝ) hy).elim
    have freq : ∃ᶠ y in 𝓝 (j z), y ∈ range j ∧ G (j z) < G y := by
      have : (𝓝[>] z.2).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,by rw [h]; exact zero_lt_one⟩
      intro bad
      apply frequently_gt_nhds z.2
      filter_upwards [ct.eventually bad] with t ht hlt
      exact ht ⟨⟨_,rfl⟩,by rw [eq,eq]; exact hlt⟩
    filter_upwards [(sideTest ca cb cover hr hs (reg z) seam).1 freq] with y hy h'
    exact hy (e.trans_le h'.1)
  · have e : G (j z) = 1 := by rw [eq,h]; rfl
    have seam : ∀ᶠ y in 𝓝 (j z), y ∈ range j → y ∈ B → G y = G (j z) := by
      filter_upwards [cg.continuousAt.eventually (lt_mem_nhds (zero_lt_one.trans_eq e.symm))] with y hy
      rintro ⟨w,rfl⟩ hw
      rw [eq,e]
      rcases ends w hw with a|a
      · rw [eq,a] at hy
        exact (lt_irrefl (0:ℝ) hy).elim
      · rw [a]; rfl
    have freq : ∃ᶠ y in 𝓝 (j z), y ∈ range j ∧ G y < G (j z) := by
      have : (𝓝[<] z.2).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,by rw [h]; exact zero_lt_one⟩
      intro bad
      apply frequently_lt_nhds z.2
      filter_upwards [ct.eventually bad] with t ht hlt
      exact ht ⟨⟨_,rfl⟩,by rw [eq,eq]; exact hlt⟩
    filter_upwards [(sideTest ca cb cover hr hs (reg z) seam).2 freq] with y hy h'
    exact hy (h'.2.trans_eq e.symm)


variable [CompactSpace W.X]

include S in
lemma compactTarget : CompactSpace Y.X := by
  let _ := L.closed.1
  exact isCompact_univ_iff.mp (S.cover ▸
    (isCompact_range S.stripEmb.continuous).union (isCompact_range (oldEmbedding S).continuous))

lemma unused : ∃ P : Set Y.X, IsClosed P ∧ Disjoint (range S.strip) P ∧
    ∀ x ∈ boundary W.smooth, x ∉ range (Subtype.val ∘ S.foot) → S.old x ∈ P := by
  let _ := Y.smooth.topologicalManifold.hausdorff
  have hc := (isClosed_intrinsicBoundary W.smooth).isCompact
  let _ := isCompact_iff_compactSpace.mp hc
  let f := S.old ∘ (Subtype.val : boundary W.smooth → W.X)
  refine ⟨f '' (range S.foot)ᶜ,(S.clopen.isOpen.isClosed_compl.isCompact.image
    ((oldEmbedding S).continuous.comp continuous_subtype_val)).isClosed,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨⟨a,t⟩,rfl⟩ ⟨x,hx,he⟩
    have ht : t = 0 := (S.meet _).mp ⟨x.val,he⟩
    subst t
    exact hx ⟨a,Subtype.ext ((oldEmbedding S).injective ((S.bottom a).symm.trans he.symm))⟩
  · intro x hx h
    refine ⟨⟨x,hx⟩,?_,rfl⟩
    rintro ⟨a,ha⟩
    exact h ⟨a,congrArg Subtype.val ha⟩

/-- Work in the double so that even the outer edge is an interior level.
The complement pieces are the old body and the second copy of the target. -/
lemma neighborhood (D : Double Y) :
    ∃ (G : D.Y → ℝ) (V : Set D.Y), IsSmoothReal D.R G ∧
      (∀ z, G (D.i (S.strip z)) = z.2.val) ∧ IsOpen V ∧
      (∀ z, D.i (S.strip z) ∈ V) ∧ (∀ y ∈ V, ¬ IsCritical D.R G y) ∧
      (∀ y ∈ V, G y ≤ 1 → y ∈ range D.i) ∧
      ∀ y, D.i y ∈ V → 0 ≤ G (D.i y) → y ∈ range S.strip := by
  let _ := L.closed.1
  let _ := compactTarget S
  let _ := D.R.topologicalManifold.hausdorff
  let j := D.i ∘ S.strip
  let o := D.i ∘ S.old
  have hj : IsEmbedding j := D.emb.comp S.stripEmb
  have hp : ∀ z, matchesAt (pair (charts L.smooth) (ambient Subtype.val)) (charts D.R) j z := by
    intro z n s g x he
    exact (S.product z n s g x he).trans (D.plots _ n s (S.strip ∘ g) x rfl)
  obtain ⟨G,hs,eq⟩ := height hj hp
  have reg := regular hp eq
  have cj := (isCompact_range hj.continuous).isClosed
  have co := (isCompact_range (D.emb.continuous.comp (oldEmbedding S).continuous)).isClosed
  have cb := (isCompact_range D.other.continuous).isClosed
  have cov (y : Y.X) : y ∈ range S.strip ∨ y ∈ range S.old :=
    show y ∈ range S.strip ∪ range S.old by rw [S.cover]; trivial
  have cover (y : D.Y) : y ∈ range j ∨ y ∈ range o ∪ range D.j := by
    rcases D.cover y with ⟨p,rfl⟩|h
    · rcases cov p with ⟨z,rfl⟩|⟨x,rfl⟩
      · exact .inl ⟨z,rfl⟩
      · exact .inr (.inl ⟨x,rfl⟩)
    exact .inr (.inr h)
  have bottom (z) (h : j z ∈ range o) : z.2 = 0 := by
    obtain ⟨x,hx⟩ := h
    exact (S.meet _).mp ⟨x,D.emb.injective hx⟩
  have top (z) (h : j z ∈ range D.j) : z.2 = 1 :=
    (S.top z).mp ((D.common _).mp h)
  have side := sides hj.continuous cj (co.union cb) cover
    (fun z h => Or.imp (bottom z) (top z) h) D.empty hs eq reg
  let T := {y | (G y ≤ 1 → y ∈ range D.i) ∧ (0 ≤ G y → y ∈ range o → y ∈ range j)}
  refine ⟨G,{y | ¬ IsCritical D.R G y} ∩ _root_.interior T,hs,eq,
    (regularOpen hs).inter isOpen_interior,?_,fun _ h => h.1,
    fun _ h => (show _ ∈ T from interior_subset h.2).1,?_⟩
  · intro z
    refine ⟨reg z,mem_interior_iff_mem_nhds.mpr ?_⟩
    have cg := scalarContinuous hs
    have a : ∀ᶠ y in 𝓝 (j z), y ∈ range D.j → 0 ≤ G y := by
      by_cases h : j z ∈ range D.j
      · have e : G (j z) = 1 := by rw [eq,top z h]; rfl
        filter_upwards [cg.continuousAt.eventually (lt_mem_nhds (zero_lt_one.trans_eq e.symm))]
          with y hy _
        exact le_of_lt hy
      filter_upwards [cb.isOpen_compl.eventually_mem h] with y hy h'
      exact (hy h').elim
    have b : ∀ᶠ y in 𝓝 (j z), y ∈ range o → G y ≤ 1 := by
      by_cases h : j z ∈ range o
      · have e : G (j z) = 0 := by rw [eq,bottom z h]; rfl
        filter_upwards [cg.continuousAt.eventually (gt_mem_nhds (e.trans_lt zero_lt_one))]
          with y hy _
        exact le_of_lt hy
      filter_upwards [co.isOpen_compl.eventually_mem h] with y hy h'
      exact (hy h').elim
    filter_upwards [a,b,side z] with y ha hb h
    refine ⟨fun hy => ?_,fun hl ho => h ⟨hl,hb ho⟩⟩
    rcases D.cover y with hi|hi
    · exact hi
    obtain ⟨w,rfl⟩ := h ⟨ha hi,hy⟩
    exact ⟨_,rfl⟩
  · intro y hy h
    rcases cov y with h'|⟨x,rfl⟩
    · exact h'
    obtain ⟨z,hz⟩ := (show _ ∈ T from interior_subset hy.2).2 h ⟨x,rfl⟩
    exact ⟨z,D.emb.injective hz⟩


/-- The continuous cutoff isolates the strip as the entire slab [0,1].
On the thicker band the height still agrees with the smooth function on
the double, so regular flow provides a single product across the join. -/
lemma band :
    ∃ (f : Y.X → ℝ) (c : ℝ) (K A : Set Y.X), Continuous f ∧ c < 0 ∧
      Nonempty (Band Y.smooth f c 1 K A) ∧ slab f 0 1 ⊆ K ∧
      sublevel f 0 = range S.old ∧ sublevel f 1 = univ ∧
      ∀ x ∈ boundary W.smooth, x ∉ range (Subtype.val ∘ S.foot) → S.old x ∉ K := by
  let _ := compactTarget S
  let _ := Y.smooth.topologicalManifold.hausdorff
  let _ := L.closed.1
  obtain ⟨_,hn,_⟩ := DCoordinates.boundary.{u,u} Y.smooth
  obtain ⟨D⟩ := doubleExists (W := Y) hn (compactTarget S)
  obtain ⟨G,V,hs,eq,ho,hv,reg,side,pos⟩ := neighborhood S D
  obtain ⟨P,cp,dis,fixed⟩ := unused S
  let h := G ∘ D.i
  let U := D.i ⁻¹' V ∩ Pᶜ
  have ou : IsOpen U := (ho.preimage D.emb.continuous).inter cp.isOpen_compl
  have su : range S.strip ⊆ U := by
    rintro _ ⟨z,rfl⟩
    exact ⟨hv z,Set.disjoint_left.mp dis ⟨z,rfl⟩⟩
  have cs := isCompact_range S.stripEmb.continuous
  obtain ⟨C,hC,sc,cu⟩ := exists_compact_between cs ou su
  obtain ⟨r,r0,r1,rb⟩ := exists_continuous_zero_one_of_isClosed ou.isClosed_compl
    hC.isClosed (disjoint_compl_left_iff_subset.mpr cu)
  let f := fun y => min (h y) (2 * r y - 1)
  have ch : Continuous h := (scalarContinuous hs).comp D.emb.continuous
  have cf : Continuous f := ch.min ((continuous_const.mul r.continuous).sub continuous_const)
  have ub (y) : f y ≤ 1 := (min_le_right _ _).trans (by linarith [(rb y).2])
  have fe : EqOn f h C := by
    intro y hy
    have hu : h y ≤ 1 := by
      by_contra! h'
      obtain ⟨z,rfl⟩ := pos y (cu hy).1 (zero_le_one.trans h'.le)
      exact (not_lt.mpr ((eq z).trans_le z.2.property.2)) h'
    exact min_eq_left (by rw [show r y = 1 from r1 hy]; linarith)
  have strip (z) : f (S.strip z) = z.2.val :=
    (fe (interior_subset (sc ⟨z,rfl⟩))).trans (eq z)
  have sl : slab f 0 1 = range S.strip := by
    ext y
    constructor
    · intro hy
      have hy0 : 0 ≤ f y := hy.1
      have hyu : y ∈ U := by
        by_contra h'
        have ht : 0 ≤ 2 * r y - 1 := hy0.trans (min_le_right _ _)
        rw [show r y = 0 from r0 h'] at ht
        norm_num at ht
      exact pos y hyu.1 (hy0.trans (min_le_left _ _))
    · rintro ⟨z,rfl⟩
      exact (show f (S.strip z) ∈ Icc (0:ℝ) 1 by rw [strip]; exact z.2.property)
  have sub : sublevel f 0 = range S.old := by
    ext y
    by_cases hy : y ∈ range S.strip
    · obtain ⟨z,rfl⟩ := hy
      rw [S.meet]
      change f (S.strip z) ≤ 0 ↔ _
      rw [strip]
      exact ⟨fun h => Subtype.ext (le_antisymm h z.2.property.1), fun h => by rw [h]; exact le_rfl⟩
    · have m : y ∈ range S.strip ∪ range S.old := by rw [S.cover]; trivial
      exact iff_of_true (le_of_not_ge fun h => hy (sl ▸ (show y ∈ slab f 0 1 from ⟨h,ub y⟩)))
        (m.resolve_left hy)
  obtain ⟨O,oO,sO,oc,c,hc,hK⟩ := thickening cf (sl.symm ▸ cs : IsCompact (slab f 0 1))
    isOpen_interior (sl.symm ▸ sc : slab f 0 1 ⊆ _root_.interior C)
  have ef : EqOn f h O := fe.mono (oc.trans interior_subset)
  have ou' : O ⊆ U := (oc.trans interior_subset).trans cu
  obtain ⟨Z,oZ,hZ⟩ := D.emb.isInducing.isOpen_iff.mp oO
  have iffO (x : Y.X) : D.i x ∈ V ∩ Z ↔ x ∈ O := by
    have he : D.i x ∈ Z ↔ x ∈ O := Set.ext_iff.mp hZ x
    exact ⟨fun hy => he.mp hy.2,fun hx => ⟨(ou' hx).1,he.mpr hx⟩⟩
  let K := O ∩ slab f c 1
  let A := O ∩ level f c
  have ke (x) : x ∈ K ↔ D.i x ∈ V ∩ Z ∧ x ∈ slab h c 1 := by
    rw [iffO]
    exact and_congr_right fun hx => by simp only [slab,mem_preimage,ef hx]
  have ae (x) : x ∈ A ↔ D.i x ∈ V ∩ Z ∧ x ∈ level h c := by
    rw [iffO]
    exact and_congr_right fun hx => by simp only [level,mem_ofPred_eq,ef hx]
  obtain ⟨B,_⟩ := bandTransport D hs (h := h) (fun _ => rfl) (ho.inter oZ)
    (fun y hy => reg y hy.1) (fun y hy h' => side y hy.1 h'.2)
    (hc.trans zero_lt_one) K A ke ae hK
  refine ⟨f,c,K,A,cf,hc,⟨⟨B.closed,?_,B.P,?_,B.smooth⟩⟩,
    fun y hy => ⟨sO hy,hc.le.trans hy.1,hy.2⟩,sub,
    eq_univ_of_forall ub,fun x hx h' hk => (ou' hk.1).2 (fixed x hx h')⟩
  · intro p hp h'
    rw [ef hp.1] at h'
    filter_upwards [B.localMem p hp h',oO.eventually_mem hp.1] with q hq hqo hq'
    exact hq ((ef hqo).symm.trans_le hq')
  · intro w
    exact (ef (B.P w).property.1).trans (B.height w)


theorem absorb : absorbType.{u} := by
  intro d W Y L _ S
  obtain ⟨f,c,K,A,cf,hc,⟨B⟩,sub,lo,hi,away⟩ := band S
  have h := absorbBand B hc zero_lt_one cf sub
  rw [lo,hi] at h
  obtain ⟨E,fixed,hE⟩ := h
  let i := (oldEmbedding S).toHomeomorph
  let e := i.trans (E.trans (Homeomorph.Set.univ Y.X))
  have plots (p) : matchesAt (charts W.smooth) (charts Y.smooth) e p := by
    intro n s g x hx
    exact (oldPlots S p n s g x hx).trans (hE _ n s (i ∘ g) x rfl)
  refine ⟨e,⟨DGlue.smoothOfMatches e.continuous plots,e.symm,
    DGlue.smoothOfMatches e.symm.continuous ?_,e.symm_apply_apply,e.apply_symm_apply⟩,
    fun x hx h' => fixed (i x) (away x hx h')⟩
  intro p n s g x _
  have h' := (plots _ n s (e.symm ∘ g) x rfl).symm
  rw [show e ∘ e.symm ∘ g = g from funext fun t => e.apply_symm_apply (g t)] at h'
  exact h'

end JointTopology.TraceLayer

