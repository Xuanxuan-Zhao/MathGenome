import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceJoin
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceEnds
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceStage
noncomputable section
namespace JointTopology.TraceMorse
open SmoothManifolds HandleData Set Topology Filter MorseData StageContracts
universe u v

def Joined_conditional : JoinContracts.JoinedType.{u,v} := @Joined

section Local
variable {n : ℕ} {a b : ModelKind} {X : Type u} {Y : Type v}
  [TopologicalSpace X] [TopologicalSpace Y] {S : Manifold n a X} {T : Manifold n b Y}

private lemma subplots (S : Manifold n a X) (U : Set X) (ho : IsOpen U) :
    ∃ R : Manifold n a U, openProduct (charts R) (charts S) Subtype.val := by
  obtain ⟨R,_,eq,_⟩ := exists_openSubset_smoothManifold S U ho
  refine ⟨R,ho.isOpenEmbedding_subtypeVal,?_⟩
  rintro x k s f z rfl
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (f z).val
  let d := c.subtypeRestr (s := ⟨U,ho⟩) ⟨f z⟩
  have hd : d ∈ R.smoothStructure.val := by
    rw [eq]
    exact subset_maximalExtension (openSubsetAtlas_isContDiffAtlas ⊤ _
      S.smoothStructure.property.1 U ho) ⟨⟨f z⟩,c,hc,rfl⟩
  have hz : f z ∈ d.source := by simpa [d] using hx
  rw [DGlue.testChart R hd s f z hz,DGlue.testChart S hc s _ z hx]
  exact and_congr IsInducing.subtypeVal.continuousAt_iff Iff.rfl

private lemma descend {P : Plots X} {e : X → Y} (he : openProduct P (charts T) e)
    {g : Y → ℝ} {x : X}
    (hp : ∀ {k : ℕ} (s : Set (Euclidean k)) (f : s → X) (z : s), f z = x →
      P s f z → ambient (g ∘ e) s f z) :
    PartitionData.ScalarContDiffAt ⊤ T.smoothStructure.val g (e x) := by
  let : Nonempty X := ⟨x⟩
  let l := (he.1.toOpenPartialHomeomorph e).symm
  have ext (c) (hc : c ∈ T.smoothStructure.val) (hx : e x ∈ c.source) :
      ∃ G, IsChartExtension T g (e x) c G := by
    let z := c (e x)
    let f := l ∘ c.symm
    have eq : e ∘ f =ᶠ[𝓝 z] c.symm := by
      filter_upwards [(c.symm.continuousAt (c.map_source hx)).eventually
        (he.1.isOpen_range.eventually_mem (show c.symm z ∈ range e by
          unfold z; rw [c.left_inv hx]; exact mem_range_self _))] with w hw
      exact he.1.toOpenPartialHomeomorph_right_inv e hw
    have fx : f z = x := he.1.injective (eq.eq_of_nhds.trans (c.left_inv hx))
    have h : charts T (modelSet n b) c.symm z := by
      refine (DGlue.testChart T hc _ _ _ (by unfold z; rwa [c.left_inv hx])).mpr
        ⟨c.symm.continuousAt (c.map_source hx),univ,isOpen_univ,mem_univ _,id,
        contDiff_id.contDiffOn,?_⟩
      filter_upwards [c.open_target.eventually_mem (c.map_source hx)] with w hw
      exact congrArg Subtype.val (c.right_inv hw).symm
    obtain ⟨V,ho,hv,G,hG,eg⟩ := hp _ f z fx ((he.2 _ n _ f z fx).mpr
      ((DGlue.chartsCongr T eq).mpr h))
    refine ⟨G,hc,hx,V,ho,hv,hG,?_⟩
    filter_upwards [(c.continuousAt hx).eventually eg,(c.continuousAt hx).eventually eq,
      c.open_source.eventually_mem hx] with y hy ey cy
    exact hy.trans (congrArg g (ey.trans (c.left_inv cy)))
  constructor
  · obtain ⟨c,hc,hx⟩ := T.smoothStructure.property.1.1 (e x)
    obtain ⟨G,_,_,V,o,hv,hG,eg⟩ := ext c hc hx
    exact continuousAt_pi.mpr fun _ => ((hG.continuousOn.continuousAt (o.mem_nhds hv)).comp (f := fun y => (c y).val)
      (continuousAt_subtype_val.comp (f := ⇑c) (c.continuousAt hx))).congr eg
  · intro c hc hx
    obtain ⟨G,_,_,V,o,hv,hG,eg⟩ := ext c hc hx
    exact ⟨V,o,hv,fun y _ => G y,contDiffOn_pi.mpr fun _ => hG,
      eg.mono fun _ h => funext fun _ => h⟩

private lemma side (tr : transferType.{u,v}) (ts : transferType.{u,u})
    {i : X → Y} (hi : IsEmbedding i) {V : Set Y} (hv : IsOpen V) (sub : V ⊆ range i)
    (mat : ∀ x, i x ∈ V → matchesAt (charts S) (charts T) i x)
    {g : Y → ℝ} (hm : IsMorse S (g ∘ i)) {x : X} (hx : i x ∈ V) :
    PartitionData.ScalarContDiffAt ⊤ T.smoothStructure.val g (i x) ∧
    (IsCritical T g (i x) → IsNondegenerateCritical T g (i x)) ∧
    (IsCritical T g (i x) ↔ IsCritical S (g ∘ i) x) ∧
    ∀ k, HasIndex S (g ∘ i) x k → HasIndex T g (i x) k := by
  let U := i ⁻¹' V
  let p : U := ⟨x,hx⟩
  obtain ⟨R,hR⟩ := subplots S U (hv.preimage hi.continuous)
  let e := i ∘ (Subtype.val : U → X)
  have he : openProduct (charts R) (charts T) e := by
    have er : range e = V := by
      rw [show range e = i '' U from by simp [e,range_comp]]
      exact image_preimage_eq_of_subset sub
    refine ⟨⟨hi.comp IsEmbedding.subtypeVal,er.symm ▸ hv⟩,?_⟩
    intro y k s f z eq
    exact (hR.2 y k s f z eq).trans (mat y.val y.property k s (Subtype.val ∘ f) z
      (congrArg Subtype.val eq))
  have sm : PartitionData.ScalarContDiffAt ⊤ T.smoothStructure.val g (e p) := by
    apply descend he
    intro k s f z eq pl
    have a := (hR.2 p k s f z eq).mp pl
    obtain ⟨c,hc,hz⟩ := S.smoothStructure.property.1.1 (Subtype.val (f z))
    obtain ⟨U',o,hu,G,hG,eg⟩ := (hm.1 _).2 c hc hz
    obtain ⟨W,w,hw,F,hF,ef⟩ := a.2 c hc hz
    refine ⟨W ∩ F ⁻¹' U',hF.continuousOn.isOpen_inter_preimage w o,
      ⟨hw,?_⟩,fun t => G (F t) 0,(contDiffOn_pi.mp hG 0).comp
        (hF.mono inter_subset_left) (fun _ ht => ht.2),?_⟩
    · exact show F z.val ∈ U' from ef.eq_of_nhds.symm ▸ hu
    filter_upwards [ef,a.1.eventually eg] with y hy ey
    exact (congrArg (fun t => G t 0) hy).trans (congrFun ey 0)
  obtain ⟨_,ct,nt,it⟩ := tr (x := p) he sm
  obtain ⟨_,cs,ns,is⟩ := ts (x := p) hR (hm.1 x)
  exact ⟨sm,fun h => nt.mp (ns.mpr (hm.2 x (cs.mp (ct.mpr h)))),ct.symm.trans cs,
    fun k h => (it k).mp ((is k).mpr h)⟩
end Local

variable {d : ℕ} {W : Body.{u} (d+1)} {Y : Body.{v} (d+1)}
  {L M : Closed.{u} d} {C : Cobordism L M}

private lemma center {r : ℝ} (hr : 0 < r) {e : L.X × Ioo (-r) r → Y.X}
    (he : openProduct (pair (charts L.smooth) (ambient Subtype.val)) (charts Y.smooth) e)
    {g : Y.X → ℝ} (x : L.X) (z : L.X × Ioo (-r) r) (hz : z = (x,⟨0,neg_lt_zero.mpr hr,hr⟩))
    (eq : ∀ᶠ p in 𝓝 z, g (e p) = (1 + p.2.val)/2) :
    PartitionData.ScalarContDiffAt ⊤ Y.smooth.smoothStructure.val g (e z) ∧
    ¬ IsCritical Y.smooth g (e z) := by
  subst z
  constructor
  · apply descend he
    intro k s f t et h
    obtain ⟨V,o,hv,G,hG,eg⟩ := h.2
    have ct : ContinuousAt (Prod.snd ∘ f) t := IsInducing.subtypeVal.continuousAt_iff.mpr
      (((hG.continuousOn.continuousAt (o.mem_nhds hv)).comp continuousAt_subtype_val).congr eg)
    have cf : ContinuousAt f t := h.1.1.prodMk_nhds ct
    rw [← et] at eq
    refine ⟨V,o,hv,fun y => (1 + G y)/2,(contDiffOn_const.add hG).div_const _,?_⟩
    filter_upwards [eg,cf.eventually eq] with y hy ey
    exact (congrArg (fun t : ℝ => (1+t)/2) hy).trans ey.symm
  rintro ⟨c,G,⟨hc,hx,V,o,hv,hG,eg⟩,zero⟩
  let s : Set (Euclidean 1) := {w | w 0 ∈ Ioo (-r) r}
  let t : s := ⟨0,neg_lt_zero.mpr hr,hr⟩
  let f : s → L.X × Ioo (-r) r := fun y => (x,⟨y.val 0,y.property⟩)
  have pl : charts Y.smooth s (e ∘ f) t := by
    apply (he.2 _ 1 s f t rfl).mp
    exact ⟨⟨continuousAt_const,fun a _ _ =>
      ⟨univ,isOpen_univ,mem_univ _,fun _ => (a x).val,contDiffOn_const,EventuallyEq.rfl⟩⟩,
      univ,isOpen_univ,mem_univ _,fun y => y 0,by fun_prop,EventuallyEq.rfl⟩
  obtain ⟨U,u,hu,F,hF,ef⟩ := pl.2 c hc hx
  have cf : Continuous f := continuous_const.prodMk
    (((continuous_apply 0).comp continuous_subtype_val).subtype_mk _)
  have localEq : ∀ᶠ y in 𝓝 t, G (F y.val) = (1+y.val 0)/2 := by
    filter_upwards [ef,pl.1.eventually eg,cf.continuousAt.eventually
      (show ∀ᶠ p in 𝓝 (f t), g (e p) = (1+p.2.val)/2 from eq)] with y hy ey e'
    exact (congrArg G hy).trans (ey.trans e')
  have os : IsOpen s := isOpen_Ioo.preimage (continuous_apply 0)
  have ev : (G ∘ F) =ᶠ[𝓝 (0 : Euclidean 1)] fun y => (1+y 0)/2 := by
    rw [show 𝓝 (0 : Euclidean 1) = map Subtype.val (𝓝 t) from
      (os.isOpenEmbedding_subtypeVal.map_nhds_eq t).symm]
    exact localEq
  have df := (hF.contDiffAt (u.mem_nhds hu)).differentiableAt (by simp)
  have dg := (hG.contDiffAt (o.mem_nhds hv)).differentiableAt (by simp)
  have ff : F 0 = (c (e (f t))).val := ef.eq_of_nhds
  have der := fderiv_comp (𝕜 := ℝ) (0 : Euclidean 1) (g := G) (f := F)
    (by rw [ff]; exact dg) df
  rw [ff,show fderiv ℝ G (c (e (f t))).val = 0 from zero,ev.fderiv_eq] at der
  let A : Euclidean 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have da : HasFDerivAt (fun y : Euclidean 1 => (1+y 0)/2) ((2:ℝ)⁻¹ • A) 0 := by
    simpa only [Pi.smul_def,smul_eq_mul,inv_mul_eq_div,show (⇑A) = (fun y => y 0) from rfl] using
      (((A.hasFDerivAt (x := (0 : Euclidean 1))).const_add (1:ℝ)).const_smul (2:ℝ)⁻¹)
  have bad := congrArg (fun B : Euclidean 1 →L[ℝ] ℝ => B 1) (da.fderiv.symm.trans der)
  norm_num [A] at bad

private lemma appendPoint {ks : List ℕ} {k : ℕ} {g : Y.X → ℝ}
    (c : Fin ks.length → Y.X) (y : Y.X) (hc : StrictMono (g ∘ c))
    (lt : ∀ t, g (c t) < g y)
    (ic : ∀ t, HasIndex Y.smooth g (c t) (ks.get t)) (iy : HasIndex Y.smooth g y k)
    (crit : ∀ z, IsCritical Y.smooth g z ↔ z ∈ range c ∨ z = y) :
    ∃ a : Fin (ks ++ [k]).length → Y.X, StrictMono (g ∘ a) ∧
      (∀ t, HasIndex Y.smooth g (a t) ((ks ++ [k]).get t)) ∧
      ∀ z, IsCritical Y.smooth g z ↔ z ∈ range a := by
  have len : (ks ++ [k]).length = ks.length + 1 := by simp
  let b : Fin (ks.length+1) → Y.X := Fin.snoc c y
  have bm : StrictMono (g ∘ b) := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact False.elim (lt_irrefl _ hij)
      | cast t => simpa [b] using lt t
    | cast s =>
      induction i using Fin.lastCases with
      | last => exact False.elim (not_lt.mpr (Fin.le_last _) hij)
      | cast t => simpa [b] using hc (show t < s from hij)
  refine ⟨b ∘ Fin.cast len,fun _ _ h => bm h,?_,?_⟩
  · intro t
    generalize ht : Fin.cast len t = i
    change HasIndex _ _ (b (Fin.cast len t)) _
    rw [ht]
    have val := congrArg Fin.val ht
    change t.val = i.val at val
    induction i using Fin.lastCases with
    | last =>
      have h : t.val = ks.length := val
      simpa [b,List.get_eq_getElem,h,List.getElem_append_right] using iy
    | cast s =>
      have h : t.val = s.val := val
      simpa [b,List.get_eq_getElem,h,List.getElem_append_left,s.isLt] using ic s
  · intro z
    rw [crit,range_comp,show range (Fin.cast len) = univ from
      range_eq_univ.mpr (fun i => ⟨Fin.cast len.symm i,by simp⟩),image_univ]
    constructor
    · rintro (⟨t,rfl⟩|rfl)
      · exact ⟨t.castSucc,by simp [b]⟩
      · exact ⟨Fin.last _,by simp [b]⟩
    rintro ⟨t,rfl⟩
    induction t using Fin.lastCases with
    | last => exact Or.inr (by simp [b])
    | cast s => exact Or.inl ⟨s,by simp [b]⟩

private lemma scaledSide (tr : transferType.{u,v}) (ts : transferType.{u,u})
    (cr : critical_rescale_iffType.{u}) (ir : index_rescaleType.{u})
    (mr : morse_rescaleType.{u}) {i : W.X → Y.X} (hi : IsEmbedding i)
    {V : Set Y.X} (hv : IsOpen V) (sub : V ⊆ range i)
    (mat : ∀ x, i x ∈ V → matchesAt (charts W.smooth) (charts Y.smooth) i x)
    {g : Y.X → ℝ} {f : W.X → ℝ} {b : ℝ} (eq : g ∘ i = rescale (1/2) b f)
    (hm : IsMorse W.smooth f) {x : W.X} (hx : i x ∈ V) :
    PartitionData.ScalarContDiffAt ⊤ Y.smooth.smoothStructure.val g (i x) ∧
    (IsCritical Y.smooth g (i x) → IsNondegenerateCritical Y.smooth g (i x)) ∧
    (IsCritical Y.smooth g (i x) ↔ IsCritical W.smooth f x) ∧
    ∀ k, HasIndex W.smooth f x k → HasIndex Y.smooth g (i x) k := by
  have pos : (0:ℝ) < 1/2 := by norm_num
  have h := side tr ts hi hv sub mat (g := g) (eq.symm ▸ mr pos b hm) hx
  rw [eq] at h
  exact ⟨h.1,h.2.1,h.2.2.1.trans (cr pos.ne' b),fun k hk => h.2.2.2 k (ir pos b hk)⟩

private lemma paste {X Z T : Type*} {i : X → T} {j : Z → T}
    (hi : Function.Injective i) (hj : Function.Injective j) (cov : range i ∪ range j = univ)
    (f : X → ℝ) (h : Z → ℝ) (agree : ∀ x y, i x = j y → f x = h y) :
    ∃ g : T → ℝ, g ∘ i = f ∧ g ∘ j = h := by
  have ex (t : T) : ∃ a, (∀ x, i x = t → a = f x) ∧ (∀ y, j y = t → a = h y) := by
    rcases (show t ∈ range i ∪ range j by rw [cov]; trivial) with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨f x,fun z hz => congrArg f (hi hz.symm),fun y hy => agree x y hy.symm⟩
    · exact ⟨h y,fun x hx => (agree x y hx).symm,fun z hz => congrArg h (hj hz.symm)⟩
  choose g hg using ex
  exact ⟨g,funext fun x => (hg _).1 x rfl,funext fun y => (hg _).2 y rfl⟩

private lemma finishStage {B : Set Y.X} {ks : List ℕ} {g : Y.X → ℝ}
    (compact : CompactSpace Y.X) (sub : B ⊆ boundary Y.smooth) (good : Good Y B ks g) :
    Stage Y B ks := by
  refine ⟨compact,sub,?_,g,good⟩
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x =>
    continuousAt_pi.mp (good.1.1 x).1 0
  have closed (t : ℝ) : IsClosed (level g t) := isClosed_eq cg continuous_const
  have h0 := closed 0
  have h1 := closed 1
  rw [good.2.2.1] at h0
  rw [good.2.2.2.1] at h1
  refine ⟨h0.preimage continuous_subtype_val,isClosed_compl_iff.mp ?_⟩
  convert h1.preimage (continuous_subtype_val (p := fun y => y ∈ boundary Y.smooth)) using 1
  ext x
  exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩

set_option maxHeartbeats 3000000 in
theorem join_conditional (normalize : EndContracts.normalizeType.{u})
    (tr : transferType.{u,v}) (ts : transferType.{u,u})
    (cr : critical_rescale_iffType.{u}) (ir : index_rescaleType.{u})
    (mr : morse_rescaleType.{u}) : JoinContracts.joinType.{u,v} := by
  intro d W Y L M C F D i j B ks k h joined stage face height
  obtain ⟨hi,hj,cov,meet,mi,mj,bd,U,r,hr,hw,e,he,minus,plus⟩ := joined
  obtain ⟨f,good,a,ha,_,left⟩ := normalize F U stage face
  obtain ⟨fm,fb,f0,f1,reg,c,mono,idx,crit⟩ := good
  obtain ⟨hm,hb,h0,h1,r0,r1,⟨b,hb',_,_,right,_⟩,q,_,iq,cq⟩ := height
  let y := q 0
  have uniq (z) : IsCritical C.W.smooth h z ↔ z = y := by
    rw [cq]
    exact ⟨by rintro ⟨t,rfl⟩; exact congrArg q (by apply Fin.ext; have ht : t.val < 1 := t.isLt; change t.val = 0; omega),fun hz => ⟨0,hz.symm⟩⟩
  have regular (t) (ht : IsRegularLevel C.W.smooth h t) (z) (ez : h z = t) :
      ¬ IsCritical C.W.smooth h z := by
    rintro ⟨c',f',hf'⟩
    obtain ⟨d',g',hg',nz⟩ := ht z ez
    exact nz (Hessian.change _ _ _ _ _ _ _ hf' hg').1.2
  have hy := (uniq y).mpr rfl
  have y0 : 0 < h y := lt_of_le_of_ne (hb y).1 fun eq => regular 0 r0 y eq.symm hy
  have y1 : h y < 1 := lt_of_le_of_ne (hb y).2 fun eq => regular 1 r1 y eq hy
  have bottom (x) : f x = 0 ↔ x ∈ B := Set.ext_iff.mp f0 x
  have top (x) : f x = 1 ↔ x ∈ range F.map := Set.ext_iff.mp (f1.trans face.symm) x
  have inc (z) : h z = 0 ↔ z ∈ range C.incoming.map := Set.ext_iff.mp h0 z
  have out (z) : h z = 1 ↔ z ∈ range C.outgoing.map := Set.ext_iff.mp h1 z
  obtain ⟨g,gi,gj⟩ := paste hi.injective hj.injective cov (rescale (1/2) 0 f)
    (rescale (1/2) (1/2) h) (by
      intro x z eq
      obtain ⟨w,rfl,rfl⟩ := (meet _ _).mp eq
      simp [rescale,(top _).mpr (mem_range_self w),(inc _).mpr (mem_range_self w)])
  have leq (x) : g (i x) = f x / 2 := by
    rw [show g (i x) = _ from congrFun gi x]; unfold rescale; ring
  have req (z) : g (j z) = (1+h z)/2 := by
    rw [show g (j z) = _ from congrFun gj z]; unfold rescale; ring
  have seam (w : L.X) :
      PartitionData.ScalarContDiffAt ⊤ Y.smooth.smoothStructure.val g (i (F.map w)) ∧
      ¬ IsCritical Y.smooth g (i (F.map w)) := by
    let p : L.X × Ioo (-r) r := (w,⟨0,neg_lt_zero.mpr hr,hr⟩)
    have ep : e p = i (F.map w) := (minus p le_rfl).trans (congrArg i (by
      simpa [p] using U.base w))
    rw [← ep]
    apply center hr he w p rfl
    have ct : Continuous (fun t : L.X × Ioo (-r) r => t.2.val) :=
      continuous_subtype_val.comp continuous_snd
    filter_upwards [ct.continuousAt.eventually
      (isOpen_Ioo.eventually_mem (show p.2.val ∈ Ioo (-a) b from
        ⟨neg_lt_zero.mpr ha,hb'⟩))] with t ht
    change t.2.val ∈ Ioo (-a) b at ht
    rcases le_total t.2.val 0 with l|l
    · rw [minus t l,leq,left _ (by dsimp; linarith [ht.1])]
      dsimp
      ring
    · rw [plus t l,req,right _ ht.2]
  have := stage.1
  have := C.compact
  have := Y.smooth.topologicalManifold.hausdorff
  have ci := isCompact_range hi.continuous
  have cj := isCompact_range hj.continuous
  have cover (t) : t ∈ range i ∨ t ∈ range j := by
    change t ∈ range i ∪ range j
    rw [cov]; trivial
  have lonly (x) : i x ∉ range j ↔ f x ≠ 1 := by
    rw [ne_eq,top]
    constructor
    · rintro n ⟨w,rfl⟩
      exact n ⟨_,((meet _ _).mpr ⟨w,rfl,rfl⟩).symm⟩
    · rintro n ⟨z,eq⟩
      obtain ⟨w,hw',_⟩ := (meet _ _).mp eq.symm
      exact n ⟨w,hw'⟩
  have ronly (z) : j z ∉ range i ↔ h z ≠ 0 := by
    rw [ne_eq,inc]
    constructor
    · rintro n ⟨w,rfl⟩
      exact n ⟨_,(meet _ _).mpr ⟨w,rfl,rfl⟩⟩
    · rintro n ⟨x,eq⟩
      obtain ⟨w,_,hw'⟩ := (meet _ _).mp eq
      exact n ⟨w,hw'⟩
  have ls (x : W.X) := scaledSide (x := x) (W := W) (Y := Y) tr ts cr ir mr hi cj.isClosed.isOpen_compl
    (fun t ht => (cover t).resolve_right ht)
    (fun x hx => mi x (mt (top x).mpr ((lonly x).mp hx))) gi fm
  have rs (x : C.W.X) := scaledSide (x := x) (W := C.W) (Y := Y) tr ts cr ir mr hj ci.isClosed.isOpen_compl
    (fun t ht => (cover t).resolve_left ht)
    (fun z hz => mj z (mt (inc z).mpr ((ronly z).mp hz))) gj hm
  have lc (t) : i (c t) ∉ range j := by
    apply (lonly _).mpr
    intro eq
    have bdy := (top _).mp eq
    rw [face] at bdy
    exact reg _ bdy.1 ((crit _).mpr (mem_range_self _))
  have ry := (ronly y).mpr y0.ne'
  have casesY (t) : (∃ x, i x = t ∧ i x ∉ range j) ∨
      (∃ z, j z = t ∧ j z ∉ range i) ∨ ∃ w, i (F.map w) = t := by
    by_cases m : t ∈ range i
    · obtain ⟨x,rfl⟩ := m
      by_cases n : i x ∈ range j
      · obtain ⟨z,hz⟩ := n
        obtain ⟨w,rfl,_⟩ := (meet _ _).mp hz.symm
        exact Or.inr (Or.inr ⟨w,rfl⟩)
      exact Or.inl ⟨x,rfl,n⟩
    obtain ⟨z,rfl⟩ := (cover t).resolve_left m
    exact Or.inr (Or.inl ⟨z,rfl,m⟩)
  have point (t) : PartitionData.ScalarContDiffAt ⊤ Y.smooth.smoothStructure.val g t ∧
      (IsCritical Y.smooth g t → IsNondegenerateCritical Y.smooth g t) := by
    rcases casesY t with ⟨x,rfl,hx⟩|⟨z,rfl,hz⟩|⟨w,rfl⟩
    · exact ⟨(ls x hx).1,(ls x hx).2.1⟩
    · exact ⟨(rs z hz).1,(rs z hz).2.1⟩
    exact ⟨(seam w).1,fun h' => ((seam w).2 h').elim⟩
  have allcrit (t) : IsCritical Y.smooth g t ↔ t ∈ range (i ∘ c) ∨ t = j y := by
    constructor
    · intro ht
      rcases casesY t with ⟨x,rfl,hx⟩|⟨z,rfl,hz⟩|⟨w,rfl⟩
      · obtain ⟨s,rfl⟩ := (crit x).mp ((ls x hx).2.2.1.mp ht)
        exact Or.inl (mem_range_self s)
      · exact Or.inr (congrArg j ((uniq z).mp ((rs z hz).2.2.1.mp ht)))
      exact ((seam w).2 ht).elim
    rintro (⟨s,rfl⟩|rfl)
    · exact (ls _ (lc s)).2.2.1.mpr ((crit _).mpr (mem_range_self _))
    exact (rs _ ry).2.2.1.mpr hy
  have zero : level g 0 = i '' B := by
    ext t
    change g t = 0 ↔ _
    constructor
    · intro ht
      rcases cover t with ⟨x,rfl⟩|⟨z,rfl⟩
      · exact ⟨x,(bottom x).mp (by linarith [leq x]),rfl⟩
      linarith [req z,(hb z).1]
    rintro ⟨x,hx,rfl⟩
    rw [leq,(bottom x).mpr hx,zero_div]
  have one : level g 1 = j '' range C.outgoing.map := by
    ext t
    change g t = 1 ↔ _
    constructor
    · intro ht
      rcases cover t with ⟨x,rfl⟩|⟨z,rfl⟩
      · linarith [leq x,(fb x).2]
      exact ⟨z,(out z).mp (by linarith [req z]),rfl⟩
    rintro ⟨z,hz,rfl⟩
    rw [req,(out z).mpr hz]; norm_num
  have split : boundary Y.smooth = i '' B ∪ level g 1 := by
    rw [bd,one,face,sdiff_sdiff_cancel_left stage.2.1]
  apply finishStage (g := g)
  · exact isCompact_univ_iff.mp (cov ▸ ci.union cj)
  · rw [split]; exact subset_union_left
  refine ⟨⟨fun t => (point t).1,fun t => (point t).2⟩,?_,zero,?_,?_,?_⟩
  · intro t
    rcases cover t with ⟨x,rfl⟩|⟨z,rfl⟩
    · rw [leq]; constructor <;> linarith [(fb x).1,(fb x).2]
    rw [req]; constructor <;> linarith [(hb z).1,(hb z).2]
  · rw [split,← zero]
    ext t
    change g t = 1 ↔ (g t = 0 ∨ g t = 1) ∧ ¬g t = 0
    constructor
    · exact fun h' => ⟨Or.inr h',by linarith⟩
    exact fun h' => h'.1.resolve_left h'.2
  · rw [split,one]
    rintro _ (⟨x,hx,rfl⟩|⟨z,hz,rfl⟩)
    · have nx := (lonly x).mpr (by linarith [(bottom x).mpr hx])
      exact fun ct => reg x (stage.2.1 hx) ((ls _ nx).2.2.1.mp ct)
    have nz := (ronly z).mpr (by linarith [(out z).mpr hz])
    exact fun ct => regular 1 r1 z ((out z).mpr hz) ((rs _ nz).2.2.1.mp ct)
  · refine appendPoint (i ∘ c) (j y) ?_ ?_ (fun t => (ls _ (lc t)).2.2.2 _ (idx t))
      ((rs _ ry).2.2.2 _ (iq 0)) allcrit
    · intro s t st
      change g (i (c s)) < g (i (c t))
      rw [leq,leq]
      exact div_lt_div_of_pos_right (mono st) (by norm_num)
    intro t
    change g (i (c t)) < g (j y)
    linarith [leq (c t),req y,(fb (c t)).2]

end JointTopology.TraceMorse

universe v8_closure_7a4da5e5cfd551d1_u0 v8_closure_7a4da5e5cfd551d1_u1
def _root_.«JointTopology».«TraceMorse».«JoinData».«Joined» : _root_.«JointTopology».«TraceMorse».«JoinContracts».«JoinedType».{v8_closure_7a4da5e5cfd551d1_u0, v8_closure_7a4da5e5cfd551d1_u1} :=
  @_root_.«JointTopology».«TraceMorse».«Joined_conditional».{v8_closure_7a4da5e5cfd551d1_u0, v8_closure_7a4da5e5cfd551d1_u1}
theorem _root_.«JointTopology».«TraceMorse».«join» : _root_.«JointTopology».«TraceMorse».«JoinContracts».«joinType».{v8_closure_7a4da5e5cfd551d1_u0, v8_closure_7a4da5e5cfd551d1_u1} :=
  @_root_.«JointTopology».«TraceMorse».«join_conditional».{v8_closure_7a4da5e5cfd551d1_u0, v8_closure_7a4da5e5cfd551d1_u1} (@_root_.«JointTopology».«TraceMorse».«normalize».{v8_closure_7a4da5e5cfd551d1_u0}) (@_root_.«JointTopology».«TraceMorse».«transfer».{v8_closure_7a4da5e5cfd551d1_u0, v8_closure_7a4da5e5cfd551d1_u1}) (@_root_.«JointTopology».«TraceMorse».«transfer».{v8_closure_7a4da5e5cfd551d1_u0, v8_closure_7a4da5e5cfd551d1_u0}) (@_root_.«JointTopology».«TraceMorse».«critical_rescale_iff».{v8_closure_7a4da5e5cfd551d1_u0}) (@_root_.«JointTopology».«TraceMorse».«index_rescale».{v8_closure_7a4da5e5cfd551d1_u0}) (@_root_.«JointTopology».«TraceMorse».«morse_rescale».{v8_closure_7a4da5e5cfd551d1_u0})
