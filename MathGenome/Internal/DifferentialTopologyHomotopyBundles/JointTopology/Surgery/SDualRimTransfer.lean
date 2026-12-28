import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRimTransfer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualSharpCollars

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimSmoothing
noncomputable section
namespace JointTopology.RelativeTrace.Graph.Strip
open HandleData SurgeryData Topology Set Filter SmoothManifolds SmoothManifolds.ModelData
open Sharp.Corner Surgery.Radial
open scoped ContDiff
universe u
set_option maxHeartbeats 800000

/-- Pull back a partial chart preserving the range of an embedding. -/
private theorem pullChart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] {i : X → Y} (hi : IsEmbedding i) (j : OpenPartialHomeomorph Y Y)
    (im : j.IsImage (range i) (range i)) :
    ∃ l : OpenPartialHomeomorph X X, l.source = i ⁻¹' j.source ∧
      ∀ x, i x ∈ j.source → i (l x) = j (i x) := by
  let a := Function.invFun i ∘ j ∘ i
  let b := Function.invFun i ∘ j.symm ∘ i
  have ha : ∀ x, i x ∈ j.source → i (a x) = j (i x) :=
    fun x hx => Function.invFun_eq ((im hx).mpr (mem_range_self x))
  have hb : ∀ x, i x ∈ j.target → i (b x) = j.symm (i x) :=
    fun x hx => Function.invFun_eq ((im.symm hx).mpr (mem_range_self x))
  have ma : MapsTo a (i ⁻¹' j.source) (i ⁻¹' j.target) :=
    fun x hx => show i (a x) ∈ j.target from (ha x hx).symm ▸ j.map_source hx
  have mb : MapsTo b (i ⁻¹' j.target) (i ⁻¹' j.source) :=
    fun x hx => show i (b x) ∈ j.source from (hb x hx).symm ▸ j.map_target hx
  refine ⟨{ toFun := a, invFun := b, source := i ⁻¹' j.source, target := i ⁻¹' j.target
            map_source' := ma, map_target' := mb
            left_inv' := ?_, right_inv' := ?_
            open_source := j.open_source.preimage hi.continuous
            open_target := j.open_target.preimage hi.continuous
            continuousOn_toFun := ?_, continuousOn_invFun := ?_ }, rfl, ha⟩
  · intro x hx
    apply hi.injective
    rw [hb _ (ma hx),ha _ hx,j.left_inv hx]
  · intro x hx
    apply hi.injective
    rw [ha _ (mb hx),hb _ hx,j.right_inv hx]
  · exact hi.continuousOn_iff.mpr ((j.continuousOn.comp hi.continuous.continuousOn
      (fun _ h => h)).congr ha)
  · exact hi.continuousOn_iff.mpr ((j.symm.continuousOn.comp hi.continuous.continuousOn
      (fun _ h => h)).congr hb)

variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {R : Replacement a M}
  {f : ℝ → M.X → M.X} {t : ℝ} {p : Edge k q R.width}

private theorem packedEmbedding {r : ℝ} :
    IsEmbedding (fun w : ℝ × Edge k q r => pack w.1 w.2) := by
  have e : IsEmbedding (fun z : Rim k q => (z.1.val,z.2.val)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  exact ((IsEmbedding.id.prodMap e).prodMap IsEmbedding.subtypeVal).comp
    (Homeomorph.prodAssoc ℝ (Rim k q) (Ioo (-r) r)).symm.isEmbedding

private theorem modelChart (h : Model R f t p) :
    ∃ J : OpenPartialHomeomorph (ℝ × M.X) (ℝ × M.X), (t,R.seam p) ∈ J.source ∧
      ∀ᶠ y in 𝓝 (t,R.seam p), (y.1,f y.1 y.2) = J y := by
  obtain ⟨j,hj,_,_,im,eq⟩ := h
  let : Nonempty (ℝ × Edge k q R.width) := ⟨(t,p)⟩
  obtain ⟨l,hl,el⟩ := pullChart packedEmbedding j im
  let i := Prod.map (id : ℝ → ℝ) R.seam
  have hi : IsOpenEmbedding i := IsOpenEmbedding.id.prodMap R.product.1
  let e := hi.toOpenPartialHomeomorph i
  have ei (w) : e.symm (i w) = w := hi.toOpenPartialHomeomorph_left_inv i
  refine ⟨e.symm.trans (l.trans e),?_,?_⟩
  · change i (t,p) ∈ _
    refine ⟨e.map_source (show (t,p) ∈ e.source from mem_univ _),?_⟩
    change e.symm (i (t,p)) ∈ (l.trans e).source
    rw [ei]
    refine ⟨?_,mem_univ _⟩
    change (t,p) ∈ l.source
    rw [hl]
    exact hj
  · rw [show (t,R.seam p) = i (t,p) from rfl, ← hi.map_nhds_eq, eventually_map]
    filter_upwards [eq,packedEmbedding.continuous.continuousAt.eventually
      (j.open_source.eventually_mem hj)] with w hw hs
    obtain ⟨y,ey,ef⟩ := hw
    have ew : l w = (w.1,y) := packedEmbedding.injective ((el w hs).trans ey)
    change (w.1,f w.1 (R.seam w.2)) = i (l (e.symm (i w)))
    rw [ei,ew,ef]
    rfl

private theorem packPlots {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s}
    {τ : s → ℝ} (ht : ambient id s τ x) (v : s → Edge k q R.width) :
    charts M.smooth s (R.seam ∘ v) x ↔ ambient id s (fun y => pack (τ y) (v y)) x := by
  refine (R.product.2 _ _ _ v x rfl).symm.trans ?_
  constructor
  · intro h
    exact ambient_pair (ambient_pair ht (ambient_pair
      (ambient_comp h isOpen_univ (mem_univ _) contDiffOn_fst)
      (ambient_comp h isOpen_univ (mem_univ _) contDiffOn_snd.fst)))
      (ambient_comp h isOpen_univ (mem_univ _) contDiffOn_snd.snd)
  · intro h
    exact ambient_pair (ambient_comp h isOpen_univ (mem_univ _) contDiffOn_fst.snd.fst)
      (ambient_pair (ambient_comp h isOpen_univ (mem_univ _) contDiffOn_fst.snd.snd)
        (ambient_comp h isOpen_univ (mem_univ _) contDiffOn_snd))

private theorem chartsGerm {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s}
    {v w : s → M.X} (h : v =ᶠ[𝓝 x] w) :
    charts M.smooth s v x ↔ charts M.smooth s w x :=
  ⟨fun hv => localCharts M.toBody hv h, fun hw => localCharts M.toBody hw h.symm⟩

theorem Model.localTrack (h : Model R f t p) : LocalTrack M f (t,R.seam p) := by
  refine ⟨modelChart h,?_⟩
  intro m s τ v x hx ht cv
  obtain ⟨et,ev⟩ := Prod.mk.inj hx
  subst t
  obtain ⟨j,hj,dj,di,_,eq⟩ := h
  let : Nonempty (Edge k q R.width) := ⟨p⟩
  let e := R.product.1.toOpenPartialHomeomorph R.seam
  let b := e.symm ∘ v
  have hb : b x = p := by
    unfold b
    rw [Function.comp_apply,ev]
    exact R.product.1.toOpenPartialHomeomorph_left_inv _
  have hv : v x ∈ e.target := ev.symm ▸ e.map_source (show p ∈ e.source from mem_univ _)
  have cb : ContinuousAt b x := (e.symm.continuousAt hv).comp cv
  have eb : v =ᶠ[𝓝 x] R.seam ∘ b := by
    filter_upwards [cv.eventually (e.open_target.eventually_mem hv)] with z hz
    exact (e.right_inv hz).symm
  have c : ContinuousAt (fun z => (τ z,b z)) x := (ambient_cont IsEmbedding.id ht).prodMk cb
  have tend := c.tendsto
  change Tendsto _ _ (𝓝 (τ x,b x)) at tend
  rw [hb] at tend
  let w := fun z => e.symm (f (τ z) (v z))
  have both : ∀ᶠ z in 𝓝 x, pack (τ z) (w z) = j (pack (τ z) (b z)) ∧
      f (τ z) (v z) = R.seam (w z) := by
    filter_upwards [eb,tend.eventually eq] with z ez hz
    obtain ⟨y,ey,fy⟩ := hz
    have ef : f (τ z) (v z) = R.seam y := (congrArg (f (τ z)) ez).trans fy
    have ew : w z = y := (congrArg e.symm ef).trans
      (R.product.1.toOpenPartialHomeomorph_left_inv _)
    rw [ew]
    exact ⟨ey.symm,ef⟩
  have src : pack (τ x) (b x) ∈ j.source := by rw [hb]; exact hj
  have ec : (fun z => pack (τ z) (w z)) =ᶠ[𝓝 x] j ∘ (fun z => pack (τ z) (b z)) :=
    both.mono fun _ h => h.1
  exact (chartsGerm (M := M) eb).trans ((packPlots ht b).trans
    ((ambient_chart dj di src (packedEmbedding.continuous.continuousAt.comp c) ec).trans
      ((packPlots ht w).symm.trans (chartsGerm (M := M)
        (show (fun z => f (τ z) (v z)) =ᶠ[𝓝 x] R.seam ∘ w from
          both.mono fun _ h => h.2)).symm)))

private theorem constantTrack {z : M.X} (g : M.X ≃ₜ M.X)
    (hg : ∀ x, matchesAt (charts M.smooth) (charts M.smooth) g x)
    (eq : ∀ᶠ r in 𝓝 t, ∀ y, f r y = g y) : LocalTrack M f (t,z) := by
  refine ⟨⟨((Homeomorph.refl ℝ).prodCongr g).toOpenPartialHomeomorph,trivial,?_⟩,?_⟩
  · filter_upwards [continuousAt_fst.eventually eq] with w hw
    exact Prod.ext rfl (hw w.2)
  · intro m s τ v x hx ht _
    have ct := (ambient_cont IsEmbedding.id ht).tendsto
    rw [(Prod.mk.inj hx).1] at ct
    apply (hg _ m s v x rfl).trans
    apply chartsGerm (M := M)
    filter_upwards [ct.eventually eq] with y hy
    exact (hy (v y)).symm

theorem transfer_motion_conditional (smooth : smoothOfStripType.{u}) :
    transferMotionType.{u} := by
  intro d k q L M a R B hf ρ f hp hr start finish outside inside
  refine smooth B ρ hp hr f (start 0 le_rfl) (finish 1 le_rfl) ?_ outside
  intro t p h
  rcases lt_or_ge t 0 with ht|ht
  · apply constantTrack (Homeomorph.refl _) (fun _ _ _ _ _ _ => Iff.rfl)
    filter_upwards [gt_mem_nhds ht] with r hr'
    exact start r (le_of_lt hr')
  rcases le_or_gt t 1 with h1|h1
  · exact (inside t ⟨ht,h1⟩ p h).localTrack
  apply constantTrack (B.path 1) hf
  filter_upwards [lt_mem_nhds h1] with r hr'
  exact finish r (le_of_lt hr')

theorem transfer_motion : transferMotionType.{u} :=
  transfer_motion_conditional.{u} (@smooth_of_strip.{u})

end JointTopology.RelativeTrace.Graph.Strip
