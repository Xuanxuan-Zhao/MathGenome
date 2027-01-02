import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ExteriorRank
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleAttachment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace IndexGeometry.TOP08.ExteriorRank
open JointTopology HandleData SurgeryData Topology Filter Set
open JointTopology.Surgery.Radial SmoothManifolds
open scoped ContDiff

def LocalMatch {n : ℕ} (W Y : Body.{0} n) (g : W.X → Y.X) (z : W.X) : Prop :=
  ∀ m (s : Set (SmoothManifolds.ModelData.Euclidean m)) (p : s → W.X) (x : s), p x = z →
    ContinuousAt p x → (charts W.smooth s p x ↔ charts Y.smooth s (g ∘ p) x)

section Rank
variable {n : ℕ} {X : Type} [TopologicalSpace X] {a : ModelKind}
    {c : ModelData.ModelChart n a X} {x : X}

theorem derivativeAtEdge (m : x ∈ c.source) {U : Set X} (o : IsOpen U)
    (freq : ∃ᶠ y in 𝓝 x, y ∈ U) {H : Euclidean n → Euclidean n}
    {V : Set (Euclidean n)} (ov : IsOpen V) (hv : (c x).val ∈ V)
    (dH : ContDiffOn ℝ ∞ H V)
    (e : ∀ᶠ y in 𝓝 x, y ∈ U → H (c y).val = (c y).val) :
    fderiv ℝ H (c x).val = ContinuousLinearMap.id ℝ (Euclidean n) := by
  let j := fun y => (c y).val
  have cj : ContinuousAt j x := continuous_subtype_val.continuousAt.comp (c.continuousAt m)
  have ct : ContinuousAt (fun y => fderiv ℝ H (j y)) x :=
    ((dH.continuousOn_fderiv_of_isOpen ov (by simp)).continuousAt (ov.mem_nhds hv)).comp (f := j) cj
  obtain ⟨W,hw,ow,mw⟩ := mem_nhds_iff.mp e
  by_contra bad
  obtain ⟨y,hy,ne,my,vy,wy⟩ := (freq.and_eventually
    ((ct.eventually (isOpen_ne_fun continuous_id
      (continuous_const (y := ContinuousLinearMap.id ℝ (Euclidean n))) |>.eventually_mem bad)).and
    ((c.open_source.eventually_mem m).and
      ((cj.eventually (ov.eventually_mem hv)).and (ow.eventually_mem mw))))).exists
  let S := c.target ∩ c.symm ⁻¹' (W ∩ U)
  have os : IsOpen S := c.continuousOn_symm.isOpen_inter_preimage c.open_target (ow.inter o)
  have ms : c y ∈ S := ⟨c.map_source my,by simpa only [mem_preimage,c.left_inv my] using
    (show y ∈ W ∩ U from ⟨wy,hy⟩)⟩
  have eq : EqOn H id (Subtype.val '' S) := by
    rintro _ ⟨z,hz,rfl⟩
    have a : H (c (c.symm z)).val = (c (c.symm z)).val := hw hz.2.1 hz.2.2
    rwa [c.right_inv hz.1] at a
  have mm : j y ∈ Subtype.val '' S := ⟨c y,ms,rfl⟩
  exact ne ((uniqueDiffOn_modelDomain os _ mm).eq
    (((dH.differentiableOn (by simp)).differentiableAt (ov.mem_nhds vy)).hasFDerivAt.hasFDerivWithinAt)
    ((hasFDerivAt_id _).hasFDerivWithinAt.congr eq (eq mm)))

end Rank

section Charts
variable {n : ℕ} {W Y : Body.{0} n}
    {c : ModelChart n W.kind W.X} {l : ModelChart n Y.kind Y.X}
    {x : W.X} {g : W.X → Y.X}

def Push (W Y : Body.{0} n) (g : W.X → Y.X) (S : Set W.X) (x : W.X) : Prop :=
  ∀ m (s : Set (Euclidean m)) (p : s → W.X) (t : s),
    p t = x → (∀ z, p z ∈ S) → charts W.smooth s p t → charts Y.smooth s (g ∘ p) t

theorem chartRep (hc : c ∈ W.smooth.smoothStructure.val) (hl : l ∈ Y.smooth.smoothStructure.val)
    (mx : x ∈ c.source) (mg : g x ∈ l.source) {S : Set W.X} (m : x ∈ S)
    (push : Push W Y g S x) :
    ∃ (U : Set (Euclidean n)) (H : Euclidean n → Euclidean n),
      IsOpen U ∧ (c x).val ∈ U ∧ ContDiffOn ℝ ∞ H U ∧
        ∀ᶠ z in 𝓝 x, z ∈ S → H (c z).val = (l (g z)).val := by
  let T := {z : Euclidean n | ∃ h : z ∈ modelSet n W.kind, c.symm ⟨z,h⟩ ∈ S}
  let i : T → ModelSpace n W.kind := fun z => ⟨z.val,z.property.choose⟩
  let p := c.symm ∘ i
  let t : T := ⟨(c x).val,(c x).property,by change c.symm (c x) ∈ S; rwa [c.left_inv mx]⟩
  have pt : p t = x := c.left_inv mx
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have h : charts W.smooth T p t := by
    apply (DGlue.testChart W.smooth hc _ p t (pt.symm ▸ mx)).mpr
    refine ⟨(c.symm.continuousAt (show i t ∈ c.target from c.map_source mx)).comp (f := i) (ci.continuousAt (x := t)),
      univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,?_⟩
    filter_upwards [ci.continuousAt (x := t) |>.eventually
      (c.open_target.eventually_mem (c.map_source mx))] with z hz
    exact congrArg Subtype.val (c.right_inv hz).symm
  have gp := push n T p t pt (fun z => z.property.choose_spec) h
  obtain ⟨U,o,mu,H,dH,e⟩ := gp.2 l hl (by rw [Function.comp_apply,pt]; exact mg)
  rw [Filter.EventuallyEq,Filter.Eventually,nhds_subtype_eq_comap] at e
  obtain ⟨V,mv,sub⟩ := Filter.mem_comap.mp e
  refine ⟨U,H,o,mu,dH,?_⟩
  have cc := continuous_subtype_val.continuousAt.comp (c.continuousAt mx)
  filter_upwards [cc.eventually mv,c.open_source.eventually_mem mx] with y hy my
  intro ys
  let z : T := ⟨(c y).val,(c y).property,by change c.symm (c y) ∈ S; rwa [c.left_inv my]⟩
  have a : H (c y).val = (l (g (p z))).val := sub (a := z) hy
  rwa [show p z = y from c.left_inv my] at a

open SmoothHandle.Gluing in
theorem localIFT (hc : c ∈ W.smooth.smoothStructure.val) (hl : l ∈ Y.smooth.smoothStructure.val)
    (mx : x ∈ c.source) (mg : g x ∈ l.source)
    (cont : ∀ᶠ z in 𝓝 x, ContinuousAt g z)
    (j : OpenPartialHomeomorph (Euclidean n) (Euclidean n))
    (m : (c x).val ∈ j.source) (dj : ContDiffOn ℝ ∞ j j.source)
    (di : ContDiffOn ℝ ∞ j.symm j.target)
    (e : ∀ᶠ z in 𝓝 x, j (c z).val = (l (g z)).val) :
    (∃ U ∈ 𝓝 x, InjOn g U) ∧ ∀ᶠ z in 𝓝 x, LocalMatch W Y g z := by
  have cj := continuous_subtype_val.continuousAt.comp (c.continuousAt mx)
  obtain ⟨U,sub,o,hx⟩ := mem_nhds_iff.mp (e.and ((c.open_source.eventually_mem mx).and
    ((cont.self_of_nhds.eventually (l.open_source.eventually_mem mg)).and
      (cj.eventually (j.open_source.eventually_mem m)))))
  constructor
  · refine ⟨U,o.mem_nhds hx,fun p hp q hq eq => c.injOn (sub hp).2.1 (sub hq).2.1
      (Subtype.ext (j.injOn (sub hp).2.2.2 (sub hq).2.2.2 ?_))⟩
    exact (sub hp).1.trans ((congrArg (fun t => (l t).val) eq).trans (sub hq).1.symm)
  filter_upwards [cont,o.eventually_mem hx] with z cz hz
  rintro k s p t rfl cp
  refine (DGlue.testChart W.smooth hc s p t (sub hz).2.1).trans (Iff.trans ?_
    (DGlue.testChart Y.smooth hl s (g ∘ p) t (sub hz).2.2.1).symm)
  refine and_congr (iff_of_true cp (cz.comp cp)) ?_
  constructor
  · intro h
    apply transfer h j.open_source (sub hz).2.2.2 dj
    exact (cp.eventually (o.eventually_mem hz)).mono fun y hy => (sub hy).1
  · intro h
    have mt : (l (g (p t))).val ∈ j.target := (sub hz).1 ▸ j.map_source (sub hz).2.2.2
    apply transfer h j.open_target mt di
    filter_upwards [cp.eventually (o.eventually_mem hz)] with y hy
    exact (congrArg j.symm (sub hy).1.symm).trans (j.left_inv (sub hy).2.2.2)

theorem regularOfPartialInverse (cont : ∀ᶠ z in 𝓝 x, ContinuousAt g z)
    (push : Push W Y g univ x)
    {h : Y.X → W.X} {S : Set Y.X} (mx : g x ∈ S) (back : Push Y W h S (g x))
    (eq : h (g x) = x) {U : Set W.X} (o : IsOpen U)
    (freq : ∃ᶠ z in 𝓝 x, z ∈ U)
    (left : ∀ z ∈ U, g z ∈ S ∧ h (g z) = z) :
    (∃ V ∈ 𝓝 x, InjOn g V) ∧ ∀ᶠ z in 𝓝 x, LocalMatch W Y g z := by
  obtain ⟨c,hc,mc⟩ := W.smooth.smoothStructure.property.1.1 x
  obtain ⟨l,hl,ml⟩ := Y.smooth.smoothStructure.property.1.1 (g x)
  obtain ⟨V,H,ov,mv,dH,e⟩ := chartRep (W := W) (Y := Y) hc hl mc ml (mem_univ _) push
  obtain ⟨O,K,oo,mo,dK,a⟩ := chartRep (W := Y) (Y := W) hl hc ml
    (show h (g x) ∈ c.source by rwa [eq]) mx back
  have e' := e.mono fun z hz => hz (mem_univ _)
  let T := V ∩ H ⁻¹' O
  have ot : IsOpen T := dH.continuousOn.isOpen_inter_preimage ov oo
  have mo' : H (c x).val ∈ O := e'.self_of_nhds.symm ▸ mo
  have mt : (c x).val ∈ T := ⟨mv,mo'⟩
  have d : ContDiffOn ℝ ∞ (K ∘ H) T :=
    dK.comp (dH.mono inter_subset_left) (fun _ h => h.2)
  have ed := derivativeAtEdge mc o freq ot mt d (by
    filter_upwards [e',cont.self_of_nhds.eventually a] with z hz az
    intro u
    rw [Function.comp_apply,hz,az (left z u).1,(left z u).2])
  rw [fderiv_comp _ (dK.differentiableOn (by simp) |>.differentiableAt (oo.mem_nhds mo'))
    (dH.differentiableOn (by simp) |>.differentiableAt (ov.mem_nhds mv))] at ed
  have inj : Function.Injective (fderiv ℝ H (c x).val) := by
    intro u v he
    have e := congrArg (fderiv ℝ K (H (c x).val)) he
    simpa only [← ContinuousLinearMap.comp_apply,ed,ContinuousLinearMap.id_apply] using e
  obtain ⟨j,m,ej,dj⟩ := smoothInverse ov dH mv inj
  let J := j.restrOpen V ov
  apply localIFT (W := W) (Y := Y) hc hl mc ml cont J ⟨m,mv⟩ _ (dj.mono fun _ h => h.1)
  · change ∀ᶠ z in 𝓝 x, j (c z).val = _
    rw [ej]
    exact e'
  · change ContDiffOn ℝ ∞ j _
    rw [ej]
    exact dH.mono fun _ h => h.2

end Charts

variable {d k q : ℕ} {A B N : HandleData.Closed.{0} d}
    {D : Cobordism A N} {E : Cobordism A B} {y : Framing A k q} {b : ℝ}

theorem centerRep (G : QuadraticData.Gluing y b D) {x : D.W.X}
    (hx : x ∈ range G.inside ∩ range G.outside) :
    ∃ p, G.seam p = x ∧ p.2.2.val = 0 := by
  obtain ⟨⟨z,rfl⟩,⟨t,ht⟩⟩ := hx
  obtain ⟨u,hu,_⟩ := (G.meet z t).mp ht.symm
  let p : QuadraticData.Side k q G.width :=
    (u,t.2,⟨0,neg_lt_zero.mpr G.small.1,G.small.1⟩)
  obtain ⟨w,e,hw⟩ := G.minus p le_rfl
  have h : w = z := by
    apply Subtype.ext
    rw [hw,hu]
    simp [p]
  exact ⟨p,e.symm.trans (congrArg G.inside h),rfl⟩

/-- Positive signed parameters give an open part of the exterior accumulating
at the full rim, even at the two end levels. -/
theorem frequentExterior (G : QuadraticData.Gluing y b D) {x : D.W.X}
    (hx : x ∈ range G.inside ∩ range G.outside) :
    ∃ᶠ z in 𝓝 x, z ∈ interior (range G.outside) := by
  obtain ⟨p,rfl,hp⟩ := centerRep G hx
  let T := {z : QuadraticData.Side k q G.width | 0 < z.2.2.val}
  have ot : IsOpen T := isOpen_lt continuous_const (by fun_prop)
  have sub : G.seam '' T ⊆ interior (range G.outside) := by
    apply interior_maximal _ (G.smooth.1.isOpenMap T ot)
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,(G.plus z (le_of_lt hz)).symm⟩
  let j : Ioo (-G.width) G.width → D.W.X := fun t => G.seam (p.1,p.2.1,t)
  have cj : Continuous j := G.smooth.1.continuous.comp (by fun_prop)
  apply frequently_iff.mpr
  intro U hU
  have h : j ⁻¹' U ∈ 𝓝 p.2.2 := cj.continuousAt.preimage_mem_nhds hU
  rw [nhds_subtype_eq_comap] at h
  obtain ⟨V,hV,inc⟩ := Filter.mem_comap.mp h
  rw [hp] at hV
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ V := hV
  obtain ⟨t,ht,hv,hw⟩ := (pos.and ((near.and (eventually_lt_nhds G.small.1)).filter_mono
    nhdsWithin_le_nhds)).exists
  let w : Ioo (-G.width) G.width := ⟨t,lt_trans (neg_lt_zero.mpr G.small.1) ht,hw⟩
  exact ⟨j w,inc (a := w) hv,sub ⟨(p.1,p.2.1,w),ht,rfl⟩⟩

theorem regular : ExteriorRankSpec.regular := by
  intro d k q A B N D E y b G f outer g agree x hx cont push
  have inv : ∀ z ∈ range G.outside, g (f z) = z := by
    rintro _ ⟨u,rfl⟩
    exact agree u
  have e := inv x hx.2
  have back : Push D.W E.W f (range G.outside) (g (f x)) := by
    intro m s p t _ lift plot
    choose u hu using lift
    have eq : G.outside ∘ u = p := funext hu
    rw [← eq] at plot ⊢
    exact (outer _ m s u t rfl).mp ((G.outerSmooth _ m s u t rfl).mpr plot)
  refine regularOfPartialInverse (W := E.W) (Y := D.W) cont
    (fun m s p t pt _ => push m s p t pt) (by rw [e]; exact hx.2) back
    (congrArg f e) (f.isOpenMap (interior (range G.outside)) isOpen_interior) ?_ ?_
  · apply frequently_iff.mpr
    intro V hV
    obtain ⟨z,hz,mz⟩ := frequently_iff.mp (frequentExterior G hx)
      (f.continuous.continuousAt.preimage_mem_nhds hV)
    exact ⟨f z,hz,z,mz,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    have m := interior_subset hz
    rw [inv z m]
    exact ⟨m,rfl⟩

end IndexGeometry.TOP08.ExteriorRank
