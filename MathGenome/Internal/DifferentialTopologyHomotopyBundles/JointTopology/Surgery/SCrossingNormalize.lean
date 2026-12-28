import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCrossingNormalize
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCrossingChart

noncomputable section
namespace JointTopology.Surgery.Normalize
open Crossing HandleData SurgeryData AttachTransport Topology Filter Set Metric CrossingProof
open scoped ContDiff
universe u
set_option maxHeartbeats 900000
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k (q+1)}
attribute [local instance] Radial.sphereCompact Radial.ballCompact

lemma frame_ext {F N : Framing M k q} (h : F.a = N.a) : F = N := by
  cases F; cases N; cases h; rfl

/-- Move the entire inserted face, then extend its isotopy to the level. -/
lemma ambientMotion (B : Replacement a M) (m : Motion q k) :
    ∃ H, IsAmbientIsotopy M.smooth H ∧
      ∀ t p, H (t,B.insert p) = B.insert (m.foot t p) := by
  let A : unitInterval → Framing M (q+1) k := fun t =>
    { dim := by have := a.dim; omega
      a := B.insert ∘ m.foot t
      emb := B.inserted.comp (m.foot t).isEmbedding
      smooth := Remark.Preserves.comp B.insertSmooth (m.footSmooth t) }
  have hA : Isotopy A := by
    intro n s f x h
    have hg : Germ x (fun y => ((f y).1.val,(f y).2.1.val,(f y).2.2.val)) := h
    have hc : ContinuousAt (fun y => (f y).2.1) x :=
      IsInducing.subtypeVal.continuousAt_iff.mpr hg.snd.fst.cont
    exact (B.insertSmooth _ n s (fun y => m.foot (f y).1 (f y).2) x rfl).mp
      (((m.actGerm (u := fun y => (f y).1) (v := fun y => (f y).2.2) hg.fst
        hg.snd.snd hc).mp hg.snd.fst).pair hg.snd.snd)
  obtain ⟨H,_,hH,_,_,_,he⟩ := extendAttachment A hA univ isOpen_univ (fun _ _ => mem_univ _)
  refine ⟨H,hH,fun t p => ?_⟩
  have h : m.foot 0 p = p := Prod.ext (m.actZero _ _) rfl
  exact (congrArg (fun z => H (t,B.insert z)) h.symm).trans (he t p)

lemma transport (F : Framing M (k+1) q) {r : ℝ} (hr : RadialPath F (fun _ => r))
    {H} (hH : IsAmbientIsotopy M.smooth H) (R : Change (k+1) q)
    (hR : ∀ p, (R.foot p).2 = p.2) :
    ∃ N : Framing M (k+1) q, (∀ p, N.a p = H (1,F.a ((R.foot p).1,disk (r • p.2.val)))) ∧
      SameTrace F N := by
  obtain ⟨A,hA,h0,he⟩ := hr
  let C : unitInterval → Framing M (k+1) q := fun t => by
    have hf := (hH.2.1 t).1
    let g := (hH.2.1 t).2.choose
    have hg := (hH.2.1 t).2.choose_spec.1
    have hl := (hH.2.1 t).2.choose_spec.2.1
    have hg' := (hH.2.1 t).2.choose_spec.2.2
    let e : M.X ≃ₜ M.X :=
      { toFun := fun x => H (t,x)
        invFun := g
        left_inv := hl
        right_inv := hg'
        continuous_toFun := continuous_iff_continuousAt.mpr fun x => (hf x).1
        continuous_invFun := continuous_iff_continuousAt.mpr fun x => (hg x).1 }
    exact { dim := F.dim
            a := e ∘ (A t).a
            emb := e.isEmbedding.comp (A t).emb
            smooth := by
              intro z n s f x _
              refine ((A t).smooth _ n s f x rfl).trans ?_
              constructor
              · exact fun h => Track.pushChart hf h
              · intro hp
                exact CollarComparison.charts_congr (Track.pushChart hg hp)
                  (Eventually.of_forall (fun y => hl ((A t).a (f y)))) }
  have eq (t p) : (C t).a p = H (t,(A t).a p) := rfl
  have hC : Isotopy C := by
    intro n s f x h
    have hg : Germ x (fun y => ((f y).1.val,(f y).2.1.val,(f y).2.2.val)) := h
    have hp := hA n s f x h
    simp only [eq]
    exact (CollarLift.variableTime hH (τ := fun y => (f y).1) hg.fst hp.1).mp hp
  have hCF : C 0 = F := frame_ext (funext fun p => by rw [eq,h0,hH.2.2])
  let N : Framing M (k+1) q :=
    { dim := F.dim
      a := (C 1).a ∘ R.foot
      emb := (C 1).emb.comp R.foot.isEmbedding
      smooth := Remark.Preserves.comp (C 1).smooth R.footSmooth }
  refine ⟨N,fun p => ?_,?_⟩
  · obtain ⟨y,hy,hp⟩ := he 1 (R.foot p)
    simp only [show (1 : unitInterval).val = (1 : ℝ) from rfl,sub_self,one_mul,zero_add,hR] at hy
    have hd : disk (r • p.2.val) = y := by
      rw [← hy,disk,dite_eq_left y.property]
    change (C 1).a (R.foot p) = _
    rw [eq,hp,hd]
  suffices SameTrace (C 0) N by rwa [hCF] at this
  intro P W T
  let inv : Change (k+1) q :=
    { block := R.block.symm
      foot := R.foot.symm
      blockSmooth := Remark.Preserves.inv R.blockSmooth
      footSmooth := Remark.Preserves.inv R.footSmooth
      onWall := by
        intro p
        apply R.block.injective
        rw [Homeomorph.apply_symm_apply,R.onWall,Homeomorph.apply_symm_apply]
      onFree := fun p => by simpa using (R.onFree (R.block.symm p)).symm }
  obtain ⟨Q,D,S,G,g,hg,hg',hout,_,hf⟩ := traceAttachment C hC T N inv
    (fun p => congrArg (C 1).a (R.foot.apply_symm_apply p).symm)
  exact ⟨Q,D,S,G,g,hg,hg',hout,hf⟩

/-- Use the central fiber as a chart and invert the triangular map. -/
lemma label {b : SC q} (hb : Chart b) {G : V k × V q → V q}
    (hg : NearSmooth G) (h0 : G 0 = 0)
    (hi : Function.Bijective (fderiv ℝ (fun z => G (0,z)) 0)) :
    ∃ (j : SC q) (U : V q × V k → V q), Chart j ∧ j.symm 0 = b.symm 0 ∧
      NearSmooth U ∧ (∀ᶠ y in 𝓝 (0 : V q), U (y,0) = y) ∧
      (∀ᶠ z in 𝓝 (0 : V q), j.symm z = b.symm (G (0,z))) ∧
      ∀ᶠ p in 𝓝 (0 : V k × V q), b.symm (G p) ∈ j.source ∧
        U (j (b.symm (G p)),p.1) = p.2 := by
  obtain ⟨W,ho,hw,hg⟩ := hg
  let f := fun z : V q => ((0 : V k),z)
  have hf : ContDiff ℝ ∞ f := contDiff_const.prodMk contDiff_id
  have hs := hg.comp hf.contDiffOn (mapsTo_preimage f W)
  obtain ⟨i,hi0,ei,hsi⟩ := Radial.smoothInverse (ho.preimage hf.continuous) hs
    (show (0 : V q) ∈ f ⁻¹' W from hw) hi.1
  let l := i.restrOpen (f ⁻¹' W) (ho.preimage hf.continuous)
  have el : (l : V q → V q) = G ∘ f := ei
  have hl : 0 ∈ l.source := ⟨hi0,hw⟩
  have hl0 : l 0 = 0 := by rw [el]; exact h0
  have ht : 0 ∈ l.target := hl0 ▸ l.map_source hl
  let j := b.trans l.symm
  have hj : 0 ∈ j.target := ⟨hl,show l 0 ∈ b.target by rw [hl0]; exact hb.1⟩
  have hj0 : j.symm 0 = b.symm 0 := congrArg b.symm hl0
  have hls : ContDiffOn ℝ ∞ l (f ⁻¹' W) := by rw [el]; exact hs
  have hc : Chart j := by
    refine ⟨hj,?_⟩
    intro n s p x hp hx
    rw [hb.2 p x hp hx.1]
    have hy : b (p x) ∈ l.target := hx.2
    constructor
    · intro h
      have h' : ContDiffOn ℝ ∞ l.symm l.target := hsi.mono (fun _ h => h.1)
      exact Germ.onMap (f := b ∘ p) h l.open_target hy h'
    · intro h
      apply (Germ.onMap (f := j ∘ p) h (ho.preimage hf.continuous)
        (l.map_target hy).2 hls).replace
      filter_upwards [hp.eventually (j.open_source.eventually_mem hx)] with y hy'
      exact l.right_inv hy'.2
  have hd := ((hg.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ (fun p => (p.1,G p)) 0) := by
    rw [(hasFDerivAt_fst.prodMk hd).fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,z⟩ h
    have hx : x = 0 := congrArg Prod.fst h
    subst x
    refine Prod.ext rfl ?_
    change z = 0
    apply hi.1
    rw [map_zero]
    change fderiv ℝ (G ∘ f) 0 z = 0
    rw [(hd.comp (0 : V q) (hasFDerivAt_prodMk_right (0 : V k) (0 : V q))).fderiv]
    exact congrArg Prod.snd h
  obtain ⟨T,hT,eT,hsT⟩ := Radial.smoothInverse ho (contDiffOn_fst.prodMk hg) hw hinj
  have ht0 : T 0 = 0 := by rw [eT]; exact Prod.ext rfl h0
  have ht' : 0 ∈ T.target := ht0 ▸ T.map_source hT
  let A := fun p : V q × V k => (p.2,l p.1)
  have ha : ContDiffOn ℝ ∞ A (Prod.fst ⁻¹' (f ⁻¹' W)) :=
    contDiffOn_snd.prodMk (hls.comp contDiffOn_fst (mapsTo_preimage _ _))
  have ha0 : A 0 = 0 := Prod.ext rfl hl0
  refine ⟨j,fun p => (T.symm (A p)).2,hc,hj0,?_,?_,?_,?_⟩
  · exact ⟨_,ha.continuousOn.isOpen_inter_preimage
      ((ho.preimage hf.continuous).preimage continuous_fst) T.open_target,
      ⟨hw,show A 0 ∈ T.target by rwa [ha0]⟩,
      hsT.snd.comp (ha.mono inter_subset_left) (fun _ h => h.2)⟩
  · filter_upwards [(hf.continuous.tendsto 0).eventually
      (T.open_source.eventually_mem hT)] with y hy
    have e : A (y,0) = T (f y) := by unfold A; rw [el,eT]; rfl
    rw [e,T.left_inv hy]
  · exact Eventually.of_forall fun z => congrArg b.symm (congrFun el z)
  · have cg : Tendsto G (𝓝 0) (𝓝 0) := h0 ▸ (hg.contDiffAt (ho.mem_nhds hw)).continuousAt.tendsto
    filter_upwards [T.open_source.eventually_mem hT,cg.eventually (b.open_target.eventually_mem hb.1),
      cg.eventually (l.open_target.eventually_mem ht)] with p hp hb' hl'
    refine ⟨⟨b.map_target hb',by change b (b.symm (G p)) ∈ l.target; rwa [b.right_inv hb']⟩,?_⟩
    have e : A (j (b.symm (G p)),p.1) = T p := by
      change (p.1,l (l.symm (b (b.symm (G p))))) = T p
      rw [b.right_inv hb',l.right_inv hl',eT]
    rw [e,T.left_inv hp]

lemma straighten (B : Replacement a M) {b : SC q} (hb : Chart b) {G : V k × V q → V q}
    (hg : NearSmooth G) (h0 : G 0 = 0)
    (hi : Function.Bijective (fderiv ℝ (fun z => G (0,z)) 0)) :
    ∃ (j : SC q) (H : unitInterval × M.X → M.X), Chart j ∧ j.symm 0 = b.symm 0 ∧ Angular B j H ∧
      (∀ᶠ z in 𝓝 (0 : V q), j.symm z = b.symm (G (0,z))) ∧
      ∀ᶠ p in 𝓝 (0 : V k × V q),
        H (1,B.insert (b.symm (G p),disk p.1)) = B.insert (j.symm p.2,disk p.1) := by
  obtain ⟨j,U,hj,hj0,hu,hu0,hjG,hU⟩ := label hb hg h0 hi
  obtain ⟨D,K,hd,hk,hsub,hoff,hd0,hdu⟩ := cutoff U hu hu0 (j.open_target.mem_nhds hj.1)
  obtain ⟨s,hs,hS⟩ := nhds_basis_closedBall.mem_iff.mp (small D hd hk hoff hd0)
  let r := min s (1/2)
  have hr : 0 < r := lt_min hs (by norm_num)
  let β : ContDiffBump (0 : V k) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hz (x : V k) (hx : r ≤ ‖x‖) : β x = 0 :=
    β.zero_of_le_dist (by rwa [dist_zero_right])
  let l := fun x => β x • x
  have hl (x) : l x ∈ closedBall 0 s := by
    rw [mem_closedBall,dist_zero_right]
    by_cases h : r ≤ ‖x‖
    · simpa [l,hz x h] using hs.le
    rw [show l x = β x • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg β.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg x) β.le_one).trans
      ((not_le.mp h).le.trans (min_le_left _ _))
  let E := fun p : V q × V k => D (p.1,l p.2)
  have he : ContDiff ℝ ∞ E :=
    hd.comp (contDiff_fst.prodMk ((β.contDiff.comp contDiff_snd).smul contDiff_snd))
  have hbnd (x y) : ‖fderiv ℝ (fun w => E (w,x)) y‖ < 1/2 := hS (hl x) y
  have he0 (y) : E (y,0) = 0 := by simp [E,l,hd0]
  let m : Motion q k := ⟨j,hj,E,he,K,hk,hsub,fun y h x => hoff y h _,he0,1,
    fun _ _ _ => hbnd _ _⟩
  obtain ⟨H,hH,heq⟩ := ambientMotion B m
  have hact (x : Disk k) (y) (hy : y ∈ j.source) :
      H (1,B.insert (y,x)) = B.insert (j.symm (j y + E (j y,x.val)),x) := by
    rw [heq]
    change B.insert (m.act 1 x y,x) = _
    rw [m.inside _ _ hy]
    simp [Motion.shift,Motion.scale,m]
  refine ⟨j,H,hj,hj0,⟨hH,fun t y x => ⟨_,heq t (y,x)⟩,E,he,he0,
    fun x y => lt_trans (hbnd x y) (by norm_num),⟨K,hk,hsub,fun y h x => hoff y h _⟩,
    ⟨r,hr,lt_of_le_of_lt (min_le_right _ _) (by norm_num),fun x hx y => by
      simp [E,l,hz x hx,hd0]⟩,?_,?_⟩,hjG,?_⟩
  · intro x y hy
    rw [hact x _ (j.map_target hy),j.right_inv hy]
  · intro x y hy
    rw [heq]
    change B.insert (m.act 1 x y,x) = _
    rw [m.outside _ _ hy]
  · obtain ⟨W,ho,hw,hg⟩ := hg
    have cg : Tendsto G (𝓝 0) (𝓝 0) := h0 ▸ (hg.contDiffAt (ho.mem_nhds hw)).continuousAt.tendsto
    have cy : Tendsto (fun p => j (b.symm (G p))) (𝓝 0) (𝓝 0) := by
      have cs : Tendsto (b.symm ∘ G) (𝓝 0) (𝓝 (j.symm 0)) := by
        rw [hj0]; exact (b.symm.continuousAt hb.1).tendsto.comp cg
      have h := (j.continuousAt (j.map_target hj.1)).tendsto.comp cs
      rwa [j.right_inv hj.1] at h
    have cp := continuous_fst.tendsto (0 : V k × V q)
    filter_upwards [hU,(cy.prodMk_nhds cp).eventually hdu,cp.eventually disk_near,
      cp.eventually β.eventuallyEq_one] with p hp hd' hp' hb'
    rw [hact _ _ hp.1,hp']
    have h : j (b.symm (G p)) + E (j (b.symm (G p)),p.1) = p.2 := by
      have hl' : l p.1 = p.1 := by simp [l,show β p.1 = 1 from hb']
      unfold E
      rw [hl']
      exact hd'.trans hp.2
    rw [h]

lemma diskCont : ContinuousAt (@disk k) 0 :=
  IsInducing.subtypeVal.continuousAt_iff.mpr
    (continuousAt_id.congr (show (fun z : V k => (disk z).val) =ᶠ[𝓝 0] id from disk_near).symm)

/-- The two disk coordinates of unwanted intersections form a compact set
missing the origin. The angular variable ranges over the whole belt sphere. -/
lemma exclude (B : Replacement a M) (A : Framing M (k+1) q)
    {O : Set (HandleData.Sphere (k+1))} (ho : IsOpen O)
    (hu : ∀ w y, A.a (w,disk 0) = B.insert (y,disk 0) → w ∈ O) :
    ∀ᶠ p in 𝓝 (0 : V k × V q), ∀ w y,
      A.a (w,disk p.2) = B.insert (y,disk p.1) → w ∈ O := by
  let : T2Space M.X := M.smooth.topologicalManifold.hausdorff
  let S := {p : Wall (k+1) q × Wall (q+1) k | A.a p.1 = B.insert p.2 ∧ p.1.1 ∉ O}
  have hs : IsCompact S := IsClosed.isCompact
    ((isClosed_eq (A.emb.continuous.comp continuous_fst)
      (B.inserted.continuous.comp continuous_snd)).inter
      (ho.isClosed_compl.preimage continuous_fst.fst))
  let f := fun p : Wall (k+1) q × Wall (q+1) k => (p.2.2,p.1.2)
  have hf : Continuous f := continuous_snd.snd.prodMk continuous_fst.snd
  have h : (disk 0,disk 0) ∉ f '' S := by
    rintro ⟨⟨⟨w,z⟩,⟨y,x⟩⟩,⟨he,hn⟩,hx⟩
    change (x,z) = (disk 0,disk 0) at hx
    cases hx
    exact hn (hu w y he)
  have hc : ContinuousAt (fun p : V k × V q => (disk p.1,disk p.2)) 0 :=
    (diskCont.comp (f := Prod.fst) (x := (0 : V k × V q)) continuousAt_fst).prodMk (diskCont.comp (f := Prod.snd) (x := (0 : V k × V q)) continuousAt_snd)
  filter_upwards [hc.eventually ((hs.image hf).isClosed.isOpen_compl.eventually_mem h)]
    with p hp
  intro w y he
  by_contra hn
  exact hp ⟨((w,disk p.2),(y,disk p.1)),⟨he,hn⟩,rfl⟩

lemma patchGerm (B : Replacement a M) (A : Framing M (k+1) q)
    {e : SC k} (he : Chart e) {j : SC q} (hj : Chart j) (r : ℝ)
    (hu : ∀ w y, A.a (w,disk 0) = B.insert (y,disk 0) → w = e.symm 0)
    (hp : ∀ᶠ p in 𝓝 (0 : V k × V q),
      A.a (e.symm p.1,disk p.2) = B.insert (j.symm (r • p.2),disk p.1)) :
    ∀ᶠ p in 𝓝 (0 : V k × V q), p.1 ∈ e.target ∧ r • p.2 ∈ j.target ∧
      ∀ w y, A.a (w,disk p.2) = B.insert (y,disk p.1) ↔
        w = e.symm p.1 ∧ y = j.symm (r • p.2) := by
  have hz : Tendsto (fun z : V q => r • z) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : V q => r • z) by fun_prop).tendsto 0
  have hfst := continuous_fst.tendsto (0 : V k × V q)
  have hsnd := continuous_snd.tendsto (0 : V k × V q)
  have hev := hp.and ((hfst.eventually disk_near).and
    ((hfst.eventually (e.open_target.eventually_mem he.1)).and
      (hsnd.eventually (hz.eventually (j.open_target.eventually_mem hj.1)))))
  rw [show (0 : V k × V q) = (0,0) from rfl,nhds_prod_eq] at hev
  obtain ⟨S,hS,T,hT,hst⟩ := mem_prod_iff.mp hev
  let O := e.source ∩ e ⁻¹' interior S
  have ho : IsOpen O := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_interior
  have ho0 : e.symm 0 ∈ O :=
    ⟨e.map_target he.1,show e (e.symm 0) ∈ interior S by
      rw [e.right_inv he.1]; exact mem_interior_iff_mem_nhds.mpr hS⟩
  have hx := exclude B A ho (fun w y h => (hu w y h).symm ▸ ho0)
  filter_upwards [hx,hfst.eventually hS,hsnd.eventually hT] with p hx' hs ht
  have h := hst (a := p) ⟨hs,ht⟩
  refine ⟨h.2.2.1,h.2.2.2,fun w y => ⟨fun hw => ?_,?_⟩⟩
  · have hw' := hx' w y hw
    have h' := hst (a := (e w,p.2)) ⟨interior_subset hw'.2,ht⟩
    have ha : A.a (e.symm (e w),disk p.2) = B.insert (j.symm (r • p.2),disk (e w)) := h'.1
    rw [e.left_inv hw'.1,hw] at ha
    have hxy := B.inserted.injective ha
    have hwx : e w = p.1 := h'.2.1.symm.trans
      ((congrArg (fun v => v.2.val) hxy).symm.trans h.2.1)
    exact ⟨by rw [← hwx,e.left_inv hw'.1],congrArg Prod.fst hxy⟩
  · rintro ⟨rfl,rfl⟩
    exact h.1

lemma fixedBelt (B : Replacement a M) {j : SC q} {H} (h : Angular B j H)
    (y : HandleData.Sphere (q+1)) : H (1,B.insert (y,disk 0)) = B.insert (y,disk 0) := by
  obtain ⟨_,_,D,_,h0,_,_,_,he,hoff⟩ := h
  by_cases hy : y ∈ j.source
  · have hh := he (disk 0) (j y) (j.map_source hy)
    rwa [disk_zero,h0,add_zero,j.left_inv hy] at hh
  exact hoff _ _ hy

lemma uniqueCore (B : Replacement a M) (F A : Framing M (k+1) q)
    {j : SC q} {H} (h : Angular B j H)
    {e : SC k} (R : Change (k+1) q) (hR : ∀ p, (R.foot p).2 = p.2)
    (hA : ∀ w, A.a (w,disk 0) = H (1,F.a (R.foot (w,disk 0))))
    (hc : A.a (e.symm 0,disk 0) = B.insert (j.symm 0,disk 0))
    (hi : attaching F ∩ beltSphere B = {B.insert (j.symm 0,disk 0)}) :
    ∀ w y, A.a (w,disk 0) = B.insert (y,disk 0) → w = e.symm 0 := by
  intro w y hy
  obtain ⟨g,_,hl,_⟩ := (h.1.2.1 1).2
  have he : F.a (R.foot (w,disk 0)) = B.insert (y,disk 0) :=
    hl.injective ((hA w).symm.trans (hy.trans (fixedBelt B h y).symm))
  have hp : B.insert (y,disk 0) ∈ attaching F ∩ beltSphere B := by
    refine ⟨⟨R.foot (w,disk 0),?_,he⟩,⟨(y,disk 0),⟨disk_zero,y.property⟩,rfl⟩⟩
    change (R.foot (w,disk 0)).2.val = 0
    rw [hR]; exact disk_zero
  rw [hi] at hp
  exact congrArg Prod.fst (A.emb.injective (hy.trans
    ((mem_singleton_iff.mp hp).trans hc.symm)))

def retime (s : unitInterval) (R : unitInterval → Change (k+1) q) :=
  fun t : unitInterval => R (t*s)

lemma retime_ext {R : unitInterval → Change (k+1) q} (hR : Crossing.Extension R)
    (s : unitInterval) : Crossing.Extension (retime s R) := by
  refine ⟨by simpa [retime] using hR.1,fun _ _ => hR.2.1 _ _,fun _ _ => hR.2.2.1 _ _,
    fun _ _ => hR.2.2.2.1 _ _,?_⟩
  intro n S f x h
  have hg : Germ x (fun y => ((f y).1.val,(f y).2.1.val,(f y).2.2.val)) := h
  exact hR.2.2.2.2 n S (fun y => ((f y).1*s,(f y).2)) x
    ((hg.fst.map (fun t => t*s.val) (by fun_prop)).pair hg.snd)

lemma scale_disk (s : unitInterval) (z : Disk q) : (disk (s.val • z.val)).val = s.val • z.val := by
  have h : ‖s.val • z.val‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg s.property.1]
    exact (mul_le_of_le_one_right s.property.1 z.property).trans s.property.2
  simp [disk,h]

def compatibleScale (R : unitInterval → Change (k+1) q) : Prop :=
  ∀ s : unitInterval, ∀ w, ∀ z : Disk q,
    ((retime s R 1).foot (w,z)).1 = ((R 1).foot (w,disk (s.val • z.val))).1

lemma scale_eq (e : SC k) (r : ℝ) (R : unitInterval → Change (k+1) q)
    (D : V k × V q → V k)
    (h : ∀ t : unitInterval, ∀ z : Disk q,
      (∀ x, ‖fderiv ℝ (fun w => D (w,(t.val*r) • z.val)) x‖ < 1) ∧
      (∀ x ∈ e.target, x + D (x,(t.val*r) • z.val) ∈ e.target ∧
        ((R t).foot (e.symm x,z)).1 = e.symm (x + D (x,(t.val*r) • z.val))) ∧
      (∀ w ∉ e.source, (R t).foot (w,z) = (w,z))) : compatibleScale R := by
  intro s w z
  simp only [retime,one_mul]
  by_cases hw : w ∈ e.source
  · rw [← e.left_inv hw,(h s z).2.1 _ (e.map_source hw) |>.2,
      (h 1 _).2.1 _ (e.map_source hw) |>.2,scale_disk,
      show (1 : unitInterval).val = (1 : ℝ) from rfl,one_mul,← mul_smul,mul_comm r]
  rw [(h s z).2.2 _ hw,(h 1 _).2.2 _ hw]

lemma finalPatch (B : Replacement a M) (F A : Framing M (k+1) q)
    {e : SC k} {j : SC q} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {R : unitInterval → Change (k+1) q} (hR : Crossing.Extension R)
    (hscale : compatibleScale R)
    {H} (hH : IsAmbientIsotopy M.smooth H)
    (hA : ∀ p, A.a p = H (1,F.a (((R 1).foot p).1,disk (r • p.2.val))))
    (hc : ∀ᶠ z in 𝓝 (0 : V q),
      F.a (((R 1).foot (e.symm 0,disk z)).1,disk (r • z)) =
        B.insert (j.symm (r • z),disk 0))
    (hp : ∀ᶠ p in 𝓝 (0 : V k × V q), p.1 ∈ e.target ∧ r • p.2 ∈ j.target ∧
      ∀ w y, A.a (w,disk p.2) = B.insert (y,disk p.1) ↔
        w = e.symm p.1 ∧ y = j.symm (r • p.2)) :
    ∃ (ρ h : ℝ) (S : unitInterval → Change (k+1) q) (N : Framing M (k+1) q),
      0 < ρ ∧ ρ ≤ 1 ∧ RadialPath F (fun _ => ρ) ∧ Crossing.Extension S ∧
      (∀ z : Disk q, F.a (((S 1).foot (e.symm 0,z)).1,disk (ρ • z.val)) =
        B.insert (j.symm (ρ • z.val),disk 0)) ∧
      (∀ p, N.a p = H (1,F.a (((S 1).foot p).1,disk (ρ • p.2.val)))) ∧
      ProductPatch B N e j ρ h ∧ SameTrace F N := by
  obtain ⟨s,hs,hs1,hx⟩ := uniformDisk (hp.and ((continuous_snd.tendsto
    (0 : V k × V q)).eventually hc))
  let t : unitInterval := ⟨s,hs.le,hs1⟩
  have hS := retime_ext hR t
  have hρ := mul_pos hr hs
  have hρ1 := (mul_le_of_le_one_right hr.le hs1).trans hr1
  have path := shrinkAttachment F (r*s) hρ hρ1
  obtain ⟨N,hN,htrace⟩ := transport F path hH (retime t R 1) (hS.2.2.1 1)
  have eq (w) (z : Disk q) : N.a (w,z) = A.a (w,disk (s • z.val)) := by
    rw [hN,hA,hscale t w z,scale_disk t z,mul_smul]
  obtain ⟨b,hb,hB⟩ := nhds_basis_closedBall.mem_iff.mp hx
  let l := min b (1/2)
  have hl : 0 < l := lt_min hb (by norm_num)
  refine ⟨r*s,l/2,retime t R,N,hρ,hρ1,path,hS,?_,hN,⟨half_pos hl,?_,?_,?_⟩,htrace⟩
  · intro z
    have h := (hx.self_of_nhds z 1).2
    simp only [show (1 : unitInterval).val = (1 : ℝ) from rfl,one_mul] at h
    rw [hscale t _ z,mul_smul]
    exact h
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  · intro z
    have h := (hx.self_of_nhds z 1).1.2.1
    simpa only [show (1 : unitInterval).val = (1 : ℝ) from rfl,one_mul,mul_smul] using h
  · intro x hx'
    have hm : x.val ∈ closedBall 0 b := by
      rw [mem_closedBall,dist_zero_right]
      have : l ≤ b := min_le_left _ _
      linarith
    refine ⟨(hB hm (disk 0) 1).1.1,fun w z y => ?_⟩
    have h := (hB hm z 1).1.2.2 w y
    have dx : disk x.val = x := by rw [disk,dite_eq_left x.property]
    rw [eq,mul_smul]
    simpa only [show (1 : unitInterval).val = (1 : ℝ) from rfl,one_mul,dx] using h

end JointTopology.Surgery.Normalize

namespace JointTopology.Surgery
open Crossing HandleData SurgeryData Topology Filter Set Normalize CrossingProof
universe u
set_option maxHeartbeats 1200000

/-- Straightening the full framed crossing, TOP02 6-A1. -/
theorem crossingNormalize : Crossing.normalizeType.{u} := by
  intro d k q L M a B F hk hq c b hc hb X hx he hz hi hd
  obtain ⟨e,_,_,_,G,r,R,D,hec,he0,_,_,_,_,hg,_,_,_,hg0,_,hgi,hr,hr1,path,hR,_,hd',hl⟩ :=
    crossingChart B F hk hq c b hc hb X hx he hz hi hd
  obtain ⟨j,H,hj,hj0,hH,hjg,hang⟩ := straighten B hb hg hg0 hgi
  obtain ⟨A,hA,_⟩ := transport F path hH.1 (R 1) (hR.2.2.1 1)
  have hlocal : ∀ᶠ p in 𝓝 (0 : V k × V q),
      A.a (e.symm p.1,disk p.2) = B.insert (j.symm (r • p.2),disk p.1) := by
    have ht : Tendsto (fun p : V k × V q => (p.1,r • p.2)) (𝓝 0) (𝓝 0) := by
      simpa using! (show Continuous (fun p : V k × V q => (p.1,r • p.2)) by fun_prop).tendsto 0
    filter_upwards [(continuous_fst.tendsto (0 : V k × V q)).eventually hl,
      (continuous_snd.tendsto (0 : V k × V q)).eventually disk_near,ht.eventually hang]
      with p h hp h'
    rw [hA,(h (disk p.2)).2,hp]
    exact h'
  have hcore : A.a (e.symm 0,disk 0) = B.insert (j.symm 0,disk 0) := by
    simpa using hlocal.self_of_nhds
  have hu := uniqueCore B F A hH (R 1) (hR.2.2.1 1) (e := e) (by
    intro w
    have h : (((R 1).foot (w,disk 0)).1,disk (0 : V q)) = (R 1).foot (w,disk 0) :=
      Prod.ext rfl (hR.2.2.1 1 (w,disk 0)).symm
    rw [hA,disk_zero,smul_zero,h]) hcore (by rwa [hj0,← hz])
  have hp := patchGerm B A hec hj r hu hlocal
  have hcentral : ∀ᶠ z in 𝓝 (0 : V q),
      F.a (((R 1).foot (e.symm 0,disk z)).1,disk (r • z)) =
        B.insert (j.symm (r • z),disk 0) := by
    have ht : Tendsto (fun z : V q => r • z) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun z : V q => r • z) by fun_prop).tendsto 0
    filter_upwards [disk_near,ht.eventually hjg] with z hz' hh
    have h := (hl.self_of_nhds (disk z)).2
    rw [hz'] at h
    rw [h,hh]
  obtain ⟨ρ,l,S,N,hρ,hρ1,hs,hS,heq,hN,hpatch,htrace⟩ :=
    finalPatch B F A hr hr1 hR (scale_eq e r R D hd') hH.1 hA hcentral hp
  exact ⟨e,j,ρ,l,S,H,N,hec,he0,hj,hj0,hρ,hρ1,hs,hS,hH,heq,hN,hpatch,htrace⟩

end JointTopology.Surgery
