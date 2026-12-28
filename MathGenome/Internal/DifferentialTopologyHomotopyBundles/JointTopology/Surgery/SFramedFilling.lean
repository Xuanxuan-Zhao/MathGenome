import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SFramedExpansion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SFramedFilling

noncomputable section
namespace JointTopology.FramedFilling
open HandleData SurgeryData Crossing FirstChart FramedPolar FramedExpansion Radial RimData Set Filter Topology
open CancelData (Point Width Radius Y H Q B firstRegion secondRegion)
open scoped ContDiff
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d} {f : Framing L k (q+1)}
open Surgery.CrossingProof
set_option maxHeartbeats 1000000

lemma smoothQ (δ : Radius) : ContDiff ℝ ∞ (@Q k q _ _ δ) :=
  contDiff_const.sub (contDiff_snd.snd.norm_sq ℝ)

theorem rim : rimType := by
  intro k q _ _ r w δ hw p hy he hz
  let v : Space k := (p.1,p.2.1-1)
  let z : Plane → V q := fun y => Real.sqrt (1-y.2/δ.val^2) • p.2.2
  have z0 : z 0 = p.2.2 := by simp [z]
  have zs : ContDiffAt ℝ ∞ z 0 :=
    ((contDiffAt_const.sub (contDiffAt_snd.div_const _)).sqrt (by simp)).smul contDiffAt_const
  let u : Plane × ℝ → Point k q := fun y => (y.2 • p.1,1+y.2*v.2,z y.1)
  have u0 : u (0,1) = p := by simp [u,z0,v]
  have us : ContDiffAt ℝ ∞ u (0,1) :=
    (contDiffAt_snd.smul contDiffAt_const).prodMk
      ((contDiffAt_const.add (contDiffAt_snd.mul contDiffAt_const)).prodMk (zs.comp ((0,1) : Plane × ℝ) (f := Prod.fst) contDiffAt_fst))
  let l : Plane × ℝ → ℝ := fun y => H r w (u y) - y.1.1
  have l0 : l (0,1) = 0 := by simp [l,u0,he]
  have sh := (roundChart (k := k) (q := q) r w).1
  have ls : ContDiffAt ℝ ∞ l (0,1) := (sh.contDiffAt.comp _ us).sub contDiffAt_fst.fst
  have d := ((basic k q r w hw p.2.2 hz).2.2 (p.1,p.2.1) ⟨hy,he.le⟩).2 he
  have dl : deriv (fun t => l (0,t)) 1 ≠ 0 := by
    simpa [l,u,z0,v,level,ray] using d.ne'
  obtain ⟨t,ht,st,et⟩ := scalarImplicit ls dl
  let s := fun y => u (y,t y)
  have s0 : s 0 = p := by simp [s,ht,u0]
  have ss : ContDiffAt ℝ ∞ s 0 :=
    (show ContDiffAt ℝ ∞ u (0,t 0) by rwa [ht]).comp (0:Plane) (f := fun y => (y,t y)) (contDiffAt_id.prodMk st)
  have ev : ∀ᶠ y in 𝓝 (0:Plane), H r w (s y) = y.1 := by
    filter_upwards [et] with y h
    exact sub_eq_zero.mp (h.trans l0)
  constructor
  · refine ⟨fun a => t (a,0),ht,st.comp (0:ℝ) (f := fun a => (a,0)) (contDiffAt_id.prodMk contDiffAt_const),?_⟩
    have cc : ContinuousAt (fun a : ℝ => (a,(0:ℝ))) 0 := by fun_prop
    filter_upwards [cc.eventually ev] with a ha
    simpa [s,u,z,level,ray,v] using ha
  intro hq
  have eq := sub_eq_zero.mp hq
  have hd := δ.property.1
  have hv : ∀ᶠ y in 𝓝 (0:Plane), 0 < 1-y.2/δ.val^2 :=
    (show ContinuousAt (fun y : Plane => 1-y.2/δ.val^2) 0 by fun_prop).eventually
      (lt_mem_nhds (by simp))
  have en : normals₂ r w δ ∘ s =ᶠ[𝓝 0] id := by
    filter_upwards [ev,hv] with y h h'
    refine Prod.ext h ?_
    change δ.val^2 - ‖z y‖^2 = y.2
    unfold z
    rw [scaleSq _ h',← eq]
    field_simp
    ring
  have dn : DifferentiableAt ℝ (normals₂ r w δ) (s 0) :=
    ((sh.prodMk (smoothQ δ)).differentiable (by simp) _)
  have hh := en.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp 0 dn (ss.differentiableAt (by simp)),s0,fderiv_id] at hh
  intro y
  exact ⟨fderiv ℝ s 0 y, DFunLike.congr_fun hh y⟩

theorem round : roundType := by
  intro k q _ _ r w w' δ _
  have hm := (r w'.val w'.property).choose_spec.2.2.2
  refine ⟨hm.1.comp ((roundChart r w).1.prodMk (smoothQ δ)),?_⟩
  intro p
  refine ⟨fun h => by simp [secondRegion,not_le.mpr h],fun h => ?_⟩
  have he : p ∈ secondRegion r w w' δ ↔ 0 ≤ CancelData.M r w' (H r w p) (Q δ p) := by
    simp [secondRegion,h]
  refine ⟨he,?_⟩
  dsimp only
  let a := H r w p
  let b := Q δ p
  have eb : 0 ≤ b ↔ ‖p.2.2‖ ≤ δ.val := by
    unfold b Q
    constructor <;> intro hh <;> nlinarith [δ.property.1,norm_nonneg p.2.2]
  have ef : (p ∈ firstRegion r w ∨ (‖p.2.2‖ ≤ δ.val ∧ (p.1,p.2.1) ∈ B r w p.2.2)) ↔
      0 ≤ max a b := by
    rw [le_max_iff,eb]
    change (0 ≤ a ∨ _ ∧ Y p ≤ 3 ∧ a ≤ 0) ↔ _
    grind
  rw [ef,he]
  have ht := hm.2 a b
  refine ⟨fun h => h.trans ht.1,fun hout => ⟨fun h => ?_,fun h => h.trans ht.1⟩⟩
  by_contra! hn
  have hd : |a-b| < w'.val := by
    by_contra! hh
    exact hn.not_ge (h.trans_eq (ht.2.2.1 hh))
  have hl := h.trans ht.2.1
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hn
  apply hout
  change |a| < 2*w'.val ∧ |b| < 2*w'.val
  rcases max_choice a b with h'|h' <;> rw [h'] at hl <;>
    constructor <;> apply abs_lt.mpr <;> constructor <;>
    linarith [(abs_lt.mp hd).1,(abs_lt.mp hd).2,w'.property]

variable {r : DRound.Rounding} {w : Width} {ρ : ℝ}
lemma labelBound (hp : 0 < ρ) (hu : ρ < 1/4) (z : Disk q) : ‖ρ • z.val‖ ≤ 1/4 := by
  rw [norm_smul,Real.norm_of_nonneg hp.le]
  exact (mul_le_of_le_one_right hp.le z.property).trans hu.le

def region (k q : ℕ) [NeZero k] [NeZero q] (w : Width) (ρ : ℝ) : Set (V k × V q) :=
  {p | ‖p.2‖ < ρ ∧ ‖p.1‖^2 < 3 ∧ w.val < longitude p.2 (p.1,0)}

lemma regionOpen : IsOpen (region k q w ρ) := by
  unfold region longitude CancelData.P Y
  refine IsOpen.inter (isOpen_lt continuous_snd.norm continuous_const) ?_
  refine IsOpen.inter (isOpen_lt (continuous_fst.norm.pow 2) continuous_const) ?_
  exact isOpen_lt continuous_const (show Continuous (fun p : V k × V q => longitude p.2 (p.1,0)) by unfold longitude CancelData.P Y; fun_prop)

variable (T : Balls k q r w) (hw : w.val < 1/4) (hp : 0 < ρ) (hu : ρ < 1/4)
include hp hu in
lemma edgeCont : Continuous (edge T ρ) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h := T.forward (ρ • p.2.val) (by linarith [labelBound hp hu p.2]) p.1.val p.1.property.le
  exact h.2.2.1.continuousAt.comp (f := fun a : Wall (k+1) q => (ρ • a.2.val,a.1.val))
    (by fun_prop)

include hp hu in
lemma bandOpen : IsOpen (band T ρ) := by
  have hc := edgeCont T hp hu
  unfold band longitude CancelData.P Y
  refine IsOpen.inter (isOpen_lt (show Continuous (fun p : Wall (k+1) q => ‖p.2.val‖) by fun_prop) continuous_const) ?_
  exact isOpen_lt continuous_const (show Continuous (fun p : Wall (k+1) q => longitude (ρ • p.2.val) (edge T ρ p)) by unfold longitude CancelData.P Y; fun_prop)

include hw hp hu in
lemma bandZero (p : band T ρ) : (edge T ρ p.val).2 = 0 := by
  have hz : ‖ρ • p.val.2.val‖ < 1/3 := by linarith [labelBound hp hu p.val.2]
  have h := (T.forward _ hz _ p.val.1.property.le).2.2.2.mp p.val.1.property
  have h' : edge T ρ p.val ∈ {x ∈ frontier (B r w (ρ • p.val.2.val)) |
      longitude (ρ • p.val.2.val) (edge T ρ p.val) ≤ longitude (ρ • p.val.2.val) x} := ⟨h,le_rfl⟩
  rw [flatDisk r w _ hw hz _ p.property.2] at h'
  exact h'.1

include hw hu in
lemma flatMem (x : region k q w ρ) :
    (x.val.1,(0:ℝ)) ∈ frontier (B r w x.val.2) := by
  have hz : ‖x.val.2‖ < 1/3 := by linarith [x.property.1]
  rw [frontier_eq r w _ hw hz]
  refine ⟨by simpa [Y] using x.property.2.1.le,?_⟩
  have hl := x.property.2.2
  unfold longitude at hl
  have eq := ((r w.val w.property).choose_spec.2.2.2.2 (-0) (CancelData.P (x.val.1,0,x.val.2))).2.2.1
    (hl.le.trans (le_abs_self _))
  rw [max_eq_left (by linarith [w.property]),neg_zero] at eq
  simpa only [level,H,CancelData.M,neg_zero] using eq

include hw hp hu in
lemma flatRange : range (flat T ρ) = region k q w ρ := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    have hz : ‖ρ • p.val.2.val‖ < 1/3 := by linarith [labelBound hp hu p.val.2]
    have h := (T.forward _ hz _ p.val.1.property.le).1
    have hy := ((basic k q r w hw _ hz).2.2 _ h).1
    change ‖ρ • p.val.2.val‖ < ρ ∧ ‖(edge T ρ p.val).1‖^2 < 3 ∧
      w.val < longitude (ρ • p.val.2.val) ((edge T ρ p.val).1,0)
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    change Y ((edge T ρ p.val).1,(edge T ρ p.val).2,ρ • p.val.2.val) < 3 at hy
    rw [Y,bandZero T hw hp hu p,add_zero] at hy
    refine ⟨mul_lt_of_lt_one_right hp p.property.1,hy,?_⟩
    conv => rhs; arg 2; arg 2; rw [← bandZero T hw hp hu p]
    exact p.property.2
  intro hx
  have hz : ‖x.2‖ < 1/3 := by linarith [hx.1]
  have hf := flatMem (r := r) hw hu (⟨x,hx⟩ : region k q w ρ)
  have hm := (frontier_subset_closure hf)
  rw [(Radial.compact r w x.2).isClosed.closure_eq] at hm
  obtain ⟨hn,he,_⟩ := T.backward _ hz _ hm
  have he' : ‖T.inv x.2 (x.1,0)‖ = 1 :=
    (T.forward _ hz _ hn).2.2.2.mpr (he.symm ▸ hf)
  have hv : ‖ρ⁻¹ • x.2‖ < 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_lt_iff₀ hp,mul_one]
    exact hx.1
  let p : Wall (k+1) q := (⟨_,he'⟩,⟨_,hv.le⟩)
  have ez : ρ • p.2.val = x.2 := smul_inv_smul₀ hp.ne' _
  have ep : edge T ρ p = (x.1,0) := by unfold edge; rw [ez]; exact he
  have hb : p ∈ band T ρ := ⟨hv,by rw [ep,ez]; exact hx.2.2⟩
  have ep1 := congrArg Prod.fst ep
  exact ⟨⟨p,hb⟩,Prod.ext ep1 ez⟩

def recoverFlat (ρ : ℝ) (x : V k × V q) := (T.inv x.2 (x.1,0),ρ⁻¹ • x.2)
include hw hu in
lemma recoverSmooth : ContDiffOn ℝ ∞ (recoverFlat T ρ) (region k q w ρ) := by
  intro x hx
  have hf := frontier_subset_closure (flatMem (r := r) hw hu (⟨x,hx⟩ : region k q w ρ))
  rw [(Radial.compact r w x.2).isClosed.closure_eq] at hf
  have hs := (T.backward x.2 (by linarith [hx.1]) _ hf).2.2
  exact ((hs.comp x (f := fun y => (y.2,y.1,(0:ℝ)))
    (contDiffAt_snd.prodMk (contDiffAt_fst.prodMk contDiffAt_const))).prodMk
    ((contDiffAt_const (c := ρ⁻¹)).smul contDiffAt_snd)).contDiffWithinAt

def coords (p : Wall (k+1) q) := (p.1.val,p.2.val)

include hw hp hu in
lemma recover_eq (p : band T ρ) : recoverFlat T ρ (flat T ρ p) = coords p.val := by
  have hz : ‖ρ • p.val.2.val‖ < 1/3 := by linarith [labelBound hp hu p.val.2]
  unfold recoverFlat flat
  rw [← bandZero T hw hp hu p]
  exact Prod.ext (T.forward _ hz _ p.val.1.property.le).2.1 (inv_smul_smul₀ hp.ne' _)

include hw hp hu in
lemma flatOpen : IsOpenEmbedding (flat T ρ) := by
  have hc := edgeCont T hp hu
  let j : band T ρ → region k q w ρ := fun p => ⟨flat T ρ p,by rw [← flatRange T hw hp hu]; exact mem_range_self p⟩
  have cj : Continuous j := by unfold j flat; fun_prop
  have hr := (recoverSmooth T hw hu).continuousOn.domRestrict
  have emb : IsEmbedding (coords (k := k) (q := q)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have ej : IsEmbedding j := by
    refine IsEmbedding.of_comp cj hr ?_
    have eq : (region k q w ρ).domRestrict (recoverFlat T ρ) ∘ j = coords ∘ Subtype.val :=
      funext (recover_eq T hw hp hu)
    rw [eq]
    exact emb.comp IsEmbedding.subtypeVal
  exact ⟨IsEmbedding.subtypeVal.comp ej, by rw [flatRange T hw hp hu]; exact regionOpen⟩

include hw hp hu in
lemma flatTests {n} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
    (p : s → band T ρ) (x : s) :
    ambient (flat T ρ) s p x ↔ wallPlots (k+1) q s (Subtype.val ∘ p) x := by
  constructor
  · intro h
    have h1 : Germ x (flat T ρ ∘ p) := h
    have hx : flat T ρ (p x) ∈ region k q w ρ := by rw [← flatRange T hw hp hu]; exact mem_range_self _
    exact (h1.onMap regionOpen hx (recoverSmooth T hw hu)).replace
      (Eventually.of_forall fun y => recover_eq T hw hp hu (p y))
  intro h
  have h1 : Germ x (coords ∘ Subtype.val ∘ p) := h
  let R := Surgery.Radial.normalizeV (k := k+1)
  let U := {a : V (k+1) × V q | a.1 ≠ 0 ∧ ‖ρ • a.2‖ < 1/3}
  have ho : IsOpen U := (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_lt (show Continuous (fun a : V (k+1) × V q => ‖ρ • a.2‖) by fun_prop) continuous_const)
  have hx : coords (p x).val ∈ U := by
    refine ⟨norm_ne_zero_iff.mp ((p x).val.1.property.trans_ne one_ne_zero),?_⟩
    change ‖ρ • (p x).val.2.val‖ < 1/3
    linarith [labelBound hp hu (p x).val.2]
  let g := fun a : V (k+1) × V q => ((T.toBall (ρ • a.2) (R a.1)).1,ρ • a.2)
  have hg : ContDiffOn ℝ ∞ g U := by
    intro a ha
    have hn : ‖R a.1‖ = 1 := Surgery.Radial.normalizeV_norm ha.1
    have hs : ContDiffAt ℝ ∞ R a.1 :=
      ((contDiffAt_id.norm ℝ ha.1).inv (norm_ne_zero_iff.mpr ha.1)).smul contDiffAt_id
    have hz : ContDiffAt ℝ ∞ (fun b : V (k+1) × V q => ρ • b.2) a :=
      by fun_prop
    have ht := (T.forward _ ha.2 _ hn.le).2.2.1
    exact ((ht.comp a (hz.prodMk (hs.comp a contDiffAt_fst))).fst.prodMk hz).contDiffWithinAt
  refine (h1.onMap ho hx hg).replace (Eventually.of_forall fun y => ?_)
  change ((T.toBall (ρ • (p y).val.2.val) (R (p y).val.1.val)).1,_) = _
  rw [show R (p y).val.1.val = _ from Surgery.Radial.normalizeV_unit (p y).val.1.property]
  rfl

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

lemma avoid (J : Replacement f M) (x : complement f) (h : J.keep x ∉ range J.insert) :
    x.val ∉ range f.a := by
  rintro ⟨p,he⟩
  have hn : ‖p.2.val‖ = 1 := p.2.property.eq_or_lt.resolve_right
    fun ht => x.property ⟨p,ht,he⟩
  let z : Rim k (q+1) := (p.1,⟨p.2.val,hn⟩)
  exact h ⟨_,((J.meet x (HandleData.rim z.swap)).mpr ⟨z,he.symm,rfl⟩).symm⟩

include hw hp hu in
lemma install (J : Replacement f M) (N : Framing M (k+1) q)
    (miss : ∀ p : band T ρ, N.a p.val ∉ range J.insert) : oldChart J N T ρ := by
  have ho := bandOpen T hp hu
  have ex (p : band T ρ) : ∃ x, J.keep x = N.a p.val := by
    obtain ⟨x,hx⟩ := J.quotientMap.surjective (N.a p.val)
    rcases x with x|x
    · exact ⟨x,hx⟩
    exact (miss p ⟨x,hx⟩).elim
  choose i hi using ex
  have away (p) := avoid J (i p) (by rw [hi]; exact miss p)
  have eq : J.keep ∘ i = N.a ∘ Subtype.val := funext hi
  have op : IsOpenEmbedding (J.keep ∘ i) := by
    rw [eq]
    refine ⟨N.emb.comp IsEmbedding.subtypeVal,?_⟩
    obtain ⟨U,hU,e⟩ := N.emb.isInducing.isOpen_iff.mp ho
    have hs : band T ρ ⊆ {z | ‖z.2.val‖ < 1} := fun _ h => h.1
    rw [range_comp,Subtype.range_val,← inter_eq_self_of_subset_left hs,← e,image_preimage_inter]
    exact hU.inter (Surgery.open_foot N)
  have oi : IsOpenEmbedding i := by
    refine ⟨J.kept.of_comp_iff.mp op.isEmbedding,?_⟩
    have hh := op.isOpen_range.preimage J.kept.continuous
    rwa [range_comp,preimage_image_eq _ J.kept.injective] at hh
  refine ⟨ho,flatOpen T hw hp hu,flatRange T hw hp hu,i,
    fun p => ⟨hi p,away p,bandZero T hw hp hu p⟩,⟨⟨IsEmbedding.subtypeVal.comp oi.isEmbedding,?_⟩,?_⟩⟩
  · let : T2Space L.X := L.smooth.topologicalManifold.hausdorff
    have hs : range i ⊆ Subtype.val ⁻¹' (range f.a)ᶜ := by rintro _ ⟨p,rfl⟩; exact away p
    obtain ⟨U,hU,e⟩ := IsInducing.subtypeVal.isOpen_iff.mp oi.isOpen_range
    rw [range_comp,← inter_eq_self_of_subset_left hs,← e,image_preimage_inter]
    have he : (Subtype.val : complement f → L.X) '' (Subtype.val ⁻¹' (range f.a)ᶜ) =
        (range f.a)ᶜ := by
      rw [image_preimage_eq_of_subset]
      rw [Subtype.range_val]
      exact fun _ h ⟨p,_,e⟩ => h ⟨p,e⟩
    rw [he]
    exact hU.inter (isCompact_range f.emb.continuous).isClosed.isOpen_compl
  · intro _ n S p x _
    refine (flatTests T hw hp hu p x).trans ((N.smooth _ n S (Subtype.val ∘ p) x rfl).trans ?_)
    have e : N.a ∘ (Subtype.val ∘ p) = J.keep ∘ (i ∘ p) := funext fun y => (hi (p y)).symm
    rw [e]
    exact (J.keepSmooth _ n S (i ∘ p) x rfl).symm

open Real in
lemma meridians (v : Space k) (hv : sq v = 1) :
    ∃ θ : V k, ‖θ‖ = 1 ∧ ∃ s ∈ Icc 0 π, meridian θ s = v := by
  obtain ⟨θ,hθ,e⟩ := direction v.1
  unfold Radial.sq at hv
  refine ⟨θ,hθ,arccos v.2,⟨arccos_nonneg _,arccos_le_pi _⟩,?_⟩
  unfold meridian
  rw [cos_arccos (by nlinarith [sq_nonneg ‖v.1‖]) (by nlinarith [sq_nonneg ‖v.1‖]),
    sin_arccos,show 1-v.2^2 = ‖v.1‖^2 by linarith,Real.sqrt_sq (norm_nonneg _),e]

lemma edgePolar {z : V q} (hz : ‖z‖ < 1/3) {R : Space k → ℝ} {σ A a : ℝ}
    (ha : 0 < a) (gr : Graph r w z R) (pol : Polar r w z R σ A) (e : Coordinates k)
    (he : ∀ x, ‖x‖ ≤ a → T.toBall z (e.symm x).val =
      ray (north ((Real.sin A / (1+Real.cos A) / a) • x))
        (R (north ((Real.sin A / (1+Real.cos A) / a) • x)))) (p : Sphere (k+1)) :
    longitude z (T.toBall z p.val) ≤ σ ↔ ∃ x, ‖x‖ ≤ a ∧ p = e.symm x := by
  let l := fun x => T.toBall z (e.symm x).val
  have hi := polarImage ha pol.1 pol.2.1 l R he
  let X := T.toBall z p.val
  have hm := T.forward _ hz _ p.property.le
  have hf := hm.2.2.2.mp p.property
  constructor
  · intro h
    let v : Space k := (X.1,X.2-1)
    have hv : v ≠ 0 := by
      intro ev
      have ev1 := congrArg Prod.fst ev
      have ev2 := congrArg Prod.snd ev
      have eq : X = (0,1) := Prod.ext ev1 (sub_eq_zero.mp ev2)
      change X ∈ frontier _ at hf
      rw [eq] at hf
      have hx := gr.2 (north 0) (north_sq _)
      have hj := (hx.2 0 le_rfl).2.mp (by simpa [ray] using hf)
      exact hx.1.ne hj
    have hl := Radial.len_pos hv
    obtain ⟨θ,hθ,s,hs,es⟩ := meridians _ (unit_sq hv)
    have eq : ray (meridian θ s) (Radial.len v) = X := by
      rw [es,← ray_add,decompose hv]
      simp [v]
    have hh := (gr.2 _ (meridian_sq θ hθ s)).2 (Radial.len v) hl.le
    have ee := hh.2.mp (eq.symm ▸ (show X ∈ frontier _ from hf))
    rw [ee] at eq
    have le := ((pol.2.2.2.2 θ hθ).2.1 s hs).mp (by dsimp only; rw [eq]; exact h)
    have mem : X ∈ l '' Metric.closedBall 0 a := by
      rw [hi]
      exact ⟨θ,hθ,s,⟨hs.1,le⟩,eq.symm⟩
    obtain ⟨x,hx,ex⟩ := mem
    refine ⟨x,by simpa using hx,Subtype.ext ?_⟩
    exact hm.2.1.symm.trans ((congrArg (T.inv z) ex.symm).trans
      (T.forward _ hz _ (e.symm x).property.le).2.1)
  rintro ⟨x,hx,rfl⟩
  have mem : l x ∈ l '' Metric.closedBall 0 a := ⟨x,by simpa using hx,rfl⟩
  rw [hi] at mem
  obtain ⟨θ,hθ,s,hs,es⟩ := mem
  change longitude z (l x) ≤ σ
  rw [es]
  exact ((pol.2.2.2.2 θ hθ).2.1 s ⟨hs.1,hs.2.trans pol.2.1.le⟩).mpr hs.2

lemma moveFrame (F : Framing M (k+1) q) {I : unitInterval × M.X → M.X}
    (hI : IsAmbientIsotopy M.smooth I) :
    ∃ N : Framing M (k+1) q, relative F N ∧ ∀ p, N.a p = I (1,F.a p) := by
  obtain ⟨E,he,hs⟩ := Surgery.CollarLift.endMap hI
  let N : Framing M (k+1) q :=
    ⟨F.dim,E ∘ F.a,E.isEmbedding.comp F.emb,fun _ n s p x _ =>
      (F.smooth _ n s p x rfl).trans (hs _ n s (F.a ∘ p) x rfl)⟩
  refine ⟨N,?_,fun p => he _⟩
  intro A P C D c S h
  let R := rotate (k+1) (LinearIsometryEquiv.refl ℝ (V q))
  obtain ⟨b,χ,t,u,Q',Y',U,G,g,_,_,_,_,_,_,_,_,_,⟨ε,hε,hfix⟩,hu,hG,hg,ho,hb,hR⟩ :=
    Surgery.transportAttachment c F N S h I hI R (fun p => (he _).symm)
  refine ⟨Q',Y',U,G,g,hu,hG,hg,ho,?_,ε,hε,?_⟩
  · exact hR
  intro x s hx
  exact (congrFun hb (c.left.j (x,s))).trans (congrArg U.glue.old (hfix x s hx))

include hp in
lemma shrinkFrame (N : Framing M (k+1) q) (δ : Radius) (hd : δ.val < ρ) :
    ∃ U : Framing M (k+1) q, SameTrace N U ∧
      ∀ p : Wall (k+1) q, ∃ z : Disk q, ‖z.val‖ < 1 ∧ ρ • z.val = δ.val • p.2.val ∧ U.a p = N.a (p.1,z) := by
  have h0 := div_pos δ.property.1 hp
  have h1 := (div_lt_one hp).mpr hd
  obtain ⟨A,hA,hN,h⟩ := Surgery.shrinkAttachment N _ h0 h1.le
  refine ⟨A 1,?_,?_⟩
  · rw [← hN]
    exact byPath A hA (A 1) (rotate _ (LinearIsometryEquiv.refl ℝ _)) (fun _ => rfl)
  intro p
  obtain ⟨z,hz,he⟩ := h 1 p
  simp only [show (1 : unitInterval).val = (1 : ℝ) from rfl,sub_self,one_mul,zero_add] at hz
  refine ⟨z,?_,?_,he⟩
  · rw [hz,norm_smul,Real.norm_of_nonneg h0.le]
    exact (mul_le_of_le_one_right h0.le p.2.property).trans_lt h1
  rw [hz,smul_smul,mul_div_cancel₀ _ hp.ne']

lemma angular (C : Axes q) (z : V q) (hz : ‖z‖ ≤ 1/4) :
    ∃ y : Sphere (q+1), C.split y.val = (-Real.sqrt (1-‖z‖^2),z) := by
  let v := C.split.symm (-Real.sqrt (1-‖z‖^2),z)
  have he : C.split v = _ := C.split.apply_symm_apply _
  have hv := C.norm v
  rw [he] at hv
  simp only [neg_sq,Real.sq_sqrt (show 0 ≤ 1-‖z‖^2 by nlinarith [norm_nonneg z])] at hv
  exact ⟨⟨v,by nlinarith [norm_nonneg v]⟩,he⟩

theorem filling : fillingType.{u} := by
  intro d k q _ _ L M f J F e C ρ h he hp hu hh h2 cen
  obtain ⟨b,hb,j,c,hj,hj0,hc,expand⟩ := expansion J F e C ρ h hp hu hh h2 cen
  refine ⟨b,hb,j,c,hj,hj0,hc,?_⟩
  intro r w σ hw hs hc'
  obtain ⟨R,A,l,hl,hr,ball⟩ := fill (q := q) e he r w σ hw hs
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hh hl)
  obtain ⟨hah,hal⟩ := lt_min_iff.mp ha'
  obtain ⟨U,G,ht⟩ := ball a ha hal
  let T : Balls k q r w := ⟨U,G,fun z hz => (ht z hz).1,fun z hz => (ht z hz).2.1⟩
  obtain ⟨D,m,g,I,hD,hd,ham,hm,hI,hg,_,out⟩ :=
    expand r w σ hw hs hc' R A hr a ha hah
  obtain ⟨N,hrel,hn⟩ := moveFrame F hI
  let n := min m l
  have han : a < n := lt_min ham hal
  have hnm : n ≤ m := min_le_left _ _
  have hnl : n ≤ l := min_le_right _ _
  have patch (z : Disk q) (x : V k) (hx : ‖x‖ ≤ n) :
      let Z := ρ • z.val
      let p := (e.symm x,z)
      ∃ v : Wide (q+1) k b, N.a p = j v ∧ ‖v.2.val‖ < b ∧
        C.split v.1.val = (-Real.sqrt (1-‖Z‖^2),Z) ∧
        D v.1.val = 3 - Real.sqrt (1-‖Z‖^2) ∧
        (∃ t : ℝ, 0 < t ∧ v.2.val = t • x ∧ ∃ s : ℝ, 0 < s ∧ (edge T ρ p).1 = s • x) ∧
        long D v.1 v.2.val = longitude Z (edge T ρ p) ∧
        (‖x‖ = a → longitude Z (edge T ρ p) = σ) := by
    intro Z p
    have hz : ‖Z‖ ≤ 1/4 := labelBound hp hu z
    have hz' : ‖Z‖ < 1/3 := by linarith
    obtain ⟨y,ey⟩ := angular C Z hz
    have dx : (disk x).val = x := by simp [disk,show ‖x‖ ≤ 1 by linarith]
    have ef : F.a p = J.insert (y,disk x) :=
      (cen p.1 z (disk x) (by rw [dx]; linarith) y).mpr ⟨by rw [dx],ey⟩
    obtain ⟨_,pos,hv,cut,agree⟩ := hg y x (hx.trans hnm)
    obtain ⟨v,vy,vx,vb,ev⟩ := hv 1
    simp only [show (1 : unitInterval).val = (1 : ℝ) from rfl,sub_self,one_mul,zero_add] at vx
    obtain ⟨ed,el⟩ := agree Z hz ey
    obtain ⟨ht',ep,_⟩ := (ht Z hz').2.2
    have ee : edge T ρ p = polarPoint R A a Z x := ep x (hx.trans hnl)
    have eq : long D v.1 v.2.val = longitude Z (edge T ρ p) := by rw [vy,vx,ee]; exact el
    refine ⟨v,by rw [hn,ef,ev],vb,by rw [vy,ey],by rw [vy,ed],
      ⟨_,pos,vx,?_⟩,eq,fun h => by rw [← eq,vy,vx,cut h]⟩
    let t := Real.sin (A Z) / (1 + Real.cos (A Z)) / a
    have ht0 : 0 < t := ht'
    have hp0 := ((hr Z hz').1.2 (north (t • x)) (north_sq _)).1
    refine ⟨R Z (north (t • x)) * ((2/(1+‖t • x‖^2))*t),by positivity,?_⟩
    rw [ee,mul_smul,mul_smul]
    rfl
  have split (p : Wall (k+1) q) :
      (longitude (ρ • p.2.val) (edge T ρ p) ≤ σ ↔ ∃ x, ‖x‖ ≤ a ∧ p.1 = e.symm x) ∧
      (σ < longitude (ρ • p.2.val) (edge T ρ p) →
        N.a p ∈ range J.keep ∧ ∀ v, N.a p = j v → σ < long D v.1 v.2.val) := by
    have hz : ‖ρ • p.2.val‖ < 1/3 := by linarith [labelBound hp hu p.2]
    have hpol := edgePolar T hz ha (hr _ hz).1 (hr _ hz).2.1 e
      (fun x hx => (ht _ hz).2.2.2.1 x (hx.trans hal.le)) p.1
    refine ⟨hpol,fun h => ?_⟩
    rw [hn]
    exact out p (fun h' => h.not_ge (hpol.mpr h'))
  refine ⟨T,N,D,a,n,hrel,install T (hw.trans hs) hp hu J N ?_,hD,hd,ha,han,
    hnm.trans_lt hm,patch,split,shrinkFrame hp N⟩
  intro p
  rintro ⟨u,eu⟩
  have eq : N.a p.val = j (includeWall hb u) := eu.symm.trans (hj0 u).symm
  have neg : long D (includeWall hb u).1 (includeWall hb u).2.val ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ D u.1.val by linarith [hd u.1.val])
      (sub_nonpos.mpr (pow_le_one₀ (norm_nonneg _) u.2.property))
  rcases le_or_gt (longitude (ρ • p.val.2.val) (edge T ρ p.val)) σ with h|h
  · obtain ⟨x,hx,ex⟩ := (split p.val).1.mp h
    obtain ⟨v,hv,_,_,_,_,hlong,_⟩ := patch p.val.2 x (hx.trans han.le)
    have ep : p.val = (e.symm x,p.val.2) := Prod.ext ex rfl
    rw [← ep] at hv hlong
    have ev := hj.1.injective (hv.symm.trans eq)
    rw [← ev,hlong] at neg
    exact (w.property.trans p.property.2).not_ge neg
  exact (w.property.trans (hw.trans (((split p.val).2 h).2 _ eq))).not_ge neg

end JointTopology.FramedFilling
