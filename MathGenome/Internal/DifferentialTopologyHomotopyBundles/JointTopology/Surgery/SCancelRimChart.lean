import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceAtlas
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelRimChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SFirstChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart
open HandleData SurgeryData RimData FirstChart Filter Set Topology FramedFilling FramedExpansion
open CancelData (Point P Y)
open Radial (longitude)
open scoped ContDiff
open private openWithin openInverse from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q} {J : Replacement a M}
  (p : Prepared J N)
set_option maxHeartbeats 600000

namespace Foot
def coord (A : Axes q) (x : V k × V q) := transverse A (x.1,0,x.2)
lemma sq (A : Axes q) (x : V k × V q) :
    ‖coord A x‖^2 = 1 + longitude x.2 (x.1,0) := by
  rw [coord,transSq,longitude]
  simp [sub_eq_add_neg]

lemma pos (x : rimOpen p) : 0 < ‖x.val.1‖ := by
  have h : longitude x.val.2 (x.val.1,0) < p.σ := x.property
  simp only [longitude,P,Y,add_zero,neg_zero] at h
  by_contra! hn
  have hz := le_antisymm hn (norm_nonneg _)
  rw [hz] at h
  nlinarith [p.small,sq_nonneg ‖x.val.2‖]

lemma small (x : rimOpen p) : ‖coord p.axes x.val‖ < p.R := by
  have h : longitude x.val.2 (x.val.1,0) < p.σ := x.property
  nlinarith [sq p.axes x.val,p.room,p.hR]

def read (x : rimOpen p) : Wide k (q+1) p.R :=
  (⟨‖x.val.1‖⁻¹ • x.val.1,by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (pos p x).ne']⟩,
    ⟨coord p.axes x.val,(small p x).le⟩)

def write (A : Axes q) (v : V k × V (q+1)) : V k × V q :=
  (Real.sqrt (3 + (A.split v.2).1) • v.1,(A.split v.2).2)

lemma left (x : rimOpen p) :
    write p.axes ((read p x).1.val,(read p x).2.val) = x.val := by
  simp only [write,read,coord,transverse,Y,add_zero,ContinuousLinearEquiv.apply_symm_apply,
    add_sub_cancel,Real.sqrt_sq (norm_nonneg _),smul_inv_smul₀ (pos p x).ne']

lemma right {v : Wide k (q+1) p.R} (hv : ‖v.2.val‖^2 < 1 + p.σ) :
    let x := write p.axes (v.1.val,v.2.val)
    ∃ h : x ∈ rimOpen p, read p ⟨x,h⟩ = v := by
  let x := write p.axes (v.1.val,v.2.val)
  have hy : 0 < 3 + (p.axes.split v.2.val).1 := by
    nlinarith [firstBound p.axes v.2.val,p.small]
  have he : ‖x.1‖ = Real.sqrt (3 + (p.axes.split v.2.val).1) := by
    simp [x,write,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),v.1.property]
  have hc : coord p.axes x = v.2.val := by
    unfold coord transverse Y
    simp only [he,Real.sq_sqrt hy.le,add_zero,add_sub_cancel_left]
    exact p.axes.split.symm_apply_apply _
  have hx : x ∈ rimOpen p := by
    change longitude x.2 (x.1,0) < p.σ
    have hs := sq p.axes x
    rw [hc] at hs
    linarith
  refine ⟨hx,Prod.ext (Subtype.ext ?_) (Subtype.ext hc)⟩
  change ‖x.1‖⁻¹ • x.1 = v.1.val
  rw [he]
  exact inv_smul_smul₀ (Real.sqrt_pos.mpr hy).ne' _

lemma marked (v : Wall k (q+1)) :
    let x := block p.axes (v.1.val,v.2.val)
    ∃ y : rimOpen p, y.val = (x.1,x.2.2) ∧ p.foot (read p y) = a.a v := by
  have hv : ‖(includeWall p.hR v).2.val‖^2 < 1 + p.σ := by
    change ‖v.2.val‖^2 < _
    nlinarith [v.2.property,norm_nonneg v.2.val,p.cut,p.w.property]
  obtain ⟨h,he⟩ := right p hv
  exact ⟨⟨_,h⟩,rfl,(congrArg p.foot he).trans (p.footEq v)⟩

def raw (A : Axes q) (x : V k × V q) := (‖x.1‖⁻¹ • x.1,coord A x)

lemma smoothRaw (A : Axes q) :
    ContDiffOn ℝ ∞ (@raw k q _ _ A) {x | x.1 ≠ 0} := by
  have hc : ContDiff ℝ ∞ (@coord k q _ _ A) :=
    (smoothTrans A).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hn : ContDiffOn ℝ ∞ (fun x : V k × V q => ‖x.1‖) {x | x.1 ≠ 0} :=
    contDiffOn_fst.norm ℝ (fun _ h => h)
  exact ((hn.inv (fun x h => norm_ne_zero_iff.mpr (show x.1 ≠ 0 from h))).smul contDiffOn_fst).prodMk hc.contDiffOn

omit [NeZero k] [NeZero q] in

lemma smoothWrite (A : Axes q) :
    ContDiffOn ℝ ∞ (@write k q A) {v | 0 < 3 + (A.split v.2).1} := by
  have h : ContDiff ℝ ∞ (fun z : V k × V (q+1) => 3 + (A.split z.2).1) :=
    contDiff_const.add (A.split.contDiff.comp contDiff_snd).fst
  exact ((h.contDiffOn.sqrt (fun _ hx => ne_of_gt hx)).smul contDiffOn_fst).prodMk
    (A.split.contDiff.comp contDiff_snd).snd.contDiffOn

lemma openRead : IsOpenEmbedding (read p) := by
  let U := {v : Wide k (q+1) p.R | ‖v.2.val‖^2 < 1 + p.σ}
  have ho : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hm (x : rimOpen p) : read p x ∈ U := by
    change ‖coord p.axes x.val‖^2 < _
    rw [sq]
    exact add_lt_add_right x.property _
  let g : U → rimOpen p := fun v => ⟨_,(right p (v := v.val) v.property).choose⟩
  have cg : Continuous g := by
    apply Continuous.subtype_mk
    change Continuous (fun v : U => write p.axes (v.val.1.val,v.val.2.val))
    unfold write
    fun_prop
  have cr : Continuous (read p) := by
    have hn : ∀ x : rimOpen p, ‖x.val.1‖ ≠ 0 := fun x => (pos p x).ne'
    unfold read coord transverse Y
    fun_prop
  exact openInverse cr ho hm g cg (fun x => Subtype.ext (left p x))
    (fun y => (right p (v := y.val) y.property).choose_spec)

lemma product : openProduct (ambient Subtype.val) (charts L.smooth) (p.foot ∘ read p) := by
  refine ⟨openWithin p.footFull.1 (openRead p)
    (Surgery.open_wide a.dim p.foot p.footFull.1) ?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact small p x
  intro z n s f x _
  refine Iff.trans ?_ (p.footFull.2 _ n s (read p ∘ f) x rfl)
  constructor
  · intro h
    exact Surgery.Radial.ambient_comp h (g := raw p.axes)
      (isOpen_ne_fun continuous_fst continuous_const)
      (norm_pos_iff.mp (pos p (f x))) (smoothRaw p.axes)
  · intro h
    have hy : 0 < 3 + (p.axes.split (read p (f x)).2.val).1 := by
      simp [read,coord,transverse,Y,show 0 < ‖(f x).val.1‖^2 from pow_pos (pos p (f x)) 2]
    have hw := Surgery.Radial.ambient_comp h (g := write p.axes)
      (isOpen_lt continuous_const (continuous_const.add (p.axes.split.continuous.comp continuous_snd).fst))
      hy (smoothWrite p.axes)
    obtain ⟨U,ho,hx,b,hb,he⟩ := hw
    exact ⟨U,ho,hx,b,hb,he.mono fun y e => e.trans (left p (f y))⟩

lemma nonpos_bound (x : rimOpen p) (hx : longitude x.val.2 (x.val.1,0) ≤ 0)
    (z : complement a) (he : p.foot (read p x) = z.val) :
    ∃ v, J.keep z = p.j v ∧ long p.D v.1 v.2.val < p.σ := by
  have hn : ‖(read p x).2.val‖ ≤ 1 := by
    change ‖coord p.axes x.val‖ ≤ 1
    nlinarith [sq p.axes x.val]
  let v : Wall k (q+1) := ((read p x).1,⟨_,hn⟩)
  have hv : a.a v = z.val := (p.footEq v).symm.trans he
  have hb : ‖v.2.val‖ = 1 :=
    le_antisymm hn (not_lt.mp (fun h => z.property ⟨v,h,hv⟩))
  let r : Rim k (q+1) := (v.1,⟨_,hb⟩)
  refine ⟨includeWall p.hb (rim r.swap),?_,?_⟩
  · rw [p.extendsFree]
    exact (J.meet _ _).mpr ⟨r,hv.symm,rfl⟩
  · change p.D _ * (‖v.1.val‖^2 - 1) < p.σ
    rw [v.1.property]
    nlinarith [p.w.property,p.cut]
end Foot

/-- On this open subset of the plane the already transported disks give
the required chart, including the inverse smoothness test. -/
def angular : Set (V k × V q) := rimOpen p ∩ range (flat p.T p.ρ)

lemma angular_iff (x : V k × V q) :
    x ∈ angular p ↔ x ∈ rimOpen p ∧ ‖x.2‖ < p.ρ ∧ ‖x.1‖^2 < 3 ∧
      p.w.val < longitude x.2 (x.1,0) := by
  rw [angular,p.old.2.2.1]
  rfl

lemma angularChart :
    ∃ i : angular p → complement a,
      openProduct (ambient Subtype.val) (charts L.smooth) (Subtype.val ∘ i) ∧
      ∀ x, (i x).val ∉ range a.a ∧ p.axial (x.val.1,0,x.val.2) (J.keep (i x)) ∧
      ∃ v, J.keep (i x) = p.j v ∧ long p.D v.1 v.2.val < p.σ := by
  obtain ⟨ho,hf,_,j,hj,hprod⟩ := p.old
  have ha : IsOpen (angular p) := by
    refine IsOpen.inter ?_ hf.isOpen_range
    unfold rimOpen longitude P Y
    exact isOpen_lt (by fun_prop) continuous_const
  choose g hg using (fun x : angular p => (show ∃ y, flat p.T p.ρ y = x.val from x.property.2))
  have eg : IsOpenEmbedding g := by
    apply IsOpenEmbedding.of_comp g hf
    rw [show flat p.T p.ρ ∘ g = Subtype.val from funext hg]
    exact ha.isOpenEmbedding_subtypeVal
  refine ⟨j ∘ g,⟨hprod.1.comp eg,?_⟩,?_⟩
  · intro z n s f y _
    have he : flat p.T p.ρ ∘ (g ∘ f) = Subtype.val ∘ f := funext fun t => hg (f t)
    have ht := hprod.2 _ n s (g ∘ f) y rfl
    simp only [ambient] at ht ⊢
    rw [he] at ht
    exact ht
  intro x
  let b := g x
  obtain ⟨hjx,hout,hzero⟩ := hj b
  have hflat : ((edge p.T p.ρ b.val).1,p.ρ • b.val.2.val) = x.val := hg x
  have h1 := congrArg Prod.fst hflat
  have h2 := congrArg Prod.snd hflat
  dsimp only at h1 h2
  have he : edge p.T p.ρ b.val = (x.val.1,0) := Prod.ext h1 hzero
  have hcut : longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val) < p.σ := by
    rw [he,h2]
    exact x.property.1
  obtain ⟨y,hy,hey⟩ := (p.exterior b.val).1.mp hcut.le
  have hw := p.central b.val.2 y (hy.trans p.gap.le)
  dsimp only at hw
  rw [← hey,Prod.mk.eta,h2,he] at hw
  obtain ⟨v,hv,hr,hsp,hd,⟨t,ht,et,s,hs,es⟩,hl,_⟩ := hw
  have eq : J.keep ((j ∘ g) x) = p.j v := hjx.trans hv
  refine ⟨hout,⟨v,eq,hr,hsp,hd,⟨t/s,div_pos ht hs,?_⟩,hl⟩,v,eq,?_⟩
  · change v.2.val = (t/s) • x.val.1
    change x.val.1 = s • y at es
    rw [es,smul_smul,div_mul_cancel₀ _ hs.ne',et]
  · rw [hl]
    exact x.property.1

/-- The full strictly exterior part of the free chart below the cut. -/
def outer : Set (Wide (q+1) k p.b) :=
  {v | 1 < ‖v.2.val‖ ∧ long p.D v.1 v.2.val < p.σ}

lemma outer_open : IsOpen (outer p) := by
  have hc := p.smooth.continuous
  have h : Continuous (fun v : Wide (q+1) k p.b => ‖v.2.val‖) := by fun_prop
  have e : Continuous (fun v : Wide (q+1) k p.b => long p.D v.1 v.2.val) := by
    unfold long
    fun_prop
  exact (isOpen_lt continuous_const h).inter (isOpen_lt e continuous_const)

lemma outer_lt (v : outer p) : ‖v.val.2.val‖ < p.b := by
  obtain ⟨h1,h2⟩ := v.property
  unfold long at h2
  have ht : 0 < ‖v.val.2.val‖^2 - 1 := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr (p.large v.val.1.val)) ht,p.edgeRoom,p.hb]

lemma outer_keep (v : outer p) :
    ∃ z : complement a, J.keep z = p.j v.val ∧ z.val ∉ range a.a := by
  have hn : p.j v.val ∉ range J.insert := by
    rintro ⟨b,hb⟩
    rw [← p.extendsFree] at hb
    have he := p.full.1.injective hb
    have h : ‖v.val.2.val‖ ≤ 1 := he ▸ (show ‖(includeWall p.hb b).2.val‖ ≤ 1 from b.2.property)
    exact (not_lt.mpr h) v.property.1
  obtain ⟨z,hz⟩ : p.j v.val ∈ range J.keep := by
    obtain ⟨z,hz⟩ := J.quotientMap.surjective (p.j v.val)
    cases z with
    | inl z => exact ⟨z,hz⟩
    | inr z => exact (hn ⟨z,hz⟩).elim
  refine ⟨z,hz,?_⟩
  rintro ⟨b,hb⟩
  have hu : ‖b.2.val‖ = 1 :=
    le_antisymm b.2.property (not_lt.mp (fun h => z.property ⟨b,h,hb⟩))
  let r : Rim k (q+1) := (b.1,⟨_,hu⟩)
  exact hn ⟨rim r.swap,((J.meet _ _).mpr ⟨r,hb.symm,rfl⟩).symm.trans hz⟩

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

lemma outerChart :
    ∃ i : outer p → complement a,
      openProduct (ambient (fun v => (v.val.1.val,v.val.2.val))) (charts L.smooth)
        (Subtype.val ∘ i) ∧
      ∀ v, J.keep (i v) = p.j v.val ∧ (i v).val ∉ range a.a := by
  choose i hi using outer_keep p
  have he : J.keep ∘ i = p.j ∘ Subtype.val := funext fun v => (hi v).1
  have hj : IsOpenEmbedding (J.keep ∘ i) := by
    rw [he]
    refine openWithin p.full.1 (outer_open p).isOpenEmbedding_subtypeVal
      (Surgery.open_wide (L := M) (by rw [Nat.add_comm]; exact a.dim) p.j p.full.1) ?_
    rintro _ ⟨v,rfl⟩
    exact outer_lt p v
  have ei : IsOpenEmbedding i := by
    refine ⟨J.kept.of_comp_iff.mp hj.isEmbedding,?_⟩
    rw [show range i = J.keep ⁻¹' range (J.keep ∘ i) by
      rw [range_comp,Set.preimage_image_eq _ J.kept.injective]]
    exact hj.isOpen_range.preimage J.kept.continuous
  let : T2Space L.X := L.smooth.topologicalManifold.hausdorff
  have hc : IsClosed (range a.a) := (isCompact_range a.emb.continuous).isClosed
  have ho : IsOpen (Subtype.val '' {z : complement a | z.val ∉ range a.a}) := by
    convert hc.isOpen_compl using 1
    ext y
    constructor
    · rintro ⟨z,h,rfl⟩
      exact h
    · intro h
      exact ⟨⟨y,fun ⟨v,_,hv⟩ => h ⟨v,hv⟩⟩,h,rfl⟩
  refine ⟨i,⟨openWithin IsEmbedding.subtypeVal ei ho ?_,?_⟩,hi⟩
  · rintro _ ⟨v,rfl⟩
    exact (hi v).2
  intro z n s f x _
  have ht := J.keepSmooth _ n s (i ∘ f) x rfl
  rw [← Function.comp_assoc,he] at ht
  exact (p.full.2 _ n s (Subtype.val ∘ f) x rfl).trans ht.symm


/-- The literal foot is already inside the prescribed short free collar
on a uniform strip. This includes the rim itself. -/
lemma shortFoot :
    ∃ ε : ℝ, 0 < ε ∧ ε < p.w.val ∧ ∀ x : rimOpen p,
      longitude x.val.2 (x.val.1,0) < ε → ∀ z : complement a,
      p.foot (Foot.read p x) = z.val →
      ∃ v, J.keep z = p.j v ∧ ‖v.2.val‖ < p.b ∧ long p.D v.1 v.2.val < p.w.val := by
  let V₀ := {v : Wide (q+1) k p.b | ‖v.2.val‖ < p.b ∧ long p.D v.1 v.2.val < p.w.val}
  have hv : IsOpen V₀ := by
    have hc := p.smooth.continuous
    have hn : Continuous (fun v : Wide (q+1) k p.b => ‖v.2.val‖) := by fun_prop
    have hl : Continuous (fun v : Wide (q+1) k p.b => long p.D v.1 v.2.val) := by
      unfold long
      fun_prop
    exact (isOpen_lt hn continuous_const).inter (isOpen_lt hl continuous_const)
  have hj : IsOpen (p.j '' V₀) := by
    have h := openWithin p.full.1 hv.isOpenEmbedding_subtypeVal
      (Surgery.open_wide (L := M) (by rw [Nat.add_comm]; exact a.dim) p.j p.full.1)
      (by rintro _ ⟨v,rfl⟩; exact v.property.1)
    simpa only [range_comp,Subtype.range_val] using h.isOpen_range
  let B := (J.keep ⁻¹' (p.j '' V₀))ᶜ
  let A := p.foot ⁻¹' (Subtype.val '' B)
  have ha : IsCompact A := by
    have hb : IsClosed B := (hj.preimage J.kept.continuous).isClosed_compl
    have hc : IsClosed (complement a) := (Surgery.open_foot a).isClosed_compl
    exact (((hc.isClosedEmbedding_subtypeVal.isClosedMap B hb).preimage
      p.footFull.1.continuous)).isCompact
  let f := fun v : Wide k (q+1) p.R => ‖v.2.val‖^2 - 1
  have hp (v) (hv : v ∈ A) : 0 < f v := by
    obtain ⟨z,hz,he⟩ := hv
    by_contra! hn
    have h : ‖v.2.val‖ ≤ 1 := by unfold f at hn; nlinarith [norm_nonneg v.2.val]
    let y : Wall k (q+1) := (v.1,⟨_,h⟩)
    have hy : a.a y = z.val := (p.footEq y).symm.trans he.symm
    have hu : ‖y.2.val‖ = 1 :=
      le_antisymm h (not_lt.mp (fun ht => z.property ⟨y,ht,hy⟩))
    let r : Rim k (q+1) := (y.1,⟨_,hu⟩)
    apply hz
    refine ⟨includeWall p.hb (rim r.swap),⟨?_,?_⟩,?_⟩
    · exact y.1.property.trans_lt p.hb
    · change p.D _ * (‖y.1.val‖^2 - 1) < p.w.val
      rw [y.1.property,one_pow,sub_self,mul_zero]
      exact p.w.property
    rw [p.extendsFree]
    exact ((J.meet _ _).mpr ⟨r,hy.symm,rfl⟩).symm
  obtain ⟨ε,hε,hw,hm⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < p.w.val ∧ ∀ v ∈ A, ε ≤ f v := by
    by_cases h : A.Nonempty
    · obtain ⟨v,hv,hm⟩ := ha.exists_isMinOn h (show Continuous f by unfold f; fun_prop).continuousOn
      obtain ⟨e,he,he'⟩ := exists_between (lt_min p.w.property (hp v hv))
      exact ⟨e,he,(lt_min_iff.mp he').1,fun _ h => (lt_min_iff.mp he').2.le.trans (hm h)⟩
    obtain ⟨e,he,he'⟩ := exists_between p.w.property
    exact ⟨e,he,he',fun v hv => (h ⟨v,hv⟩).elim⟩
  refine ⟨ε,hε,hw,fun x hx z he => ?_⟩
  have hz : J.keep z ∈ p.j '' V₀ := by
    by_contra h
    have hc := hm (Foot.read p x) ⟨z,h,he.symm⟩
    change ε ≤ ‖Foot.coord p.axes x.val‖^2 - 1 at hc
    linarith [Foot.sq p.axes x.val]
  obtain ⟨v,hv,he⟩ := hz
  exact ⟨v,he.symm,hv⟩
namespace Join
def t (x : rimOpen p) := longitude x.val.2 (x.val.1,0)
lemma ct : Continuous (t p) := by unfold t longitude P Y; fun_prop

def outside : Set (rimOpen p) := {x | 0 < t p x}

structure Extension where
  v : outside p → outer p
  product : openProduct (ambient (fun x => x.val.val))
    (ambient (fun y => (y.val.1.val,y.val.2.val))) v
  near : ∃ ε : ℝ, 0 < ε ∧ ∀ x : outside p, t p x.val < ε →
    ∃ z : complement a, z.val = p.foot (Foot.read p x.val) ∧ J.keep z = p.j (v x).val
  axis : ∀ x : outside p, x.val.val ∈ angular p →
    p.axial (x.val.val.1,0,x.val.val.2) (p.j (v x).val)

variable {p}

private lemma localTest {A : Type} [TopologicalSpace A] (f : A → rimOpen p)
    (hf : IsOpenEmbedding f) {j : rimOpen p → L.X} (hj : IsOpenEmbedding j)
    (h : ∀ x, matchesAt (ambient (Subtype.val ∘ f)) (charts L.smooth) (j ∘ f) x)
    (x : A) : matchesAt (ambient Subtype.val) (charts L.smooth) j (f x) := by
  intro m s g z hg
  have hc : ContinuousAt g z → (ambient Subtype.val s g z ↔ charts L.smooth s (j ∘ g) z) := by
    intro hc
    let : Nonempty A := ⟨x⟩
    let r := (hf.toOpenPartialHomeomorph f).symm ∘ g
    have he : f ∘ r =ᶠ[𝓝 z] g := by
      filter_upwards [hc.eventually (hf.isOpen_range.eventually_mem ⟨x,hg.symm⟩)] with y hy
      exact hf.toOpenPartialHomeomorph_right_inv _ hy
    have ha : ambient Subtype.val s g z ↔ ambient (Subtype.val ∘ f) s r z := by
      constructor
      · rintro ⟨V,hV,hz,b,hb,e⟩
        exact ⟨V,hV,hz,b,hb,e.trans (he.symm.fun_comp Subtype.val)⟩
      rintro ⟨V,hV,hz,b,hb,e⟩
      exact ⟨V,hV,hz,b,hb,e.trans (he.fun_comp Subtype.val)⟩
    exact ha.trans ((h _ m s r z rfl).trans (DGlue.chartsCongr L.smooth (he.fun_comp j)))
  constructor
  · intro ha
    refine (hc ?_).mp ha
    obtain ⟨U,hU,hz,G,hG,he⟩ := ha
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact ((hG.continuousOn.continuousAt (hU.mem_nhds hz)).comp
      continuousAt_subtype_val).congr he
  exact fun ha => (hc (hj.isInducing.continuousAt_iff.mpr ha.1)).mpr ha

lemma finish (E : Extension p) :
    ∃ R : Annulus p, ∀ v : Wall k (q+1),
      let x := block p.axes (v.1.val,v.2.val)
      ∃ y : rimOpen p, y.val = (x.1,x.2.2) ∧ R.put y = a.a v := by
  classical
  obtain ⟨i,hi,he⟩ := outerChart p
  obtain ⟨ε,hε,hnear⟩ := E.near
  let O := outside p
  let U := {x : rimOpen p | t p x < ε}
  have hu : IsOpen U := isOpen_lt (ct p) continuous_const
  have ho : IsOpen O := isOpen_lt continuous_const (ct p)
  let j : rimOpen p → L.X := fun x =>
    if h : x ∈ O then (i (E.v ⟨x,h⟩)).val else p.foot (Foot.read p x)
  have jo (x : O) : j x.val = (i (E.v x)).val := dite_eq_left x.property
  have ju (x : U) : j x.val = p.foot (Foot.read p x.val) := by
    by_cases hx : x.val ∈ O
    · obtain ⟨z,hz,hj⟩ := hnear ⟨_,hx⟩ x.property
      exact (jo ⟨_,hx⟩).trans ((congrArg Subtype.val
        (J.kept.injective ((he _).1.trans hj.symm))).trans hz)
    exact dite_eq_right hx
  have po : openProduct (ambient (fun x : O => x.val.val)) (charts L.smooth)
      (j ∘ Subtype.val) := by
    rw [show j ∘ (Subtype.val : O → _) = (Subtype.val ∘ i) ∘ E.v from funext jo]
    exact ⟨hi.1.comp E.product.1,fun x n s f y hy =>
      (E.product.2 x n s f y hy).trans (hi.2 _ n s (E.v ∘ f) y rfl)⟩
  have pu : openProduct (ambient (fun x : U => x.val.val)) (charts L.smooth)
      (j ∘ Subtype.val) := by
    rw [show j ∘ (Subtype.val : U → _) = (p.foot ∘ Foot.read p) ∘ Subtype.val from funext ju]
    exact ⟨(Foot.product p).1.comp hu.isOpenEmbedding_subtypeVal,fun _ n s f y _ =>
      (Foot.product p).2 _ n s (Subtype.val ∘ f) y rfl⟩
  have cover (x : rimOpen p) : x ∈ O ∨ x ∈ U := by
    change 0 < t p x ∨ t p x < ε
    by_cases h : 0 < t p x
    · exact .inl h
    exact .inr ((le_of_not_gt h).trans_lt hε)
  have hj : IsOpenEmbedding j := by
    have hn (x : rimOpen p) : Filter.map j (𝓝 x) = 𝓝 (j x) := by
      rcases cover x with h|h
      · rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x,h⟩,Filter.map_map]
        exact po.1.map_nhds_eq _
      rw [← hu.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x,h⟩,Filter.map_map]
      exact pu.1.map_nhds_eq _
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_iff_continuousAt.mpr fun x => (hn x).le) ?_
      (isOpenMap_iff_nhds_le.mpr fun x => (hn x).ge)
    have inside (x : rimOpen p) (hx : x ∉ O) : j x ∈ range a.a := by
      have ht : longitude x.val.2 (x.val.1,0) ≤ 0 := le_of_not_gt hx
      have h : ‖(Foot.read p x).2.val‖ ≤ 1 := by
        change ‖Foot.coord p.axes x.val‖ ≤ 1
        nlinarith [Foot.sq p.axes x.val]
      exact ⟨((Foot.read p x).1,⟨_,h⟩),(p.footEq _).symm.trans (show j x = p.foot (Foot.read p x) from dite_eq_right hx).symm⟩
    have out (x : rimOpen p) (hx : x ∈ O) : j x ∉ range a.a := by
      rw [show j x = _ from jo ⟨_,hx⟩]
      exact (he _).2
    intro x y h
    by_cases hx : x ∈ O
    · by_cases hy : y ∈ O
      · exact congrArg Subtype.val (po.1.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)
      exact (out x hx (h.symm ▸ inside y hy)).elim
    by_cases hy : y ∈ O
    · exact (out y hy (h ▸ inside x hx)).elim
    exact (Foot.product p).1.injective ((dite_eq_right hx).symm.trans (h.trans (dite_eq_right hy)))
  have hp : openProduct (ambient Subtype.val) (charts L.smooth) j := by
    refine ⟨hj,fun x => ?_⟩
    rcases cover x with h|h
    · exact localTest _ ho.isOpenEmbedding_subtypeVal hj po.2 ⟨x,h⟩
    exact localTest _ hu.isOpenEmbedding_subtypeVal hj pu.2 ⟨x,h⟩
  refine ⟨⟨j,hp,?_,?_⟩,?_⟩
  · intro x z hz
    by_cases hx : x ∈ O
    · let v := E.v ⟨x,hx⟩
      have ez : i v = z := Subtype.ext ((jo ⟨x,hx⟩).symm.trans hz)
      exact ⟨v.val,ez ▸ (he v).1,v.property.2⟩
    exact Foot.nonpos_bound p x (le_of_not_gt hx) z ((dite_eq_right hx).symm.trans hz)
  · intro x h2 h1 h
    let u : O := ⟨x,p.w.property.trans h⟩
    refine ⟨i (E.v u),jo u,?_⟩
    rw [(he _).1]
    exact E.axis u ((angular_iff p _).mpr ⟨x.property,h2,h1,h⟩)
  intro v
  obtain ⟨y,hy,heq⟩ := Foot.marked p v
  refine ⟨y,hy,?_⟩
  have hn : y ∉ O := by
    intro h
    have hs : Foot.read p y = includeWall p.hR v :=
      p.footFull.1.injective (heq.trans (p.footEq v).symm)
    have hb : ‖Foot.coord p.axes y.val‖ ≤ 1 := by
      change ‖(Foot.read p y).2.val‖ ≤ 1
      rw [hs]
      exact v.2.property
    change 0 < longitude y.val.2 (y.val.1,0) at h
    nlinarith [Foot.sq p.axes y.val,norm_nonneg (Foot.coord p.axes y.val)]
  exact (show j y = _ from dite_eq_right hn).trans heq

end Join
end JointTopology.Cancellation.SignedChart.PlaneChart

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Join
open HandleData SurgeryData RimData Filter Set Topology SmoothManifolds
open Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
set_option maxHeartbeats 800000
variable {k q : ℕ} [NeZero k] [NeZero q]

abbrev Base (k q : ℕ) := Rim k (q+1)
abbrev Tube (k q : ℕ) (r : ℝ) := Base k q × Ico (0:ℝ) r
def bp (k q : ℕ) : Plots (Base k q) :=
  ambient (fun x => (x.1.val,x.2.val))
def tp (k q : ℕ) (r : ℝ) : Plots (Tube k q r) :=
  pair (bp k q) (ambient Subtype.val)

omit [NeZero k] [NeZero q] in
lemma baseCont {m} {s : Set (ModelData.Euclidean m)} {f : s → Base k q} {x : s}
    (h : bp k q s f x) : ContinuousAt f x := by
  change Good x (fun y => ((f y).1.val,(f y).2.val)) at h
  exact (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germFst h))).prodMk_nhds
    (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous (germSnd h)))

omit [NeZero k] in
lemma baseCover : TestedCover (k-1+(q-1)+1) (bp k q) ∅ := by
  intro z
  obtain ⟨c,hc,tc⟩ := sphereCoord z.1
  obtain ⟨b,hb,tb⟩ := sphereCoord z.2
  refine interiorMarked (Q := bp k q) (B := ∅) (z := z) (c.prod b) ⟨hc,hb⟩ ?_ ?_
    (by simp)
  · simp [Module.finrank_prod]
    have := NeZero.pos q
    omega
  intro m s f x hx
  refine Iff.trans (b := ContinuousAt f x ∧ bp k q s f x) ⟨fun h => ⟨baseCont h,h⟩,And.right⟩ ?_
  refine and_congr_right fun hf => ?_
  change Good x (fun y => ((f y).1.val,(f y).2.val)) ↔
    Good x (fun y => (c (f y).1,b (f y).2))
  rw [goodPair,goodPair,tc _ x hf.fst hx.1,tb _ x hf.snd hx.2]

variable {r w ε : ℝ}
def up (x : Ico (0:ℝ) r) : Ray := ⟨x.val,x.property.1⟩
lemma upOpen : IsOpenEmbedding (up (r := r)) := by
  have hi : IsEmbedding (up (r := r)) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  refine ⟨hi,?_⟩
  rw [show range (up (r := r)) = {y : Ray | y.val < r} by
    ext y
    exact ⟨by rintro ⟨x,rfl⟩; exact x.property.2,fun h => ⟨⟨y.val,y.property,h⟩,rfl⟩⟩]
  exact isOpen_lt continuous_subtype_val continuous_const

omit [NeZero k] in
lemma tubeCover : TestedCover (k-1+(q-1)+1+1) (tp k q r) {p | p.2.val = 0} := by
  intro z
  obtain ⟨c,hc,tc⟩ := sphereCoord z.1.1
  obtain ⟨b,hb,tb⟩ := sphereCoord z.1.2
  let : Nonempty (Ico (0:ℝ) r) := ⟨z.2⟩
  let e := (upOpen (r := r)).toOpenPartialHomeomorph
  refine faceMarked (Q := tp k q r) (B := {p | p.2.val = 0}) (z := z)
    ((c.prod b).prod e) ⟨⟨hc,hb⟩,mem_univ _⟩ ?_ ?_ (fun _ _ => Iff.rfl)
  · simp [Module.finrank_prod]
    have := NeZero.pos q
    omega
  intro m s f x hx
  have ct (h : tp k q r s f x) : ContinuousAt f x :=
    (baseCont h.1).prodMk_nhds (IsInducing.subtypeVal.continuousAt_iff.mpr
      (germContinuous (f := fun y => (f y).2.val) h.2))
  refine Iff.trans (b := ContinuousAt f x ∧ tp k q r s f x) ⟨fun h => ⟨ct h,h⟩,And.right⟩ ?_
  refine and_congr_right fun hf => ?_
  change (Good x (fun y => ((f y).1.1.val,(f y).1.2.val)) ∧ Good x (fun y => (f y).2.val)) ↔
    Good x (fun y => ((c (f y).1.1,b (f y).1.2),(f y).2.val))
  rw [goodPair,goodPair,goodPair,tc _ x hf.fst.fst hx.1.1,tb _ x hf.fst.snd hx.1.2]

attribute [local instance] Surgery.Radial.sphereCompact

omit [NeZero k] in
/-- Extend a change of collars to the whole cylinder, keeping the
coordinates fixed at and beyond the specified positive height. -/
lemma correct (he : 0 < ε) (hw : 0 < w) (hr : 0 < r)
    (g : Tube k q ε → Tube k q r) (hg : openProduct (tp k q ε) (tp k q r) g)
    (h0 : ∀ x, g (x,⟨0,le_rfl,he⟩) = (x,⟨0,le_rfl,hr⟩)) :
    ∃ (F : Tube k q r ≃ₜ Tube k q r) (δ : ℝ),
      openProduct (tp k q r) (tp k q r) F ∧
      (∀ y, w ≤ y.2.val → F y = y) ∧
      (∀ y, (F y).2.val = 0 ↔ y.2.val = 0) ∧
      0 < δ ∧ δ ≤ ε ∧
      ∀ x (s : Ico (0:ℝ) r) (t : Ico (0:ℝ) ε), s.val = t.val → s.val < δ →
        F (x,s) = g (x,t) := by
  obtain ⟨S,_,hs⟩ := (baseCover (k := k) (q := q)).build
  obtain ⟨T,hb,ht⟩ := (tubeCover (k := k) (q := q) (r := r)).build
  let W : Body (k-1+(q-1)+1+1) := ⟨Tube k q r,.halfSpace,T⟩
  let i : Base k q → W.X := fun x => (x,⟨0,le_rfl,hr⟩)
  let c : Collar S W i :=
    { width := r
      pos := hr
      j := id
      base := fun _ => rfl
      inward := fun y => by change y ∈ boundary T ↔ _; rw [hb]; rfl
      product := by
        refine ⟨IsOpenEmbedding.id,fun _ m s f x _ => ?_⟩
        exact (and_congr (hs s (Prod.fst ∘ f) x) Iff.rfl).trans (ht s f x).symm }
  let d : Collar S W i :=
    { width := ε
      pos := he
      j := g
      base := h0
      inward := by
        intro y
        change g y ∈ boundary T ↔ y.2.val = 0
        rw [hb]
        change (g y).2.val = 0 ↔ _
        constructor
        · intro h
          have e : g y = g ((g y).1,⟨0,le_rfl,he⟩) := by
            rw [h0]
            exact Prod.ext rfl (Subtype.ext h)
          exact congrArg (fun z => z.2.val) (hg.1.injective e)
        · intro h
          rw [show y = (y.1,⟨0,le_rfl,he⟩) from Prod.ext rfl (Subtype.ext h),h0]
      product := by
        refine ⟨hg.1,fun _ m s f x _ => ?_⟩
        exact (and_congr (hs s (Prod.fst ∘ f) x) Iff.rfl).trans
          ((hg.2 _ m s f x rfl).trans (ht s (g ∘ f) x).symm) }
  let U : Set (Tube k q r) := {y | y.2.val < w}
  have ho : IsOpen U := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have sub : i '' univ ⊆ U := by rintro _ ⟨x,_,rfl⟩; exact hw
  obtain ⟨f,δ,⟨hf,b,hb',hl,hr'⟩,supp,fix,hδ,_,hd,eq⟩ :=
    CollarComparison.compareCollars c d univ isCompact_univ U ho sub
  let F : Tube k q r ≃ₜ Tube k q r :=
    { toFun := f
      invFun := b
      left_inv := hl
      right_inv := hr'
      continuous_toFun := continuous_iff_continuousAt.mpr fun x => (hf x).1
      continuous_invFun := continuous_iff_continuousAt.mpr fun x => (hb' x).1 }
  refine ⟨F,δ,⟨F.isOpenEmbedding,?_⟩,?_,?_,hδ,hd,fun x s t => eq x (mem_univ _) s t⟩
  · intro _ m s u x _
    refine (ht s u x).symm.trans (Iff.trans ?_ (ht s (F ∘ u) x))
    refine ⟨fun h => Surgery.Track.pushChart hf h,fun h => ?_⟩
    exact CollarComparison.charts_congr (Surgery.Track.pushChart hb' h)
      (Eventually.of_forall (fun y => hl (u y)))
  · intro y hy
    by_contra h
    exact (not_lt.mpr hy) (supp (subset_closure (show y ∈ {z | f z ≠ z} from h)))
  · have fixed (y : Tube k q r) (h : y.2.val = 0) : F y = y :=
      fix (show y ∈ i '' univ from ⟨y.1,mem_univ _,Prod.ext rfl (Subtype.ext h.symm)⟩)
    intro y
    constructor
    · intro h
      rwa [← F.injective (fixed (F y) h)]
    · intro h
      rw [fixed y h,h]

open FramedExpansion FirstChart
open Radial (longitude)
open Surgery.Remark
variable {d : ℕ} {L M : Closed.{u} d} {a : Framing L k (q+1)}
  {N : Framing M (k+1) q} {J : Replacement a M} (p : Prepared J N)

lemma σpos : 0 < p.σ := by linarith [p.cut,p.w.property]

/-- Two parametrizations of the exterior, including their common rim. -/
structure Model where
  old : Tube k q p.σ → rimOpen p
  free : Tube k q p.σ → Wide (q+1) k p.b
  oldEmb : IsEmbedding old
  freeEmb : IsEmbedding free
  oldTest : Preserves (tp k q p.σ) (ambient Subtype.val) old
  freeTest : Preserves (tp k q p.σ) (ambient (fun v => (v.1.val,v.2.val))) free
  oldTime : ∀ x, t p (old x) = x.2.val
  freeTime : ∀ x, long p.D (free x).1 (free x).2.val = x.2.val
  oldAll : ∀ y : rimOpen p, 0 ≤ t p y → y ∈ range old
  freeAll : ∀ v : Wide (q+1) k p.b, 1 ≤ ‖v.2.val‖ → long p.D v.1 v.2.val < p.σ →
    v ∈ range free
  oldBase : ∀ b, p.foot (Foot.read p (old (b,⟨0,le_rfl,σpos p⟩))) = a.a (rim b)
  freeBase : ∀ b, p.j (free (b,⟨0,le_rfl,σpos p⟩)) = J.insert (rim b.swap)
  rule : ∀ x, (old x).val ∈ angular p →
    p.axial ((old x).val.1,0,(old x).val.2) (p.j (free x))

lemma footSide (y : rimOpen p) :
    p.foot (Foot.read p y) ∈ complement a ↔ 0 ≤ t p y := by
  have hs : ‖(Foot.read p y).2.val‖^2 = 1 + t p y := Foot.sq p.axes y.val
  constructor
  · intro h
    by_contra! hn
    have h1 : ‖(Foot.read p y).2.val‖ < 1 := by nlinarith
    exact h ⟨((Foot.read p y).1,⟨_,h1.le⟩),h1,(p.footEq _).symm⟩
  rintro h ⟨v,hv,he⟩
  have eq := p.footFull.1.injective ((p.footEq v).trans he)
  rw [← eq] at hs
  change ‖v.2.val‖^2 = _ at hs
  change ‖v.2.val‖ < 1 at hv
  nlinarith [norm_nonneg v.2.val]

def keptPoint (B : Model p) (x : Tube k q p.σ) : complement a :=
  ⟨_,(footSide p (B.old x)).mpr (by rw [B.oldTime]; exact x.2.property.1)⟩

lemma keptOpen (B : Model p) : IsOpenEmbedding (keptPoint p B) := by
  have e : Subtype.val ∘ keptPoint p B = (p.foot ∘ Foot.read p) ∘ B.old := rfl
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp ((Foot.product p).1.isEmbedding.comp B.oldEmb),?_⟩
  have hr : range (keptPoint p B) = Subtype.val ⁻¹' range (p.foot ∘ Foot.read p) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨B.old x,rfl⟩
    rintro ⟨y,hy⟩
    have hz : p.foot (Foot.read p y) ∈ complement a := by change (p.foot ∘ Foot.read p) y ∈ _; rw [hy]; exact z.property
    obtain ⟨x,rfl⟩ := B.oldAll y ((footSide p y).mp hz)
    exact ⟨x,Subtype.ext hy⟩
  rw [hr]
  exact (Foot.product p).1.isOpen_range.preimage continuous_subtype_val

lemma freeKept (B : Model p) (x : Tube k q p.σ) : p.j (B.free x) ∈ range J.keep := by
  rcases x.2.property.1.eq_or_lt with h|h
  · have ex : x = (x.1,⟨0,le_rfl,σpos p⟩) := Prod.ext rfl (Subtype.ext h.symm)
    rw [ex,B.freeBase]
    exact ⟨keptPoint p B (x.1,⟨0,le_rfl,σpos p⟩),
      (J.meet _ _).mpr ⟨x.1,B.oldBase _,rfl⟩⟩
  have hn : 1 < ‖(B.free x).2.val‖ := by
    have hh := B.freeTime x
    unfold long at hh
    by_contra! he
    have hl : ‖(B.free x).2.val‖^2 - 1 ≤ 0 := by nlinarith [norm_nonneg (B.free x).2.val]
    exact h.not_ge (hh ▸ mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ p.D (B.free x).1.val by linarith [p.large (B.free x).1.val]) hl)
  obtain ⟨z,hz,_⟩ := outer_keep p ⟨B.free x,hn,by rw [B.freeTime]; exact x.2.property.2⟩
  exact ⟨z,hz⟩

def shorten (h : ε ≤ r) (x : Tube k q ε) : Tube k q r :=
  (x.1,⟨x.2.val,x.2.property.1,x.2.property.2.trans_le h⟩)

omit [NeZero k] [NeZero q] in
lemma shortenOpen (h : ε ≤ r) :
    openProduct (tp k q ε) (tp k q r) (shorten h) := by
  have he : IsOpenEmbedding (shorten (k := k) (q := q) h) := by
    let j : Tube k q r → Base k q × ℝ := fun y => (y.1,y.2.val)
    have hj : IsEmbedding j := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
    refine ⟨hj.of_comp_iff.mp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal),?_⟩
    rw [show range (shorten (k := k) (q := q) h) = {x | x.2.val < ε} by
      ext x
      exact ⟨by rintro ⟨y,rfl⟩; exact y.2.property.2,fun hx =>
        ⟨(x.1,⟨_,x.2.property.1,hx⟩),rfl⟩⟩]
    exact isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  exact ⟨he,fun _ _ _ _ _ _ => Iff.rfl⟩

/-- Lift the prescribed foot through the kept part of the replacement, then
read its free coordinates on a uniform short collar. -/
lemma transition (B : Model p) :
    ∃ ε : ℝ, ∃ he : 0 < ε, ∃ hs : ε ≤ p.σ, ∃ g : Tube k q ε → Tube k q p.σ,
      openProduct (tp k q ε) (tp k q p.σ) g ∧
      (∀ x, g (x,⟨0,le_rfl,he⟩) = (x,⟨0,le_rfl,σpos p⟩)) ∧
      ∀ x, p.j (B.free (g x)) = J.keep (keptPoint p B (shorten hs x)) := by
  obtain ⟨ε,he,hw,hs⟩ := shortFoot p
  have hσ : ε ≤ p.σ := by linarith [p.cut,p.w.property]
  let z := keptPoint p B ∘ shorten hσ
  have hz : IsOpenEmbedding z := (keptOpen p B).comp (shortenOpen hσ).1
  have ex (x : Tube k q ε) : ∃ y, p.j (B.free y) = J.keep (z x) := by
    let u := shorten hσ x
    have hu : t p (B.old u) < ε := by rw [B.oldTime]; exact x.2.property.2
    obtain ⟨v,hv,_,hl⟩ := hs _ hu (z x) rfl
    have hn : 1 ≤ ‖v.2.val‖ := by
      by_contra! h
      let b : Wall (q+1) k := (v.1,⟨_,h.le⟩)
      have h' : J.keep (z x) = J.insert b := hv.trans (p.extendsFree b)
      obtain ⟨r,_,hr⟩ := (J.meet _ _).mp h'
      have eq : ‖b.2.val‖ = 1 := by rw [hr]; exact r.1.property
      exact h.ne eq
    obtain ⟨y,rfl⟩ := B.freeAll v hn (by linarith [p.cut,p.w.property])
    exact ⟨y,hv.symm⟩
  choose g hg using ex
  have ef := p.full.1.comp B.freeEmb
  refine ⟨ε,he,hσ,g,⟨?_,?_⟩,?_,hg⟩
  · choose l hl using freeKept p B
    have el : IsEmbedding l := J.kept.of_comp_iff.mp (by
      rw [show J.keep ∘ l = p.j ∘ B.free from funext hl]
      exact ef)
    have e : l ∘ g = z := funext fun x => J.kept.injective ((hl _).trans (hg x))
    refine ⟨el.of_comp_iff.mp (by rw [e]; exact hz.isEmbedding),?_⟩
    rw [show range g = l ⁻¹' range z by
      rw [← e,range_comp,preimage_image_eq _ el.injective]]
    exact hz.isOpen_range.preimage el.continuous
  · intro _ m s f x _
    have h := ((shortenOpen (k := k) (q := q) hσ).2 _ m s f x rfl).trans
      ((B.oldTest _ m s (shorten hσ ∘ f) x rfl) |>.trans
        ((Foot.product p).2 _ m s (B.old ∘ shorten hσ ∘ f) x rfl))
    have left := h.trans (J.keepSmooth _ m s (z ∘ f) x rfl)
    have right := (B.freeTest _ m s (g ∘ f) x rfl).trans
      (p.full.2 _ m s (B.free ∘ g ∘ f) x rfl)
    rw [show J.keep ∘ (z ∘ f) = p.j ∘ (B.free ∘ g ∘ f) from
      funext fun y => (hg (f y)).symm] at left
    exact left.trans right.symm
  · intro b
    apply ef.injective
    simp only [Function.comp_apply,hg,B.freeBase]
    exact (J.meet _ _).mpr ⟨b,B.oldBase _,rfl⟩

/-- Correct the free parametrization on a short collar and restrict to
positive heights. The correction fixes the entire prescribed angular band. -/
lemma extension (B : Model p) : Nonempty (Extension p) := by
  obtain ⟨ε,he,hs,g,hg,h0,eq⟩ := transition p B
  obtain ⟨F,δ,hF,fix,zero,hδ,hd,hnear⟩ := correct he p.w.property (σpos p) g hg h0
  choose l hl using fun x : outside p => B.oldAll x.val (le_of_lt x.property)
  have lt (x : outside p) : (l x).2.val = t p x.val := by rw [← B.oldTime,hl]
  have pl : openProduct (ambient (fun x : outside p => x.val.val)) (tp k q p.σ) l := by
    have el : B.old ∘ l = Subtype.val := funext hl
    refine ⟨⟨B.oldEmb.of_comp_iff.mp (by rw [el]; exact IsEmbedding.subtypeVal),?_⟩,?_⟩
    · rw [show range l = {y : Tube k q p.σ | 0 < y.2.val} by
        ext y
        constructor
        · rintro ⟨x,rfl⟩
          rw [mem_ofPred,lt]
          exact x.property
        intro h
        exact ⟨⟨B.old y,show 0 < t p _ by rw [B.oldTime]; exact h⟩,B.oldEmb.injective (hl _)⟩]
      exact isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
    intro _ m s f x _
    have ht := B.oldTest _ m s (l ∘ f) x rfl
    rw [← Function.comp_assoc,el] at ht
    exact ht.symm
  have vmem (x : outside p) : B.free (F (l x)) ∈ outer p := by
    have h : 0 < (F (l x)).2.val := lt_of_le_of_ne (F (l x)).2.property.1
      (fun e => (show 0 < (l x).2.val by rw [lt]; exact x.property).ne ((zero _).mp e.symm).symm)
    refine ⟨?_,by rw [B.freeTime]; exact (F (l x)).2.property.2⟩
    rw [← B.freeTime] at h
    unfold long at h
    by_contra! hn
    have hn' : ‖(B.free (F (l x))).2.val‖^2 - 1 ≤ 0 := by
      nlinarith [norm_nonneg (B.free (F (l x))).2.val]
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos
      (by linarith [p.large (B.free (F (l x))).1.val]) hn')
  let v : outside p → outer p := fun x => ⟨_,vmem x⟩
  refine ⟨⟨v,⟨?_,?_⟩,⟨δ,hδ,?_⟩,?_⟩⟩
  · have ev : IsEmbedding v := IsEmbedding.subtypeVal.of_comp_iff.mp
      (B.freeEmb.comp (F.isEmbedding.comp pl.1.isEmbedding))
    apply ev.isOpenEmbedding_of_surjective
    intro y
    obtain ⟨b,hb⟩ := B.freeAll y.val y.property.1.le y.property.2
    have hb' : 0 < b.2.val := by
      rw [← B.freeTime,hb]
      exact mul_pos (by linarith [p.large y.val.1.val])
        (by nlinarith [y.property.1])
    let a' := F.symm b
    have ha : 0 < a'.2.val := by
      refine lt_of_le_of_ne a'.2.property.1 (fun h => hb'.ne ?_)
      have hh := (zero a').mpr h.symm
      rw [show F a' = b from F.apply_symm_apply _] at hh
      exact hh.symm
    let x : outside p := ⟨B.old a',show 0 < t p _ by rw [B.oldTime]; exact ha⟩
    refine ⟨x,Subtype.ext ?_⟩
    change B.free (F (l x)) = y.val
    rw [show l x = a' from B.oldEmb.injective (hl x),show F a' = b from F.apply_symm_apply _,hb]
  · exact Preserves.comp B.freeTest (Preserves.comp hF.2 pl.2)
  · intro x hx
    let u : Ico (0:ℝ) ε := ⟨(l x).2.val,(l x).2.property.1,by rw [lt]; exact hx.trans_le hd⟩
    refine ⟨keptPoint p B (l x),?_,?_⟩
    · unfold keptPoint
      simp only [hl]
    change _ = p.j (B.free (F (l x)))
    rw [show F (l x) = g ((l x).1,u) from hnear _ _ _ rfl (by rw [lt]; exact hx)]
    have eqx := eq ((l x).1,u)
    rw [show shorten hs ((l x).1,u) = l x from Prod.ext rfl (Subtype.ext rfl)] at eqx
    exact eqx.symm
  · intro x hx
    have h : p.w.val ≤ (l x).2.val := by rw [lt]; exact ((angular_iff p _).mp hx).2.2.2.le
    have hh := B.rule (l x) (by rw [hl]; exact hx)
    rw [hl] at hh
    change p.axial _ (p.j (B.free (F (l x))))
    rw [fix _ h]
    exact hh

namespace Angle
/-- Allocate the height between squared label radius and squared axial coordinate.
Near the poles the label is fixed. Near the equator the axis is fixed. -/
def χ (s : ℝ) := Real.smoothTransition (3*s-1)
def zf (s : ℝ) := χ s / s
def uf (s : ℝ) := (1-χ s)/(1-s)
lemma low {s : ℝ} (h : s ≤ 1/3) : χ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma high {s : ℝ} (h : 2/3 ≤ s) : χ s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma cm : Monotone χ := fun _ _ h => Real.smoothTransition.monotone (by linarith)
lemma cf : ContDiff ℝ ∞ χ := by unfold χ; fun_prop
lemma zsmooth : ContDiff ℝ ∞ zf := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s = 0
  · subst s
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num)] with t ht
    simp [zf,low ht.le]
  exact cf.contDiffAt.div contDiffAt_id hs
lemma usmooth : ContDiff ℝ ∞ uf := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s = 1
  · subst s
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (2:ℝ)/3 < 1 by norm_num)] with t ht
    simp [uf,high ht.le]
  exact (contDiffAt_const.sub cf.contDiffAt).div (contDiffAt_const.sub contDiffAt_id)
    (sub_ne_zero.mpr (Ne.symm hs))
lemma z_mul (s : ℝ) : zf s * s = χ s := by
  by_cases h : s = 0
  · simp [h,low (show (0:ℝ) ≤ 1/3 by norm_num)]
  exact div_mul_cancel₀ _ h
lemma u_mul (s : ℝ) : uf s * (1-s) = 1-χ s := by
  by_cases h : s = 1
  · simp [h,high (show (2:ℝ)/3 ≤ 1 by norm_num)]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))
lemma zpos {t s : ℝ} (h : 0 ≤ t) (hs : 0 ≤ s) : 0 < 1+t*zf s :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg h (div_nonneg (Real.smoothTransition.nonneg _) hs))
lemma upos {t s : ℝ} (h : 0 ≤ t) (hs : s ≤ 1) : 0 < 1+t*uf s :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg h
    (div_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (sub_nonneg.mpr hs)))

/-- Retain height when changing squared label radius. The second coordinate
is strictly increasing at every nonnegative height, including zero. -/
def track (a : ℝ × ℝ) := (a.1,a.2+a.1*χ a.2)
lemma trackMono {t : ℝ} (h : 0 ≤ t) : StrictMono (fun s => s+t*χ s) :=
  fun _ _ hab => add_lt_add_of_lt_of_le hab (mul_le_mul_of_nonneg_left (cm hab.le) h)
lemma smoothTrack : ContDiff ℝ ∞ track :=
  contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.mul (cf.comp contDiff_snd)))

lemma localInv (a : ℝ × ℝ) (ha : 0 ≤ a.1) :
    ∃ j : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), a ∈ j.source ∧
      (j : _ → _) = track ∧ ContDiffOn ℝ ∞ j.symm j.target := by
  apply Surgery.Radial.smoothInverse isOpen_univ smoothTrack.contDiffOn (mem_univ a)
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  let g := ContinuousLinearMap.snd ℝ ℝ ℝ
  have df : HasFDerivAt (@Prod.fst ℝ ℝ) f a := f.hasFDerivAt
  have dg : HasFDerivAt (@Prod.snd ℝ ℝ) g a := g.hasFDerivAt
  have dh := (cf.differentiable (by simp) a.2).hasDerivAt.comp_hasFDerivAt a dg
  have de := df.prodMk (dg.add (df.mul dh))
  rw [show fderiv ℝ track a = _ from de.fderiv]
  intro x y he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change x.1 = y.1 at h1
  simp [f,g,h1,smul_eq_mul] at h2
  refine Prod.ext h1 ?_
  apply mul_left_cancel₀ (show (1+a.1*deriv χ a.2) ≠ 0 by
    have := mul_nonneg ha (cm.deriv_nonneg (x := a.2)); linarith)
  linarith
end Angle

section
variable {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma untrack {a : s → ℝ × ℝ} (ha : ∀ y, 0 ≤ (a y).1)
    (ht : Good x (fun y => Angle.track (a y))) : Good x a := by
  obtain ⟨j,hj,hf,hs⟩ := Angle.localInv (a x) (ha x)
  have hm : Angle.track (a x) ∈ j.target := hf ▸ j.map_source hj
  have hg : Good x (fun y => j.symm (Angle.track (a y))) :=
    Surgery.Radial.ambient_comp (i := id) ht j.open_target hm hs
  apply germChange _ hg
  filter_upwards [(germContinuous ht).eventually (j.open_target.eventually_mem hm)] with y hy
  let b := j.symm (Angle.track (a y))
  have e : Angle.track b = Angle.track (a y) := by
    change Angle.track (j.symm _) = _
    exact (congrFun hf b).symm.trans (j.right_inv hy)
  have h1 : b.1 = (a y).1 := by have hf := congrArg Prod.fst e; exact hf
  refine Prod.ext h1 ((Angle.trackMono (ha y)).injective ?_)
  change b.2 + (a y).1 * Angle.χ b.2 = _
  have h2 := congrArg Prod.snd e
  simp only [Angle.track,h1] at h2
  exact h2

lemma rootGood {f : s → ℝ} (h : Good x f) (hp : 0 < f x) :
    Good x (fun y => Real.sqrt (f y)) :=
  Surgery.Radial.ambient_comp (i := id) h (g := Real.sqrt) isOpen_Ioi hp
    (contDiffOn_id.sqrt fun _ h => ne_of_gt h)

lemma invGood {f : s → ℝ} (h : Good x f) (hp : 0 < f x) :
    Good x (fun y => (f y)⁻¹) :=
  Surgery.Radial.ambient_comp (i := id) h (g := fun t => t⁻¹) isOpen_Ioi hp
    (contDiffOn_id.inv fun _ h => ne_of_gt h)

lemma scaleGood {f : s → ℝ} {g : s → E} (h : Good x f) (hp : ∀ y, 0 < f y) :
    Good x (fun y => f y • g y) ↔ Good x g := by
  refine ⟨fun hg => ?_,h.smul⟩
  simpa only [inv_smul_smul₀ (hp _).ne'] using (invGood h (hp x)).smul hg
end

section
variable {X Y E H : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {i : X → E} {j : Y → H} {f : X → Y}

omit [FiniteDimensional ℝ H] in
lemma plotContinuous (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hf : Preserves (ambient i) (ambient j) f) : Continuous f := by
  let e : E ≃L[ℝ] ModelData.Euclidean (Module.finrank ℝ E) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let a := e ∘ i
  have ha : IsEmbedding a := e.toHomeomorph.isEmbedding.comp hi
  choose g hg using (fun y : range a => y.property)
  have hc : Continuous (f ∘ g) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply hj.isInducing.continuousAt_iff.mpr
    apply germContinuous (f := j ∘ f ∘ g)
    apply (hf _ _ _ g x rfl).mp
    refine ⟨univ,isOpen_univ,mem_univ _,e.symm,e.symm.contDiff.contDiffOn,?_⟩
    exact Eventually.of_forall fun y => (congrArg e.symm (hg y).symm).trans (e.symm_apply_apply _)
  have eq : f = (f ∘ g) ∘ Set.rangeFactorization a :=
    funext fun x => congrArg f (ha.injective (hg ⟨a x,mem_range_self _⟩)).symm
  rw [eq]
  exact hc.comp (ha.continuous.subtype_mk _)

lemma plotEmbedding (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hf : Preserves (ambient i) (ambient j) f) (hinj : Function.Injective f) :
    IsEmbedding f := by
  choose g hg using (fun y : range f => y.property)
  have hg' : Preserves (ambient (j ∘ Subtype.val)) (ambient i) g := by
    intro _ m s a x _
    have hh := (hf _ m s (g ∘ a) x rfl).symm
    rw [show f ∘ (g ∘ a) = Subtype.val ∘ a from funext fun z => hg (a z)] at hh
    exact hh
  have eg : IsEmbedding (rangeFactorization f) := IsEmbedding.of_leftInverse
    (f := g) (fun x => hinj (hg _)) (plotContinuous (hj.comp IsEmbedding.subtypeVal) hi hg')
    ((plotContinuous hi hj hf).subtype_mk _)
  exact IsEmbedding.subtypeVal.comp eg
end

namespace Angle
variable (A : Axes q)
omit [NeZero q]
def radius (v : V (q+1)) := ‖(A.split v).2‖^2
def U (t s : ℝ) := Real.sqrt (1+t*uf s)
def Z (t s : ℝ) := Real.sqrt (1+t*zf s)
def stretch (v : V (q+1)) (t : ℝ) : V (q+1) :=
  A.split.symm (U t (radius A v) • (A.split v).1,Z t (radius A v) • (A.split v).2)
lemma split (v : V (q+1)) (t : ℝ) :
    A.split (stretch A v t) =
      (U t (radius A v) • (A.split v).1,Z t (radius A v) • (A.split v).2) :=
  A.split.apply_symm_apply _
lemma bound (y : HandleData.Sphere (q+1)) : radius A y.val ≤ 1 := by
  have h := A.norm y.val
  rw [y.property] at h
  unfold radius
  nlinarith [sq_nonneg (A.split y.val).1]
lemma rad (v : V (q+1)) {t : ℝ} (h : 0 ≤ t) :
    radius A (stretch A v t) = radius A v + t*χ (radius A v) := by
  unfold radius
  rw [split]
  simp only [Z,FirstChart.scaleSq _ (zpos h (show 0 ≤ radius A v from sq_nonneg _))]
  change (1+t*zf (radius A v)) * radius A v = _
  rw [add_mul,one_mul,mul_assoc,z_mul]
  rfl
lemma len (y : HandleData.Sphere (q+1)) {t : ℝ} (h : 0 ≤ t) :
    ‖stretch A y.val t‖^2 = 1+t := by
  have he : (A.split y.val).1^2 = 1-radius A y.val := by
    have hh := A.norm y.val
    rw [y.property] at hh
    unfold radius
    linarith
  rw [A.norm]
  change (A.split (stretch A y.val t)).1^2 + radius A (stretch A y.val t) = _
  rw [rad A _ h,split]
  simp only [smul_eq_mul,mul_pow,U,Real.sq_sqrt (upos h (bound A y)).le,he]
  rw [add_mul,one_mul,mul_assoc,u_mul]
  ring

lemma zero (v : V (q+1)) : stretch A v 0 = v := by simp [stretch,U,Z]

lemma inj {y y' : HandleData.Sphere (q+1)} {t : ℝ} (h : 0 ≤ t)
    (e : stretch A y.val t = stretch A y'.val t) : y = y' := by
  have hr : radius A y.val = radius A y'.val := (trackMono h).injective (by
    simpa only [rad A _ h] using congrArg (radius A) e)
  have ee := congrArg A.split e
  rw [split,split,← hr] at ee
  have hu : U t (radius A y.val) ≠ 0 := (Real.sqrt_pos.mpr (upos h (bound A y))).ne'
  have hz : Z t (radius A y.val) ≠ 0 := (Real.sqrt_pos.mpr (zpos h (sq_nonneg _))).ne'
  exact Subtype.ext (A.split.injective (Prod.ext (smul_right_injective ℝ hu (congrArg Prod.fst ee))
    (smul_right_injective (V q) hz (congrArg Prod.snd ee))))

lemma onto (v : V (q+1)) {t : ℝ} (h : 0 ≤ t) (hv : ‖v‖^2 = 1+t) :
    ∃ y : HandleData.Sphere (q+1), stretch A y.val t = v := by
  have hr : radius A v ∈ Icc (0+t*χ 0) (1+t*χ 1) := by
    rw [low (by norm_num),high (by norm_num)]
    unfold radius
    constructor <;> nlinarith [A.norm v,sq_nonneg (A.split v).1,sq_nonneg ‖(A.split v).2‖]
  have hc : Continuous (fun s => s+t*χ s) := continuous_id.add (continuous_const.mul cf.continuous)
  obtain ⟨s,⟨hs,hs'⟩,es⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hr
  change s+t*χ s = radius A v at es
  have hu : U t s ≠ 0 := (Real.sqrt_pos.mpr (upos h hs')).ne'
  have hz : Z t s ≠ 0 := (Real.sqrt_pos.mpr (zpos h hs)).ne'
  let y := A.split.symm ((U t s)⁻¹ • (A.split v).1,(Z t s)⁻¹ • (A.split v).2)
  have ey : A.split y = _ := A.split.apply_symm_apply _
  have ez : Z t s • (A.split y).2 = (A.split v).2 := by
    rw [ey]; exact smul_inv_smul₀ hz _
  have eu : U t s • (A.split y).1 = (A.split v).1 := by
    rw [ey]; exact smul_inv_smul₀ hu _
  have er : radius A y = s := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hz)
    have e : ‖Z t s • (A.split y).2‖^2 = Z t s ^ 2 * radius A y := by
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]; rfl
    rw [← e,ez,show Z t s ^ 2 = _ from Real.sq_sqrt (zpos h hs).le,
      add_mul,one_mul,mul_assoc,z_mul]
    exact es.symm
  have ep : (A.split y).1^2 = 1-s := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    rw [← mul_pow,← smul_eq_mul,eu,show U t s ^ 2 = _ from Real.sq_sqrt (upos h hs').le,
      add_mul,one_mul,mul_assoc,u_mul]
    unfold radius at es
    nlinarith [A.norm v]
  have hn : ‖y‖ = 1 := by
    unfold radius at er
    nlinarith [A.norm y,norm_nonneg y]
  refine ⟨⟨y,hn⟩,A.split.injective ?_⟩
  change A.split (stretch A y t) = _
  rw [split,er,eu,ez]
end Angle

namespace Angle
variable (A : Axes q)
omit [NeZero q] in
lemma test {m} {s : Set (ModelData.Euclidean m)} (x : s)
    (y : s → HandleData.Sphere (q+1)) (t : s → ℝ) (h : ∀ i, 0 ≤ t i) :
    Good x (fun i => stretch A (y i).val (t i)) ↔
      Good x (fun i => (y i).val) ∧ Good x t := by
  let b := fun i => stretch A (y i).val (t i)
  let l := fun i => radius A (y i).val
  have hr : ContDiff ℝ ∞ (radius A) := A.split.contDiff.snd.norm_sq ℝ
  have equiv (ht : Good x t) (hl : Good x l) :
      Good x b ↔ Good x (fun i => (y i).val) := by
    have hu : Good x (fun i => U (t i) (l i)) :=
      rootGood (germMap (germPair ht hl) (fun p => 1+p.1*uf p.2)
        (contDiff_const.add (contDiff_fst.mul (usmooth.comp contDiff_snd))))
          (upos (h x) (bound A (y x)))
    have hz : Good x (fun i => Z (t i) (l i)) :=
      rootGood (germMap (germPair ht hl) (fun p => 1+p.1*zf p.2)
        (contDiff_const.add (contDiff_fst.mul (zsmooth.comp contDiff_snd))))
          (zpos (h x) (sq_nonneg _))
    rw [← linearGood A.split b,← linearGood A.split (fun i => (y i).val)]
    simp only [b,split]
    rw [goodPair]
    exact (and_congr (scaleGood hu (fun i => Real.sqrt_pos.mpr (upos (h i) (bound A (y i)))))
      (scaleGood hz (fun i => Real.sqrt_pos.mpr (zpos (h i) (sq_nonneg _))))).trans goodPair.symm
  constructor
  · intro hb
    have ht : Good x t := by
      have hg := germMap hb (fun v => ‖v‖^2 - 1) ((contDiff_id.norm_sq ℝ).sub contDiff_const)
      exact germChange (Eventually.of_forall fun i => by rw [len A _ (h i),add_sub_cancel_left]) hg
    have hl : Good x l := by
      have hg := germPair ht (germMap hb _ hr)
      have he : (fun i => (t i,radius A (b i))) = fun i => track (t i,l i) := by
        funext i
        unfold b l track
        rw [rad A _ (h i)]
      change Good x (fun i => (t i,radius A (b i))) at hg
      rw [he] at hg
      exact germSnd (untrack (a := fun i => (t i,l i)) h hg)
    exact ⟨(equiv ht hl).mp hb,ht⟩
  rintro ⟨hy,ht⟩
  exact (equiv ht (germMap hy _ hr)).mpr hy
end Angle

def scale (x : Tube k q p.σ) := Real.sqrt (1 + x.2.val / p.D x.1.2.val)
lemma dpos (v : V (q+1)) : 0 < p.D v := lt_trans one_pos (p.large v)
lemma scaleArg (x : Tube k q p.σ) : 0 < 1 + x.2.val / p.D x.1.2.val :=
  add_pos_of_pos_of_nonneg one_pos (div_nonneg x.2.property.1 (dpos p _).le)
lemma scalePos (x : Tube k q p.σ) : 0 < scale p x := Real.sqrt_pos.mpr (scaleArg p x)
lemma scaleNorm (x : Tube k q p.σ) : ‖scale p x • x.1.1.val‖ = scale p x := by
  rw [norm_smul,Real.norm_of_nonneg (scalePos p x).le,x.1.1.property,mul_one]

def freeCoord (x : Tube k q p.σ) : Wide (q+1) k p.b :=
  (x.1.2,⟨scale p x • x.1.1.val,by
    rw [scaleNorm,scale]
    have ht := div_le_self x.2.property.1 (p.large x.1.2.val).le
    exact (Real.sqrt_le_iff.mpr ⟨by linarith [p.hb],by linarith [p.edgeRoom,x.2.property.2]⟩)⟩)

lemma freeTime (x : Tube k q p.σ) :
    long p.D (freeCoord p x).1 (freeCoord p x).2.val = x.2.val := by
  simp only [freeCoord,long,scaleNorm ]
  rw [scale,Real.sq_sqrt (scaleArg p x).le,add_sub_cancel_left,
    mul_div_cancel₀ _ (dpos p _).ne']

lemma freeInj : Function.Injective (freeCoord p) := by
  rintro ⟨⟨a,b⟩,t⟩ ⟨⟨c,d⟩,s⟩ e
  have et : t = s := Subtype.ext (by
    have h := freeTime p ((a,b),t)
    rw [e,freeTime] at h
    exact h.symm)
  have eb : b = d := congrArg Prod.fst e
  subst d s
  have he := congrArg (fun v : Wide (q+1) k p.b => v.2.val) e
  have ea : a = c := Subtype.ext (smul_right_injective _ (scalePos p ((a,b),t)).ne' he)
  rw [ea]

lemma freeSurj (v : Wide (q+1) k p.b) (h : 1 ≤ ‖v.2.val‖)
    (hc : long p.D v.1 v.2.val < p.σ) : v ∈ range (freeCoord p) := by
  have hn := one_pos.trans_le h
  let θ : HandleData.Sphere k := ⟨‖v.2.val‖⁻¹ • v.2.val,by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']⟩
  let x : Tube k q p.σ := ((θ,v.1),⟨_,mul_nonneg (dpos p _).le (by nlinarith),hc⟩)
  have hs : scale p x = ‖v.2.val‖ := by
    change Real.sqrt (1 + p.D v.1.val * (‖v.2.val‖^2 - 1) / p.D v.1.val) = _
    rw [mul_div_cancel_left₀ _ (dpos p _).ne',add_sub_cancel,Real.sqrt_sq hn.le]
  refine ⟨x,Prod.ext rfl (Subtype.ext ?_)⟩
  change scale p x • (‖v.2.val‖⁻¹ • v.2.val) = _
  rw [hs,smul_inv_smul₀ hn.ne']

lemma freeTest : Preserves (tp k q p.σ) (ambient (fun v => (v.1.val,v.2.val))) (freeCoord p) := by
  intro _ m s f x _
  change (Good x (fun i => ((f i).1.1.val,(f i).1.2.val)) ∧ Good x (fun i => (f i).2.val)) ↔
    Good x (fun i => ((f i).1.2.val, scale p (f i) • (f i).1.1.val))
  rw [goodPair,goodPair,germPolar (fun i => (f i).1.1) (fun i => scale p (f i))
    (fun i => scalePos p (f i))]
  constructor
  · rintro ⟨⟨ha,hb⟩,ht⟩
    refine ⟨hb,ha,rootGood ?_ (scaleArg p (f x))⟩
    have hd := invGood (germMap hb p.D p.smooth) (dpos p _)
    simpa only [div_eq_mul_inv] using germMap (germPair ht hd) (fun v => 1 + v.1 * v.2)
      (contDiff_const.add (contDiff_fst.mul contDiff_snd))
  rintro ⟨hb,ha,hr⟩
  refine ⟨⟨ha,hb⟩,?_⟩
  have hh := germMap (germPair (germMap hb p.D p.smooth) hr) (fun v => v.1*(v.2^2-1))
    (contDiff_fst.mul ((contDiff_snd.pow 2).sub contDiff_const))
  apply germChange _ hh
  exact Eventually.of_forall fun i => by
    have h := freeTime p (f i)
    simp only [long,freeCoord,scaleNorm] at h
    exact h

def frame (x : Tube k q p.σ) : Wide k (q+1) p.R :=
  (x.1.1,⟨Angle.stretch p.axes x.1.2.val x.2.val,by
    nlinarith [Angle.len p.axes x.1.2 x.2.property.1,x.2.property.2,p.room,p.hR]⟩)

lemma frameSq (x : Tube k q p.σ) :
    ‖(frame p x).2.val‖^2 = 1 + x.2.val := Angle.len p.axes _ x.2.property.1

def oldCoord (x : Tube k q p.σ) : rimOpen p :=
  ⟨_,(Foot.right p (v := frame p x) (by rw [frameSq]; exact add_lt_add_right x.2.property.2 _)).choose⟩

lemma readOld (x : Tube k q p.σ) : Foot.read p (oldCoord p x) = frame p x :=
  (Foot.right p (v := frame p x) (by rw [frameSq]; exact add_lt_add_right x.2.property.2 _)).choose_spec

lemma oldTime (x : Tube k q p.σ) : t p (oldCoord p x) = x.2.val := by
  have hs : ‖(Foot.read p (oldCoord p x)).2.val‖^2 = 1 + t p (oldCoord p x) :=
    Foot.sq _ _
  rw [readOld,frameSq] at hs
  linarith

lemma oldInj : Function.Injective (oldCoord p) := by
  rintro ⟨⟨a,b⟩,t⟩ ⟨⟨c,d⟩,s⟩ e
  have et : t = s := Subtype.ext (by
    have h := oldTime p ((a,b),t)
    rw [e,oldTime] at h
    exact h.symm)
  subst s
  have eq := congrArg (Foot.read p) e
  rw [readOld,readOld] at eq
  have ea : a = c := congrArg Prod.fst eq
  have eb : b = d := Angle.inj p.axes t.property.1
    (congrArg (fun v : Wide k (q+1) p.R => v.2.val) eq)
  rw [ea,eb]

lemma oldSurj (y : rimOpen p) (hy : 0 ≤ t p y) : y ∈ range (oldCoord p) := by
  obtain ⟨v,hv⟩ := Angle.onto p.axes (Foot.read p y).2.val hy (Foot.sq p.axes y.val)
  let x : Tube k q p.σ := (((Foot.read p y).1,v),⟨_,hy,y.property⟩)
  refine ⟨x,(Foot.openRead p).injective ?_⟩
  rw [readOld]
  exact Prod.ext rfl (Subtype.ext hv)

lemma oldTest : Preserves (tp k q p.σ) (ambient Subtype.val) (oldCoord p) := by
  intro _ m s f x _
  have h := ((Foot.product p).2 _ m s (oldCoord p ∘ f) x rfl).trans
    (p.footFull.2 _ m s (Foot.read p ∘ oldCoord p ∘ f) x rfl).symm
  rw [show Foot.read p ∘ oldCoord p ∘ f = frame p ∘ f from funext fun i => readOld p _] at h
  refine Iff.trans ?_ h.symm
  change (Good x (fun i => ((f i).1.1.val,(f i).1.2.val)) ∧ Good x (fun i => (f i).2.val)) ↔
    Good x (fun i => ((f i).1.1.val,Angle.stretch p.axes (f i).1.2.val (f i).2.val))
  rw [goodPair,goodPair,Angle.test p.axes x (fun i => (f i).1.2)
    (fun i => (f i).2.val) (fun i => (f i).2.property.1),and_assoc]

def tubeVal (x : Tube k q r) := ((x.1.1.val,x.1.2.val),x.2.val)
omit [NeZero k] [NeZero q] in
lemma tubeEmbedding {Y E : Type} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {j : Y → E} {f : Tube k q r → Y}
    (hj : IsEmbedding j) (hf : Preserves (tp k q r) (ambient j) f)
    (hinj : Function.Injective f) : IsEmbedding f := by
  have hi : IsEmbedding (tubeVal (k := k) (q := q) (r := r)) :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal
  refine plotEmbedding hi hj ?_ hinj
  intro _ m s g x _
  refine Iff.trans ?_ (hf _ m s g x rfl)
  exact goodPair (f := fun i => ((g i).1.1.val,(g i).1.2.val)) (g := fun i => (g i).2.val)

lemma oldBase (b : Base k q) :
    p.foot (Foot.read p (oldCoord p (b,⟨0,le_rfl,σpos p⟩))) = a.a (rim b) := by
  rw [readOld,← p.footEq]
  exact congrArg p.foot (Prod.ext rfl (Subtype.ext (Angle.zero p.axes _)))

lemma freeBase (b : Base k q) :
    p.j (freeCoord p (b,⟨0,le_rfl,σpos p⟩)) = J.insert (rim b.swap) := by
  rw [← p.extendsFree]
  apply congrArg p.j
  exact Prod.ext rfl (Subtype.ext (by simp [freeCoord,scale,includeWall,rim]))

lemma depth (v : HandleData.Sphere (q+1)) (z : V q) (hz : ‖z‖ < p.ρ)
    (hv : p.axes.split v.val = (-Real.sqrt (1-‖z‖^2),z)) :
    p.D v.val = 3 - Real.sqrt (1-‖z‖^2) := by
  have hr := p.δ.property.1.trans p.margin
  let b : Disk q := ⟨p.ρ⁻¹ • z,by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_iff₀ hr).mpr (by simpa using hz.le)⟩
  have hb : p.ρ • b.val = z := smul_inv_smul₀ hr.ne' _
  have h := p.central b 0 (by rw [norm_zero]; exact (p.pos.trans p.gap).le)
  dsimp only at h
  rw [hb] at h
  obtain ⟨u,_,_,he,hd,_⟩ := h
  rw [p.axes.split.injective (hv.trans he.symm)]
  exact hd

namespace Angle
omit [NeZero q] in
lemma negative (A : Axes q) (y : HandleData.Sphere (q+1)) {t : ℝ} (ht : 0 ≤ t)
    {z : V q} (hz : ‖z‖ < 1/4) (he : (A.split (stretch A y.val t)).2 = z)
    (hn : (A.split (stretch A y.val t)).1 < 0) :
    A.split y.val = (-Real.sqrt (1-‖z‖^2),z) := by
  have hr := rad A y.val ht
  have hsq : radius A (stretch A y.val t) = ‖z‖^2 := by unfold radius; rw [he]
  have hs : radius A y.val ≤ 1/3 := by
    have hc : 0 ≤ χ (radius A y.val) := Real.smoothTransition.nonneg _
    nlinarith [mul_nonneg ht hc,norm_nonneg z]
  rw [split] at he hn
  have e : (A.split y.val).2 = z := by
    simpa only [Z,zf,low hs,zero_div,mul_zero,add_zero,Real.sqrt_one,one_smul] using he
  have neg : (A.split y.val).1 < 0 := by
    have hu : 0 < U t (radius A y.val) := Real.sqrt_pos.mpr (upos ht (bound A y))
    exact lt_of_not_ge fun h => hn.not_ge (mul_nonneg hu.le h)
  have hy := A.norm y.val
  rw [y.property,e] at hy
  refine Prod.ext ?_ e
  change (A.split y.val).1 = -Real.sqrt (1-‖z‖^2)
  rw [show 1-‖z‖^2 = (A.split y.val).1^2 by linarith,Real.sqrt_sq_eq_abs,abs_of_neg neg,neg_neg]
end Angle

lemma axialRule (x : Tube k q p.σ) (hx : (oldCoord p x).val ∈ angular p) :
    p.axial ((oldCoord p x).val.1,0,(oldCoord p x).val.2) (p.j (freeCoord p x)) := by
  let y := oldCoord p x
  obtain ⟨_,hz,hn,_⟩ := (angular_iff p y.val).mp hx
  have he : Foot.coord p.axes y.val = Angle.stretch p.axes x.1.2.val x.2.val :=
    congrArg (fun b : Wide k (q+1) p.R => b.2.val) (readOld p x)
  have hsplit : p.axes.split x.1.2.val = (-Real.sqrt (1-‖y.val.2‖^2),y.val.2) := by
    apply Angle.negative p.axes x.1.2 x.2.property.1 (hz.trans p.rhoSmall)
    · rw [← he]
      simp [Foot.coord,transverse]
    rw [← he]
    simp only [Foot.coord,transverse,ContinuousLinearEquiv.apply_symm_apply,CancelData.Y,add_zero]
    exact sub_neg.mpr hn
  have hnorm : ‖(freeCoord p x).2.val‖ < p.b := by
    change ‖scale p x • x.1.1.val‖ < _
    rw [scaleNorm,scale]
    exact (Real.sqrt_lt (scaleArg p x).le (show 0 ≤ p.b by linarith [p.hb])).mpr (by
      linarith [div_le_self x.2.property.1 (p.large x.1.2.val).le,p.edgeRoom,x.2.property.2])
  refine ⟨freeCoord p x,rfl,hnorm,hsplit,depth p _ _ hz hsplit,?_,?_⟩
  · have ha : ‖y.val.1‖⁻¹ • y.val.1 = x.1.1.val :=
      congrArg (fun b : Wide k (q+1) p.R => b.1.val) (readOld p x)
    refine ⟨scale p x * ‖y.val.1‖⁻¹,mul_pos (scalePos p x) (inv_pos.mpr (Foot.pos p y)),?_⟩
    change scale p x • x.1.1.val = _ • y.val.1
    rw [mul_smul,ha]
  rw [freeTime]
  exact (oldTime p x).symm

def build : Model p where
  old := oldCoord p
  free := freeCoord p
  oldEmb := tubeEmbedding IsEmbedding.subtypeVal (oldTest p) (oldInj p)
  freeEmb := tubeEmbedding (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
    (freeTest p) (freeInj p)
  oldTest := oldTest p
  freeTest := freeTest p
  oldTime := oldTime p
  freeTime := freeTime p
  oldAll := oldSurj p
  freeAll := freeSurj p
  oldBase := oldBase p
  freeBase := freeBase p
  rule := axialRule p
end JointTopology.Cancellation.SignedChart.PlaneChart.Join

namespace JointTopology.Cancellation.SignedChart.PlaneChart
universe u
theorem rimChart : rimChartType.{u} := by
  intro d k q _ _ A L M C D a N S p
  obtain ⟨E⟩ := Join.extension p (Join.build p)
  exact Join.finish E
end JointTopology.Cancellation.SignedChart.PlaneChart
