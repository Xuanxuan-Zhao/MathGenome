import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SSeamMove
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelRimChart
noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open HandleData SurgeryData SmoothManifolds Domain Set Filter Topology
open CancelData (Point Width H P Y)
open FramedFilling Radial
open scoped ContDiff
universe u
set_option maxHeartbeats 800000

namespace Repair




open RimCoordinates FirstChart StepCompare.RimAlignment
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
  {C : Cobordism A L} {D : Cobordism A M}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} {r : ℝ}




open Surgery.TraceCharts Surgery.TraceCharts.Prepared
namespace Edge
variable {G : UnionSpace w.transition} {c : Collared C} {e : Width}


lemma frontier_chart (G : UnionSpace w.transition) (e : Width) (h : Room w r) (y : tube p e r) :
    (modelTube G h y).val ∈ frontier (region G e) ↔ H p.r e y.val = 0 := by
  let x : w.main := ⟨y.val,in_main h y⟩
  change G.chart x ∈ frontier (region G e) ↔ H p.r e y.val = 0
  rw [mem_frontier_iff_notMem_interior ((region_chart G e x).mpr y.property.2)]
  constructor
  · intro h₀
    apply le_antisymm _ y.property.2
    by_contra! hp
    have sm : Continuous (fun t : w.main => H p.r e t.val) :=
      (p.r e.val e.property).choose_spec.2.2.2.1.continuous.comp
        (Cut.norm_smooth.continuous.comp continuous_subtype_val)
    apply h₀
    have ho := G.chartOpen.isOpenMap _ (isOpen_lt (continuous_const (y:=(0:ℝ))) sm)
    exact mem_interior.mpr ⟨_,fun z hz => by
      obtain ⟨b,hb,rfl⟩ := hz
      exact (region_chart G e b).mpr (le_of_lt hb),ho,⟨x,hp,rfl⟩⟩
  intro h₀ hin
  let C₀ := cutoff p.r
  let z := C₀.get p.axes y.val
  let v (t : ℝ) : Cut.Input k q := (z.1,z.2.1,-y.val.2.1-t,P y.val-t)
  have hv : v 0 = z := by simp only [v,sub_zero];rfl
  have f := C₀.get_facts p.axes (square_mono h.small.le y.property.1)
  have hz : Cut.valid z := f.1
  have hc : Continuous v := by unfold v;fun_prop
  have ht : Tendsto (C₀.put p.axes ∘ v) (𝓝 0) (𝓝 y.val) :=
    by
      have eq : C₀.put p.axes z = y.val := f.2.1
      have hn := (hc.tendsto 0)
      rw [hv] at hn
      have hh := (C₀.put_facts p.axes hz).1.continuousAt.tendsto.comp hn
      rw [eq] at hh
      exact hh
  have ho : ∀ᶠ t in 𝓝 (0:ℝ), (v t).2.2 ∈ square (1/4) :=
    (hc.snd.snd.tendsto _).eventually ((square_open _).eventually_mem (by rw [hv];exact hz.2.2))
  have ha : {y : w.main | G.chart y ∈ region G e} ∈ 𝓝 x :=
    G.chartOpen.continuous.continuousAt (mem_interior_iff_mem_nhds.mp hin)
  obtain ⟨V,hV,o,hm⟩ := mem_nhds_iff.mp ha
  have hy : V.image Subtype.val ∈ 𝓝 y.val :=
    w.mainOpen.isOpenMap_subtype_val _ o |>.mem_nhds ⟨x,hm,rfl⟩
  obtain ⟨t,⟨h1,h2⟩,h3⟩ := ((ho.and (ht.eventually hy)).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi 0))).and self_mem_nhdsWithin |>.exists
  obtain ⟨x',hx',he⟩ := h2
  have hn : 0 ≤ H p.r e x'.val := (region_chart G e x').mp (hV hx')
  have hn' : normals x'.val = (v t).2.2 := (congrArg normals he).trans
    (C₀.put_facts p.axes (show Cut.valid (v t) from ⟨hz.1,hz.2.1,h1⟩)).2.2.1
  change 0 ≤ CancelData.M p.r e (normals x'.val).1 (normals x'.val).2 at hn
  rw [hn'] at hn
  change 0 ≤ CancelData.M p.r e (-y.val.2.1-t) (P y.val-t) at hn
  change 0 < t at h3
  unfold H CancelData.M DRound.smoothMax at h₀
  unfold CancelData.M DRound.smoothMax at hn
  rw [show -y.val.2.1-t - (P y.val-t) = -y.val.2.1 - P y.val by ring] at hn
  linarith





open Marking
def profile (ρ : DRound.Rounding) (e : Width) (t : ℝ) : Plane :=
  (t+Marking.normal ρ e t,Marking.normal ρ e t)

lemma profile_smooth (ρ : DRound.Rounding) (e : Width) :
    ContDiff ℝ ∞ (profile ρ e) :=
  (contDiff_id.add (smoothNormal ρ e)).prodMk (smoothNormal ρ e)

lemma profile_eq (ρ : DRound.Rounding) (e : Width) (t : ℝ) :
    CancelData.M ρ e (profile ρ e t).1 (profile ρ e t).2 = 0 := by
  unfold CancelData.M DRound.smoothMax profile
  simp only [add_sub_cancel_right,Marking.normal]
  change (t + (-((ρ e.val e.property).choose t + t) / 2) + (-((ρ e.val e.property).choose t + t) / 2) + (ρ e.val e.property).choose t)/2 = 0
  ring

lemma profile_bound (ρ : DRound.Rounding) (e : Width) (hr : 4*e.val < r) {t : ℝ}
    (ht : |t| < r) : profile ρ e t ∈ square r := by
  let φ := (ρ e.val e.property).choose
  obtain ⟨ha,hb,_,tail⟩ := (ρ e.val e.property).choose_spec.2.2.1 t
  have lim : φ t < r := by
    rcases le_total e.val |t| with he|he
    · exact (tail he).trans_lt ht
    · dsimp [φ];linarith [e.property]
  change |t| ≤ φ t at ha
  change |t + -(φ t + t)/2| < r ∧ |-(φ t + t)/2| < r
  rw [abs_lt,abs_lt]
  obtain ⟨a,b⟩ := abs_lt.mp ht
  obtain ⟨c,d⟩ := abs_le.mp ha
  constructor <;> constructor <;> linarith



abbrev Strip (k q : ℕ) (r : ℝ) := Shift.Zone (Rim k (q+1)) (-r) r
def carrier (k q : ℕ) : Plots (Rim k (q+1)) :=
  ambient fun z => (z.1.val,z.2.val)
def stripPlots (k q : ℕ) (r : ℝ) : Plots (Strip k q r) :=
  Shift.labels (carrier k q) (-r) r

def toParam (p : Prepared S.endMap N) (he : 4*e.val < r) (x : Strip k q r) :
    Param k q p.r e r :=
  (x.1,⟨profile p.r e x.2.val,profile_bound _ _ he (abs_lt.mpr x.2.property),
    (profile_eq _ _ _).ge⟩)

lemma toParam_emb (p : Prepared S.endMap N) (he : 4*e.val < r) :
    IsEmbedding (toParam p he) := by
  let L : Param k q p.r e r → Rim k (q+1) × ℝ := fun z => (z.1,z.2.val.1-z.2.val.2)
  have hl : Continuous L := continuous_fst.prodMk
    (continuous_snd.subtype_val.fst.sub continuous_snd.subtype_val.snd)
  have eq : L ∘ toParam p he = Prod.map id Subtype.val := by
    funext t
    exact Prod.ext rfl (add_sub_cancel_right _ _)
  refine IsEmbedding.of_comp ?_ hl (eq.symm ▸ (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))
  exact continuous_fst.prodMk (((profile_smooth p.r e).continuous.comp
    continuous_snd.subtype_val).subtype_mk _)

lemma strip_test (p : Prepared S.endMap N) (he : 4*e.val < r) (x : Strip k q r) :
    matchesAt (stripPlots k q r) (seamPlots k (q+1) _) (toParam p he) x := by
  intro n U f z _
  constructor
  · rintro ⟨u,t⟩
    exact germPair (germFst u) (germPair (germSnd u) (germMap t _ (profile_smooth p.r e)))
  intro h
  let F : Cut.Input k q → ℝ := fun a => a.2.2.1 - a.2.2.2
  have hm := germMap h F (show ContDiff ℝ ∞ F from contDiff_snd.snd.fst.sub contDiff_snd.snd.snd)
  refine ⟨germPair (germFst h) (germFst (germSnd h)),?_⟩
  have eq : (fun y : U => F ((f y).1.1.val,(f y).1.2.val,profile p.r e (f y).2.val)) =
      fun y => (f y).2.val := funext fun _ => add_sub_cancel_right _ _
  change Good z (fun y : U => F ((f y).1.1.val,(f y).1.2.val,profile p.r e (f y).2.val)) at hm
  rw [eq] at hm
  exact hm



def onTube (p : Prepared S.endMap N) (hr : r < 1/4) (he : 4*e.val < r) :
    Strip k q r → tube p e r :=
  (tubeEquiv p e hr).symm ∘ toParam p he

lemma onTube_facts (p : Prepared S.endMap N) (hr : r < 1/4) (he : 4*e.val < r)
    (x : Strip k q r) :
    normals (onTube p hr he x).val = profile p.r e x.2.val ∧
    H p.r e (onTube p hr he x).val = 0 ∧ ell (onTube p hr he x).val = x.2.val := by
  have eq : normals (onTube p hr he x).val = profile p.r e x.2.val :=
    ((cutoff p.r).put_facts p.axes (valid_coords hr (toParam p he x))).2.2.1
  refine ⟨eq,?_,?_⟩
  · change CancelData.M _ _ (normals _).1 (normals _).2 = _
    rw [eq]
    exact profile_eq _ _ _
  · change (normals _).1 - (normals _).2 = _
    rw [eq]
    exact add_sub_cancel_right _ _

lemma in_onTube (p : Prepared S.endMap N) (hr : r < 1/4) (he : 4*e.val < r)
    (x : tube p e r) (hx : H p.r e x.val = 0) (ht : |ell x.val| < r) :
    x ∈ range (onTube p hr he) := by
  let X : Strip k q r := ((encode hr x).1,⟨ell x.val,abs_lt.mp ht⟩)
  have hm : profile p.r e (ell x.val) = normals x.val := by
    unfold profile
    rw [normal_eq e hx]
    exact Prod.ext (sub_add_cancel _ _) rfl
  have hn : toParam p he X = tubeEquiv p e hr x := Prod.ext rfl (Subtype.ext hm)
  exact ⟨X,(congrArg (tubeEquiv p e hr).symm hn).trans ((tubeEquiv p e hr).symm_apply_apply x)⟩



lemma band_chart (R : Relative S p G c e)
    (hi : S.glue.old ∘ C.incoming.map = D.incoming.map)
    (h : Room w r) (hr : 4*e.val < r) (ok : Ready R r h) :
    ∃ j : Strip k q r → M.X, openProduct (stripPlots k q r) (charts M.smooth) j ∧
      ∀ x, D.outgoing.map (j x) = R.put (modelTube G h (onTube p h.small hr x)).val := by
  let F := onTube p h.small hr
  let f := modelTube (e:=e) G h
  have hf : IsOpenEmbedding f := modelTube_open G h
  have emb : IsEmbedding F := (tubeEquiv p e h.small).symm.isEmbedding.comp (toParam_emb p hr)
  refine trace_chart R hi (f ∘ F) (hf.isEmbedding.comp emb) ?_ ?_ ?_
  · intro x
    exact (frontier_chart G e h _).mpr (onTube_facts p h.small hr x).2.1
  · let V := {x : tube p e r | |ell x.val| < r}
    have C' : Continuous (fun x : tube p e r => ell x.val) :=
      ((Cut.norm_smooth.continuous.comp continuous_subtype_val).fst.sub
        (Cut.norm_smooth.continuous.comp continuous_subtype_val).snd)
    have op : IsOpen V := isOpen_lt C'.abs continuous_const
    refine ⟨f '' V,hf.isOpenMap _ op,fun t => ?_⟩
    rw [range_comp]
    constructor
    · rintro ⟨y,⟨x,rfl⟩,rfl⟩
      obtain ⟨_,hh,ht⟩ := onTube_facts p h.small hr x
      have hl : F x ∈ V := by
        change |ell (onTube p h.small hr x).val| < r
        rw [ht];exact abs_lt.mpr x.2.property
      exact ⟨⟨_,hl,rfl⟩,(frontier_chart G e h _).mpr hh⟩
    · rintro ⟨⟨y,hy,rfl⟩,hm⟩
      exact ⟨y,in_onTube p h.small hr y ((frontier_chart G e h y).mp hm) hy,rfl⟩
  intro x n U g z hz
  have hm := (tube_test h.small (F x) n U (F ∘ g) z (congrArg F hz)).symm
  have co : encode h.small ∘ (F ∘ g) = toParam p hr ∘ g := funext fun y =>
    (tubeEquiv p e h.small).apply_symm_apply _
  rw [co] at hm
  exact (strip_test p hr x n U g z hz).trans (hm.trans
    (ok.rim _ n U (F ∘ g) z (congrArg F hz)))



open FramedExpansion Surgery.Remark RimData
open Join (plotEmbedding rootGood invGood)
open private openWithin from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
section Tip
variable (p : Prepared S.endMap N)
def den (y : V (q+1)) := 3 + (p.axes.split y).1
lemma den_smooth : ContDiff ℝ ∞ (den p) := contDiff_const.add p.axes.split.contDiff.fst
lemma den_ge (y : HandleData.Sphere (q+1)) : 2 ≤ den p y.val := by
  unfold den
  linarith [firstBound p.axes y.val,y.property]

def radius (x : Strip k q r) := Real.sqrt (1 + x.2.val / den p x.1.2.val)
variable (hr : r ≤ p.σ)
include hr in
lemma positiveArg (x : Strip k q r) : 0 < 1 + x.2.val / den p x.1.2.val := by
  have hx := den_ge p x.1.2
  have : -1 < x.2.val / den p x.1.2.val :=
    (lt_div_iff₀ (by linarith)).mpr (by linarith [x.2.property.1,p.small])
  linarith
include hr in
lemma positive (x : Strip k q r) : 0 < radius p x := Real.sqrt_pos.mpr (positiveArg p hr x)
lemma radiusNorm (x : Strip k q r) : ‖radius p x • x.1.1.val‖ = radius p x := by
  have hx : 0 ≤ radius p x := Real.sqrt_nonneg _
  rw [norm_smul,Real.norm_of_nonneg hx,x.1.1.property,mul_one]

include hr in
lemma bound (x : Strip k q r) : radius p x < p.b := by
  have hd := den_ge p x.1.2
  have hu : x.2.val / den p x.1.2.val < p.σ := by
    apply (div_lt_iff₀ (by linarith)).mpr
    nlinarith [p.cut,p.w.property,x.2.property.2]
  exact Real.sqrt_lt' (by linarith [p.hb]) |>.mpr (by linarith [p.edgeRoom])

def extCoord (hr : r ≤ p.σ) (x : Strip k q r) : Wide (q+1) k p.b :=
  (x.1.2,⟨radius p x • x.1.1.val,by rw [radiusNorm];exact (bound p hr x).le⟩)

lemma time (x : Strip k q r) :
    long (den p) (extCoord p hr x).1 (extCoord p hr x).2.val = x.2.val := by
  simp only [extCoord,long,radiusNorm]
  rw [radius,Real.sq_sqrt (positiveArg p hr x).le,add_sub_cancel_left,mul_div_cancel₀ _ (by
    linarith [den_ge p x.1.2])]

lemma inj : Function.Injective (extCoord p hr) := by
  rintro ⟨⟨a,b⟩,t⟩ ⟨⟨c,d⟩,s⟩ e
  have et : t = s := Subtype.ext (by
    have h := time p hr ((a,b),t)
    rw [e,time] at h
    exact h.symm)
  have eb : b = d := congrArg Prod.fst e
  subst d s
  have he := congrArg (fun v : Wide (q+1) k p.b => v.2.val) e
  have ea : a = c := Subtype.ext (smul_right_injective _ (positive p hr ((a,b),t)).ne' he)
  subst c
  rfl


lemma ext_test : Preserves (stripPlots k q r)
    (ambient (fun v => (v.1.val,v.2.val))) (extCoord p hr) := by
  intro _ m s f x _
  change (Surgery.TraceCharts.Good x (fun i => ((f i).1.1.val,(f i).1.2.val)) ∧ Surgery.TraceCharts.Good x (fun i => (f i).2.val)) ↔
    Surgery.TraceCharts.Good x (fun i => ((f i).1.2.val, radius p (f i) • (f i).1.1.val))
  rw [Surgery.TraceCharts.goodPair,Surgery.TraceCharts.goodPair,germPolar (fun i => (f i).1.1) (fun i => radius p (f i))
    (fun i => positive p hr (f i))]
  constructor
  · rintro ⟨⟨ha,hb⟩,ht⟩
    refine ⟨hb,ha,rootGood ?_ (positiveArg p hr (f x))⟩
    have hd := invGood (germMap hb (den p) (den_smooth p))
      (show 0 < den p (f x).1.2.val by linarith [den_ge p (f x).1.2])
    simpa only [div_eq_mul_inv] using germMap (germPair ht hd) (fun v => 1 + v.1 * v.2)
      (contDiff_const.add (contDiff_fst.mul contDiff_snd))
  rintro ⟨hb,ha,hv⟩
  refine ⟨⟨ha,hb⟩,?_⟩
  have hh := germMap (germPair (germMap hb (den p) (den_smooth p)) hv) (fun v => v.1*(v.2^2-1))
    (contDiff_fst.mul ((contDiff_snd.pow 2).sub contDiff_const))
  apply germChange _ hh
  exact Eventually.of_forall fun i => by
    have h := time p hr (f i)
    simp only [long,extCoord,radiusNorm] at h
    exact h

def clk (v : Wide (q+1) k p.b) := long (den p) v.1 v.2.val

lemma surj (v : Wide (q+1) k p.b) (hv : clk p v ∈ Ioo (-r) r) :
    v ∈ range (extCoord p hr) := by
  have hp : 0 < den p v.1.val := by linarith [den_ge p v.1]
  have hn : 0 < ‖v.2.val‖ := by
    by_contra! ht
    have hz := le_antisymm ht (norm_nonneg _)
    have hx := hv.1
    unfold clk long at hx
    rw [hz] at hx
    linarith [den_ge p v.1,p.small]
  let θ : HandleData.Sphere k := ⟨‖v.2.val‖⁻¹ • v.2.val,by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']⟩
  let x : Strip k q r := ((θ,v.1),⟨_,hv⟩)
  have hs : radius p x = ‖v.2.val‖ := by
    change Real.sqrt (1 + den p v.1.val * (‖v.2.val‖^2 - 1) / den p v.1.val) = _
    rw [mul_div_cancel_left₀ _ hp.ne',add_sub_cancel,Real.sqrt_sq hn.le]
  refine ⟨x,Prod.ext rfl (Subtype.ext ?_)⟩
  change radius p x • (‖v.2.val‖⁻¹ • v.2.val) = _
  rw [hs,smul_inv_smul₀ hn.ne']

lemma ext_emb : IsOpenEmbedding (extCoord p hr) := by
  have e₁ : IsEmbedding (fun v : Wide (q+1) k p.b => (v.1.val,v.2.val)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have e₂ : IsEmbedding (fun v : Strip k q r => ((v.1.1.val,v.1.2.val),v.2.val)) :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal
  refine ⟨plotEmbedding e₂ e₁ ?_ (inj p hr),?_⟩
  · intro _ m s g x _
    refine Iff.trans ?_ (ext_test p hr _ m s g x rfl)
    exact ⟨fun h => ⟨germFst h,germSnd h⟩,fun h => germPair h.1 h.2⟩
  have H : range (extCoord p hr) = clk p ⁻¹' Ioo (-r) r := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      change clk p (extCoord p hr x) ∈ Ioo (-r) r
      unfold clk
      rw [time]
      exact x.2.property
    exact surj p hr v
  rw [H]
  exact isOpen_Ioo.preimage (((den_smooth p).continuous.comp continuous_fst.subtype_val).mul
    ((continuous_snd.subtype_val.norm.pow 2).sub continuous_const))

lemma j_chart : openProduct (stripPlots k q r) (charts M.smooth) (p.j ∘ extCoord p hr) := by
  refine ⟨openWithin p.full.1 (ext_emb p hr)
    (Surgery.open_wide (L := M) (by rw [Nat.add_comm]; exact a.dim) p.j p.full.1) ?_,?_⟩
  · rintro _ ⟨v,rfl⟩
    change ‖radius p v • v.1.1.val‖ < p.b
    rw [radiusNorm]
    exact bound p hr v
  intro x m s f z hz
  exact (ext_test p hr x m s f z hz).trans
    (p.full.2 _ m s (extCoord p hr ∘ f) z (congrArg (extCoord p hr) hz))







lemma labels_agree (x : Strip k q r) (hs : r < 1/4) (he : 4*e.val < r)
    (y : markedSet p e) (eq : (onTube p hs he x).val = y.val) :
    p.axes.split x.1.2.val = (-Real.sqrt (1-‖y.val.2.2‖^2),y.val.2.2) ∧
    x.1.1.val = ‖y.val.1‖⁻¹ • y.val.1 := by
  let C₀ := cutoff p.r
  let v := transverse p.axes y.val
  have hy : normals y.val ∈ square (1/4) := square_mono hs.le
    (show normals y.val ∈ square r by rw [← eq];exact (onTube p hs he x).property.1)
  have ey : p.axes.split v = (Y y.val - 3,y.val.2.2) := p.axes.split.apply_symm_apply _
  have hz : ‖y.val.2.2‖ < 1/4 := (y.property.1.trans_lt p.margin).trans p.rhoSmall
  have hl : Cut.label p.axes v ≤ 1/8 := by
    unfold Cut.label
    rw [ey]
    change ‖y.val.2.2‖^2 ≤ _
    nlinarith [norm_nonneg y.val.2.2]
  have hget : C₀.get p.axes y.val = (x.1.1.val,x.1.2.val,profile p.r e x.2.val) := by
    rw [← eq]
    exact ((cutoff p.r).put_facts p.axes (valid_coords hs (toParam p he x))).2.2.2
  refine ⟨?_,(congrArg Prod.fst hget).symm⟩
  have face : x.1.2.val = C₀.back p.axes (P y.val) v :=
    (congrArg (fun a : Cut.Input k q => a.2.1) hget).symm
  have el : (p.axes.split x.1.2.val).2 = y.val.2.2 := by
    rw [face,C₀.back_label p.axes hl (show |P y.val| < 1/4 from hy.2),ey]
  have nonpos : (p.axes.split x.1.2.val).1 ≤ 0 := by
    rw [face,Cut.back,p.axes.split.apply_symm_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (by rw [ey];exact sub_nonpos.mpr y.property.2.1)
  have hn := p.axes.norm x.1.2.val
  rw [x.1.2.property,el] at hn
  refine Prod.ext ?_ el
  change (p.axes.split x.1.2.val).1 = -Real.sqrt (1-‖y.val.2.2‖^2)
  rw [show 1-‖y.val.2.2‖^2 = (p.axes.split x.1.2.val).1^2 by linarith,
    Real.sqrt_sq_eq_abs,abs_of_nonpos nonpos,neg_neg]

lemma j_mark (x : Strip k q r) (he : 4*e.val < r) (le : e.val ≤ p.w.val)
    (y : markedSet p e) (eq : (onTube p (hr.trans_lt p.small) he x).val = y.val) :
    boundaryMap le y = p.j (extCoord p hr x) := by
  have hτ : ell y.val = x.2.val := by rw [← eq]; exact (onTube_facts _ _ _ _).2.2
  obtain ⟨splitX,ray⟩ := labels_agree p x _ he y eq
  have hh := Join.depth p x.1.2 y.val.2.2 (y.property.1.trans_lt p.margin) splitX
  have hd : p.D x.1.2.val = den p x.1.2.val := by rw [hh,den,splitX];simp [sub_eq_add_neg]
  refine boundary_axis le y (hτ.trans_le (x.2.property.2.le.trans hr)) _
    ⟨extCoord p hr x,rfl,?_,splitX,hh,?_,?_⟩
  · change ‖radius p x • x.1.1.val‖ < _
    rw [radiusNorm];exact bound p hr x
  · have hn : 0 < ‖y.val.1‖ := by
      by_contra! h
      have heq := le_antisymm h (norm_nonneg _)
      have hu := x.1.1.property
      rw [ray,heq,inv_zero,zero_smul,norm_zero] at hu
      exact zero_ne_one hu
    exact ⟨radius p x * ‖y.val.1‖⁻¹,mul_pos (positive p hr x) (inv_pos.mpr hn),
      by rw [mul_smul,← ray];rfl⟩
  · change p.D x.1.2.val * _ = ell y.val
    rw [hd,hτ]
    exact time p hr x



def freeAt (x : Strip k q r) (hx : x.2.val ≤ 0) : Wall (q+1) k :=
  (x.1.2,⟨radius p x • x.1.1.val,by
    rw [radiusNorm,radius]
    have hp := den_ge p x.1.2
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by
      have := div_nonpos_of_nonpos_of_nonneg hx (show 0 ≤ den p x.1.2.val by linarith)
      linarith⟩⟩)

theorem free_point (hs : r < 1/4) (he : 4*e.val < r) (x : Strip k q r)
    (hx : x.2.val ≤ -e.val) :
    (onTube p hs he x).val =
      handlePoint S p (free (freeAt p x (hx.trans (neg_nonpos.mpr e.property.le)))) := by
  let C₀ := cutoff p.r
  have eq : profile p.r e x.2.val = (x.2.val,0) := by
    rw [profile,normal_free e p.r hx,add_zero]
  change C₀.put p.axes (x.1.1.val,x.1.2.val,profile p.r e x.2.val) =
     block p.axes (radius p x • x.1.1.val,x.1.2.val)
  rw [eq,Cut.put]
  simp only [C₀.move_zero]
  have hp := den_ge p x.1.2
  have hpos : 0 < den p x.1.2.val := by linarith
  have eqt : den p x.1.2.val * (1-‖radius p x • x.1.1.val‖^2) = -x.2.val := by
    rw [radiusNorm,radius,Real.sq_sqrt (by
      have h : -1 < x.2.val / den p x.1.2.val :=
        (lt_div_iff₀ hpos).mpr (by linarith [x.2.property.1])
      linarith)]
    field_simp
    ring
  change (Real.sqrt (den p x.1.2.val - -x.2.val) • x.1.1.val, -x.2.val,
      (p.axes.split x.1.2.val).2) =
    (Real.sqrt (den p x.1.2.val) • radius p x • x.1.1.val,_,_)
  rw [← smul_assoc,smul_eq_mul,radius,← Real.sqrt_mul hpos.le,
    show den p x.1.2.val * (1+x.2.val / den p x.1.2.val) = den p x.1.2.val - -x.2.val by
      field_simp;ring]
  exact Prod.ext rfl (Prod.ext eqt.symm rfl)

lemma free_value {B : PlaneChart p} {w : B.WidthChoice} (G : UnionSpace w.transition) (h : Room w r) (he : 4*e.val < r)
    (x : Strip k q r) (hx : x.2.val ≤ -e.val) :
    (modelTube G h (onTube p h.small he x)).val =
      handleIn S p G (free (freeAt p x (hx.trans (neg_nonpos.mpr e.property.le)))) := by
  exact congrArg G.chart (Subtype.ext (free_point p h.small he x hx))

lemma j_free (x : Strip k q r) (hx : x.2.val ≤ 0) :
    p.j (extCoord p hr x) = S.endMap.insert (freeAt p x hx) :=
  p.extendsFree (freeAt p x hx)

end Tip



attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
lemma match_across (R : Relative S p G c e)
    (hi : S.glue.old ∘ C.incoming.map = D.incoming.map)
    (h : Room w r) (hr : 4*e.val < r) (hs : r ≤ p.σ) (ok : Ready R r h)
    (near : ∀ (x : Strip k q r) (hx : x.2.val ≤ 0), x.2.val < -(r/2) →
      R.put (handleIn S p G (free (freeAt p x hx))) = D.outgoing.map (S.endMap.insert (freeAt p x hx))) :
    ∃ Q : EndAdjustment S, (∀ x : Strip k q r, x.2.val ≤ 2*e.val →
      Q.E (R.put (modelTube G h (onTube p h.small hr x)).val) =
        D.outgoing.map (p.j (extCoord p hs x))) ∧
      ∀ y, (∀ x : Strip k q r, D.outgoing.map y ≠ R.put (modelTube G h (onTube p h.small hr x)).val) →
        (∀ x, p.j (extCoord p hs x) ≠ y) → Q.E (D.outgoing.map y) = D.outgoing.map y := by
  obtain ⟨i,I,hi'⟩ := band_chart R hi h hr ok
  have match0 (x : Strip k q r) (hx : x.2.val < -(r/2)) : i x = p.j (extCoord p hs x) := by
    have hu : x.2.val ≤ -e.val := by linarith [e.property]
    have hv := hu.trans (neg_nonpos.mpr e.property.le)
    apply (CollarMotion.faceEmbedding D.outgoing).injective
    rw [hi',free_value p G h hr x hu,j_free p hs x hv]
    exact near x _ hx
  obtain ⟨Q,hQ,off⟩ := Shift.stretch S hi I (j_chart p hs)
    (show -r < -(r/2) by linarith [e.property]) (r:=2*e.val)
    (by linarith [e.property]) (by linarith [e.property]) match0
  refine ⟨Q,fun x hx => ?_,fun y hy hz => off _ ?_ ?_⟩
  · rw [← hi']
    exact hQ _ hx
  · rintro ⟨x,rfl⟩
    exact hy x (hi' x)
  rintro ⟨x,hx⟩
  exact hz x hx



end Edge
end Repair
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
