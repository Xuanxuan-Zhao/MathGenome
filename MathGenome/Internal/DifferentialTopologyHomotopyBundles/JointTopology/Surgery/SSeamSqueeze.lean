import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SSeamPlate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelGermExtension
noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open HandleData SurgeryData SmoothManifolds Domain Set Filter Topology
open CancelData (Point Width H P Y)
open FramedFilling Radial
open scoped ContDiff
universe u
set_option maxHeartbeats 800000

namespace Repair




namespace Squeeze


open scoped NNReal
open private perturb from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U K : Set E} {a : ℝ}

structure Motion (U : Set E) (a : ℝ) where
  F : E × ℝ ≃ₜ E × ℝ
  fw : ContDiff ℝ ∞ F
  bw : ContDiff ℝ ∞ F.symm
  level : ∀ x, (F x).2 = x.2
  support : ∃ K : Set (E × ℝ), IsCompact K ∧ K ⊆ U ×ˢ Ioo (-a) a ∧ ∀ x ∉ K, F x = x

def Motion.chain (m n : Motion U a) : Motion U a where
  F := m.F.trans n.F
  fw := n.fw.comp m.fw
  bw := m.bw.comp n.bw
  level x := (n.level (m.F x)).trans (m.level x)
  support := by
    obtain ⟨T,t,o,i⟩ := m.support
    obtain ⟨S,s,p,j⟩ := n.support
    refine ⟨_,t.union s,union_subset o p,fun x hx => ?_⟩
    rw [Homeomorph.trans_apply,i x (fun h => hx (.inl h)),j x (fun h => hx (.inr h))]

def Motion.back (m : Motion U a) : Motion U a where
  F := m.F.symm
  fw := m.bw
  bw := m.fw
  level x := (m.level (m.F.symm x)).symm.trans (congrArg Prod.snd (m.F.apply_symm_apply x))
  support := by
    obtain ⟨T,t,o,i⟩ := m.support
    exact ⟨T,t,o,fun x h => m.F.symm_apply_eq.mpr (i x h).symm⟩

def Moves (U K : Set E) (a : ℝ) (f : ℝ → E → E) (t u : ℝ) :=
  ∃ m : Motion U a, ∀ x ∈ K, m.F (f t x,0) = (f u x,0)

lemma shrink (o : IsOpen U) (ck : IsCompact K) (ha : 0 < a) (f : ℝ → E → E)
    (g : E → E) (hg : ContDiff ℝ ∞ g)
    (smooth : ∀ t, Continuous (f t))
    (inside : ∀ t ∈ Ioc (0 : ℝ) 1, MapsTo (f t) K U)
    (law : ∀ x, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ u : ℝ, f t x + (u/t-1) • g (f t x) = f u x)
    {b c : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) (hc : c ∈ Ioc (0:ℝ) 1) :
    Moves U K a f b c := by
  refine isPreconnected_Ioc.induction₂ (Moves U K a f) ?_ ?_ ?_ hb hc
  · intro t ht
    have cs := ck.image ((smooth t).prodMk (continuous_const (y:=(0 : ℝ))))
    obtain ⟨χ,dχ,_,hχ,uχ,oχ⟩ := StepCompare.LocalExtension.cutoff cs (o.prod isOpen_Ioo)
      (by
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨inside t ht hx,neg_lt_zero.mpr ha,ha⟩)
    let v := fun x : E × ℝ => χ x • (g x.1,(0 : ℝ))
    have dv : ContDiff ℝ ∞ v := dχ.smul ((hg.comp contDiff_fst).prodMk contDiff_const)
    have kv : HasCompactSupport v := hχ.smul_right
    obtain ⟨C,hC⟩ := dv.lipschitzWith_of_hasCompactSupport kv (by simp)
    let k := fun y : ℝ => y/t - 1
    have hct : Continuous (fun y => ‖k y‖₊ * C) := by unfold k; fun_prop
    filter_upwards [(hct.continuousAt (x := t) |>.eventually
      (gt_mem_nhds (show ‖k t‖₊ * C < 1 by simp [k,div_self ht.1.ne']))).filter_mono
        nhdsWithin_le_nhds] with y hy
    have hl : LipschitzWith (‖k y‖₊ * C) (fun x => k y • v x) := by
      apply LipschitzWith.of_dist_le_mul
      intro x z
      rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm (v x) (v z),NNReal.coe_mul,coe_nnnorm,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC.dist_le_mul x z) (norm_nonneg _)
    obtain ⟨F,hF,hG,h⟩ := perturb (g:=fun x => k y • v x) (by fun_prop) hl hy
    have level (x : E × ℝ) : (F x).2 = x.2 := by simp [h,v]
    have fix (x : E × ℝ) (hx : x ∉ tsupport χ) : F x = x := by
      have h₀ := image_eq_zero_of_notMem_tsupport hx
      simp [h,v,h₀]
    refine ⟨⟨F,hF,hG,level,_,hχ,uχ,fix⟩,fun x hx => ?_⟩
    change F _ = _
    have ho : χ (f t x,0) = 1 := (oχ _ ⟨x,hx,rfl⟩).self_of_nhds
    refine Prod.ext ?_ (level _)
    simpa only [h,v,ho,one_smul,Prod.fst_add,Prod.smul_fst,k] using law x t ht y
  · rintro x y z _ _ _ ⟨F,m⟩ ⟨G,n⟩
    exact ⟨F.chain G,fun p hp => (congrArg G.F (m p hp)).trans (n p hp)⟩
  · rintro x y _ _ ⟨F,m⟩
    exact ⟨F.back,fun p hp => F.F.symm_apply_eq.mpr (m p hp).symm⟩
end

variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
  {C : Cobordism A L} {D : Cobordism A M}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} {r : ℝ}





variable {e : Width}


open Plate
def coreSet (p : Prepared S.endMap N) (e : Width) : Set (V k × V q) :=
  {z | gap z ≤ e.val ∨ ‖z.1‖^2 ≤ 3 ∧ ‖z.2‖ ≤ p.δ.val}

lemma express (z : V k × V q) : gap z = (‖z.1‖^2-3)^2 + ‖z.2‖^2 - 1 := by
  simp only [gap,ground,P,Y];ring

lemma contained (le : e.val ≤ p.w.val) : coreSet p e ⊆ patchSet B e := by
  intro x h
  have hx : ground x ∈ LocalField.patch p.w p.w' p.δ := by
    refine ⟨le_rfl,?_⟩
    rcases h with h|⟨hx,hz⟩
    · exact .inl (neg_le.mp (h.trans le))
    right
    change ‖x.1‖^2 + (0:ℝ) ≤ 3 ∧ -p.w'.val ≤ p.δ.val^2 - ‖x.2‖^2
    exact ⟨by linarith,by nlinarith [p.w'.property,norm_nonneg x.2]⟩
  refine ⟨B.room _ hx rfl,?_⟩
  rcases lt_or_ge (gap x) (2*e.val) with h'|h'
  · exact .inl h'
  obtain ⟨hx,hz⟩ := Or.resolve_left h (by linarith [e.property])
  refine .inr ⟨hz.trans_lt p.margin,lt_of_le_of_ne hx ?_,by linarith [e.property]⟩
  intro he
  rw [express,he] at h'
  have hu := hz.trans_lt (p.margin.trans p.rhoSmall)
  nlinarith [norm_nonneg x.2,e.property]

lemma small (le : e.val ≤ p.w.val) (z : V k × V q) (hz : z ∈ coreSet p e) :
    ‖z.1‖ ≤ 4 ∧ ‖z.2‖ ≤ 2 := by
  rcases hz with hz|⟨hu,hz⟩
  · rw [express] at hz
    have he : e.val < 1 := by linarith [p.cut,p.small]
    have hx : ‖z.1‖^2-3 ≤ 2 := by nlinarith [sq_nonneg ‖z.2‖]
    exact ⟨by nlinarith,by nlinarith [sq_nonneg (‖z.1‖^2-3)]⟩
  exact ⟨by nlinarith,by linarith [p.margin,p.rhoSmall]⟩

lemma compact (le : e.val ≤ p.w.val) : IsCompact (coreSet p e) := by
  have hc : IsClosed (coreSet p e) := (isClosed_le gap_cont continuous_const).union
    ((isClosed_le (continuous_fst.norm.pow 2) continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const))
  refine (isCompact_closedBall 0 4).of_isClosed_subset hc ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  exact ⟨(small le z hz).1,by linarith [(small le z hz).2]⟩

def press (s : ℝ) (z : V k × V q) := (z.1,s • z.2)
def tilt (x : V k) (t : ℝ) (z : V k × V q) := (x + t • (z.1 - x),z.2)

lemma press_core {s : ℝ} (h : s ∈ Ioc (0:ℝ) 1) :
    MapsTo (press (k:=k) (q:=q) s) (coreSet p e) (coreSet p e) := by
  intro z hz
  have hn : ‖(press s z).2‖ ≤ ‖z.2‖ := by
    simp only [press,norm_smul,Real.norm_of_nonneg h.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  rcases hz with hz|⟨hu,hz⟩
  · left
    rw [express] at hz ⊢
    rw [show (press s z).1 = z.1 from rfl]
    nlinarith [norm_nonneg (press s z).2]
  exact .inr ⟨hu,hn.trans hz⟩

lemma tilt_core (x : V k) (hx : ‖x‖ = 7/4)
    {t : ℝ} (h : t ∈ Ioc (0:ℝ) 1)
    {z : V k × V q} (hz : z ∈ coreSet p e) (hd : ‖z.2‖ ≤ p.δ.val) :
    tilt x t z ∈ coreSet p e := by
  let y := tilt x t z
  have top : ‖y.1‖ ≤ max (7/4) ‖z.1‖ := by
    have he : y.1 = (1-t) • x + t • z.1 := by
      dsimp [y,tilt];rw [sub_smul,one_smul,smul_sub];abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h.2),Real.norm_of_nonneg h.1.le,hx]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (7/4:ℝ) ‖z.1‖) (sub_nonneg.mpr h.2),
      mul_le_mul_of_nonneg_left (le_max_right (7/4:ℝ) ‖z.1‖) h.1.le]
  rcases le_or_gt (‖y.1‖^2) 3 with h3|h3
  · exact .inr ⟨h3,hd⟩
  left
  change gap y ≤ e.val
  rw [express,show y.2 = z.2 from rfl]
  rcases le_max_iff.mp top with h7|h7
  · have h' := hd.trans_lt (p.margin.trans p.rhoSmall)
    have h₁ : ‖y.1‖^2-3 ≤ 1/2 := by nlinarith [norm_nonneg y.1]
    nlinarith [e.property,norm_nonneg z.2]
  have he : ‖y.1‖^2 ≤ ‖z.1‖^2 := by nlinarith [norm_nonneg y.1]
  have hz' := Or.resolve_right hz (fun hh => h3.not_ge (he.trans hh.1))
  rw [express] at hz'
  nlinarith



lemma squeezed (le : e.val ≤ p.w.val) {b : ℝ} (hb : 0 < b) :
    ∃ m : Motion (patchSet B e) b, ∀ z ∈ coreSet p e, gap (m.F (z,0)).1 < 0 := by
  let s := p.δ.val/4
  have hs : s ∈ Ioc (0:ℝ) 1 := ⟨by dsimp [s];linarith [p.δ.property.1],
    by dsimp [s];linarith [p.margin,p.rhoSmall]⟩
  let K := coreSet p e
  let U := patchSet B e
  have sub : K ⊆ U := contained le
  have cm : IsCompact K := compact le
  have h₁ : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  obtain ⟨m,hm⟩ := shrink (patch_open B e) cm hb press (fun z => (0,z.2))
    (by fun_prop) (by intro t;unfold press;fun_prop)
    (fun _ ht _ hz => sub (press_core ht hz)) (by
      intro x t ht u
      ext1
      · simp [press]
      change t • x.2 + (u/t-1) • (t • x.2) = u • x.2
      rw [smul_smul,← add_smul]
      congr 1
      field_simp [ht.1.ne']
      ring) h₁ hs
  have hz' (z : V k × V q) (hz : z ∈ K) : ‖(press s z).2‖ ≤ p.δ.val := by
    rw [press,norm_smul,Real.norm_of_nonneg hs.1.le]
    have hl := mul_le_mul_of_nonneg_left (small le _ hz).2 hs.1.le
    dsimp [s] at *
    linarith [p.δ.property.1]
  obtain ⟨v,hv⟩ := exists_ne (0 : V k)
  let x := ((7/4 : ℝ) / ‖v‖) • v
  have hx : ‖x‖ = 7/4 := by
    have hp := norm_pos_iff.mpr hv
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  let K' := press s '' K
  have ck : IsCompact K' := cm.image (by unfold press;fun_prop)
  have tt : (1/100:ℝ) ∈ Ioc (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨n,hn⟩ := shrink (patch_open B e) ck hb (tilt x) (fun z => (z.1-x,0))
    (by fun_prop) (by intro t;unfold tilt;fun_prop)
    (by
      rintro t ht _ ⟨z,hz,rfl⟩
      exact sub (tilt_core x hx ht (press_core hs hz) (hz' z hz)))
    (by
      intro z t ht u
      ext1
      · change x + t • (z.1-x) + (u/t-1) • (x + t • (z.1-x) - x) = x + u • (z.1-x)
        rw [add_sub_cancel_left,add_assoc,smul_smul,← add_smul]
        congr 2
        field_simp [ht.1.ne']
        ring
      simp [tilt]) h₁ tt
  refine ⟨m.chain n,fun z hz => ?_⟩
  have eq := hm z hz
  rw [show press 1 z = z by simp [press]] at eq
  have eq' := hn (press s z) ⟨z,hz,rfl⟩
  rw [show tilt x 1 (press s z) = press s z by simp [tilt]] at eq'
  let y := tilt x (1/100) (press s z)
  have em : (m.chain n).F (z,0) = (y,0) := (congrArg n.F eq).trans eq'
  rw [em]
  change gap y < 0
  have h₂ : ‖y.2‖ < 1/4 := (hz' z hz).trans_lt (p.margin.trans p.rhoSmall)
  have h₃ : |‖y.1‖ - ‖x‖| ≤ 1/10 := by
    apply (abs_norm_sub_norm_le _ _).trans
    change ‖x + (1/100:ℝ) • (z.1 - x) - x‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg tt.1.le]
    linarith [norm_sub_le z.1 x,(small le _ hz).1]
  obtain ⟨hl,hu⟩ := abs_le.mp h₃
  have ll : 5/2 ≤ ‖y.1‖^2 := by nlinarith
  have uu : ‖y.1‖^2 ≤ 7/2 := by nlinarith [norm_nonneg y.1]
  rw [express]
  nlinarith [norm_nonneg y.2]





open ReorderData.Lower Surgery.TraceCharts Surgery.TraceCharts.Prepared
section Window
variable {D₀ : Set (V k × V q)} {b : ℝ}
abbrev Window (D₀ : Set (V k × V q)) (b : ℝ) := D₀ ×ˢ Ioo (-b) b

variable (m : Motion D₀ b)



omit [NeZero k] [NeZero q] in
lemma win (m : Motion D₀ b) (x : (V k × V q) × ℝ) :
    m.F x ∈ Window D₀ b ↔ x ∈ Window D₀ b := by
  obtain ⟨K,_,hs,hf⟩ := m.support
  constructor
  · intro hx
    by_contra hn
    rw [hf _ (fun h => hn (hs h))] at hx
    exact hn hx
  intro hx
  by_contra hn
  have h' := hf (m.F x) (fun h => hn (hs h))
  exact hn (by rw [m.F.injective h'];exact hx)

def realMove : Window D₀ b ≃ₜ Window D₀ b :=
  m.F.subtype (fun x => (win m x).symm)

omit [NeZero k] [NeZero q] in
lemma move_test : openProduct (ambient Subtype.val) (ambient Subtype.val) (realMove m) := by
  refine ⟨(realMove m).isOpenEmbedding,?_⟩
  intro y n U f z _
  constructor
  · exact fun h => germMap h m.F m.fw
  intro h
  have h' := germMap h m.F.symm m.bw
  exact (goodCongr (Eventually.of_forall fun t => m.F.symm_apply_apply (f t).val)).mp h'

omit [NeZero k] [NeZero q] in
lemma localized :
    ∃ K : Set (Window D₀ b), IsCompact K ∧ ∀ x ∉ K, realMove m x = x := by
  obtain ⟨K,ck,hs,hf⟩ := m.support
  let f : K → Window D₀ b := fun x => ⟨_,hs x.property⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp ck
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  refine ⟨range f,isCompact_range cf,fun x hx => Subtype.ext (hf x.val ?_)⟩
  exact fun h => hx ⟨⟨_,h⟩,rfl⟩

variable (G : UnionSpace w.transition)
def depthIn (w : B.WidthChoice) (t : Ioo (-(w.ε/2)) (w.ε/2)) : Ioo (-w.ε) w.ε :=
  ⟨t.val,by linarith [t.property.1,w.pos],by linarith [t.property.2,w.pos]⟩

def slot (i : D₀ → L.X) (x : Window D₀ (w.ε/2)) :=
  G.old (i ⟨x.val.1,x.property.1⟩,depthIn w ⟨x.val.2,x.property.2⟩)

lemma slot_height (i : D₀ → L.X) (x : Window D₀ (w.ε/2)) :
    height G (slot G i x) = x.val.2 := height_old G _

lemma slot_test (i : D₀ → L.X) (oi : openProduct (ambient Subtype.val) (charts L.smooth) i) :
    openProduct (ambient Subtype.val) (plots G) (slot G i) := by
  let f : Window D₀ (w.ε/2) → w.Strip := fun x =>
    (i ⟨x.val.1,x.property.1⟩,depthIn w ⟨x.val.2,x.property.2⟩)
  have hf : IsOpenEmbedding f := by
    have ho : IsOpenEmbedding (depthIn w) :=
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.of_comp_iff (depthIn w)).mp isOpen_Ioo.isOpenEmbedding_subtypeVal
    exact (oi.1.prodMap ho).comp (Homeomorph.Set.prod D₀ _).isOpenEmbedding
  refine ⟨G.oldOpen.comp hf,?_⟩
  intro y n U g z _
  refine Iff.trans ?_ (Seam.strip_test S p G U (f ∘ g) z)
  let t : U → D₀ := fun u => ⟨(g u).val.1,(g u).property.1⟩
  have ht := oi.2 _ n U t z rfl
  exact ⟨fun h => ⟨ht.mp (germFst h),germSnd h⟩,
    fun h => germPair (ht.mpr h.1) h.2⟩

lemma global (i : D₀ → L.X) (oi : openProduct (ambient Subtype.val) (charts L.smooth) i)
    (m : Motion D₀ (w.ε/2)) :
    ∃ E : G.Z ≃ₜ G.Z, openProduct (plots G) (plots G) E ∧
      (∀ x, E (slot G i x) = slot G i (realMove m x)) ∧
      (∀ x, height G (E x) = height G x) ∧
      (∀ x, height G x < -(w.ε/2) → E x = x) := by
  have germs : GermPlots (plots G) := fun h => ⟨h.1,fun e => (show_plots e).mp h⟩
  obtain ⟨K,ck,hk⟩ := localized m
  obtain ⟨E,o,h,u⟩ := extendMotion germs (slot_test G i oi) _ (move_test m) ck hk
  refine ⟨E,o,h,fun x => ?_,fun x hx => u x ?_⟩
  · by_cases hx : x ∈ range (slot G i)
    · obtain ⟨v,rfl⟩ := hx
      rw [h,slot_height,slot_height]
      exact m.level v.val
    rw [u _ hx]
  rintro ⟨v,rfl⟩
  rw [slot_height] at hx
  exact (v.property.2.1.not_gt hx)
end Window



variable {G : UnionSpace w.transition} {c : Collared C}

structure Tuning (G : UnionSpace w.transition) (e : Width) where
  E : G.Z ≃ₜ G.Z
  test : openProduct (plots G) (plots G) E
  depth : ∀ x, height G (E x) = height G x
  far : ∀ x, height G x < -(w.ε/2) → E x = x
  still : ∀ x : B.U, gap x.val ≤ e.val → ⇑E =ᶠ[𝓝 (basePt G (B.put x))] id

def onBase (w : B.WidthChoice) {U : Set (V k × V q)} (x : U) :
    Window U (w.ε/2) :=
  ⟨(x.val,0),x.property,neg_lt_zero.mpr (half_pos w.pos),half_pos w.pos⟩

lemma slot_base (G : UnionSpace w.transition) {U : Set (V k × V q)} (i : U → L.X) (x : U) :
    slot G i (onBase w x) = basePt G (i x) := rfl

lemma tune (X : Far.Aligned S p G c) (hi : S.glue.old ∘ C.incoming.map = D.incoming.map) :
    ∃ T : Tuning G X.e, ∀ x ∈ coreSet p X.e, ∀ hx : x ∈ B.U, ∀ hy : x ∈ Plate.cap p X.e,
      X.R.put (T.E (basePt G (B.put ⟨x,hx⟩))) = D.outgoing.map (want X ⟨x,hy⟩) := by
  obtain ⟨j,oj,hj,mark⟩ := combined X hi
  obtain ⟨m,hm⟩ := squeezed (B:=B) X.le (half_pos w.pos)
  let i := Plate.first B X.e
  have oi := first_chart B X.e
  obtain ⟨F,f,fi,hf,df⟩ := global G i oi m
  obtain ⟨J,g,gj,hg,dg⟩ := global G j oj m
  let E := F.trans J.symm
  have test : openProduct (plots G) (plots G) E := by
    refine ⟨E.isOpenEmbedding,fun x n U t z hz => ?_⟩
    have eq : J ∘ E ∘ t = F ∘ t := funext fun _ => J.apply_symm_apply _
    have he := g.2 _ n U (E ∘ t) z rfl
    rw [eq] at he
    exact (f.2 x n U t z hz).trans he.symm
  have level (x : G.Z) : height G (E x) = height G x :=
    (hg (E x)).symm.trans ((congrArg (height G) (J.apply_symm_apply (F x))).trans (hf x))
  have far (x : G.Z) (h : height G x < -(w.ε/2)) : E x = x :=
    J.symm_apply_eq.mpr ((df _ h).trans (dg _ h).symm)
  have mapped (x : Window (patchSet B X.e) (w.ε/2))
      (hx : gap (realMove m x).val.1 ≤ 2*X.e.val) :
      E (slot G i x) = slot G j x := by
    refine J.symm_apply_eq.mpr ?_
    change F (slot G i x) = J (slot G j x)
    rw [fi,gj]
    unfold slot
    rw [hj ⟨(realMove m x).val.1,(realMove m x).property.1⟩ hx]
  have stay (x : B.U) (hx : gap x.val ≤ X.e.val) :
      ⇑E =ᶠ[𝓝 (basePt G (B.put x))] id := by
    have hk : x.val ∈ coreSet p X.e := .inl hx
    let t : patchSet B X.e := ⟨x.val,contained X.le hk⟩
    let v := onBase w t
    have eq : basePt G (B.put x) = slot G i v := rfl
    rw [eq,← (slot_test G i oi).1.map_nhds_eq]
    apply eventually_map.mpr
    have c₁ : Continuous (fun u : Window (patchSet B X.e) (w.ε/2) => gap u.val.1) :=
      gap_cont.comp continuous_subtype_val.fst
    have c₂ : Continuous (fun u => gap (realMove m u).val.1) := c₁.comp (realMove m).continuous
    have hv : gap v.val.1 < 2*X.e.val := hx.trans_lt (by linarith [X.e.property])
    have hv' : gap (realMove m v).val.1 < 2*X.e.val :=
      (hm x.val hk).trans (by linarith [X.e.property])
    filter_upwards [c₁.continuousAt.eventually (gt_mem_nhds hv),
      c₂.continuousAt.eventually (gt_mem_nhds hv')] with u hu hu'
    change E (slot G i u) = slot G i u
    rw [mapped _ (le_of_lt hu')]
    unfold slot
    rw [hj ⟨u.val.1,u.property.1⟩ (le_of_lt hu)]
  refine ⟨⟨E,test,level,far,stay⟩,fun x hk hx hy => ?_⟩
  let v : patchSet B X.e := ⟨x,contained X.le hk⟩
  change X.R.put (E (slot G i (onBase w v))) = _
  have hm' : gap (realMove m (onBase w v)).val.1 ≤ 2*X.e.val :=
    (hm x hk).le.trans (by linarith [X.e.property])
  rw [mapped _ hm',slot_base]
  exact mark v hy





open Marking RimCoordinates FirstChart
namespace Tuning
variable (T : Tuning G e)

def inv : Tuning G e where
  E := T.E.symm
  test := by
    refine ⟨T.E.symm.isOpenEmbedding,fun _ n U f z _ => ?_⟩
    have h := T.test.2 _ n U (T.E.symm ∘ f) z rfl
    rw [show T.E ∘ T.E.symm ∘ f = f from funext fun _ => T.E.apply_symm_apply _] at h
    exact h.symm
  depth x := (T.depth (T.E.symm x)).symm.trans (congrArg (height G) (T.E.apply_symm_apply x))
  far x h := T.E.symm_apply_eq.mpr (T.far x h).symm
  still x hx := (T.still x hx).mono fun y h => T.E.symm_apply_eq.mpr h.symm

def cut (z : G.Z) : G.Z := if height G z ≤ 0 then T.E z else z

lemma cut_depth (z : G.Z) : height G (T.cut z) = height G z := by
  unfold cut
  split
  · exact T.depth z
  rfl

lemma cut_inv (z : G.Z) : T.inv.cut (T.cut z) = z := by
  unfold cut
  rw [show height G (if height G z ≤ 0 then T.E z else z) = height G z from T.cut_depth z]
  by_cases h : height G z ≤ 0
  · rw [ite_eq_left h,ite_eq_left h];exact T.E.symm_apply_apply _
  rw [ite_eq_right h,ite_eq_right h]

def map (x : region G e) : region G e :=
  ⟨T.cut x.val,by
    by_cases h : height G x.val ≤ 0
    · exact .inl (show height G (T.cut x.val) ≤ 0 by rw [cut_depth];exact h)
    rw [cut,ite_eq_right h]
    exact x.property⟩

lemma stationary (x : w.main) (ht : x.val.2.1 = 0) (hp : -e.val ≤ P x.val) :
    ⇑T.E =ᶠ[𝓝 (G.chart x)] id := by
  let y : B.U := ⟨horizontal x.val,x.property.2.resolve_left (by rw [ht];exact w.pos.not_gt)⟩
  have he : ground y.val = x.val := Prod.ext rfl (Prod.ext ht.symm rfl)
  have hy : gap y.val ≤ e.val := by rw [gap,he];linarith
  have hg : basePt G (B.put y) = G.chart x := by
    rw [base_eq];exact congrArg G.chart (Subtype.ext he)
  rw [← hg]
  exact T.still y hy

lemma cut_stationary (x : w.main) (ht : x.val.2.1 = 0) (hp : -e.val ≤ P x.val) :
    T.cut =ᶠ[𝓝 (G.chart x)] id := by
  filter_upwards [T.stationary x ht hp] with z hz
  unfold cut
  rw [hz]
  simp

lemma flat_neighborhood (x : w.main) (ht : x.val.2.1 = 0) (hp : P x.val < -e.val) :
    ∀ᶠ z in 𝓝 (G.chart x), z ∈ region G e → height G z ≤ 0 := by
  rw [← G.chartOpen.map_nhds_eq]
  apply eventually_map.mpr
  have h₀ : e.val < ell x.val := by rw [ell,ht];linarith
  have co : Continuous (fun y : w.main => ell y.val) :=
    continuous_subtype_val.snd.fst.neg.sub (smoothP.continuous.comp continuous_subtype_val)
  filter_upwards [co.continuousAt.eventually (Ioi_mem_nhds h₀),
    (smoothP.continuous.comp continuous_subtype_val).continuousAt.eventually (gt_mem_nhds hp)] with y hy hy'
  intro hm
  rw [height_chart]
  have he := (region_chart G e y).mp hm
  unfold H CancelData.M at he
  rw [((p.r e.val e.property).choose_spec.2.2.2.2 _ _).2.2.1
    ((show e.val < ell y.val from hy).le.trans (le_abs_self _))] at he
  have hl : P y.val < -e.val := hy'
  rw [max_eq_left (by change e.val < -y.val.2.1 - P y.val at hy;linarith [e.property])] at he
  linarith

lemma local_choice (h : Room w r) (hr : 2*e.val < r) (c : Collared C) (x : region G e) :
    (Subtype.val ∘ T.map =ᶠ[𝓝 x] Subtype.val) ∨
      (Subtype.val ∘ T.map =ᶠ[𝓝 x] T.E ∘ Subtype.val) := by
  have hc : Continuous (fun x : region G e => height G x.val) :=
    (height_continuous S p G).comp continuous_subtype_val
  have hlow (hh : ∀ᶠ y in 𝓝 x, height G y.val ≤ 0) :
      Subtype.val ∘ T.map =ᶠ[𝓝 x] T.E ∘ Subtype.val :=
    hh.mono fun y h' => show T.cut y.val = _ by rw [cut,ite_eq_left h'];rfl
  rcases lt_trichotomy (height G x.val) 0 with hl|hl|hl
  · exact .inr (hlow ((hc.continuousAt.eventually (gt_mem_nhds hl)).mono fun _ h' => le_of_lt h'))
  · by_cases hm : x.val ∈ range G.chart
    · obtain ⟨y,hy⟩ := hm
      have ht : y.val.2.1 = 0 := by rw [← hy,height_chart] at hl;exact hl
      rcases le_or_gt (-e.val) (P y.val) with hp|hp
      · have hi := T.cut_stationary y ht hp
        rw [hy] at hi
        exact .inl (continuous_subtype_val.continuousAt.eventually hi)
      have hi := flat_neighborhood (G:=G) y ht hp
      rw [hy] at hi
      exact .inr (hlow ((continuous_subtype_val.continuousAt.eventually hi).mono fun z hz =>
        hz z.property))
    have hz : x.val ∉ range (Subtype.val ∘ modelTube (e:=e) G h) := by
      rintro ⟨u,hu⟩;exact hm ⟨_,hu⟩
    have hoff : x.val ∉ G.chart '' {x : w.main | x.val ∈ wallSet p r} :=
      fun he => hm (image_subset_range _ _ he)
    rcases off_or_pair (c:=c) h hr x hz hoff with hn|hn
    · exact .inr (hlow (hn.mono fun z he => (lower_range S p G c _).mp he))
    obtain ⟨z,he⟩ := hn.self_of_nhds
    exact (hm ⟨_,he⟩).elim
  exact .inl ((hc.continuousAt.eventually (Ioi_mem_nhds hl)).mono fun _ h' =>
    ite_eq_right (not_le.mpr h'))
end Tuning



namespace Tuning
variable (T : Tuning G e)

lemma map_cont (h : Room w r) (hr : 2*e.val < r) (c : Collared C) : Continuous T.map := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  rw [continuous_iff_continuousAt]
  intro x
  rcases T.local_choice h hr c x with hh|hh
  · exact continuous_subtype_val.continuousAt.congr hh.symm
  exact (T.E.continuous.comp continuous_subtype_val).continuousAt.congr hh.symm

def restrict (h : Room w r) (hr : 2*e.val < r) (c : Collared C) : region G e ≃ₜ region G e where
  toFun := T.map
  invFun := T.inv.map
  left_inv _ := Subtype.ext (T.cut_inv _)
  right_inv _ := Subtype.ext (T.inv.cut_inv _)
  continuous_toFun := T.map_cont h hr c
  continuous_invFun := T.inv.map_cont h hr c

lemma map_forward (h : Room w r) (hr : 2*e.val < r) (c : Collared C)
    {n} {s : Set (ModelData.Euclidean n)} (f : s → region G e) (z : s)
    (hf : plots G s (Subtype.val ∘ f) z) :
    plots G s (Subtype.val ∘ T.map ∘ f) z := by
  have hc : ContinuousAt f z := IsInducing.subtypeVal.continuousAt_iff.mpr hf.1
  rcases T.local_choice h hr c (f z) with hh|hh
  · exact (show_plots (hh.comp_tendsto hc)).mpr hf
  exact (show_plots (hh.comp_tendsto hc)).mpr (T.test.2 _ n s (Subtype.val ∘ f) z rfl |>.mp hf)

lemma map_test (h : Room w r) (hr : 2*e.val < r) (c : Collared C)
    {n} {s : Set (ModelData.Euclidean n)} (f : s → region G e) (z : s) :
    plots G s (Subtype.val ∘ f) z ↔ plots G s (Subtype.val ∘ T.map ∘ f) z := by
  refine ⟨T.map_forward h hr c f z,fun hg => ?_⟩
  have he := T.inv.map_forward h hr c (T.map ∘ f) z hg
  rwa [show T.inv.map ∘ T.map ∘ f = f from funext fun _ => Subtype.ext (T.cut_inv _)] at he

def correct (R : Relative S p G c e) (h : Room w r) (hr : 2*e.val < r) :
    Relative S p G c e where
  push := R.push
  fixed := R.fixed
  smooth := R.smooth
  put := R.put ∘ T.cut
  emb := R.emb.comp (T.restrict h hr c).isOpenEmbedding
  image := by
    rw [← R.image]
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,(T.map ⟨z,hz⟩).property,rfl⟩
    rintro ⟨z,hz,rfl⟩
    obtain ⟨y,hy⟩ := (T.restrict h hr c).surjective ⟨z,hz⟩
    exact ⟨_,y.property,congrArg R.put (congrArg Subtype.val hy)⟩
  overlap t ht := by
    have ht' : height G (inward G c.right t) < -(w.ε/2) := by
      rw [inward,height_old]
      change scale c.right w * t.2.val < _
      linarith [mul_lt_mul_of_neg_left ht (scale_neg c.right (w := w)),scale_width c.right (w := w)]
    rw [Function.comp_apply,cut,ite_eq_left (show height G (inward G c.right t) ≤ 0 by
      linarith [w.pos]),T.far _ ht']
    exact R.overlap _ ht
  deep x hx := by
    intro n U f z hz
    have hh : height G (T.map x).val < -(w.ε/2) := (T.cut_depth _).trans_lt hx
    exact (T.map_test h hr c f z).trans (R.deep _ hh n U (T.map ∘ f) z (congrArg T.map hz))
end Tuning



namespace Tuning
variable (T : Tuning G e)

lemma at_wall (R : Relative S p G c e) (h : Room w r) (hr : 2*e.val < r)
    {n} {s : Set (ModelData.Euclidean n)} (z : s) (f : s → G.Z)
    (hf : ∀ y, f y ∈ region G e) (fix : T.cut =ᶠ[𝓝 (f z)] id) :
    charts D.W.smooth s (R.put ∘ f) z ↔ charts D.W.smooth s ((T.correct R h hr).put ∘ f) z := by
  let b : s → region G e := fun y => ⟨_,hf y⟩
  have pull (R' : Relative S p G c e) (hh : charts D.W.smooth s (R'.put ∘ f) z) :
      ContinuousAt f z := by
    have hb : ContinuousAt b z := R'.emb.isEmbedding.isInducing.continuousAt_iff.mpr hh.1
    exact continuous_subtype_val.continuousAt.comp hb
  have he (hc : ContinuousAt f z) : (T.correct R h hr).put ∘ f =ᶠ[𝓝 z] R.put ∘ f :=
    (fix.comp_tendsto hc).fun_comp R.put
  constructor
  · exact fun hh => (DGlue.chartsCongr _ (he (pull R hh))).mpr hh
  exact fun hh => (DGlue.chartsCongr _ (he (pull (T.correct R h hr) hh))).mp hh

lemma finish (R : Relative S p G c e) (h : Room w r) (hr : 2*e.val < r)
    (ok : Ready R r h) (he : e.val ≤ p.w.val)
    (marked : ∀ (x : w.main) (y : markedSet p e), x.val = y.val →
      R.put (T.cut (G.chart x)) = D.outgoing.map (boundaryMap he y)) :
    WallRepair (T.correct R h hr) := by
  obtain ⟨hk,hp,hj,hpos,hK⟩ := wall_basic (p:=p) (w:=w) h.small hr
  have stand (v : w.main) (hv : v.val ∈ wallSet p r) :
      T.cut =ᶠ[𝓝 (G.chart v)] id := T.cut_stationary v (hp hv) (by linarith [hpos _ hv,e.property])
  refine repair_from_pieces _ he marked hk hp hj hpos hK ?_ ?_ ?_
  · intro v hv t ht n s f z hz
    refine (ok.left t (ht.symm ▸ wall_away (e:=e) (G:=G) h v hv) n s f z hz).trans
      (T.at_wall R h hr z (inward G c.right ∘ f) (fun y => ?_) ?_)
    · exact .inl ((lower_range S p G c _).mp ⟨f y,rfl⟩)
    rw [Function.comp_apply,hz,ht]
    exact stand v hv
  · intro v hv t ht n s f z hz
    refine (ok.right t (ht.symm ▸ wall_away (e:=e) (G:=G) h v hv) n s f z hz).trans
      (T.at_wall R h hr z (handleIn S p G ∘ f) (fun y => Far.in_region G e (f y)) ?_)
    rw [Function.comp_apply,hz,ht]
    exact stand v hv
  intro x hx n s f z hz
  have h' : (T.map x).val ∉ G.chart '' {v : w.main | v.val ∈ wallSet p r} := by
    rintro ⟨v,hv,hh⟩
    have eq : T.cut (G.chart v) = G.chart v := (stand v hv).eq_of_nhds
    have hf : G.chart v = x.val :=
      (T.cut_inv _).symm.trans ((congrArg T.inv.cut (eq.trans hh)).trans (T.cut_inv _))
    exact hx ⟨v,hv,hf⟩
  exact (T.map_test h hr c f z).trans
    (off_good R h hr ok (T.map x) h' n s (T.map ∘ f) z (congrArg T.map hz))

end Tuning

lemma complete (X : Far.Aligned S p G c)
    (hi : S.glue.old ∘ C.incoming.map = D.incoming.map) :
    ∃ R : Relative S p G c X.e, WallRepair R := by
  obtain ⟨T,hm⟩ := tune X hi
  have hr : 2*X.e.val < X.r := by linarith [X.hr,X.e.property]
  refine ⟨T.correct X.R X.h hr,T.finish X.R X.h hr X.ok X.le ?_⟩
  intro x y eq
  have he : H p.r X.e x.val = 0 := eq.symm ▸ y.property.2.2
  have ht : 0 ≤ x.val.2.1 := by
    have h := ((p.r X.e.val X.e.property).choose_spec.2.2.2.2 (-x.val.2.1) (P x.val)).1
    have h' : max (-x.val.2.1) (P x.val) ≤ 0 := h.trans_eq he
    linarith [(le_max_left _ _).trans h']
  rcases le_or_gt (ell x.val) X.e.val with hl|hl
  · have hs : T.cut (G.chart x) = G.chart x := by
      rcases ht.eq_or_lt with hz|hz
      · exact (T.cut_stationary x hz.symm (by unfold ell at hl;linarith)).eq_of_nhds
      rw [Tuning.cut,height_chart,ite_eq_right hz.not_ge]
    rw [hs]
    exact Far.covered X x y eq (eq ▸ (show ell x.val ≤ 2*X.e.val by linarith [X.e.property]))
  have h₀ : x.val.2.1 = 0 := by
    unfold H CancelData.M at he
    rw [((p.r X.e.val X.e.property).choose_spec.2.2.2.2 _ _).2.2.1
      (hl.le.trans (le_abs_self _))] at he
    unfold ell at hl
    rw [max_eq_left (by linarith [X.e.property])] at he
    linarith
  let a₀ := horizontal x.val
  have hy : ground a₀ = x.val := Prod.ext rfl (Prod.ext h₀.symm rfl)
  have hg : X.e.val < gap a₀ := by rw [← at_gap,hy];exact hl
  have hz : ‖a₀.2‖ ≤ p.δ.val := show ‖x.val.2.2‖ ≤ _ by rw [eq];exact y.property.1
  have h₂ : ‖a₀.1‖^2 ≤ 3 := by
    have hu : Y x.val ≤ 3 := eq.symm ▸ y.property.2.1
    unfold Y at hu
    change ‖x.val.1‖^2 ≤ 3
    linarith
  have hx : a₀ ∈ B.U := x.property.2.resolve_left (by rw [h₀];exact w.pos.not_gt)
  have hd : a₀ ∈ Plate.cap p X.e := by
    refine ⟨hz.trans_lt p.margin,lt_of_le_of_ne h₂ ?_,hg⟩
    intro h
    rw [express,h] at hg
    nlinarith [X.e.property,hz.trans_lt (p.margin.trans p.rhoSmall),norm_nonneg a₀.2]
  have hp : G.chart x = basePt G (B.put ⟨a₀,hx⟩) := by
    rw [base_eq];exact congrArg G.chart (Subtype.ext hy.symm)
  have hf : boundaryMap X.le y = want X ⟨a₀,hd⟩ :=
    congrArg (whole X.le) (Subtype.ext (hy.trans eq).symm)
  rw [Tuning.cut,height_chart,h₀,ite_eq_left le_rfl,hf,hp]
  exact hm _ (.inr ⟨h₂,hz⟩) hx hd

theorem seam : firstSeamType.{u} := by
  intro d k q _ _ A L M C D a N S p c hi B hf _ w G
  obtain ⟨X⟩ := Far.align G c hf hi
  exact ⟨c,X.e,X.le,complete X hi⟩



end Squeeze
end Repair
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
