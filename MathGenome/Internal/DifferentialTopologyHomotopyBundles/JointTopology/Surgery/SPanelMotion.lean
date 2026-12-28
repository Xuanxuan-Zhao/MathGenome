import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SPanelMotion
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
namespace JointTopology.ReorderData.Lower
open HandleData Set Topology Filter
open scoped NNReal ContDiff
namespace Compression
abbrev Space := ℝ × Plane

private theorem perturb (V : Space → Space) (hv : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) :
    ∃ (a : ℝ) (e : Space ≃ₜ Space), 0 < a ∧ a < 1 ∧
      (∀ x, e x = x - a • V x) ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hv (by simp)
  let a : ℝ := 1 / (2 * (C + 1 : ℝ))
  have cp : 0 ≤ (C : ℝ) := C.coe_nonneg
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a < 1 := by unfold a; rw [div_lt_iff₀ (by positivity)]; linarith
  have hac : a * C < 1 := by
    unfold a
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  let f := fun x => x - a • V x
  let c : ℝ≥0 := ⟨a * C, by positivity⟩
  have ap : ApproximatesLinearOn f (ContinuousLinearEquiv.refl ℝ Space : Space →L[ℝ] Space) univ c := by
    intro x _ y _
    change ‖x - a • V x - (y - a • V y) - (x-y)‖ ≤ a * C * ‖x-y‖
    rw [show x - a • V x - (y - a • V y) - (x-y) = a • (V y - V x) by rw [smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg ha.le, mul_assoc, norm_sub_rev x y]
    exact mul_le_mul_of_nonneg_left (hC.norm_sub_le y x) ha.le
  have small : c < ‖(ContinuousLinearMap.id ℝ Space)‖₊⁻¹ := by
    rw [ContinuousLinearMap.nnnorm_id, inv_one]
    exact hac
  let e := ap.toHomeomorph f (.inr small)
  have sm : ContDiff ℝ ∞ e := contDiff_id.sub ((contDiff_const (c := a)).smul hv)
  refine ⟨a,e,ha,ha1,fun _ => rfl, sm, ?_⟩
  have hd (x : Space) := (hv.differentiable (by simp) x).hasFDerivAt
  have hu (x : Space) : IsUnit (1 - a • fderiv ℝ V x) := by
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hd x).le_of_lipschitz hC) ha.le) hac
  apply e.contDiff_symm (f₀' := fun x => ContinuousLinearEquiv.ofUnit (hu x).unit) _ sm
  intro x
  exact (hasFDerivAt_id x).sub ((hd x).const_smul a)

variable {ε b δ r ρ : ℝ}

structure Motion (ε b : ℝ) where
  e : Space ≃ₜ Space
  sm : ContDiff ℝ ∞ e
  inv : ContDiff ℝ ∞ e.symm
  time : ∀ x, (e x).1 = x.1
  radial : ∀ x, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ (e x).2 = c • x.2
  fixed : ∀ x, x.1 = 0 ∨ ‖x.2‖ ≤ ε ∨ b ≤ ‖x.2‖ → e x = x

theorem Motion.bound (m : Motion ε b) (x : Space) : ‖(m.e x).2‖ ≤ ‖x.2‖ := by
  obtain ⟨c,hc,h1,he⟩ := m.radial x
  rw [he,norm_smul,Real.norm_of_nonneg hc.le]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

def Motion.thenDo (m n : Motion ε b) : Motion ε b where
  e := m.e.trans n.e
  sm := n.sm.comp m.sm
  inv := m.inv.comp n.inv
  time x := (n.time _).trans (m.time x)
  radial x := by
    obtain ⟨c,hc,h1,he⟩ := m.radial x
    obtain ⟨d,hd,h2,hf⟩ := n.radial (m.e x)
    exact ⟨d*c,mul_pos hd hc,(mul_le_of_le_one_left hc.le h2).trans h1,by rw [Homeomorph.trans_apply,hf,he,mul_smul]⟩
  fixed x hx := by rw [Homeomorph.trans_apply,m.fixed x hx,n.fixed x hx]

private theorem step (hed : ε < δ) (hrb : r < b) :
    ∃ (m : Motion ε b) (u : ℝ), 0 < u ∧ u < 1 ∧
      ∀ x : Space, x.1 = 1 → δ ≤ ‖x.2‖ → ‖x.2‖ ≤ r →
        ‖(m.e x).2‖ = u * ‖x.2‖ := by
  let U := Ioo (0:ℝ) 2 ×ˢ ((fun p : Plane => ‖p‖) ⁻¹' Ioo ε b)
  let K := ({1} : Set ℝ) ×ˢ ((fun p : Plane => ‖p‖) ⁻¹' Icc δ r)
  have op : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.preimage continuous_norm)
  have cl : IsClosed K := isClosed_singleton.prod (isClosed_Icc.preimage continuous_norm)
  have sub : K ⊆ U := by
    rintro ⟨t,p⟩ ⟨ht,hp,hq⟩
    change t = 1 at ht
    exact ⟨by rw [show (t,p).1 = 1 from ht]; constructor <;> norm_num,
      hed.trans_le hp, hq.trans_lt hrb⟩
  obtain ⟨g,hg,gb,gs,go⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) op cl sub
  let V : Space → Space := fun x => (0,g x • x.2)
  have vv : ContDiff ℝ ∞ V := contDiff_const.prodMk (hg.smul contDiff_snd)
  have supp : Function.support V ⊆ U := by
    rw [← gs]
    intro x hx
    by_contra hn
    have h : g x = 0 := Function.notMem_support.mp hn
    exact hx (by simp [V,h])
  have vk : HasCompactSupport V := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (0:ℝ)) (b := 2)).prod (isCompact_closedBall (0 : Plane) b))
    intro x hx
    obtain ⟨ht,_,hp⟩ := supp hx
    exact ⟨Ioo_subset_Icc_self ht, by rw [Metric.mem_closedBall,dist_zero_right]; exact hp.le⟩
  obtain ⟨a,e,ha,ha1,eqn,sm,inv⟩ := perturb V vv vk
  have form (x : Space) : e x = (x.1,(1-a*g x) • x.2) := by
    rw [eqn, sub_smul, one_smul, mul_smul]
    ext <;> simp [V]
  have rad (x : Space) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ (e x).2 = c • x.2 := by
    obtain ⟨lo,hi⟩ := gb (mem_range_self x)
    exact ⟨_,sub_pos.mpr ((mul_le_of_le_one_right ha.le hi).trans_lt ha1),
      sub_le_self _ (mul_nonneg ha.le lo),congrArg Prod.snd (form x)⟩
  have fx (x : Space) (h : x.1 = 0 ∨ ‖x.2‖ ≤ ε ∨ b ≤ ‖x.2‖) : e x = x := by
    have hz : V x = 0 := by
      apply Function.notMem_support.mp
      intro hx
      obtain ⟨⟨ht,_⟩,hl,hu⟩ := supp hx
      rcases h with h|h|h
      · exact ht.ne h.symm
      · exact hl.not_ge h
      · exact hu.not_ge h
    rw [eqn,hz,smul_zero,sub_zero]
  let m : Motion ε b := ⟨e,sm,inv,fun x => by rw [form],rad,fx⟩
  refine ⟨m,1-a,sub_pos.mpr ha1,sub_lt_self _ ha,?_⟩
  intro x ht hl hu
  change ‖(e x).2‖ = _
  rw [form,(go x).mp ⟨ht,hl,hu⟩,mul_one]
  exact (norm_smul _ _).trans (by rw [Real.norm_of_nonneg (sub_nonneg.mpr ha1.le)])

theorem compress (he : 0 < ε) (hed : ε < δ) (hdr : δ < r) (hrb : r < b) :
    ∃ m : Motion ε b, ∀ p : Plane, ‖p‖ < r → ‖(m.e (1,p)).2‖ < δ := by
  obtain ⟨s,u,hu,hu1,contract⟩ := step hed hrb
  have hd := he.trans hed
  have hr := hd.trans hdr
  have iter (n : ℕ) : ∃ m : Motion ε b, ∀ p : Plane, ‖p‖ < r →
      ‖(m.e (1,p)).2‖ < δ ∨ ‖(m.e (1,p)).2‖ ≤ u^n * r := by
    induction n with
    | zero =>
      let i : Motion ε b := ⟨Homeomorph.refl _,contDiff_id,contDiff_id,fun _ => rfl,
        fun _ => ⟨1,zero_lt_one,le_rfl,(one_smul _ _).symm⟩,fun _ _ => rfl⟩
      exact ⟨i,fun p hp => Or.inr (by rw [pow_zero,one_mul]; exact hp.le)⟩
    | succ n ih =>
      obtain ⟨m,hm⟩ := ih
      refine ⟨m.thenDo s,fun p hp => ?_⟩
      by_cases h : ‖(m.e (1,p)).2‖ < δ
      · exact Or.inl ((s.bound _).trans_lt h)
      right
      change ‖(s.e (m.e (1,p))).2‖ ≤ _
      rw [contract _ (m.time _) (le_of_not_gt h) ((m.bound _).trans hp.le),pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hm p hp).resolve_left h) hu.le
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hd hr) hu1
  obtain ⟨m,hm⟩ := iter n
  exact ⟨m,fun p hp => (hm p hp).elim id (fun h => h.trans_lt ((lt_div_iff₀ hr).mp hn))⟩

theorem sq {p : Plane} : p ∈ square r ↔ ‖p‖ < r := by
  simp [square,Prod.norm_def,Real.norm_eq_abs]

structure Panel (ρ : ℝ) (D : Set Plane) where
  cone : Set Plane
  closed : IsClosed cone
  scale : ∀ (c : ℝ), 0 < c → ∀ p : Plane, c • p ∈ cone ↔ p ∈ cone
  mem : ∀ p, p ∈ D ↔ ‖p‖ < ρ ∧ p ∈ cone

def left (ρ : ℝ) : Panel ρ (leftHalf ρ) where
  cone := {x | 0 ≤ x.1}
  closed := isClosed_le continuous_const continuous_fst
  scale c hc p := by
    change 0 ≤ c * p.1 ↔ 0 ≤ p.1
    exact mul_nonneg_iff_of_pos_left hc
  mem p := and_congr sq Iff.rfl

def right (ρ : ℝ) : Panel ρ (quadrant ρ) where
  cone := {x | x.1 ≤ 0 ∧ 0 ≤ x.2}
  closed := (isClosed_le continuous_fst continuous_const).inter
    (isClosed_le continuous_const continuous_snd)
  scale c hc p := by
    change c * p.1 ≤ 0 ∧ 0 ≤ c * p.2 ↔ p.1 ≤ 0 ∧ 0 ≤ p.2
    exact and_congr (by simpa using (show c * p.1 ≤ c * 0 ↔ p.1 ≤ 0 from mul_le_mul_iff_right₀ hc)) (mul_nonneg_iff_of_pos_left hc)
  mem p := and_congr sq Iff.rfl

variable {D : Set Plane} {k q : ℕ}

theorem Panel.stable (P : Panel ρ D) (m : Motion ε b) (hb : b < ρ) (x : Space) :
    (m.e x).2 ∈ D ↔ x.2 ∈ D := by
  by_cases h : b ≤ ‖x.2‖
  · rw [m.fixed x (.inr (.inr h))]
  have hx := (lt_of_not_ge h).trans hb
  obtain ⟨c,hc,_,hc'⟩ := m.radial x
  rw [P.mem,P.mem,and_iff_right ((m.bound _).trans_lt hx),and_iff_right hx,hc',P.scale c hc]

theorem Panel.compact (P : Panel ρ D) (hb : b < ρ) :
    IsCompact {x : D | ‖x.val‖ ≤ b} := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have eq : Subtype.val '' {x : D | ‖x.val‖ ≤ b} =
      Metric.closedBall (0 : Plane) b ∩ P.cone := by
    ext p
    rw [mem_inter_iff,Metric.mem_closedBall,dist_zero_right]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,((P.mem _).mp x.property).2⟩
    · rintro ⟨h,hp⟩
      exact ⟨⟨p,(P.mem _).mpr ⟨h.trans_lt hb,hp⟩⟩,h,rfl⟩
  rw [eq]
  exact (isCompact_closedBall _ _).inter_right P.closed

theorem compactSphere (k : ℕ) : CompactSpace (Sphere k) := by
  apply isCompact_iff_compactSpace.mp
  have h := isCompact_sphere (0 : V k) 1
  simp [Metric.sphere,dist_zero_right] at h
  exact h

structure Action (D : Set Plane) where
  f : Space → Space
  sm : ContDiff ℝ ∞ f
  tm : ∀ x, (f x).1 = x.1
  maps : ∀ x, x.2 ∈ D → (f x).2 ∈ D

def Action.run (a : Action D) (t : ℝ) (x : Rim k q × D) : Rim k q × D :=
  (x.1,⟨(a.f (t,x.2.val)).2,a.maps _ x.2.property⟩)

theorem Action.cont (a : Action D) :
    Continuous (fun p : ℝ × Rim k q × D => a.run p.1 p.2) := by
  unfold run
  have := a.sm.continuous
  fun_prop

theorem Action.cancel {a z : Action D} (h : Function.LeftInverse z.f a.f)
    (t : ℝ) (x : Rim k q × D) : z.run t (a.run t x) = x := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change (z.f (t,(a.f (t,x.2.val)).2)).2 = x.2.val
  rw [show (t,(a.f (t,x.2.val)).2) = a.f (t,x.2.val) from Prod.ext (a.tm (t,x.2.val)).symm rfl,h _]

open SmoothManifolds.ModelData

theorem Action.plot (a : Action D) {d : ℕ} {s : Set (Euclidean d)}
    {t : s → ℝ} {f : s → Rim k q × D} {x : s}
    (ht : ambient (id : ℝ → ℝ) s t x) (hf : seamPlots k q D s f x) :
    seamPlots k q D s (fun y => a.run (t y) (f y)) x := by
  obtain ⟨U,oU,xU,T,hT,eT⟩ := ht
  obtain ⟨W,oW,xW,F,hF,eF⟩ := hf
  refine ⟨U ∩ W,oU.inter oW,⟨xU,xW⟩,
    fun y => ((F y).1,(F y).2.1,(a.f (T y,(F y).2.2)).2),?_,?_⟩
  · have A := hT.mono (inter_subset_left (t := W))
    have B := hF.mono (inter_subset_right (s := U))
    exact B.fst.prodMk (B.snd.fst.prodMk
      (a.sm.comp_contDiffOn (A.prodMk B.snd.snd)).snd)
  · filter_upwards [eT,eF] with y hy hz
    dsimp only [Function.comp_apply,id] at hy hz ⊢
    rw [hy,hz]
    rfl

theorem Action.slicePlot (a : Action D) (t : ℝ) {d : ℕ} {s : Set (Euclidean d)}
    {f : s → Rim k q × D} {x : s} (hf : seamPlots k q D s f x) :
    seamPlots k q D s (a.run t ∘ f) x :=
  a.plot (t := fun _ => t) ⟨univ,isOpen_univ,mem_univ _,fun _ => t,
    contDiffOn_const,EventuallyEq.rfl⟩ hf

structure Flow (D : Set Plane) where
  a : Action D
  z : Action D
  l : Function.LeftInverse z.f a.f
  r : Function.LeftInverse a.f z.f

def restrict (m : Motion ε b) (hb : b < ρ) (P : Panel ρ D) : Flow D where
  a := ⟨m.e,m.sm,m.time,fun x => (P.stable m hb x).mpr⟩
  z := ⟨m.e.symm,m.inv,by
    intro x
    simpa using (m.time (m.e.symm x)).symm,by
    intro x hx
    apply (P.stable m hb _).mp
    simpa⟩
  l := m.e.symm_apply_apply
  r := m.e.apply_symm_apply

variable (v : Flow D)

def Flow.slice (t : ℝ) : (Rim k q × D) ≃ₜ (Rim k q × D) where
  toFun := v.a.run t
  invFun := v.z.run t
  left_inv := Action.cancel v.l t
  right_inv := Action.cancel v.r t
  continuous_toFun := v.a.cont.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := v.z.cont.comp (continuous_const.prodMk continuous_id)

def Flow.track : (ℝ × Rim k q × D) ≃ₜ (ℝ × Rim k q × D) where
  toFun p := (p.1,v.a.run p.1 p.2)
  invFun p := (p.1,v.z.run p.1 p.2)
  left_inv _p := Prod.ext rfl (Action.cancel v.l _ _)
  right_inv _p := Prod.ext rfl (Action.cancel v.r _ _)
  continuous_toFun := continuous_fst.prodMk v.a.cont
  continuous_invFun := continuous_fst.prodMk v.z.cont

theorem Flow.sliceSmooth (t : ℝ) : openProduct (seamPlots k q D) (seamPlots k q D) (v.slice t) := by
  refine ⟨(v.slice t).isOpenEmbedding,?_⟩
  intro p d s f x _
  constructor
  · exact fun h => v.a.slicePlot t h
  · intro h
    have hh := v.z.slicePlot t h
    change seamPlots k q D s ((v.slice t).symm ∘ ((v.slice t) ∘ f)) x at hh
    simpa [Function.comp_def] using hh

def tracks (k q : ℕ) (D : Set Plane) : Plots (ℝ × Rim k q × D) :=
  pair (ambient (id : ℝ → ℝ)) (seamPlots k q D)

theorem Flow.trackSmooth : openProduct (tracks k q D) (tracks k q D) v.track := by
  refine ⟨v.track.isOpenEmbedding,?_⟩
  intro p d s f x _
  constructor
  · intro h
    exact ⟨h.1,v.a.plot h.1 h.2⟩
  · intro h
    have hh : tracks k q D s (v.track.symm ∘ (v.track ∘ f)) x :=
      ⟨h.1,v.z.plot h.1 h.2⟩
    simpa [Function.comp_def] using hh

variable (m : Motion ε b) (hb : b < ρ) (P : Panel ρ D)

theorem runFixed (t : ℝ) (x : Rim k q × D)
    (h : t = 0 ∨ ‖x.2.val‖ ≤ ε ∨ b ≤ ‖x.2.val‖) :
    (restrict m hb P).a.run t x = x := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (m.e (t,x.2.val)).2 = _
  rw [m.fixed _ h]

theorem runScale (t : ℝ) (x : Rim k q × D) :
    ((restrict m hb P).a.run t x).1 = x.1 ∧
    ∃ c : ℝ, 0 < c ∧ ((restrict m hb P).a.run t x).2.val = c • x.2.val := by
  obtain ⟨c,hc,_,hc'⟩ := m.radial (t,x.2.val)
  exact ⟨rfl,c,hc,hc'⟩

theorem runCompact : ∃ K : Set (Rim k q × D), IsCompact K ∧
    ∀ x, x ∉ K → (restrict m hb P).slice 1 x = x := by
  let := compactSphere k
  let := compactSphere q
  refine ⟨_,(isCompact_univ (X := Rim k q)).prod (P.compact hb),?_⟩
  intro x hx
  apply runFixed
  exact .inr (.inr (le_of_not_ge (fun h => hx ⟨mem_univ _,h⟩)))

theorem firstZero (x : Rim k q × D) :
    ((restrict m hb P).slice 1 x).2.val.1 = 0 ↔ x.2.val.1 = 0 := by
  obtain ⟨_,c,hc,he⟩ := runScale m hb P 1 x
  change ((restrict m hb P).a.run 1 x).2.val.1 = 0 ↔ _
  rw [he]
  change c * x.2.val.1 = 0 ↔ _
  simp [hc.ne']

theorem secondZero (x : Rim k q × D) :
    ((restrict m hb P).slice 1 x).2.val.2 = 0 ↔ x.2.val.2 = 0 := by
  obtain ⟨_,c,hc,he⟩ := runScale m hb P 1 x
  change ((restrict m hb P).a.run 1 x).2.val.2 = 0 ↔ _
  rw [he]
  change c * x.2.val.2 = 0 ↔ _
  simp [hc.ne']

end Compression
open Compression

theorem panelMotionExists {k q : ℕ} {ρ r δ : ℝ} (hd : 0 < δ) (hdr : δ < r) (hr : r < ρ) :
    ∃ m : PanelMotion k q ρ r δ, PanelPath m := by
  obtain ⟨ε,he,hed⟩ := exists_between hd
  obtain ⟨b,hrb,hb⟩ := exists_between hr
  obtain ⟨m,small⟩ := compress he hed hdr hrb
  let l := restrict m hb (left ρ)
  let h := restrict m hb (right ρ)
  let a : PanelMotion k q ρ r δ := {
    l := l.slice 1
    h := h.slice 1
    sl := l.sliceSmooth 1
    sh := h.sliceSmooth 1
    kl := runCompact m hb (left ρ)
    kh := runCompact m hb (right ρ)
    face := firstZero m hb (left ρ)
    side := firstZero m hb (right ρ)
    top := secondZero m hb (right ρ)
    center := by
      intro x hx
      apply runFixed
      right; left
      rw [hx,show ((0,0) : Plane) = 0 from rfl,norm_zero]
      exact he.le
    agree := by
      intro x y hxy hv
      refine ⟨hxy,?_⟩
      change (m.e (1,x.2.val)).2 = (m.e (1,y.2.val)).2
      rw [hv]
    leftSmall := fun x hx => sq.mpr (small _ (sq.mp hx))
    rightSmall := fun x hx => sq.mpr (small _ (sq.mp hx)) }
  refine ⟨a,l.a.run,h.a.run,⟨l.track,fun _ => rfl,l.trackSmooth⟩,
    ⟨h.track,fun _ => rfl,h.trackSmooth⟩,?_,?_,rfl,rfl,
    ⟨ε,b,he,hed.trans (hdr.trans hrb),hb,?_⟩,runScale m hb (left ρ),runScale m hb (right ρ)⟩
  · exact funext fun x => runFixed m hb (left ρ) 0 x (.inl rfl)
  · exact funext fun x => runFixed m hb (right ρ) 0 x (.inl rfl)
  · intro t
    exact ⟨fun x hx => runFixed m hb (left ρ) t x (.inr hx),
      fun x hx => runFixed m hb (right ρ) t x (.inr hx)⟩

end JointTopology.ReorderData.Lower
