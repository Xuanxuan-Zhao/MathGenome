import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandPinch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandEndpointModel

noncomputable section
namespace IndexGeometry.TOP08.BandEndpointModel
open Geometry Surgery JointTopology.HandleData Set NormedSpace BandPinchSpec BandArcSpec BandPinch
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
variable {M : Space} {q r : ℕ} {u v Y x : S q} {h : ℝ} {R : Orth q}

def distSlope (u : S q) (h : ℝ) (x : S q) := radius u (2*h) x * (2*h)
def read (u x : S q) := (⟪u.val,x.val⟫_ℝ)⁻¹ • x.val - u.val

lemma recover {p : V (q+1)} (hp : ⟪u.val,p⟫_ℝ = 0) (hx : x.val = ξ u p) :
    0 < ⟪u.val,x.val⟫_ℝ ∧ read u x = p := by
  have hn := norm_normalize_eq_one_iff.mp ((congrArg norm hx).symm.trans (unitNorm x))
  have e : ⟪u.val,x.val⟫_ℝ = ‖u.val+p‖⁻¹ := by
    rw [hx,ξ,NormedSpace.normalize,real_inner_smul_right,inner_add_right,BandPinch.self,hp]; ring
  rw [read,e,hx,ξ,NormedSpace.normalize,inv_inv,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
  exact ⟨inv_pos.mpr (norm_pos_iff.mpr hn),add_sub_cancel_left _ _⟩

lemma distance (hh : 0 < h) {p : V (q+1)} (hp : ⟪u.val,p⟫_ℝ = 0)
    (hx : x.val = ξ u p) (hb : ‖p‖ ≤ 3*h) : distSlope u h x = ‖p‖ := by
  rw [distSlope,radiusSlope (by positivity) hp hx (by linarith),div_mul_cancel₀ _ (by positivity)]

lemma chart (hh : 0 < h) (hx : distSlope u h x ≤ 3*h) :
    0 < ⟪u.val,x.val⟫_ℝ ∧ ⟪u.val,read u x⟫_ℝ = 0 ∧ x.val = ξ u (read u x) ∧
    ‖read u x‖ = distSlope u h x ∧ x ∈ N u h := by
  unfold distSlope at *
  obtain ⟨p,hp,he,hn⟩ := radiusChart (u := u) (h := 2*h) (by positivity) x
    (le_of_mul_le_mul_right (by linarith) (show 0 < 2*h by positivity))
  rw [(recover hp he).2]
  exact ⟨(recover hp he).1,hp,he,hn,p,hp,hn.trans_le hx,he⟩

lemma denom (hh : 0 < h) (p : V (q+1)) : 0 < ‖p‖^2 + (h^2-‖p‖^2)^2 := by
  by_cases e : p = 0
  · subst p; simp; positivity
  have := norm_pos_iff.mpr e
  positivity

lemma bubNorm (hh : 0 < h) (hr : R u.val = v.val) {p : V (q+1)}
    (hp : ⟪u.val,p⟫_ℝ = 0) : ‖bubble v R h p‖ = 1 := by
  have ho : ⟪v.val,R p⟫_ℝ = 0 := by rw [← hr,R.inner_map_map,hp]
  rw [bubble,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (denom hh p).le),
    inv_mul_eq_one₀ (denom hh p).ne']
  symm
  apply (sq_eq_sq₀ (norm_nonneg _) (denom hh p).le).mp
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,
    norm_smul,norm_smul,R.norm_map,unitNorm,mul_pow,mul_pow,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs]
  ring

lemma bubZero (hh : 0 < h) (v : S q) (R : Orth q) : bubble v R h 0 = -v.val := by
  simp only [bubble,norm_zero,map_zero,smul_zero,add_zero,zero_add,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,zero_sub,neg_smul,smul_neg]
  rw [← mul_smul,inv_mul_cancel₀ (by positivity),one_smul]

lemma bubRim (hh : 0 < h) (v : S q) (R : Orth q) {p : V (q+1)} (e : ‖p‖ = h) :
    bubble v R h p = v.val := by
  simp [bubble,e,inv_smul_smul₀ (show h^2 ≠ 0 by positivity)]

def mix (t a b : ℝ) := (1-t)*a+t*b
lemma between {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (a b : ℝ) :
    min a b ≤ mix t a b ∧ mix t a b ≤ max a b := by
  unfold mix
  rcases le_total a b with h'|h'
  · rw [min_eq_left h',max_eq_right h']
    constructor <;> nlinarith [ht.1,ht.2]
  rw [min_eq_right h',max_eq_left h']
  constructor <;> nlinarith [ht.1,ht.2]

abbrev I := unitInterval
section Glue
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {s t : Set X}

def first (t : I) : I := projIcc 0 1 zero_le_one (2*t.val)
def second (t : I) : I := projIcc 0 1 zero_le_one (2*t.val-1)
def run (f g : I × X → Z) (a : I × X) :=
  if a.1.val ≤ 1/2 then f (first a.1,a.2) else g (second a.1,a.2)

lemma runCont {f g : I × X → Z} (cf : Continuous f) (cg : Continuous g)
    (e : ∀ x, f (1,x) = g (0,x)) : Continuous (run f g) := by
  have c1 : Continuous first := by unfold first; fun_prop
  have c2 : Continuous second := by unfold second; fun_prop
  apply continuous_if_le (continuous_subtype_val.comp continuous_fst) continuous_const
  · exact (cf.comp ((c1.comp continuous_fst).prodMk continuous_snd)).continuousOn
  · exact (cg.comp ((c2.comp continuous_fst).prodMk continuous_snd)).continuousOn
  intro a ha
  change a.1.val = 1/2 at ha
  rw [show first a.1 = 1 by ext; norm_num [first,coe_projIcc,ha],
      show second a.1 = 0 by ext; norm_num [second,coe_projIcc,ha],e]

omit [TopologicalSpace X] [TopologicalSpace Z] in
@[simp] lemma runZero (f g : I × X → Z) (x : X) : run f g (0,x) = f (0,x) := by
  have e : first 0 = 0 := by ext; norm_num [first,coe_projIcc]
  norm_num [run,e]
omit [TopologicalSpace X] [TopologicalSpace Z] in
@[simp] lemma runOne (f g : I × X → Z) (x : X) : run f g (1,x) = g (1,x) := by
  have e : second 1 = 1 := by ext; norm_num [second,coe_projIcc]
  norm_num [run,e]

lemma glue (hs : IsClosed s) (ht : IsClosed t)
    (f : I × s → Z) (g : I × t → Z) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ i x (a : x ∈ s) (b : x ∈ t), f (i,⟨x,a⟩) = g (i,⟨x,b⟩)) :
    ∃ H : I × ↥(s ∪ t) → Z, Continuous H ∧
      (∀ i (x : ↥(s ∪ t)) (a : x.val ∈ s), H (i,x) = f (i,⟨x,a⟩)) ∧
      (∀ i (x : ↥(s ∪ t)) (b : x.val ∈ t), H (i,x) = g (i,⟨x,b⟩)) := by
  classical
  let H := fun z : I × ↥(s ∪ t) => if a : z.2.val ∈ s then f (z.1,⟨_,a⟩)
    else g (z.1,⟨_,z.2.property.resolve_left a⟩)
  have left (i) (x : ↥(s ∪ t)) (a : x.val ∈ s) : H (i,x) = f (i,⟨x,a⟩) := dite_eq_left a
  have right (i) (x : ↥(s ∪ t)) (b : x.val ∈ t) : H (i,x) = g (i,⟨x,b⟩) := by
    by_cases a : x.val ∈ s
    · rw [left i x a,e i _ a b]
    exact dite_eq_right a
  refine ⟨H,?_,left,right⟩
  let p := fun z : I × ↥(s ∪ t) => z.2.val
  have cp : Continuous p := by unfold p; fun_prop
  have l : ContinuousOn H (p ⁻¹' s) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (cf.comp (show Continuous (fun z : ↥(p ⁻¹' s) => (z.val.1, (⟨_,z.property⟩ : s))) by
      fun_prop)).congr (fun z => (left _ _ z.property).symm)
  have r' : ContinuousOn H (p ⁻¹' t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (cg.comp (show Continuous (fun z : ↥(p ⁻¹' t) => (z.val.1, (⟨_,z.property⟩ : t))) by
      fun_prop)).congr (fun z => (right _ _ z.property).symm)
  exact continuous_iff_continuousAt.mpr fun z =>
    ((l.union_of_isClosed r' (hs.preimage cp) (ht.preimage cp)).mono
      (show univ ⊆ _ from fun a _ => a.2.property)).continuousAt (by simp)
end Glue

structure Data (M : Space) (q r : ℕ) where
  C : Datum M q r
  B : Datum M q r
  T : Datum M q r
  u : S q
  v : S q
  Y : S q
  R : Orth q
  h : ℝ
  hh : 0 < h
  hr : R u.val = v.val
  hy : Y.val = -v.val
  L : Collar T
  z : S r
  d : Ioo (-L.germ.width) L.germ.width
  A : Path (core C u) (slice L z d v)
  Q : ∀ w, Path (core T w) (slice L z d w)
  cq : Continuous (fun a : S q × I => Q a.1 a.2)
  l : ℝ
  τ : ℝ
  b : ℝ
  hl : l < 0
  K : S q × ℝ → M
  e : S q → ℝ
  F : V (q+1) → V (q+1)
  ck : ContinuousOn K (N u h ×ˢ Icc l 1)
  ce : Continuous e
  cf : Continuous F
  base : ∀ a ∈ N u h, K (a,l) = core C a ∧ e a ∈ Icc l 1
  axis : ∀ t : I, K (u,if t.val ≤ 1/2 then l*(1-2*t.val) else 2*t.val-1) = A t
  tip : ∀ a ∈ N u h, ∀ t ∈ Ioc τ 1, ∃ w : S q, w.val = R a.val ∧
    Radial L w z (d.val + b*(1-t)) (K (a,t))
  center : F 0 = Y.val
  off : ∀ a ∉ N u h, core B a = core C a
  profile : ∀ (a : S q) (p : V (q+1)), ⟪u.val,p⟫_ℝ = 0 → a.val = ξ u p →
      (‖p‖ ∈ Icc (2*h) (3*h) → core B a = core C a) ∧
      (‖p‖ ∈ Icc h (2*h) → core B a = K (a,e a)) ∧
      (‖p‖ = 2*h → e a = l) ∧
      (‖p‖ = h → τ < e a ∧ F p = v.val + R p ∧
        (1+d.val)*‖F p‖-1 = d.val + b*(1-e a)) ∧
      (‖p‖ ≤ h → (p ≠ 0 → 0 < ⟪R p,F p⟫_ℝ) ∧
        ∃ w : S q, w.val = normalize (F p) ∧
          Radial L w z ((1+d.val)*‖F p‖-1) (core B a))

namespace Data
variable (D : Data M q r)
def ρ := distSlope D.u D.h
def p := read D.u
lemma cρ : Continuous D.ρ := (radiusCont D.u (show 0 < 2*D.h by linarith [D.hh])).mul continuous_const
lemma info (a : S q) (ha : D.ρ a ≤ 3*D.h) :
    0 < ⟪D.u.val,a.val⟫_ℝ ∧ ⟪D.u.val,D.p a⟫_ℝ = 0 ∧ a.val = ξ D.u (D.p a) ∧
    ‖D.p a‖ = D.ρ a ∧ a ∈ N D.u D.h := chart D.hh ha

lemma cp {X : Type} [TopologicalSpace X] {a : X → S q} (ca : Continuous a)
    (ha : ∀ x, D.ρ (a x) ≤ 3*D.h) : Continuous (fun x => D.p (a x)) := by
  have c := continuous_subtype_val.comp ca
  exact (((continuous_const.inner (𝕜 := ℝ) c).inv₀ fun x => (D.info _ (ha x)).1.ne').smul c).sub continuous_const

def cap := {a | D.ρ a ≤ D.h}
def neck := {a | D.ρ a ∈ Icc D.h (2*D.h)}
def outer := {a | D.ρ a ∈ Icc (2*D.h) (3*D.h)}
def far := {a | 3*D.h ≤ D.ρ a}

lemma capBound (a : D.cap) : D.ρ a ≤ 3*D.h :=
  le_trans a.property (by linarith [D.hh] : D.h ≤ 3*D.h)
lemma capNorm (a : D.cap) : ‖D.p a‖ ≤ D.h :=
  (D.info a (D.capBound a)).2.2.2.1.trans_le a.property
lemma capPerp (a : D.cap) : ⟪D.u.val,D.p a⟫_ℝ = 0 := (D.info a (D.capBound a)).2.1

def raw (a : I × D.cap) :=
  (1-a.1.val) • D.F (D.p a.2) + a.1.val • bubble D.v D.R D.h (D.p a.2)

lemma rawNe (t : I) (a : D.cap) : D.raw (t,a) ≠ 0 := by
  have hp := D.capPerp a
  have hn := D.capNorm a
  have hf := ((D.profile a _ hp (D.info a (D.capBound a)).2.2.1).2.2.2.2 hn).1
  have hu := bubNorm D.hh D.hr hp
  by_cases he : D.p a = 0
  · have e : D.raw (t,a) = D.Y.val := by
      simp only [raw,he,D.center,bubZero D.hh,← D.hy]
      module
    rw [e]
    exact norm_ne_zero_iff.mp (by rw [unitNorm]; norm_num)
  by_cases ht : t.val = 1
  · simp only [raw,ht,sub_self,zero_smul,one_smul,zero_add]
    exact norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have ho : ⟪D.R (D.p a),D.v.val⟫_ℝ = 0 := by
    rw [← D.hr,D.R.inner_map_map,real_inner_comm,hp]
  have hb : 0 ≤ ⟪D.R (D.p a),bubble D.v D.R D.h (D.p a)⟫_ℝ := by
    rw [bubble,real_inner_smul_right,inner_add_right,real_inner_smul_right,ho,
      mul_zero,zero_add,real_inner_smul_right,real_inner_self_eq_norm_sq]
    have hl := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hn 2)
    positivity
  have pos : 0 < ⟪D.R (D.p a),D.raw (t,a)⟫_ℝ := by
    rw [raw,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne t.property.2 ht))
      (hf he)) (mul_nonneg t.property.1 hb)
  intro e
  rw [e,inner_zero_right] at pos
  exact lt_irrefl _ pos

def angle (a : I × D.cap) : S q :=
  ⟨normalize (D.raw a),mem_sphere_zero_iff_norm.mpr (norm_normalize (D.rawNe a.1 a.2))⟩
def level (a : S q) := (1+D.d.val)*‖D.F (D.p a)‖-1

lemma initial (a : D.cap) : Radial D.L (D.angle (0,a)) D.z (D.level a) (core D.B a) := by
  obtain ⟨w,hw,hr⟩ := ((D.profile a _ (D.capPerp a)
    (D.info a (D.capBound a)).2.2.1).2.2.2.2 (D.capNorm a)).2
  rw [show D.angle (0,a) = w from Subtype.ext (by simp [angle,raw,hw])]
  exact hr

def depth (a : I × D.cap) : Ioo (-D.L.germ.width) D.L.germ.width :=
  ⟨mix a.1.val (D.level a.2) D.d.val,by
    obtain ⟨s,hs,_⟩ := D.initial a.2
    rw [← hs]
    have m := between a.1.property s.val D.d.val
    exact ⟨lt_of_lt_of_le (lt_min s.property.1 D.d.property.1) m.1,
      lt_of_le_of_lt m.2 (max_lt s.property.2 D.d.property.2)⟩⟩

def disk (a : I × D.cap) := slice D.L D.z (D.depth a) (D.angle a)
def back (a : I × D.cap) := (D.Q (D.angle (1,a.2))).symm a.1
def inside := run D.disk D.back

lemma angleOne (a : D.cap) : (D.angle (1,a)).val = bubble D.v D.R D.h (D.p a) := by
  simp [angle,raw,normalize_eq_self_of_norm_eq_one (bubNorm D.hh D.hr (D.capPerp a))]

lemma cAngle : Continuous D.angle := by
  have c := D.cp (a := fun a : I × D.cap => a.2.val) (by fun_prop) (fun a => D.capBound a.2)
  have cf := D.cf.comp c
  have cb : Continuous (fun a : I × D.cap => bubble D.v D.R D.h (D.p a.2)) := by
    unfold bubble
    have n := c.norm.pow 2
    have m := continuous_const (y := D.h^2) |>.sub n
    exact (((n.add (m.pow 2)).inv₀ (fun a => (denom D.hh (D.p a.2)).ne' )).smul
      (((n.sub (m.pow 2)).smul continuous_const).add
        ((continuous_const.mul m).smul (D.R.continuous.comp c))))
  exact (normCont (g := D.raw) (
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul cf).add
      ((continuous_subtype_val.comp continuous_fst).smul cb)) (fun a => D.rawNe a.1 a.2)).subtype_mk _

lemma cInside : Continuous D.inside := by
  have c := D.cp (a := fun a : I × D.cap => a.2.val) (by fun_prop) (fun a => D.capBound a.2)
  have cd : Continuous D.depth := by
    have cf := (D.cf.comp c).norm
    unfold depth
    apply Continuous.subtype_mk
    have ct : Continuous (fun a : I × D.cap => a.1.val) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ct).mul ((continuous_const.mul cf).sub continuous_const)).add (ct.mul continuous_const)
  apply runCont
  · exact D.L.germ.patch.1.continuous.comp ((D.cAngle.prodMk continuous_const).prodMk cd)
  · exact D.cq.comp ((D.cAngle.comp (continuous_const.prodMk continuous_snd)).prodMk
      (show Continuous (fun a : I × D.cap => unitInterval.symm a.1) by fun_prop))
  intro a
  simp [disk,back,show D.depth (1,a) = D.d from Subtype.ext (by simp [depth,mix])]

lemma insideZero (a : D.cap) : D.inside (0,a) = core D.B a := by
  obtain ⟨s,hs,he⟩ := D.initial a
  rw [inside,runZero,disk,he,show D.depth (0,a) = s from Subtype.ext (by simp [depth,mix,hs])]

lemma insideOne (a : D.cap) : D.inside (1,a) = core D.T (D.angle (1,a)) := by
  simp [inside,back]

lemma atCenter (a : D.cap) (ha : a.val = D.u) (t : I) :
    D.disk (t,a) = slice D.L D.z D.d D.Y ∧ D.angle (t,a) = D.Y := by
  have e : D.p a = 0 := by rw [ha,p,read,BandPinch.self]; simp
  have he : D.angle (t,a) = D.Y := by
    have h : D.raw (t,a) = D.Y.val := by
      simp only [raw,e,D.center,bubZero D.hh,← D.hy]
      module
    exact Subtype.ext (by simp [angle,h,fixedNorm])
  have hd : D.depth (t,a) = D.d := by
    apply Subtype.ext
    simp only [depth,mix,level,e,D.center,unitNorm]
    ring
  exact ⟨by rw [disk,he,hd],he⟩

def shrink (a : S q) (ha : D.ρ a ≤ 3*D.h) (k : ℝ) :=
  BandPinch.ray D.u (D.p a) (D.info a ha).2.1 k

lemma shrinkOne (a : S q) (ha : D.ρ a ≤ 3*D.h) : D.shrink a ha 1 = a :=
  Subtype.ext (by change ξ _ (1 • _) = _; rw [one_smul,← (D.info a ha).2.2.1])

lemma shrinkZero (a : S q) (ha : D.ρ a ≤ 3*D.h) : D.shrink a ha 0 = D.u :=
  Subtype.ext (by simp [shrink,BandPinch.ray,ξ,fixedNorm])

lemma cShrink {X : Type} [TopologicalSpace X] {a : X → S q} {k : X → ℝ}
    (ha : ∀ x, D.ρ (a x) ≤ 3*D.h) (ca : Continuous a) (ck : Continuous k) :
    Continuous (fun x => D.shrink (a x) (ha x) (k x)) := by
  exact (normCont (g := fun x => D.u.val + k x • D.p (a x))
    (continuous_const.add (ck.smul (D.cp ca ha)))
    (fun x => norm_normalize_eq_one_iff.mp (unitNorm (D.shrink _ (ha x) (k x))))).subtype_mk _

lemma shrinkMem (a : S q) (ha : D.ρ a ≤ 3*D.h) (t : I) :
    D.shrink a ha (1-t.val) ∈ N D.u D.h := by
  refine ⟨(1-t.val) • D.p a,by rw [real_inner_smul_right,(D.info a ha).2.1,mul_zero],?_,rfl⟩
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.property.1])).trans
    ((D.info a ha).2.2.2.1.trans_le ha)

lemma rim (a : D.cap) (ha : D.ρ a = D.h) (t : I) :
    D.disk (t,a) = D.K (D.shrink a (D.capBound a) (1-t.val),mix t.val (D.e a) 1) := by
  have h := D.info a (D.capBound a)
  have hn := h.2.2.2.1.trans ha
  obtain ⟨he,hf,hd⟩ := (D.profile a _ h.2.1 h.2.2.1).2.2.2.1 hn
  have m := between t.property (D.e a) 1
  have e1 := (D.base a h.2.2.2.2).2.2
  obtain ⟨w,hw,s,hs,hs'⟩ := D.tip _ (D.shrinkMem a (D.capBound a) t) _
    (show mix t.val (D.e a) 1 ∈ Ioc D.τ 1 from
      ⟨lt_of_lt_of_le (lt_min he (he.trans_le e1)) m.1,m.2.trans (max_le e1 le_rfl)⟩)
  have eq : D.angle (t,a) = w := by
    apply Subtype.ext
    rw [hw]
    change normalize (D.raw (t,a)) = D.R (normalize (D.u.val + (1-t.val) • D.p a))
    have er : D.raw (t,a) = D.R (D.u.val + (1-t.val) • D.p a) := by
      simp only [raw,hf,bubRim D.hh D.v D.R hn,map_add,map_smul,D.hr]
      module
    rw [er,NormedSpace.normalize,NormedSpace.normalize,map_smul,D.R.norm_map]
  have es : D.depth (t,a) = s := by
    apply Subtype.ext
    simp only [depth,level,hd,hs,mix]
    ring
  rw [disk,eq,es,hs']

def clock (t : I) := if t.val ≤ 1/2 then D.l*(1-2*t.val) else 2*t.val-1
lemma cClock : Continuous D.clock := by
  apply continuous_if_le continuous_subtype_val continuous_const
  · fun_prop
  · fun_prop
  intro t ht
  change t.val = 1/2 at ht
  rw [ht]; ring

lemma clockRange (t : I) : D.clock t ∈ Icc D.l 1 := by
  unfold clock
  split
  · constructor <;> nlinarith [D.hl,t.property.1]
  constructor <;> linarith [D.hl,t.property.2]

def s (a : S q) := (2*D.h-D.ρ a)/D.h
lemma cs : Continuous D.s := (continuous_const.sub D.cρ).div_const _
lemma sRange (a : D.neck) : D.s a ∈ Icc (0:ℝ) 1 := by
  have ha : D.ρ a ∈ Icc D.h (2*D.h) := a.property
  exact ⟨div_nonneg (sub_nonneg.mpr ha.2) D.hh.le,
    (div_le_iff₀ D.hh).mpr (by linarith [ha.1])⟩

def stop (a : S q) : I := projIcc 0 1 zero_le_one (2*D.s a)
lemma cStop : Continuous D.stop := by
  have := D.cs
  unfold stop
  fun_prop

lemma neckBound (a : D.neck) : D.ρ a ≤ 3*D.h := a.property.2.trans (by linarith [D.hh])

def time (a : I × D.neck) := mix a.1.val (D.e a.2) (D.clock (D.stop a.2))
def tube (a : I × D.neck) :=
  D.K (D.shrink a.2 (D.neckBound a.2) (1-a.1.val),D.time a)
def wire := D.A.trans (D.Q D.v).symm
def travel (a : I × D.neck) := D.wire.extend (min (D.s a.2) ((1+a.1.val)/2))
def middle := run D.tube D.travel

lemma cTube : Continuous D.tube := by
  have c : Continuous (fun a : I × D.neck => a.2.val) := continuous_subtype_val.comp continuous_snd
  have ct : Continuous (fun a : I × D.neck => a.1.val) := continuous_subtype_val.comp continuous_fst
  have cm : Continuous D.time := ((continuous_const.sub ct).mul (D.ce.comp c)).add
    (ct.mul (D.cClock.comp (D.cStop.comp c)))
  have cc : Continuous (fun a : I × D.neck => D.shrink a.2 (D.neckBound a.2) (1-a.1.val)) :=
    D.cShrink (a := fun a : I × D.neck => a.2.val) (k := fun a => 1-a.1.val) (fun a => D.neckBound a.2) c (continuous_const.sub ct)
  refine D.ck.comp_continuous (cc.prodMk cm) ?_
  intro a
  have he := (D.base _ (D.info _ (D.neckBound a.2)).2.2.2.2).2
  have hm := between a.1.property (D.e a.2) (D.clock (D.stop a.2))
  have hk := D.clockRange (D.stop a.2)
  exact ⟨D.shrinkMem a.2 (D.neckBound a.2) a.1,(le_min he.1 hk.1).trans hm.1,hm.2.trans (max_le he.2 hk.2)⟩

lemma cMiddle : Continuous D.middle := by
  apply runCont D.cTube
  · exact D.wire.continuous_extend.comp ((D.cs.comp
      (continuous_subtype_val.comp continuous_snd)).min
        ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const _))
  intro a
  have e : D.time (1,a) = D.clock (D.stop a) := by simp [time,mix]
  simp only [tube,e,show (1:I).val = 1 from rfl,sub_self,D.shrinkZero,clock,D.axis,travel,
    show (0:I).val = 0 from rfl,add_zero,wire]
  rw [Path.extend_trans_of_le_half _ _ (min_le_right _ _)]
  change D.A (D.stop a) = D.A (projIcc 0 1 zero_le_one (2 * min (D.s a) (1/2)))
  congr 1
  apply Subtype.ext
  simp only [stop,coe_projIcc]
  rcases le_total (D.s a) (1/2) with h'|h'
  · rw [min_eq_left h']
  rw [min_eq_right h',min_eq_left (show 1 ≤ 2*D.s a by linarith)]
  norm_num

lemma middleZero (a : D.neck) : D.middle (0,a) = core D.B a := by
  have h := D.info _ (D.neckBound a)
  rw [middle,runZero,tube,show D.time (0,a) = D.e a by simp [time,mix],
    show (0:I).val = 0 from rfl,sub_zero,D.shrinkOne]
  exact ((D.profile a _ h.2.1 h.2.2.1).2.1 (by rw [h.2.2.2.1]; exact a.property)).symm

lemma middleOne (a : D.neck) : D.middle (1,a) = D.wire ⟨D.s a,D.sRange a⟩ := by
  rw [middle,runOne,travel,show (1:I).val = 1 from rfl,show (1+1:ℝ)/2 = 1 by norm_num,
    min_eq_left (D.sRange a).2,Path.extend_apply _ (D.sRange a)]

lemma innerSeam (i : I) (x : S q) (a : x ∈ D.cap) (b : x ∈ D.neck) :
    D.inside (i,⟨x,a⟩) = D.middle (i,⟨x,b⟩) := by
  have he : D.ρ x = D.h := le_antisymm a b.1
  have es : D.s x = 1 := by
    rw [s,he,show 2*D.h-D.h = D.h by ring,div_self D.hh.ne']
  have hstop : D.stop x = 1 := by ext; norm_num [stop,coe_projIcc,es]
  simp only [inside,middle,run]
  split
  · rw [D.rim ⟨x,a⟩ he (first i),tube]
    norm_num [time,hstop,clock]
  · let t := second i
    have ha : D.angle (1,⟨x,a⟩) = D.v := Subtype.ext ((D.angleOne ⟨x,a⟩).trans
      (bubRim D.hh _ _ ((D.info x (D.capBound ⟨x,a⟩)).2.2.2.1.trans he)))
    change (D.Q (D.angle (1,⟨x,a⟩))).symm t = D.wire.extend (min (D.s x) ((1+t.val)/2))
    rw [ha,es,min_eq_right (by linarith [t.property.2] : (1+t.val)/2 ≤ 1),wire,
      Path.extend_trans_of_half_le _ _ (by linarith [t.property.1]),
      show 2*((1+t.val)/2)-1 = t.val by ring,Path.extend_extends']

def factor (a : S q) := (D.ρ a-2*D.h)/D.h
def turn (a : I × D.outer) := core D.C
  (D.shrink a.2 a.2.property.2 (mix a.1.val 1 (D.factor a.2)))
def ringMap := run D.turn (fun a => D.turn (1,a.2))

lemma cRing : Continuous D.ringMap := by
  have c : Continuous (fun a : I × D.outer => a.2.val) := continuous_subtype_val.comp continuous_snd
  have ct : Continuous (fun a : I × D.outer => a.1.val) := continuous_subtype_val.comp continuous_fst
  have cf : Continuous D.factor := (D.cρ.sub continuous_const).div_const _
  have ht : Continuous D.turn := (coreEmb D.C).continuous.comp (D.cShrink (a := fun a : I × D.outer => a.2.val) (k := fun a => mix a.1.val 1 (D.factor a.2))
    (fun a : I × D.outer => a.2.property.2) c
    (((continuous_const.sub ct).mul continuous_const).add (ct.mul (cf.comp c))))
  exact runCont ht (ht.comp (continuous_const.prodMk continuous_snd)) (fun _ => rfl)

lemma ringZero (a : D.outer) : D.ringMap (0,a) = core D.B a := by
  have h := D.info a a.property.2
  rw [ringMap,runZero,turn,show mix (0:I).val 1 (D.factor a) = 1 by simp [mix],D.shrinkOne]
  exact ((D.profile a _ h.2.1 h.2.2.1).1 (by rw [h.2.2.2.1]; exact a.property)).symm

lemma ringOne (a : D.outer) :
    D.ringMap (1,a) = core D.C (D.shrink a a.property.2 (D.factor a)) := by
  simp [ringMap,turn,mix]

lemma outerSeam (i : I) (x : S q) (a : x ∈ D.neck) (b : x ∈ D.outer) :
    D.middle (i,⟨x,a⟩) = D.ringMap (i,⟨x,b⟩) := by
  have he : D.ρ x = 2*D.h := le_antisymm a.2 b.1
  have es : D.s x = 0 := by simp [s,he]
  have ef : D.factor x = 0 := by simp [factor,he]
  have hstop : D.stop x = 0 := by ext; norm_num [stop,coe_projIcc,es]
  have h := D.info x b.2
  have ee := (D.profile x _ h.2.1 h.2.2.1).2.2.1 (h.2.2.2.1.trans he)
  simp only [middle,ringMap,run]
  split
  · let t := first i
    have ht : D.time (t,⟨x,a⟩) = D.l := by
      norm_num [time,mix,ee,hstop,clock]
      ring
    rw [tube,ht,(D.base _ (D.shrinkMem x b.2 t)).1]
    simp [turn,mix,ef,t]
  · have ht := (second i).property.1
    simp only [travel,es,min_eq_left (show 0 ≤ (1+(second i).val)/2 by linarith),
      Path.extend_zero,turn,ef]
    simp [mix,D.shrinkZero]

lemma lastSeam (i : I) (x : S q) (a : x ∈ D.outer) (b : x ∈ D.far) :
    D.ringMap (i,⟨x,a⟩) = core D.C x := by
  have he : D.ρ x = 3*D.h := le_antisymm a.2 b
  have ef : D.factor x = 1 := by
    rw [factor,he,show 3*D.h-2*D.h = D.h by ring,div_self D.hh.ne']
  have e (t : I) : D.turn (t,⟨x,a⟩) = core D.C x := by
    rw [turn,show mix t.val 1 (D.factor x) = 1 by rw [ef,mix]; ring,D.shrinkOne]
  simp [ringMap,run,e]

lemma cover (x : S q) : x ∈ (D.cap ∪ D.neck) ∪ (D.outer ∪ D.far) := by
  rcases le_total (D.ρ x) D.h with e|e
  · exact .inl (.inl e)
  rcases le_total (D.ρ x) (2*D.h) with f|f
  · exact .inl (.inr ⟨e,f⟩)
  rcases le_total (D.ρ x) (3*D.h) with g|g
  · exact .inr (.inl ⟨f,g⟩)
  exact .inr (.inr g)

lemma assemble : ∃ H : C(I × S q,M),
    (∀ t x (a : x ∈ D.cap), H (t,x) = D.inside (t,⟨x,a⟩)) ∧
    (∀ t x (a : x ∈ D.neck), H (t,x) = D.middle (t,⟨x,a⟩)) ∧
    (∀ t x (a : x ∈ D.outer), H (t,x) = D.ringMap (t,⟨x,a⟩)) ∧
    (∀ t x, x ∈ D.far → H (t,x) = core D.C x) := by
  have ci : IsClosed D.cap := isClosed_le D.cρ continuous_const
  have cn : IsClosed D.neck := isClosed_Icc.preimage D.cρ
  have co : IsClosed D.outer := isClosed_Icc.preimage D.cρ
  have cf : IsClosed D.far := isClosed_le continuous_const D.cρ
  obtain ⟨f,hf,fi,fn'⟩ := glue ci cn D.inside D.middle D.cInside D.cMiddle D.innerSeam
  obtain ⟨g,hg,go',gf⟩ := glue co cf D.ringMap (fun a => core D.C a.2.val) D.cRing
    ((coreEmb D.C).continuous.comp (continuous_subtype_val.comp continuous_snd)) D.lastSeam
  have seam (t : I) (x : S q) (a : x ∈ D.cap ∪ D.neck) (b : x ∈ D.outer ∪ D.far) :
      f (t,⟨x,a⟩) = g (t,⟨x,b⟩) := by
    have h : D.ρ x ≤ 2*D.h := a.elim
      (fun h => le_trans h (by linarith [D.hh] : D.h ≤ 2*D.h)) (fun h => h.2)
    have k : 2*D.h ≤ D.ρ x := b.elim (fun h => h.1)
      (fun h => le_trans (by linarith [D.hh] : 2*D.h ≤ 3*D.h) h)
    have hn : x ∈ D.neck := ⟨by linarith [D.hh],h⟩
    have ho : x ∈ D.outer := ⟨k,by linarith [D.hh]⟩
    rw [fn' t ⟨x,a⟩ hn,go' t ⟨x,b⟩ ho,D.outerSeam t x hn ho]
  obtain ⟨w,cw,lw,rw'⟩ := glue (ci.union cn) (co.union cf) f g hf hg seam
  let j := fun x : S q => (⟨x,D.cover x⟩ : ↥((D.cap ∪ D.neck) ∪ (D.outer ∪ D.far)))
  have cj : Continuous j := continuous_id.subtype_mk _
  refine ⟨⟨fun z => w (z.1,j z.2),cw.comp (continuous_fst.prodMk (cj.comp continuous_snd))⟩,
    ?_,?_,?_,?_⟩
  · intro t x a
    exact (lw t (j x) (.inl a)).trans (fi t ⟨x,.inl a⟩ a)
  · intro t x a
    exact (lw t (j x) (.inr a)).trans (fn' t ⟨x,.inr a⟩ a)
  · intro t x a
    exact (rw' t (j x) (.inl a)).trans (go' t ⟨x,.inl a⟩ a)
  intro t x a
  exact (rw' t (j x) (.inr a)).trans (gf t ⟨x,.inr a⟩ a)

lemma centerMem : D.u ∈ D.cap := by
  have h := distance (u := D.u) (x := D.u) (p := 0) D.hh (by simp)
    (by simp [ξ,fixedNorm]) (by simp; linarith [D.hh])
  exact h.trans_le (by rw [norm_zero]; exact D.hh.le)

lemma outside (x : S q) (hx : x ∉ N D.u D.h) : x ∈ D.far :=
  le_of_not_ge fun h => hx (D.info x h).2.2.2.2

lemma complete :
    core D.B D.u = slice D.L D.z D.d D.Y ∧
    ∃ (f : C(S q,M)) (H : C(I × S q,M)),
      Model D.C D.T D.u D.v D.R D.wire D.h f ∧
      (∀ a, H (0,a) = core D.B a) ∧ (∀ a, H (1,a) = f a) ∧
      (∀ t a, a ∉ N D.u D.h → H (t,a) = core D.C a) ∧
      ∀ t, ∃ s, H (t,D.u) = D.Q D.Y s := by
  let o : D.cap := ⟨D.u,D.centerMem⟩
  constructor
  · exact (D.insideZero o).symm.trans ((runZero D.disk D.back o).trans (D.atCenter o rfl 0).1)
  obtain ⟨H,hi,hn,ho,hf⟩ := D.assemble
  let f : C(S q,M) := ⟨fun x => H (1,x),H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨f,H,?_,?_,fun _ => rfl,fun t a ha => hf t a (D.outside a ha),?_⟩
  · constructor
    · exact fun x hx => hf 1 x (D.outside x hx)
    · intro x p hp hx hb
      have he : D.ρ x = ‖p‖ := distance D.hh hp hx hb.2
      have a : x ∈ D.outer := by change D.ρ x ∈ Icc (2*D.h) (3*D.h); rw [he]; exact hb
      refine ⟨D.shrink x a.2 (D.factor x),?_,(ho 1 x a).trans (D.ringOne ⟨x,a⟩)⟩
      change ξ D.u (D.factor x • D.p x) = _
      rw [factor,he,Data.p,(recover hp hx).2]
    · intro x p hp hx hb
      have he : D.ρ x = ‖p‖ := distance D.hh hp hx (hb.2.trans (by linarith [D.hh]))
      have a : x ∈ D.neck := by change D.ρ x ∈ Icc D.h (2*D.h); rw [he]; exact hb
      exact ⟨⟨D.s x,D.sRange ⟨x,a⟩⟩,by simp [s,he],(hn 1 x a).trans (D.middleOne ⟨x,a⟩)⟩
    intro x p hp hx hb
    have he : D.ρ x = ‖p‖ := distance D.hh hp hx (hb.trans (by linarith [D.hh]))
    have a : x ∈ D.cap := he.trans_le hb
    refine ⟨D.angle (1,⟨x,a⟩),?_,(hi 1 x a).trans (D.insideOne ⟨x,a⟩)⟩
    exact (D.angleOne ⟨x,a⟩).trans (congrArg (bubble D.v D.R D.h) (recover hp hx).2)
  · intro x
    by_cases hx : x ∈ N D.u D.h
    · obtain ⟨p,hp,hb,he⟩ := hx
      have hr : D.ρ x ≤ 3*D.h := (distance D.hh hp he hb).trans_le hb
      rcases le_total (D.ρ x) D.h with a|a
      · exact (hi 0 x a).trans (D.insideZero ⟨x,a⟩)
      rcases le_total (D.ρ x) (2*D.h) with b|b
      · exact (hn 0 x ⟨a,b⟩).trans (D.middleZero ⟨x,a,b⟩)
      exact (ho 0 x ⟨b,hr⟩).trans (D.ringZero ⟨x,b,hr⟩)
    exact (hf 0 x (D.outside x hx)).trans (D.off x hx).symm
  intro t
  rw [hi t D.u D.centerMem]
  change ∃ s, run D.disk D.back (t,o) = D.Q D.Y s
  unfold run
  split
  · exact ⟨1,(D.atCenter o rfl (first t)).1.trans (D.Q D.Y).target.symm⟩
  refine ⟨unitInterval.symm (second t),?_⟩
  change (D.Q (D.angle (1,o))).symm (second t) = _
  rw [(D.atCenter o rfl 1).2]
  rfl

end Data

theorem result : BandEndpointModelSpec.result := by
  intro q r M C B T u v Y R h hh hr hy L z d _hd A Q cq l τ b hl _ht _hb K e F ck ce cf
    base axis tip center off profile
  exact (Data.complete (M := M) (q := q) (r := r)
    ⟨C,B,T,u,v,Y,R,h,hh,hr,hy,L,z,d,A,Q,cq,l,τ,b,hl,K,e,F,ck,ce,cf,base,axis,tip,
      center,off,profile⟩)

end IndexGeometry.TOP08.BandEndpointModel
