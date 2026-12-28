import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SFramedPolar

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SFramedExpansion

noncomputable section
namespace JointTopology.FramedExpansion
open HandleData SurgeryData Crossing FirstChart FramedPolar Radial RimData Set Filter Topology
open scoped ContDiff
universe u
set_option maxHeartbeats 800000
variable {d k q : ℕ} [NeZero k] [NeZero q]
variable {L M : Closed.{u} d} {f : Framing L k (q+1)}

lemma direction (v : V k) : ∃ θ : V k, ‖θ‖ = 1 ∧ ‖v‖ • θ = v := by
  by_cases hz : v = 0
  · obtain ⟨θ,hθ⟩ := exists_norm_eq (V k) (show (0:ℝ) ≤ 1 from zero_le_one)
    exact ⟨θ,hθ,by simp [hz]⟩
  have h := norm_pos_iff.mpr hz
  exact ⟨‖v‖⁻¹ • v,by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h.ne'],
    smul_inv_smul₀ h.ne' _⟩

omit [NeZero k] in
lemma along {θ : V k} (hθ : ‖θ‖ = 1) {s : ℝ} (hs : 0 ≤ s) : ‖s • θ‖ = s := by
  rw [norm_smul,hθ,mul_one,Real.norm_of_nonneg hs]

lemma cover {a σ : ℝ} (ha : 0 < a) {D : V (q+1) → ℝ} (hD : ∀ y, 1 < D y)
    (y : Sphere (q+1)) (g : V k → ℝ)
    (hg : ∀ x, ‖x‖ ≤ a → ContinuousAt g x ∧ 0 < g x)
    (he : ∀ x, ‖x‖ = a → long D y (g x • x) = σ)
    (v : V k) (hv : long D y v ≤ σ) :
    ∃ x, ‖x‖ ≤ a ∧ g x • x = v := by
  obtain ⟨θ,hθ,eq⟩ := direction v
  let l := fun s : ℝ => g (s • θ) * s
  have hc : ContinuousOn l (Icc 0 a) := by
    intro s hs
    exact (((hg _ ((along hθ hs.1).le.trans hs.2)).1.comp (f := fun t : ℝ => t • θ)
      (show ContinuousAt (fun t : ℝ => t • θ) s by fun_prop)).mul continuousAt_id).continuousWithinAt
  have h := he _ (along hθ ha.le)
  rw [← h] at hv
  unfold long at hv
  have hl := le_of_mul_le_mul_left hv (show 0 < D y.val by linarith [hD y.val])
  rw [norm_smul,along hθ ha.le,Real.norm_of_nonneg
    (hg _ (along hθ ha.le).le).2.le] at hl
  have hu : ‖v‖ ≤ l a := by
    exact le_of_sq_le_sq (by unfold l; linarith) (mul_nonneg (hg _ (along hθ ha.le).le).2.le ha.le)
  obtain ⟨s,hs,es⟩ := intermediate_value_Icc ha.le hc
    (show ‖v‖ ∈ Icc (l 0) (l a) from ⟨by simp [l],hu⟩)
  exact ⟨s • θ,(along hθ hs.1).le.trans hs.2,by rw [smul_smul,show g (s • θ)*s = ‖v‖ from es,eq]⟩

lemma exclude (B : Replacement f M) (F : Framing M (k+1) q)
    {e : Coordinates k} {C : Axes q} {δ h a σ b : ℝ} (cen : Central B F e C δ h)
    (ha : 0 < a) (hah : a < h) (hh : 2*h < 1) (hs : 0 < σ)
    (hb : 1 < b) {j : Wide (q+1) k b → M.X} (_hj : Full M j)
    (hj0 : ∀ p, j (includeWall hb p) = B.insert p)
    {D : V (q+1) → ℝ} (hD : ∀ y, 1 < D y)
    {g : V (q+1) × V k → ℝ} {H : unitInterval × M.X → M.X}
    (hH : IsAmbientIsotopy M.smooth H)
    (hg : ∀ y : Sphere (q+1), ∀ x : V k, ‖x‖ ≤ a →
      ContinuousAt (fun u => g (y.val,u)) x ∧ 0 < g (y.val,x) ∧
      (∃ v : Wide (q+1) k b, v.1 = y ∧ v.2.val = g (y.val,x) • x ∧
        H (1,B.insert (y,disk x)) = j v) ∧
      (‖x‖ = a → long D y (g (y.val,x) • x) = σ))
    (p : Wall (k+1) q) (hp : ¬ ∃ x : V k, ‖x‖ ≤ a ∧ p.1 = e.symm x) :
    H (1,F.a p) ∈ range B.keep ∧ ∀ v, H (1,F.a p) = j v → σ < long D v.1 v.2.val := by
  have out (v : Wide (q+1) k b) (ev : H (1,F.a p) = j v) : σ < long D v.1 v.2.val := by
    by_contra! h
    obtain ⟨x,hx,ex⟩ := cover ha hD v.1 (fun u => g (v.1.val,u))
      (fun x h => ⟨(hg _ x h).1,(hg _ x h).2.1⟩)
      (fun x h => (hg _ x h.le).2.2.2 h) _ h
    obtain ⟨w,hw,ew,eh⟩ := (hg v.1 x hx).2.2.1
    have vw : w = v := Prod.ext hw (Subtype.ext (ew.trans ex))
    rw [vw] at eh
    obtain ⟨_,_,hi,_⟩ := (hH.2.1 1).2
    have ee : F.a p = B.insert (v.1,disk x) := hi.injective (ev.trans eh.symm)
    have dx : (disk x).val = x := by rw [disk,dite_eq_left (show ‖x‖ ≤ 1 by linarith)]
    have ep := ((cen p.1 p.2 (disk x) (by rw [dx]; linarith) v.1).mp ee).1
    exact hp ⟨x,hx,by rwa [dx] at ep⟩
  refine ⟨?_,out⟩
  obtain ⟨u,hu⟩ := B.quotientMap.surjective (H (1,F.a p))
  rcases u with u|u
  · exact ⟨u,hu⟩
  · have hl := out (includeWall hb u) (hu.symm.trans (hj0 u).symm)
    change σ < D u.1.val * (‖u.2.val‖^2 - 1) at hl
    exact False.elim ((hs.trans hl).not_ge (mul_nonpos_of_nonneg_of_nonpos
      (by linarith [hD u.1.val]) (sub_nonpos.mpr (pow_le_one₀ (norm_nonneg _) u.2.property))))

/-- Retract the angular coordinates into the range where the polar
construction is defined, retaining a margin beyond the framing. -/
def clip (z : V q) := Real.smoothTransition (3 - 32*‖z‖^2) • z

lemma clip_small (z : V q) (hz : ‖z‖ ≤ 1/4) : clip z = z := by
  rw [clip, Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg z]),one_smul]

lemma clip_lt (z : V q) : ‖clip z‖ < 1/3 := by
  by_cases hz : ‖z‖ < 1/3
  · rw [clip,norm_smul,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt hz
  rw [clip,Real.smoothTransition.zero_of_nonpos (by nlinarith),zero_smul,norm_zero]
  norm_num

lemma clip_smooth : ContDiff ℝ ∞ (@clip q) :=
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.norm_sq ℝ)))).smul contDiff_id

def depth (z : V q) := 3 - Real.sqrt (1-‖z‖^2)

lemma depth_bound (z : V q) : 1 < depth z := by
  unfold depth
  by_cases h : 0 ≤ 1 - ‖z‖^2
  · nlinarith [Real.sq_sqrt h,sq_nonneg ‖z‖]
  rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
  norm_num

lemma depth_smooth (z : V q) (hz : ‖z‖ < 1/3) : ContDiffAt ℝ ∞ depth z :=
  contDiffAt_const.sub ((contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).sqrt
    (show 1-‖z‖^2 ≠ 0 by nlinarith [norm_nonneg z]))

section Motion
variable {n : ℕ}
abbrev E (n k : ℕ) := V n × V k
def slope (g : E n k → ℝ) (p : E n k) :=
  g p + fderiv ℝ g p (0,p.2)

def radial (g : E n k → ℝ) (p : E n k) : E n k := (p.1,g p • p.2)

lemma radial_inj {g : E n k → ℝ} {p : E n k}
    (hd : DifferentiableAt ℝ g p) (hp : 0 < g p) (hs : 0 < slope g p) :
    Function.Injective (fderiv ℝ (radial g) p) := by
  change Function.Injective (fderiv ℝ (fun x : E n k => (x.1,(g • Prod.snd) x)) p)
  rw [(hasFDerivAt_fst.prodMk (hd.hasFDerivAt.smul hasFDerivAt_snd)).fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨y,v⟩ h
  have hy : y = 0 := congrArg Prod.fst h
  subst y
  let l := fderiv ℝ g p
  have e : g p • v + l (0,v) • p.2 = 0 := congrArg Prod.snd h
  have he : g p • (0,v) + l (0,v) • (0,p.2) = (0 : E n k) :=
    Prod.ext (by simp) e
  have hl := congrArg l he
  rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul] at hl
  have hz : l (0,v) = 0 := by
    apply (mul_eq_zero.mp (show slope g p * l (0,v) = 0 by
      change (g p + l (0,p.2)) * l (0,v) = 0
      linarith)).resolve_left hs.ne'
  rw [hz,zero_smul,add_zero] at e
  exact Prod.ext rfl ((smul_eq_zero.mp e).resolve_left hp.ne')

lemma rayDeriv {g : E n k → ℝ} (y : V n) (θ : V k) (s : ℝ)
    (hd : DifferentiableAt ℝ g (y,s • θ)) :
    HasDerivAt (fun u : ℝ => u * g (y,u • θ)) (slope g (y,s • θ)) s := by
  have hc : HasDerivAt (fun u : ℝ => (y,u • θ)) ((0,θ) : E n k) s := by
    simpa using HasDerivAt.prodMk (hasDerivAt_const s y) ((hasDerivAt_id' s).smul_const θ)
  have hh := (hasDerivAt_id' s).mul (hd.hasFDerivAt.comp_hasDerivAt s hc)
  unfold slope
  dsimp only
  rw [show ((0,s • θ) : E n k) = s • (0,θ) by simp,map_smul,smul_eq_mul]
  rw [one_mul] at hh; exact hh

def Valid (g : E n k → ℝ) (m b : ℝ) : Prop :=
  ∀ y : Sphere n, ∀ x : V k, ‖x‖ ≤ m →
    (∀ᶠ p in 𝓝 (y.val,x), ContDiffAt ℝ ∞ g p) ∧
    0 < g (y.val,x) ∧ 0 < slope g (y.val,x) ∧ ‖g (y.val,x) • x‖ < b

variable {g : E n k → ℝ} {m b : ℝ}

lemma rayMono (hg : Valid g m b) (y : Sphere n) (θ : V k) (hθ : ‖θ‖ = 1) :
    StrictMonoOn (fun u : ℝ => u * g (y.val,u • θ)) (Icc 0 m) := by
  have hd (s) (hs : s ∈ Icc 0 m) := rayDeriv (g := g) y.val θ s
    ((hg y _ ((along hθ hs.1).le.trans hs.2)).1.self_of_nhds.differentiableAt (by simp))
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
  intro s hs
  have h := interior_subset hs
  rw [(hd s h).deriv]
  exact (hg y _ ((along hθ h.1).le.trans h.2)).2.2.1

lemma radial_one (hg : Valid g m b) (y : Sphere n) {x z : V k}
    (hx : ‖x‖ ≤ m) (hz : ‖z‖ ≤ m)
    (e : g (y.val,x) • x = g (y.val,z) • z) : x = z := by
  obtain ⟨θ,hθ,eq⟩ := direction z
  have ex : ‖x‖ • θ = x := by
    apply smul_right_injective (V k) (hg y _ hx).2.1.ne'
    have en := congrArg norm e
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (hg y _ hx).2.1.le,
      Real.norm_of_nonneg (hg y _ hz).2.1.le] at en
    dsimp only
    rw [smul_smul,en,mul_smul,eq,e]
  have h := (rayMono hg y θ hθ).injOn (show ‖x‖ ∈ Icc 0 m from ⟨norm_nonneg _,hx⟩)
    (show ‖z‖ ∈ Icc 0 m from ⟨norm_nonneg _,hz⟩)
  have hn := congrArg norm e
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (hg y _ hx).2.1.le,
    Real.norm_of_nonneg (hg y _ hz).2.1.le] at hn
  have he := h (by rw [ex,eq,mul_comm,mul_comm ‖z‖,hn])
  exact ex.symm.trans (he ▸ eq : ‖x‖ • θ = z)

def blend (g : E n k → ℝ) (t : ℝ) (p : E n k) := 1-t+t*g p

lemma blend_valid (hg : Valid g m b) (hm : m < b) (t : unitInterval) :
    Valid (blend g t.val) m b := by
  intro y x hx
  obtain ⟨hd,hp,hs,hl⟩ := hg y x hx
  have pos (z : ℝ) (hz : 0 < z) : 0 < 1-t.val+t.val*z := by
    rcases t.property.1.eq_or_lt with h|h
    · rw [← h]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos h hz)
  refine ⟨hd.mono fun p h => contDiffAt_const.add (contDiffAt_const.mul h),pos _ hp,?_,?_⟩
  · have h := (hd.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have he : fderiv ℝ (blend g t.val) (y.val,x) = t.val • fderiv ℝ g (y.val,x) :=
      ((h.const_mul t.val).const_add (1-t.val)).fderiv
    unfold slope
    rw [he,ContinuousLinearMap.smul_apply,smul_eq_mul]
    unfold blend
    have H := pos _ hs
    unfold slope at H
    dsimp at H ⊢
    linarith
  · rw [norm_smul,Real.norm_of_nonneg (show 0 < blend g t.val (y.val,x) from pos _ hp).le]
    rw [norm_smul,Real.norm_of_nonneg hp.le] at hl
    unfold blend
    have h := max_lt (hx.trans_lt hm) hl
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left ‖x‖ (g (y.val,x)*‖x‖))
      (sub_nonneg.mpr t.property.2), mul_le_mul_of_nonneg_left
      (le_max_right ‖x‖ (g (y.val,x)*‖x‖)) t.property.1]

def coord (m : ℝ) (p : Wall n k) : E n k := (p.1.val,m • p.2.val)

lemma coord_le (hm : 0 < m) (p : Wall n k) : ‖(coord m p).2‖ ≤ m := by
  change ‖m • p.2.val‖ ≤ m
  rw [norm_smul,Real.norm_of_nonneg hm.le]
  exact mul_le_of_le_one_right hm.le p.2.property

def move (hg : Valid g m b) (hm : 0 < m) (p : Wall n k) : Wide n k b :=
  (p.1,⟨g (coord m p) • (coord m p).2,(hg p.1 _ (coord_le hm p)).2.2.2.le⟩)

lemma move_inj (hg : Valid g m b) (hm : 0 < m) : Function.Injective (move hg hm) := by
  rintro ⟨y,x⟩ ⟨w,z⟩ e
  have ey : y = w := congrArg Prod.fst e
  subst w
  have ex := radial_one hg y (coord_le hm (y,x)) (coord_le hm (y,z))
    (congrArg (fun v : Wide n k b => v.2.val) e)
  exact Prod.ext rfl (Subtype.ext (smul_right_injective (V k) hm.ne' ex))

lemma coord_cont : Continuous (coord (n := n) (k := k) m) := by unfold coord; fun_prop

lemma move_cont (hg : Valid g m b) (hm : 0 < m) : Continuous (move hg hm) := by
  have hc : Continuous (g ∘ coord m) := continuous_iff_continuousAt.mpr fun p =>
    (hg p.1 _ (coord_le hm p)).1.self_of_nhds.continuousAt.comp
      (f := coord m) coord_cont.continuousAt
  exact continuous_fst.prodMk ((hc.smul coord_cont.snd).subtype_mk _)

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
open SmoothManifolds.ModelData

lemma move_emb (hg : Valid g m b) (hm : 0 < m) : IsEmbedding (move hg hm) :=
  ((move_cont hg hm).isClosedEmbedding (move_inj hg hm)).isEmbedding

lemma move_plot (hg : Valid g m b) (hm : 0 < m)
    {l} {s : Set (Euclidean l)} {p : s → Wall n k} {x : s} :
    wallPlots n k s p x ↔ ambient (fun v => (v.1.val,v.2.val)) s (move hg hm ∘ p) x := by
  let c : E n k → E n k := fun v => (v.1,m • v.2)
  have hc : ContDiff ℝ ∞ c := by unfold c; fun_prop
  let w := coord m (p x)
  obtain ⟨hd,hp,hs,_⟩ := hg (p x).1 _ (coord_le hm (p x))
  let U := interior {z | ContDiffAt ℝ ∞ g z}
  have hw : w ∈ U := mem_interior_iff_mem_nhds.mpr hd
  have hr : ContDiffOn ℝ ∞ (radial g) U :=
    contDiffOn_fst.prodMk ((show ContDiffOn ℝ ∞ g U from fun z hz =>
      (show ContDiffAt ℝ ∞ g z from interior_subset hz).contDiffWithinAt).smul contDiffOn_snd)
  constructor
  · intro h
    have h1 : ambient (coord m) s p x := Surgery.Radial.ambient_comp
      (i := fun z : Wall n k => (z.1.val,z.2.val)) h isOpen_univ (mem_univ _) hc.contDiffOn
    exact Surgery.Radial.ambient_comp h1 isOpen_interior hw hr
  intro h
  have hv : ContinuousAt (move hg hm ∘ p) x := by
    obtain ⟨_,ho,hx,F,hF,eF⟩ := h
    have hh : ContinuousAt (fun y => F (y : s).val) x :=
      (hF.contDiffAt (ho.mem_nhds hx)).continuousAt.comp continuousAt_subtype_val
    have hm' : ContinuousAt (fun y => ((move hg hm (p y)).1.val,(move hg hm (p y)).2.val)) x :=
      hh.congr eF
    exact (IsInducing.subtypeVal.continuousAt_iff.mpr hm'.fst).prodMk
      (IsInducing.subtypeVal.continuousAt_iff.mpr hm'.snd)
  have hc' : ContinuousAt (coord m ∘ p) x :=
    coord_cont.continuousAt.comp ((move_emb hg hm).isInducing.continuousAt_iff.mpr hv)
  obtain ⟨j,hj,ej,dj⟩ := Surgery.Radial.smoothInverse isOpen_interior hr hw
    (radial_inj (hd.self_of_nhds.differentiableAt (by simp)) hp hs)
  have h0 : ambient (j ∘ coord m) s p x := by rw [ej]; exact h
  have ha := Surgery.Radial.ambient_comp h0 j.open_target (j.map_source hj) dj
  let d : E n k → E n k := fun z => (z.1,m⁻¹ • z.2)
  have fd : ContDiff ℝ ∞ d := by unfold d; fun_prop
  obtain ⟨W,hW,hx,G,hG,eG⟩ := Surgery.Radial.ambient_comp ha isOpen_univ (mem_univ _) fd.contDiffOn
  refine ⟨W,hW,hx,G,hG,?_⟩
  filter_upwards [eG,hc'.eventually (j.open_source.eventually_mem hj)] with y ey hy
  change coord m (p y) ∈ j.source at hy
  rw [ey]
  simp only [Function.comp_apply,j.left_inv hy]
  exact Prod.ext rfl (inv_smul_smul₀ hm.ne' _)

lemma family_plot (hg : Valid g m b) (hm : 0 < m) (hb : m < b)
    {l} {s : Set (Euclidean l)} {p : s → unitInterval × Wall n k} {x : s}
    (h : ambient (fun z => (z.1.val,z.2.1.val,z.2.2.val)) s p x) :
    ambient (fun v => (v.1.val,v.2.val)) s
      (fun y => move (blend_valid hg hb (p y).1) hm (p y).2) x := by
  let c : ℝ × E n k → E n k := fun z => (z.2.1,m • z.2.2)
  have hc : ContDiff ℝ ∞ c := by unfold c; fun_prop
  let U := interior {z | ContDiffAt ℝ ∞ g z}
  have hd : ContDiffOn ℝ ∞ g U := fun z hz =>
    (show ContDiffAt ℝ ∞ g z from interior_subset hz).contDiffWithinAt
  have hw : coord m (p x).2 ∈ U :=
    mem_interior_iff_mem_nhds.mpr (hg (p x).2.1 _ (coord_le hm (p x).2)).1
  have H : ContDiffOn ℝ ∞ (fun z : ℝ × E n k => radial (blend g z.1) (c z)) (c ⁻¹' U) :=
    hc.contDiffOn.fst.prodMk (((contDiffOn_const.sub contDiffOn_fst).add
      (contDiffOn_fst.mul (hd.comp hc.contDiffOn (mapsTo_preimage _ _)))).smul hc.contDiffOn.snd)
  exact Surgery.Radial.ambient_comp h (isOpen_interior.preimage hc.continuous) hw H

lemma ambient (B : Replacement f M) {g : E (q+1) k → ℝ}
    (hg : Valid g m b) (hm : 0 < m) (hm1 : m < 1)
    (hb : 1 < b) {j : Wide (q+1) k b → M.X} (hj : Full M j)
    (hj0 : ∀ p, j (includeWall hb p) = B.insert p) :
    ∃ H, IsAmbientIsotopy M.smooth H ∧
      ∀ y : Sphere (q+1), ∀ x : V k, ‖x‖ ≤ m → ∀ t : unitInterval,
        ∃ v : Wide (q+1) k b, v.1 = y ∧
          v.2.val = (1-t.val+t.val*g (y.val,x)) • x ∧ ‖v.2.val‖ < b ∧
          H (t,B.insert (y,disk x)) = j v := by
  let h := fun t => blend_valid hg (hm1.trans hb) t
  let A : unitInterval → Framing M (q+1) k := fun t =>
    { dim := by have := f.dim; omega
      a := j ∘ move (h t) hm
      emb := hj.1.comp (move_emb _ hm)
      smooth := by
        intro p l s u x _
        exact (move_plot (h t) hm).trans (hj.2 _ l s (move (h t) hm ∘ u) x rfl) }
  have hA : AttachTransport.Isotopy A := by
    intro l s u x hu
    exact (hj.2 _ l s (fun z => move (h (u z).1) hm (u z).2) x rfl).mp
      (family_plot hg hm (hm1.trans hb) hu)
  obtain ⟨H,_,hi,_,_,_,he⟩ := Surgery.extendAttachment A hA univ isOpen_univ (fun _ _ => mem_univ _)
  refine ⟨H,hi,?_⟩
  intro y x hx t
  let p : Wall (q+1) k := (y,⟨m⁻¹ • x,by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hm,mul_one]
    exact hx⟩)
  have ep : coord m p = (y.val,x) := Prod.ext rfl (smul_inv_smul₀ hm.ne' _)
  have ez : move (h 0) hm p = includeWall hb (y,disk x) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change blend g 0 (coord m p) • (coord m p).2 = (disk x).val
    rw [ep,disk,dite_eq_left (hx.trans hm1.le)]
    simp [blend]
  have e0 : (A 0).a p = B.insert (y,disk x) := (congrArg j ez).trans (hj0 _)
  refine ⟨move (h t) hm p,rfl,?_,(h t p.1 _ (coord_le hm p)).2.2.2,?_⟩
  · change blend g t.val (coord m p) • (coord m p).2 = _
    rw [ep]; rfl
  · rw [← e0]; exact he t p
end Motion
end JointTopology.FramedExpansion

noncomputable section
namespace JointTopology.FramedExpansion
open HandleData SurgeryData Crossing FirstChart FramedPolar Radial RimData Set Filter Topology
open scoped ContDiff Real
universe u
set_option maxHeartbeats 400000
variable {d k q : ℕ} [NeZero k] [NeZero q]

structure Data (k q : ℕ) [NeZero k] [NeZero q] where
  r : DRound.Rounding
  w : CancelData.Width
  σ : ℝ
  hw : w.val < σ
  hu : σ < 1/4
  A : V q → ℝ
  a : ℝ
  ha : 0 < a
  polar : ∀ z, ‖z‖ < 1/3 → Polar r w z (radius (k := k) r w z) σ (A z)
  smooth : ∀ z, ‖z‖ < 1/3 → ContDiffAt ℝ ∞ A z

namespace Data
variable (D : Data k q)
def t (z : V q) := Real.sin (D.A z) / (1+Real.cos (D.A z)) / D.a
def dir (p : E q k) := north (D.t p.1 • p.2)
def R (p : E q k) := radius D.r D.w p.1 (D.dir p)
def pt (p : E q k) := ray (D.dir p) (D.R p)
def L (p : E q k) := longitude p.1 (D.pt p)
def coeff (p : E q k) :=
  D.R p * (2 / (1+‖D.t p.1 • p.2‖^2)) * D.t p.1
def scale (p : E q k) :=
  if p.2 = 0 then D.coeff p / √(depth p.1)
  else √((depth p.1 + D.L p) / (depth p.1 * ‖p.2‖^2))

lemma t_pos (z : V q) (hz : ‖z‖ < 1/3) :
    0 < D.t z ∧ ContDiffAt ℝ ∞ D.t z := by
  obtain ⟨h0,hπ,_⟩ := D.polar z hz
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hc : 0 < 1+Real.cos (D.A z) := by nlinarith [Real.sin_sq_add_cos_sq (D.A z)]
  have hd := D.smooth z hz
  exact ⟨div_pos (div_pos hs hc) D.ha,
    (hd.sin.div (contDiffAt_const.add hd.cos) hc.ne').div contDiffAt_const D.ha.ne'⟩

lemma graphAt (p : E q k) (hz : ‖p.1‖ < 1/3) :
    0 < D.R p ∧ D.pt p ∈ frontier (CancelData.B D.r D.w p.1) := by
  have h := (graph D.r D.w p.1 (D.hw.trans D.hu) hz).2 (D.dir p) (north_sq _)
  exact ⟨h.1,(h.2 _ h.1.le).2.mpr rfl⟩

lemma facts (p : E q k) (hz : ‖p.1‖ < 1/3) :
    0 < D.coeff p ∧ (D.pt p).1 = D.coeff p • p.2 ∧
    ContDiffAt ℝ ∞ D.coeff p ∧ ContDiffAt ℝ ∞ D.L p := by
  obtain ⟨ht,dt⟩ := D.t_pos p.1 hz
  have d : ContDiffAt ℝ ∞ (fun v : E q k => D.t v.1 • v.2) p :=
    (dt.comp p contDiffAt_fst).smul contDiffAt_snd
  have h : 1+‖D.t p.1 • p.2‖^2 ≠ 0 := by positivity
  have dc : ContDiffAt ℝ ∞ (fun v : E q k => 2/(1+‖D.t v.1 • v.2‖^2)) p :=
    contDiffAt_const.div (contDiffAt_const.add (d.norm_sq ℝ)) h
  have du : ContDiffAt ℝ ∞ D.dir p :=
    (dc.smul d).prodMk ((contDiffAt_const.sub (d.norm_sq ℝ)).div
      (contDiffAt_const.add (d.norm_sq ℝ)) h)
  have dr : ContDiffAt ℝ ∞ D.R p :=
    (smoothRadius D.r D.w p.1 (D.hw.trans D.hu) hz (D.dir p) (north_sq _)).comp (f := fun v : E q k => (v.1,D.dir v)) p
      (contDiffAt_fst.prodMk du)
  have dp : ContDiffAt ℝ ∞ D.pt p :=
    (dr.smul du.fst).prodMk (contDiffAt_const.add (dr.mul du.snd))
  refine ⟨mul_pos (mul_pos (D.graphAt p hz).1 (by positivity)) ht,?_,
    (dr.mul dc).mul (dt.comp p contDiffAt_fst),?_⟩
  · simp [pt,ray,dir,north,ChartRescale.poleChart,coeff,smul_smul,mul_assoc]
  · unfold L longitude CancelData.P CancelData.Y
    dsimp
    exact dp.snd.neg.sub ((contDiffAt_const.sub ((((dp.fst.norm_sq ℝ).add dp.snd).sub
      contDiffAt_const).pow 2)).sub (contDiffAt_fst.norm_sq ℝ))

lemma free (p : E q k) (hz : ‖p.1‖ < 1/3) (hl : D.L p ≤ -D.w.val) :
    depth p.1 + D.L p = D.coeff p ^ 2 * ‖p.2‖^2 := by
  have hf := (D.graphAt p hz).2
  have hp := freeFace D.r D.w p.1 (D.hw.trans D.hu) hz _ hf hl
  rw [frontier_eq D.r D.w p.1 (D.hw.trans D.hu) hz] at hf
  have hy := hf.1
  unfold L longitude
  rw [hp,sub_zero]
  unfold CancelData.P at hp
  dsimp only at hp
  have eq : √(1-‖p.1‖^2) = 3-CancelData.Y ((D.pt p).1,(D.pt p).2,p.1) := by
    rw [Real.sqrt_eq_iff_eq_sq (by nlinarith [norm_nonneg p.1]) (by linarith)]
    linarith
  unfold depth
  rw [eq]
  unfold CancelData.Y
  dsimp only
  rw [(D.facts p hz).2.1,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

lemma center (z : V q) (hz : ‖z‖ < 1/3) : D.L (z,0) < -D.w.val := by
  let p : E q k := (z,0)
  have hf := (D.graphAt p hz).2
  rw [frontier_eq D.r D.w z (D.hw.trans D.hu) hz] at hf
  have hm := ((D.r D.w.val D.w.property).choose_spec.2.2.2.2
    (-(D.pt p).2) (CancelData.P ((D.pt p).1,(D.pt p).2,z))).2.1
  change level D.r D.w z (D.pt p) ≤ _ at hm
  rw [hf.2] at hm
  have ht : 1 < (D.pt p).2 := by
    change 1 < 1 + D.R p * (D.dir p).2
    rw [show (D.dir p).2 = 1 by simp [dir,p,north,ChartRescale.poleChart]]
    linarith [(D.graphAt p hz).1]
  have hw := D.hw.trans D.hu
  rw [max_eq_right (by by_contra! he; rw [max_eq_left he.le] at hm; linarith)] at hm
  change -(D.pt p).2 - CancelData.P ((D.pt p).1,(D.pt p).2,z) < _
  linarith

lemma positive (p : E q k) (hz : ‖p.1‖ < 1/3) (hx : p.2 ≠ 0) :
    0 < (depth p.1 + D.L p) / (depth p.1 * ‖p.2‖^2) := by
  have hd : 0 < depth p.1 := by linarith [depth_bound p.1]
  have hn := norm_pos_iff.mpr hx
  refine div_pos ?_ (by positivity)
  by_cases h : D.L p ≤ -D.w.val
  · rw [D.free p hz h]
    have := (D.facts p hz).1
    positivity
  linarith [depth_bound p.1,D.hw,D.hu]

lemma scale_eq (p : E q k) (hz : ‖p.1‖ < 1/3) :
    0 < D.scale p ∧ depth p.1 * ((D.scale p)^2 * ‖p.2‖^2 - 1) = D.L p := by
  have hd : 0 < depth p.1 := by linarith [depth_bound p.1]
  unfold scale
  split
  next h =>
    have hl : D.L p < -D.w.val := by change D.L (p.1,p.2) < _; rw [h]; exact D.center p.1 hz
    refine ⟨div_pos (D.facts p hz).1 (by positivity),?_⟩
    have he := D.free p hz hl.le
    rw [h,norm_zero] at he ⊢
    nlinarith
  next h =>
    have ht := D.positive p hz h
    refine ⟨Real.sqrt_pos.mpr ht,?_⟩
    rw [Real.sq_sqrt ht.le]
    have hn := norm_pos_iff.mpr h
    field_simp
    <;> ring

lemma scale_smooth (p : E q k) (hz : ‖p.1‖ < 1/3) :
    ContDiffAt ℝ ∞ D.scale p := by
  have dd : ContDiffAt ℝ ∞ (fun v : E q k => depth v.1) p :=
    (depth_smooth _ hz).comp p contDiffAt_fst
  have hd : 0 < depth p.1 := by linarith [depth_bound p.1]
  obtain ⟨_,_,dc,dl⟩ := D.facts p hz
  by_cases h : p.2 = 0
  · have hl : D.L p < -D.w.val := by change D.L (p.1,p.2) < _; rw [h]; exact D.center p.1 hz
    refine (dc.div (dd.sqrt hd.ne') (Real.sqrt_pos.mpr hd).ne').congr_of_eventuallyEq ?_
    filter_upwards [dl.continuousAt.eventually (gt_mem_nhds hl),
      (continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hz))] with v hv hvz
    change D.L v < _ at hv
    change ‖v.1‖ < _ at hvz
    change D.scale v = D.coeff v / √(depth v.1)
    unfold scale
    split
    · rfl
    next h =>
      have hp := D.positive v hvz h
      have hd' : 0 < depth v.1 := by linarith [depth_bound v.1]
      rw [Real.sqrt_eq_iff_eq_sq hp.le (div_pos (D.facts v hvz).1 (by positivity)).le,
        div_pow,Real.sq_sqrt hd'.le,D.free v hvz hv.le]
      have hn := norm_pos_iff.mpr h
      field_simp
  have hn := norm_pos_iff.mpr h
  refine (((dd.add dl).div (dd.mul (contDiffAt_snd.norm_sq ℝ))
    (show depth p.1 * ‖p.2‖^2 ≠ 0 by positivity)).sqrt
    (D.positive p hz h).ne').congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h)]
    with v hv
  exact ite_eq_right (show v.2 ≠ 0 from hv)

lemma north_angle (θ : V k) (hθ : ‖θ‖ = 1) (s : ℝ) :
    north (s • θ) = meridian θ (2*Real.arctan s) := by
  simp only [north,ChartRescale.poleChart,Prod.swap,meridian,norm_smul,Real.norm_eq_abs,hθ,
    mul_one,sq_abs,smul_smul,Real.sin_two_mul,Real.cos_two_mul,Real.cos_sq_arctan]
  apply Prod.ext
  · dsimp
    rw [Real.sin_arctan,Real.cos_arctan]
    congr 1
    have h : 0 < 1+s^2 := by positivity
    field_simp
    <;> rw [Real.sq_sqrt h.le]
  · dsimp
    field_simp
    <;> ring

lemma Lpos (z : V q) (hz : ‖z‖ < 1/3) (θ : V k) (hθ : ‖θ‖ = 1)
    (s : ℝ) (hs : 0 < s) : 0 < deriv (fun u => D.L (z,u • θ)) s := by
  let a := fun u => 2 * Real.arctan (D.t z * u)
  let f := fun u => longitude z (edge D.r D.w z θ u)
  have ht := (D.t_pos z hz).1
  have ha : a s ∈ Ioo 0 π :=
    ⟨mul_pos (by norm_num) (Real.arctan_pos.mpr (mul_pos ht hs)),
      by unfold a; linarith [Real.arctan_lt_pi_div_two (D.t z*s)]⟩
  have hf : 0 < deriv f (a s) := longitudePos D.r D.w z (D.hw.trans D.hu) hz θ hθ _ ha
  have df := (differentiableAt_of_deriv_ne_zero hf.ne').hasDerivAt
  have da := (((hasDerivAt_id' s).const_mul (D.t z)).arctan).const_mul 2
  have eq : (fun u => D.L (z,u • θ)) = f ∘ a := by
    funext u
    have e : D.dir (z,u • θ) = meridian θ (a u) := by
      change north (D.t z • u • θ) = _
      rw [smul_smul,north_angle θ hθ]
    simp only [L,pt,R,e,Function.comp_apply,f,edge]
  rw [eq,(df.comp s da).deriv]
  exact mul_pos hf (by positivity)

lemma slope_pos (z : V q) (hz : ‖z‖ < 1/3) (x : V k) : 0 < slope D.scale (z,x) := by
  by_cases hx : x = 0
  · subst x
    unfold slope; change 0 < D.scale (z,0) + fderiv ℝ D.scale (z,0) 0; rw [map_zero,add_zero]; exact (D.scale_eq (z,0) hz).1
  obtain ⟨θ,hθ,eq⟩ := direction x
  have hp := norm_pos_iff.mpr hx
  have hd := rayDeriv z θ ‖x‖ ((D.scale_smooth (z,‖x‖ • θ) hz).differentiableAt (by simp))
  have he : (fun u : ℝ => depth z * ((u * D.scale (z,u • θ))^2 - 1)) =
      fun u => D.L (z,u • θ) := by
    funext u
    have H := (D.scale_eq (z,u • θ) hz).2
    dsimp only at H
    rw [norm_smul,hθ,mul_one,Real.norm_eq_abs,sq_abs] at H
    rw [mul_pow,mul_comm (u^2),H]
  have hl := D.Lpos z hz θ hθ _ hp
  have hh := (((hd.pow 2).sub_const 1).const_mul (depth z)).deriv
  simp only [Pi.pow_apply] at hh
  rw [← he,hh] at hl
  simp only [eq,Nat.cast_ofNat,show 2-1 = (1:ℕ) by decide,pow_one] at hl
  have ht := (D.scale_eq (z,x) hz).1
  have hb : 0 < depth z := by linarith [depth_bound z]
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hl hb.le) (by positivity)

lemma cut (z : V q) (hz : ‖z‖ < 1/3) (x : V k) (hx : ‖x‖ = D.a) :
    D.L (z,x) = D.σ := by
  obtain ⟨θ,hθ,ex⟩ := direction x
  rw [hx] at ex
  obtain ⟨h0,hπ,_,_,hp⟩ := D.polar z hz
  have ed : D.dir (z,x) = meridian θ (D.A z) := by
    change north (D.t z • x) = _
    rw [← ex,smul_smul,t,div_mul_cancel₀ _ D.ha.ne']
    exact edge_eq h0 hπ θ hθ
  simp only [L,pt,R,ed]
  exact (hp θ hθ).1

def label (C : Axes q) (y : V (q+1)) := clip (C.split y).2

lemma label_smooth (C : Axes q) : ContDiff ℝ ∞ (label C) :=
  clip_smooth.comp C.split.contDiff.snd

def g (C : Axes q) (p : E (q+1) k) := D.scale (label C p.1,p.2)

lemma smooth_g (C : Axes q) : ContDiff ℝ ∞ (D.g C) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact (D.scale_smooth (label C p.1,p.2) (clip_lt _)).comp p
    (((label_smooth C).comp contDiff_fst).prodMk contDiff_snd).contDiffAt

lemma slope_g (C : Axes q) (y : V (q+1)) (x : V k) :
    0 < slope (D.g C) (y,x) := by
  obtain ⟨θ,hθ,ex⟩ := direction x
  have h := rayDeriv y θ ‖x‖ ((D.smooth_g C).differentiable (by simp) (y,‖x‖ • θ))
  have h' := rayDeriv (label C y) θ ‖x‖
    ((D.scale_smooth (label C y,‖x‖ • θ) (clip_lt _)).differentiableAt (by simp))
  have he := h.unique h'
  rw [ex] at he
  rw [he]
  exact D.slope_pos _ (clip_lt _) _

lemma radialBound (z : V q) (hz : ‖z‖ < 1/3) {m : ℝ} (hm : 0 < m)
    (θ : V k) (hθ : ‖θ‖ = 1) :
    StrictMonoOn (fun s : ℝ => s * D.scale (z,s • θ)) (Icc 0 m) := by
  have hd (s : ℝ) := rayDeriv z θ s
    ((D.scale_smooth (z,s • θ) hz).differentiableAt (by simp))
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
  intro s _
  rw [(hd s).deriv]
  exact D.slope_pos z hz _

lemma bound (z : V q) (hz : ‖z‖ < 1/3) {b : ℝ} (hb : 1 < b)
    (hs : D.σ < b^2-1) (x : V k) (hx : ‖x‖ ≤ D.a) :
    ‖D.scale (z,x) • x‖ < b := by
  obtain ⟨θ,hθ,ex⟩ := direction x
  have he := (D.scale_eq (z,D.a • θ) hz).2
  dsimp only at he
  rw [D.cut z hz _ (along hθ D.ha.le),along hθ D.ha.le] at he
  have hlt : D.a * D.scale (z,D.a • θ) < b := by
    have hd := depth_bound z
    by_contra! h
    have hh : b^2 ≤ D.scale (z,D.a • θ)^2 * D.a^2 := by
      rw [← mul_pow,mul_comm]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ depth z by linarith),
      mul_lt_mul_of_pos_right hd (show 0 < b^2-1 by nlinarith)]
  have h := (D.radialBound z hz D.ha θ hθ).monotoneOn
    (show ‖x‖ ∈ Icc 0 D.a from ⟨norm_nonneg _,hx⟩)
    (show D.a ∈ Icc 0 D.a from ⟨D.ha.le,le_rfl⟩) hx
  rw [norm_smul,Real.norm_of_nonneg (D.scale_eq (z,x) hz).1.le,mul_comm,← ex] 
  simpa only [ex] using h.trans_lt hlt

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

lemma margin (C : Axes q) {b h : ℝ} (hb : 1 < b)
    (hs : D.σ < b^2-1) (hh : D.a < h) :
    ∃ m, D.a < m ∧ m < 2*h ∧ Valid (D.g C) m b := by
  let f := fun p : ℝ × Wall (q+1) k => coord p.1 p.2
  have hc : Continuous f := by unfold f coord; fun_prop
  have he : ∀ᶠ m in 𝓝 D.a, ∀ p ∈ (univ : Set (Wall (q+1) k)),
      ‖D.g C (coord m p) • (coord m p).2‖ < b := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro p _
    have hd := (((D.smooth_g C).continuous.comp hc).smul hc.snd).norm
    refine (hd.continuousAt (x := (D.a,p))).eventually (p := fun t => t < b) (gt_mem_nhds ?_)
    exact D.bound (label C p.1.val)
      (clip_lt _) hb hs _ (coord_le D.ha p)
  have h1 : ∀ᶠ t in 𝓝[>] D.a, D.a < t := self_mem_nhdsWithin
  have h2 : ∀ᶠ t in 𝓝 D.a, t < 2*h := gt_mem_nhds (by linarith [D.ha])
  obtain ⟨m,hm,hlt,hbnd⟩ := (h1.and ((h2.and he).filter_mono nhdsWithin_le_nhds)).exists
  have hp := D.ha.trans hm
  refine ⟨m,hm,hlt,?_⟩
  intro y x hx
  refine ⟨Eventually.of_forall (fun _ => (D.smooth_g C).contDiffAt),
    (D.scale_eq (label C y.val,x) (clip_lt _)).1,D.slope_g C _ _,?_⟩
  let p : Wall (q+1) k := (y,⟨m⁻¹ • x,by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,mul_one]
    exact hx⟩)
  have ep : coord m p = (y.val,x) := Prod.ext rfl (smul_inv_smul₀ hp.ne' _)
  simpa only [ep] using hbnd p (mem_univ _)

lemma long_eq (C : Axes q) (y : Sphere (q+1)) (x : V k) :
    long (depth ∘ label C) y (D.g C (y.val,x) • x) =
    D.L (label C y.val,x) := by
  unfold long
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact (D.scale_eq (label C y.val,x) (clip_lt _)).2

end Data

lemma uniqueRadius {r : DRound.Rounding} {w : CancelData.Width}
    {z : V q} {R : Space k → ℝ} (hw : w.val < 1/4) (hz : ‖z‖ < 1/3)
    (gr : Graph r w z R) (v : Space k) (hv : Radial.sq v = 1) :
    R v = radius r w z v := by
  have h := gr.2 v hv
  exact (((graph r w z hw hz).2 v hv).2 (R v) h.1.le).2.mp
    ((h.2 _ h.1.le).2.mpr rfl)

lemma canonical {r : DRound.Rounding} {w : CancelData.Width}
    {z : V q} {R : Space k → ℝ} {σ A : ℝ} (hw : w.val < 1/4) (hz : ‖z‖ < 1/3)
    (gr : Graph r w z R) (hp : Polar r w z R σ A) :
    Polar r w z (radius (k := k) r w z) σ A := by
  obtain ⟨h0,hπ,h1,h2,h3⟩ := hp
  refine ⟨h0,hπ,h1,h2,fun θ hθ => ?_⟩
  have he : (fun a => longitude z (ray (meridian θ a) (R (meridian θ a)))) =
      (fun a => longitude z (ray (meridian θ a) (radius r w z (meridian θ a)))) := by
    funext a
    rw [uniqueRadius hw hz gr _ (meridian_sq θ hθ a)]
  rw [← he]
  exact h3 θ hθ
end JointTopology.FramedExpansion

noncomputable section
namespace JointTopology.FramedExpansion
open HandleData SurgeryData Crossing FirstChart FramedPolar Radial RimData Set Filter Topology
open scoped ContDiff
universe u
set_option maxHeartbeats 1000000

/-- Extend in the product chart of the free face. At each label the
signed collar coordinate is an affine function of squared disk radius,
with the normalization prescribed by the first handle on the patch. -/
theorem expansion : expansionType.{u} := by
  intro d k q _ _ L M f B F e C δ h _ _ _ hh cen
  let J : Framing M (q+1) k :=
    ⟨by have := f.dim; omega,B.insert,B.inserted,B.insertSmooth⟩
  obtain ⟨b,hb,j,hj,hj0⟩ := Surgery.extend (NeZero.pos k) J
  refine ⟨b,hb,j,b^2-1,hj,hj0,by nlinarith,?_⟩
  intro r w σ hw hu hs R A hR a ha hah
  let D : Data k q := ⟨r,w,σ,hw,hu,A,a,ha,
    fun z hz => canonical (hw.trans hu) hz (hR z hz).1 (hR z hz).2.1,
    fun z hz => (hR z hz).2.2⟩
  obtain ⟨m,ham,hm,hg⟩ := D.margin C hb hs hah
  obtain ⟨H,hH,he⟩ := ambient B hg (ha.trans ham) (hm.trans hh) hb hj hj0
  have cut (y : Sphere (q+1)) (x : V k) (hx : ‖x‖ = a) :
      long (depth ∘ Data.label C) y (D.g C (y.val,x) • x) = σ :=
    (D.long_eq C y x).trans (D.cut _ (clip_lt _) x hx)
  refine ⟨depth ∘ Data.label C,m,D.g C,H,?_,fun y => depth_bound _,ham,hm,hH,?_,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    exact (depth_smooth (Data.label C y) (clip_lt _)).comp y
      (Data.label_smooth C).contDiffAt
  · intro y x hx
    refine ⟨(D.smooth_g C).contDiffAt,(hg y x hx).2.1,he y x hx,cut y x,?_⟩
    intro z hz ez
    have ec : Data.label C y.val = z := by rw [Data.label,ez]; exact clip_small z hz
    rw [D.long_eq C,Function.comp_apply,ec]
    refine ⟨rfl,?_⟩
    have h := hR z (by linarith)
    unfold polarPoint
    dsimp only
    rw [uniqueRadius (hw.trans hu) (by linarith) h.1 _ (north_sq _)]
    rfl
  · intro y θ _ s _
    rw [(rayDeriv y.val θ s ((D.smooth_g C).differentiable (by simp) (y.val,s • θ))).deriv]
    exact D.slope_g C _ _
  · apply exclude B F cen ha hah hh (w.property.trans hw) hb hj hj0
      (D := depth ∘ Data.label C) (fun y => depth_bound _) (g := D.g C) hH
    intro y x hx
    have hxm := hx.trans ham.le
    obtain ⟨v,hv,ev,_,eh⟩ := he y x hxm 1
    refine ⟨(D.smooth_g C).continuous.continuousAt.comp
      (f := fun u => (y.val,u)) (continuousAt_const.prodMk continuousAt_id),
      (hg y x hxm).2.1,⟨v,hv,?_,eh⟩,cut y x⟩
    simpa using ev

end JointTopology.FramedExpansion
