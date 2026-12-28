import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBallTube
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeUnique
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRound
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeUnique
/-! A zero-handle and a single connecting one-handle, TOP02-5.8-A1.
We normalize the two parametrized feet in the given attachment. The model step
uses the same framing, so comparison of the two smoothings suffices. -/

noncomputable section
namespace JointTopology.BallTube
open HandleData SurgeryData Set Filter Topology
open scoped ContDiff
universe u

/-- Smooth the collar height with error at most `e / 2`. Outside the
transition strip the smoothed height agrees with the exact maximum. -/
theorem height_conditional : heightType := by
  intro d A e hA he _
  obtain ⟨φ, _, _, _, hs, h⟩ := DRound.exists_rounding e he
  let B := fun z : V d => DRound.smoothMax φ 0 (A - ‖z‖^2)
  have tail (z : V d) (hz : e ≤ |A - ‖z‖^2|) :
      B z = max 0 (A - ‖z‖^2) :=
    (h 0 (A - ‖z‖^2)).2.2.1 (by rw [zero_sub, abs_neg]; exact hz)
  refine ⟨B, hs.comp (f := fun z : V d => (0, A - ‖z‖^2)) ?_, ?_,
    fun z => ⟨(h 0 _).1, (h 0 _).2.1, tail z⟩⟩
  · exact contDiff_const.prodMk (contDiff_const.sub (contDiff_id.norm_sq ℝ))
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : V d) (Real.sqrt (A+e)))
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (by positivity)]
    by_contra! hn
    apply hz
    rw [tail z (by exact le_trans (by linarith) (neg_le_abs _)), max_eq_left (by linarith)]

/-- Contract both parametrized feet by an ambient isotopy supported in
the prescribed neighborhood of their original images. -/
theorem shrink_conditional : shrinkType.{u} := by
  intro d L a c hc hc' U ho hu
  obtain ⟨b,hb,h0,he⟩ := Surgery.shrinkAttachment a c hc hc'
  have sub : ∀ t p, (b t).a p ∈ U := by
    intro t p
    obtain ⟨y,_,hy⟩ := he t p
    exact hu ⟨_,hy.symm⟩
  obtain ⟨H,K,hH,hK,hKU,hfix,hmove⟩ := Surgery.extendAttachment b hb U ho sub
  rw [h0] at hmove
  refine ⟨H,K,hH,hK,hKU,hfix,fun t p => ?_⟩
  rw [hmove]
  exact he t p

variable {d : ℕ} {L N : Closed.{u} d}

/-- Transport the whole framing, including both directions of the plot test. -/
theorem carry {g : N.X → L.X} (hg : IsDiffeomorphism N.smooth L.smooth g)
    {k q : ℕ} (b : Framing N k q) : ∃ b' : Framing L k q, b'.a = g ∘ b.a := by
  obtain ⟨hf,i,hi,hl,hr⟩ := hg
  let e : N.X ≃ₜ L.X :=
    { toFun := g
      invFun := i
      left_inv := hl
      right_inv := hr
      continuous_toFun := continuous_iff_continuousAt.mpr fun x => (hf x).1
      continuous_invFun := continuous_iff_continuousAt.mpr fun x => (hi x).1 }
  refine ⟨⟨b.dim, g ∘ b.a, e.isEmbedding.comp b.emb, ?_⟩,rfl⟩
  intro z n s p x hx
  rw [b.smooth z n s p x hx]
  refine ⟨fun h => Surgery.Track.pushChart hf h, fun h => ?_⟩
  exact CollarComparison.charts_congr (Surgery.Track.pushChart hi h)
    (Eventually.of_forall fun y => hl (b.a (p y)))

/-- For the cap with faces u=t-b and v=A-t-r² the direction towards
(0,c) differentiates the faces to c-t and 2r²+t-c. The defining
function u+v-φ(u-v) has positive derivative there even along the
unmodified parts where only one face derivative need be positive. -/
theorem capInward {φ : ℝ → ℝ} {e A b c t r2 : ℝ}
    (he : 0 < e) (hc : b + 2*e < c) (ha : c + 2*e < A) (hr : 0 ≤ r2)
    (hφ : ∀ w, |w| ≤ φ w ∧ φ w ≤ |w| + e ∧ |deriv φ w| ≤ 1 ∧
      (e ≤ |w| → φ w = |w|))
    (h : t-b + (A-t-r2) = φ (t-b - (A-t-r2))) :
    (1 - deriv φ (t-b - (A-t-r2))) * (c-t) +
    (1 + deriv φ (t-b - (A-t-r2))) * (2*r2+t-c) > 0 := by
  set w := t-b - (A-t-r2) with hw
  obtain ⟨_,hu,hd,ht⟩ := hφ w
  by_cases hsmall : |w| ≤ e
  · have h1 : 0 < c-t := by linarith [le_abs_self w]
    have h2 : 0 < 2*r2+t-c := by linarith [neg_le_abs w]
    obtain ⟨hl,hr'⟩ := abs_le.mp hd
    rcases lt_or_eq_of_le hr' with hlt|heq
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h1)
        (mul_nonneg (by linarith) h2.le)
    · rw [heq]; linarith
  · have hw' := lt_of_not_ge hsmall
    have eq : φ =ᶠ[𝓝 w] (|·|) := by
      filter_upwards [continuous_abs.continuousAt.eventually (Ioi_mem_nhds hw')] with y hy
      exact (hφ y).2.2.2 hy.le
    rw [eq.deriv_eq]
    rw [ht hw'.le] at h
    rcases lt_or_gt_of_ne (abs_pos.mp (he.trans hw')) with hn|hp
    · rw [deriv_abs_neg hn]
      rw [abs_of_neg hn] at h
      linarith
    · rw [deriv_abs_pos hp]
      rw [abs_of_pos hp] at h
      linarith

theorem capDerivative {φ : ℝ → ℝ} {e A b c t r2 : ℝ}
    (he : 0 < e) (hc : b + 2*e < c) (ha : c + 2*e < A) (hr : 0 ≤ r2)
    (hs : ContDiff ℝ ∞ φ)
    (hφ : ∀ w, |w| ≤ φ w ∧ φ w ≤ |w| + e ∧ |deriv φ w| ≤ 1 ∧
      (e ≤ |w| → φ w = |w|))
    (h : t-b + (A-t-r2) = φ (t-b - (A-t-r2))) :
    let u := fun s : ℝ => t + s*(c-t) - b
    let v := fun s : ℝ => A - (t + s*(c-t)) - (1-s)^2*r2
    0 < deriv (fun s => u s + v s - φ (u s - v s)) 0 := by
  intro u v
  have ht : HasDerivAt (fun s : ℝ => t + s*(c-t)) (c-t) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (c-t)).const_add t)
  have hu : HasDerivAt u (c-t) 0 := ht.sub_const b
  have hv : HasDerivAt v (2*r2+t-c) 0 := by
    convert (ht.const_sub A).sub ((((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2).mul_const r2) using 1
    ring
  have hd := ((hs.differentiable (by simp)) (u 0 - v 0)).hasDerivAt.comp 0 (hu.sub hv)
  change 0 < deriv (u + v - φ ∘ (u - v)) 0
  rw [((hu.add hv).sub hd).deriv]
  simp only [u,v,zero_mul,add_zero,sub_zero,one_pow,one_mul]
  convert capInward he hc ha hr hφ h using 1
  ring

/-- Straighten a chart expression to its first jet on a uniformly small
disk. The inverse charts include the time coordinate. No sign restriction
on the derivative is needed. -/
theorem straighten {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {U : Set E} (ho : IsOpen U) (hz : (0:E) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (L : E ≃L[ℝ] E) (hd : HasFDerivAt f (L : E →L[ℝ] E) 0) :
    let F := fun p : ℝ × E => f p.2 + p.1 • (f 0 + L p.2 - f p.2)
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0:E) r ⊆ U ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∃ j : OpenPartialHomeomorph (ℝ × E) (ℝ × E),
        (∀ x ∈ Metric.closedBall (0:E) r, (t,x) ∈ j.source) ∧
        (j : ℝ × E → ℝ × E) = (fun p => (p.1,F p)) ∧ ContDiffOn ℝ ∞ j.symm j.target := by
  intro F
  let V : Set (ℝ × E) := Prod.snd ⁻¹' U
  have hv : IsOpen V := ho.preimage continuous_snd
  have hg : ContDiffOn ℝ ∞ (fun p : ℝ × E => f p.2) V :=
    hf.comp contDiff_snd.contDiffOn (fun _ h => h)
  have hF : ContDiffOn ℝ ∞ F V :=
    hg.add (contDiffOn_fst.smul ((contDiffOn_const.add
      (L.contDiff.comp contDiff_snd).contDiffOn).sub hg))
  let Good := fun (t r : ℝ) => ∃ j : OpenPartialHomeomorph (ℝ × E) (ℝ × E),
    (∀ x ∈ Metric.closedBall (0:E) r, (t,x) ∈ j.source) ∧
    (j : ℝ × E → ℝ × E) = (fun p => (p.1,F p)) ∧ ContDiffOn ℝ ∞ j.symm j.target
  have mono {t r s : ℝ} (h : r ≤ s) (g : Good t s) : Good t r := by
    obtain ⟨j,hj,hg⟩ := g
    exact ⟨j,fun x hx => hj x (Metric.closedBall_subset_closedBall h hx),hg⟩
  obtain ⟨δ,hδ,hU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  suffices ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc (0:ℝ) 1, Good t r by
    obtain ⟨r,hr,hh⟩ := this
    exact ⟨min δ r,lt_min hδ hr,(Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hU,
      fun t ht => mono (min_le_right _ _) (hh t ht)⟩
  apply isCompact_Icc.induction_on (p := fun S : Set ℝ => ∃ r : ℝ, 0 < r ∧ ∀ t ∈ S, Good t r)
  · exact ⟨1,one_pos,by simp⟩
  · rintro S T h ⟨r,hr,hh⟩
    exact ⟨r,hr,fun t ht => hh t (h ht)⟩
  · rintro S T ⟨r,hr,h⟩ ⟨s,hs,k⟩
    exact ⟨min r s,lt_min hr hs,fun t ht => ht.elim
      (fun ht => mono (min_le_left _ _) (h t ht)) (fun ht => mono (min_le_right _ _) (k t ht))⟩
  · intro t _
    have ht : (t,(0:E)) ∈ V := hz
    have D := ((hF.contDiffAt (hv.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    have inj : Function.Injective (fderiv ℝ (fun p : ℝ × E => (p.1,F p)) (t,0)) := by
      have hs := D.comp (0:E) (hasFDerivAt_prodMk_right t 0)
      have hs' : HasFDerivAt (fun x => F (t,x)) (L : E →L[ℝ] E) 0 := by
        have m := hd.add ((((L : E →L[ℝ] E).hasFDerivAt.const_add (f 0)).sub hd).const_smul t)
        simp only [sub_self,smul_zero,add_zero] at m
        exact m
      have eq := hs.unique hs'
      rw [(hasFDerivAt_fst.prodMk D).fderiv]
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨s,y⟩ h
      have h0 : s = 0 := congrArg Prod.fst h
      subst s
      have hy : fderiv ℝ F (t,0) (0,y) = L y := DFunLike.congr_fun eq y
      exact Prod.ext rfl (L.injective (hy.symm.trans ((congrArg Prod.snd h).trans (map_zero L).symm)))
    obtain ⟨j,hj,eq,sm⟩ := Surgery.Radial.smoothInverse hv (contDiffOn_fst.prodMk hF) ht inj
    obtain ⟨s,hs,B,hB,hsub⟩ := mem_nhds_prod_iff.mp (j.open_source.mem_nhds hj)
    obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hB
    exact ⟨s,mem_nhdsWithin_of_mem_nhds hs,r,hr,fun a ha =>
      ⟨j,fun x hx => hsub ⟨ha,hb hx⟩,eq,sm⟩⟩

namespace Star

/-- A continuous function that crosses every positive zero with positive
speed stays strictly positive after the first such crossing. -/
lemma after {f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ r > 0, f r = 0 → 0 < deriv f r)
    {a b : ℝ} (ha : 0 < a) (hz : f a = 0) (hab : a < b) : 0 < f b := by
  have slopePos (x : ℝ) (hx : 0 < x) (h : f x = 0) :
      ∀ᶠ y in 𝓝[≠] x, 0 < slope f x y := by
    have hp := hd x hx h
    have hf : DifferentiableAt ℝ f x := by
      by_contra hn
      exact hp.ne' (deriv_zero_of_not_differentiableAt hn)
    exact hf.hasDerivAt.tendsto_slope.eventually (Ioi_mem_nhds hp)
  have sub : Icc a b ⊆ {x | 0 ≤ f x} := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((isClosed_le continuous_const hc).inter isClosed_Icc) hz.ge
    rintro x ⟨hx,hax,_⟩
    rcases (show 0 ≤ f x from hx).eq_or_lt with he|hp
    · filter_upwards [(slopePos x (ha.trans_le hax) he.symm).filter_mono
        (nhdsGT_le_nhdsNE x),self_mem_nhdsWithin] with y hy hxy
      rw [slope_def_field, ← he, sub_zero] at hy
      exact le_of_not_gt fun hn => hy.not_ge (div_nonpos_of_nonpos_of_nonneg hn.le (sub_nonneg.mpr (le_of_lt hxy)))
    · exact mem_nhdsWithin_of_mem_nhds (hc.continuousAt (Ici_mem_nhds hp))
  refine lt_of_le_of_ne (sub ⟨hab.le,le_rfl⟩) fun h => ?_
  obtain ⟨y,hy,hay,hyb⟩ := ((slopePos b (ha.trans hab) h.symm).filter_mono
    (nhdsLT_le_nhdsNE b) |>.and ((eventually_mem_set.mpr
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab))).and
        (eventually_mem_set.mpr self_mem_nhdsWithin))).exists
  rw [slope_def_field, ← h, sub_zero] at hy
  exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ f y from sub ⟨le_of_lt hay,le_of_lt hyb⟩)
    (sub_nonpos.mpr (le_of_lt hyb)))) hy

lemma cross {f : ℝ → ℝ} (hc : Continuous f) (hn : f 0 < 0)
    (hd : ∀ r > 0, f r = 0 → 0 < deriv f r)
    (hp : ∃ b > 0, 0 < f b) :
    ∃ a > 0, f a = 0 ∧ ∀ t ≥ 0, (f t ≤ 0 ↔ t ≤ a) ∧ (f t = 0 → t = a) := by
  obtain ⟨b,hb,hfb⟩ := hp
  obtain ⟨a,ha,hz⟩ := intermediate_value_Icc hb.le hc.continuousOn ⟨hn.le,hfb.le⟩
  have ha' : 0 < a := ha.1.lt_of_ne (by rintro rfl; exact hn.ne hz)
  refine ⟨a,ha',hz,fun t ht => ⟨⟨fun h => le_of_not_gt fun h' =>
    (after hc hd ha' hz h').not_ge h, fun h => ?_⟩, fun h => ?_⟩⟩
  · by_contra! he
    obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc ht hc.continuousOn ⟨hn.le,he.le⟩
    have hx' := hx.1.lt_of_ne (by rintro rfl; exact hn.ne hfx)
    exact (after hc hd hx' hfx ((hx.2.lt_of_ne (by rintro rfl; exact he.ne' hfx)).trans_le h)).ne' hz
  · have ht' := ht.lt_of_ne (by rintro rfl; exact hn.ne h)
    exact le_antisymm (le_of_not_gt fun h' => (after hc hd ha' hz h').ne' h)
      (le_of_not_gt fun h' => (after hc hd ht' h h').ne' hz)

open private RoundCompare.rootSmooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A defining function negative at the origin whose zero level crosses
every positive ray transversely, pointing outwards. -/
structure Domain (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  f : E → ℝ
  smooth : ContDiff ℝ ∞ f
  inside : f 0 < 0
  exits : ∀ x : E, x ≠ 0 → ∃ b > (0:ℝ), 0 < f (b • x)
  outward : ∀ (x : E) (r : ℝ), 0 < r → f (r • x) = 0 →
    0 < deriv (fun t : ℝ => f (t • x)) r

namespace Domain
variable (D : Domain E)

theorem crossing (x : E) (hx : x ≠ 0) :
    ∃ a > (0:ℝ), D.f (a • x) = 0 ∧ ∀ t : ℝ, 0 ≤ t →
      (D.f (t • x) ≤ 0 ↔ t ≤ a) ∧ (D.f (t • x) = 0 → t = a) :=
  cross (D.smooth.continuous.comp (continuous_id.smul continuous_const))
    (by simpa using D.inside) (D.outward x) (D.exits x hx)

def root (x : E) : ℝ := by
  classical
  exact if hx : x ≠ 0 then (D.crossing x hx).choose else 1

theorem root_spec {x : E} (hx : x ≠ 0) :
    0 < D.root x ∧ D.f (D.root x • x) = 0 ∧ ∀ t : ℝ, 0 ≤ t →
      (D.f (t • x) ≤ 0 ↔ t ≤ D.root x) ∧ (D.f (t • x) = 0 → t = D.root x) := by
  rw [root,dite_eq_left hx]
  exact (D.crossing x hx).choose_spec

theorem root_smooth [CompleteSpace E] {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ D.root x := by
  have h := D.root_spec hx
  apply RoundCompare.rootSmooth (L := fun p : E × ℝ => D.f (p.2 • p.1))
    isOpen_Ioi h.1 h.2.1 (D.smooth.comp (contDiff_snd.smul contDiff_fst)).contDiffAt
    (D.outward x _ h.1 h.2.1)
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy t ht hz
  exact (((D.root_spec hy).2.2 t (le_of_lt ht)).2 hz).symm

def radius (x : E) := D.root (‖x‖⁻¹ • x)

theorem radius_smooth [CompleteSpace E] {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ D.radius x :=
  (D.root_smooth (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hx)).comp (f := fun y : E => ‖y‖⁻¹ • y) x
    (((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id)

theorem radius_mul {x : E} {s : ℝ} (hs : 0 < s) : D.radius (s • x) = D.radius x := by
  unfold radius
  rw [norm_smul,Real.norm_of_nonneg hs.le,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ hs.ne',mul_one]

theorem lower : ∃ a : ℝ, 0 < a ∧ ∀ x : E, x ≠ 0 → a ≤ D.radius x := by
  obtain ⟨a,ha,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (D.smooth.continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds D.inside))
  refine ⟨a,ha,fun x hx => ?_⟩
  have hn : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  apply ((D.root_spec (show ‖x‖⁻¹ • x ≠ 0 by intro h; simp [h] at hn)).2.2 a ha.le).1.mp
  apply le_of_lt
  apply hu
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ha.le,hn,mul_one]

def scale (a : ℝ) (x : E) :=
  a + Real.smoothTransition (2 * ‖x‖^2 - 1) * (D.radius x - a)

theorem scale_smooth [CompleteSpace E] (a : ℝ) : ContDiff ℝ ∞ (D.scale a) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := a)).congr_of_eventuallyEq
    have hc : Continuous (fun y : E => 2 * ‖y‖^2) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show 2 * ‖(0:E)‖^2 < 1 by norm_num))] with y hy
    have h : 2 * ‖y‖^2 < 1 := hy
    simp [scale, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le)]
  · have hs : ContDiff ℝ ∞ (fun y : E => Real.smoothTransition (2 * ‖y‖^2 - 1)) :=
      Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_id.norm_sq ℝ)).sub contDiff_const)
    exact contDiffAt_const.add (hs.contDiffAt.mul ((D.radius_smooth hx).sub contDiffAt_const))

variable {a : ℝ}

lemma scale_zero : D.scale a 0 = a := by
  simp [scale,Real.smoothTransition.zero_of_nonpos]

lemma scale_lower (ha : ∀ x : E, x ≠ 0 → a ≤ D.radius x) (x : E) : a ≤ D.scale a x := by
  by_cases hx : x = 0
  · rw [hx,scale_zero]
  exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (ha x hx)))

lemma scale_mono (ha : ∀ x : E, x ≠ 0 → a ≤ D.radius x) (x : E) :
    MonotoneOn (fun t : ℝ => D.scale a (t • x)) (Ioi 0) := by
  intro s hs t ht hst
  by_cases hx : x = 0
  · simp [hx]
  change 0 < s at hs
  change 0 < t at ht
  simp only [scale,D.radius_mul hs,D.radius_mul ht,norm_smul,Real.norm_of_nonneg hs.le,
    Real.norm_of_nonneg ht.le]
  have h : 2 * (s * ‖x‖)^2 - 1 ≤ 2 * (t * ‖x‖)^2 - 1 := by
    have hh := pow_le_pow_left₀ (mul_nonneg hs.le (norm_nonneg x))
      (mul_le_mul_of_nonneg_right hst (norm_nonneg x)) 2
    linarith
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Real.smoothTransition.monotone h) (sub_nonneg.mpr (ha x hx)))

lemma solve [CompleteSpace E] (hp : 0 < a) (ha : ∀ x : E, x ≠ 0 → a ≤ D.radius x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ x : E, 0 < g x ∧ g x * D.scale a (g x • x) = 1 ∧
      ∀ t : ℝ, 0 < t → t * D.scale a (t • x) = 1 → g x = t := by
  let H := fun p : E × ℝ => p.2 * D.scale a (p.2 • p.1) - 1
  have hs : ContDiff ℝ ∞ H := (contDiff_snd.mul
    ((D.scale_smooth a).comp (contDiff_snd.smul contDiff_fst))).sub contDiff_const
  have hd (x : E) (r : ℝ) (hr : 0 < r) : 0 < deriv (fun t => H (x,t)) r := by
    have h := ((D.scale_smooth a).comp
      (show ContDiff ℝ ∞ (fun t : ℝ => t • x) from contDiff_id.smul contDiff_const))
    have hh := (h.differentiable (by simp) r).hasDerivAt
    have hn := (D.scale_mono ha x).derivWithin_nonneg (x := r)
    rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hr)] at hn
    have he := (((hasDerivAt_id' r).mul hh).sub_const 1).deriv
    exact he.symm ▸ (add_pos_of_pos_of_nonneg
      (mul_pos one_pos (hp.trans_le (D.scale_lower ha (r • x)))) (mul_nonneg hr.le hn))
  have hit (x : E) : ∃ r > (0:ℝ), H (x,r) = 0 ∧ ∀ t > (0:ℝ), H (x,t) = 0 → r = t := by
    have hi : 0 < 2/a := by positivity
    have he : 0 < H (x,2/a) := by
      have h := mul_le_mul_of_nonneg_left (D.scale_lower ha ((2/a) • x)) hi.le
      rw [div_mul_cancel₀ _ hp.ne'] at h
      change 0 < 2/a * D.scale a ((2/a) • x) - 1
      linarith
    obtain ⟨r,hr,hz,hu⟩ := cross
      (show Continuous (fun t => H (x,t)) from hs.continuous.comp
        (continuous_const.prodMk continuous_id)) (by simp [H])
      (fun t ht _ => hd x t ht) ⟨_,hi,he⟩
    exact ⟨r,hr,hz,fun t ht ht' => ((hu t ht.le).2 ht').symm⟩
  choose g hg hz hu using hit
  refine ⟨g,contDiff_iff_contDiffAt.mpr fun x => ?_,fun x =>
    ⟨hg x,sub_eq_zero.mp (hz x),fun t ht h => hu x t ht (sub_eq_zero.mpr h)⟩⟩
  exact RoundCompare.rootSmooth (L := H) isOpen_Ioi (hg x) (hz x)
    hs.contDiffAt (hd x _ (hg x)) (Eventually.of_forall hu)

lemma scale_bounds (ha : ∀ x : E, x ≠ 0 → a ≤ D.radius x) (x : E) (hx : x ≠ 0) :
    D.scale a x ≤ D.radius x ∧ (1 ≤ ‖x‖ → D.scale a x = D.radius x) := by
  constructor
  · unfold scale
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr (ha x hx))
      (Real.smoothTransition.le_one (2 * ‖x‖^2 - 1))]
  · intro h
    rw [scale,Real.smoothTransition.one_of_one_le (by nlinarith),one_mul]
    ring

lemma level (hp : 0 < a) (ha : ∀ x : E, x ≠ 0 → a ≤ D.radius x) (x : E) :
    (D.f (D.scale a x • x) ≤ 0 ↔ ‖x‖ ≤ 1) ∧ (D.f (D.scale a x • x) = 0 ↔ ‖x‖ = 1) := by
  by_cases hx : x = 0
  · subst x
    simp [D.inside.le,D.inside.ne]
  have hn := norm_ne_zero_iff.mpr hx
  have hy := smul_ne_zero (inv_ne_zero hn) hx
  have hs := hp.trans_le (D.scale_lower ha x)
  have h := (D.root_spec hy).2.2 (D.scale a x * ‖x‖) (mul_nonneg hs.le (norm_nonneg x))
  have e : (D.scale a x * ‖x‖) • (‖x‖⁻¹ • x) = D.scale a x • x := by
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ hn,mul_one]
  rw [e] at h
  have hb := D.scale_bounds ha x hx
  have h₁ : D.f (D.scale a x • x) ≤ 0 ↔ ‖x‖ ≤ 1 := by
    rw [h.1]
    change D.scale a x * ‖x‖ ≤ D.radius x ↔ _
    constructor
    · intro hl
      by_contra! hbig
      exact ((mul_lt_mul_of_pos_left hbig hs).trans_le hl).ne (by rw [mul_one,hb.2 hbig.le])
    · intro hl
      exact (mul_le_of_le_one_right hs.le hl).trans hb.1
  refine ⟨h₁,?_,?_⟩
  · intro hz
    refine (h₁.mp hz.le).eq_of_not_lt fun hl => ?_
    exact ((mul_lt_of_lt_one_right hs hl).trans_le hb.1).ne (h.2 hz)
  · intro he
    have hr := (D.root_spec hy).2.1
    rw [hb.2 he.ge]
    unfold radius; rw [he,inv_one,one_smul]; simpa only [he,inv_one,one_smul] using hr

/-- A global smooth ambient diffeomorphism carrying the closed unit
ball to the sublevel and its boundary sphere to the exact zero level. -/
theorem ball [CompleteSpace E] :
    ∃ F G : E → E, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
      Function.LeftInverse G F ∧ Function.RightInverse G F ∧
      ∀ x, (D.f (F x) ≤ 0 ↔ ‖x‖ ≤ 1) ∧ (D.f (F x) = 0 ↔ ‖x‖ = 1) := by
  obtain ⟨a,hp,ha⟩ := D.lower
  obtain ⟨g,hg,he⟩ := D.solve hp ha
  refine ⟨fun x => D.scale a x • x,fun y => g y • y,
    (D.scale_smooth a).smul contDiff_id,hg.smul contDiff_id,?_,?_,D.level hp ha⟩
  · intro x
    have hx := hp.trans_le (D.scale_lower ha x)
    have eq := (he (D.scale a x • x)).2.2 _ (inv_pos.mpr hx)
      (by rw [inv_smul_smul₀ hx.ne',inv_mul_cancel₀ hx.ne'])
    exact (congrArg (fun t : ℝ => t • (D.scale a x • x)) eq).trans (inv_smul_smul₀ hx.ne' x)
  · intro y
    change D.scale a (g y • y) • (g y • y) = y
    rw [smul_smul,mul_comm,(he y).2.1,one_smul]

end Domain
end Star

namespace Cap

def level (φ : ℝ → ℝ) (A b : ℝ) (p : V d × ℝ) : ℝ :=
  let u := p.2 - b
  let v := A - p.2 - ‖p.1‖ ^ 2
  φ (u-v) - (u+v)

variable {φ : ℝ → ℝ} {A b c e : ℝ}

structure Data (φ : ℝ → ℝ) (A b c e : ℝ) : Prop where
  pos : 0 < e
  low : b + 2*e < c
  high : c + 2*e < A
  smooth : ContDiff ℝ ∞ φ
  profile : ∀ w, |w| ≤ φ w ∧ φ w ≤ |w| + e ∧ |deriv φ w| ≤ 1 ∧
      (e ≤ |w| → φ w = |w|)

namespace Data
variable (H : Data φ A b c e)
include H

lemma smooth_level : ContDiff ℝ ∞ (level (d := d) φ A b) := by
  have hu : ContDiff ℝ ∞ (fun p : V d × ℝ => p.2 - b) :=
    contDiff_snd.sub contDiff_const
  have hv : ContDiff ℝ ∞ (fun p : V d × ℝ => A - p.2 - ‖p.1‖^2) :=
    (contDiff_const.sub contDiff_snd).sub (contDiff_fst.norm_sq ℝ)
  exact (H.smooth.comp (hu.sub hv)).sub (hu.add hv)

lemma center : level (d := d) φ A b (0,c) < 0 := by
  simp only [level,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero]
  have hu := (H.profile (c-b-(A-c))).2.1
  rcases le_total (c-b-(A-c)) 0 with hw|hw
  · rw [abs_of_nonpos hw] at hu
    linarith [H.low,H.pos]
  · rw [abs_of_nonneg hw] at hu
    linarith [H.high,H.pos]

lemma flat (z : V d) (hz : ‖z‖^2 ≤ A-b-e) : level φ A b (z,b) = 0 := by
  simp only [level,sub_self,zero_sub,zero_add]
  rw [(H.profile _).2.2.2 (by rw [abs_neg,abs_of_nonneg (by linarith [H.pos])]; linarith),
    abs_neg,abs_of_nonneg (by linarith [H.pos]),sub_self]

lemma within {p : V d × ℝ} (hp : level φ A b p ≤ 0) :
    b ≤ p.2 ∧ p.2 ≤ A - ‖p.1‖ ^ 2 := by
  have h := abs_le.mp ((H.profile _).1.trans (sub_nonpos.mp hp))
  constructor <;> linarith [h.1,h.2]

lemma bounded {p : V d × ℝ} (hp : level φ A b (p + (0,c)) ≤ 0) :
    ‖p‖ ≤ A-b+1 := by
  obtain ⟨hl,hu⟩ := H.within hp
  simp only [Prod.fst_add,Prod.snd_add,add_zero] at hl hu
  rw [Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (‖p.1‖ - 1),sq_nonneg ‖p.1‖,H.low,H.high,H.pos]

lemma exitRay (p : V d × ℝ) (hp : p ≠ 0) :
    ∃ r > (0:ℝ), 0 < level φ A b (r • p + (0,c)) := by
  have hn := norm_pos_iff.mpr hp
  have hr : 0 < (A-b+2) / ‖p‖ := div_pos (by linarith [H.low,H.high,H.pos]) hn
  refine ⟨_,hr,lt_of_not_ge fun h => ?_⟩
  have hx := H.bounded h
  rw [norm_smul,Real.norm_of_nonneg hr.le,div_mul_cancel₀ _ hn.ne'] at hx
  linarith

lemma velocity (p : V d × ℝ) (hz : level φ A b (p + (0,c)) = 0) :
    0 < deriv (fun s : ℝ => -level φ A b ((1-s) • p + (0,c))) 0 := by
  have h := capDerivative H.pos H.low H.high (sq_nonneg ‖p.1‖) H.smooth H.profile
    (t := p.2+c) (by simpa only [level,Prod.fst_add,Prod.snd_add,add_zero,sub_eq_zero] using
      (sub_eq_zero.mp hz).symm)
  convert h using 2
  funext s
  have he : (1-s)*p.2+c = p.2+c+s*(c-(p.2+c)) := by ring
  simp only [level,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    add_zero,he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sub]

lemma outward (p : V d × ℝ) (r : ℝ) (hr : 0 < r)
    (hz : level φ A b (r • p + (0,c)) = 0) :
    0 < deriv (fun t : ℝ => level φ A b (t • p + (0,c))) r := by
  let f := fun t : ℝ => level φ A b (t • p + (0,c))
  have hf : ContDiff ℝ ∞ f := H.smooth_level.comp
    ((contDiff_id.smul contDiff_const).add contDiff_const)
  have hg : HasDerivAt (fun s : ℝ => (1-s)*r) (-r) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const r)
  have hd : HasDerivAt f (deriv f r) ((1-0)*r) := by
    rw [sub_zero,one_mul]
    exact (hf.differentiable (by simp) r).hasDerivAt
  have he := (hd.comp 0 hg).neg.deriv
  have h := H.velocity _ hz
  simp only [smul_smul] at h
  change 0 < deriv (-(f ∘ (fun s : ℝ => (1-s)*r))) 0 at h
  rw [he, mul_neg, neg_neg] at h
  exact (mul_pos_iff_of_pos_right hr).mp h

end Data

/-- Both the ball and its sphere are marked, and the identification is
smooth on ambient spaces in both directions. -/
theorem roundedBall (H : Data φ A b c e) :
    ∃ (F : V (d+1) → V d × ℝ) (G : V d × ℝ → V (d+1)),
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧ Function.LeftInverse G F ∧
      Function.RightInverse G F ∧
      (∀ x, (level φ A b (F x) ≤ 0 ↔ ‖x‖ ≤ 1) ∧
        (level φ A b (F x) = 0 ↔ ‖x‖ = 1)) ∧
      (∀ z : V d, ‖z‖^2 ≤ A-b-e → ‖G (z,b)‖ = 1) := by
  let L : V (d+1) ≃L[ℝ] V d × ℝ := ContinuousLinearEquiv.ofFinrankEq (by
    simp [V,Module.finrank_prod])
  let D : Star.Domain (V (d+1)) :=
    { f := fun x => level φ A b (L x + (0,c))
      smooth := H.smooth_level.comp (L.contDiff.add contDiff_const)
      inside := by rw [map_zero,zero_add]; exact H.center
      exits := by
        intro x hx
        simpa only [map_smul] using H.exitRay (L x) (by simpa using hx)
      outward := by
        intro x r hr hz
        simp only [map_smul] at hz ⊢
        exact H.outward (L x) r hr hz }
  obtain ⟨f,g,hf,hg,hl,hr,hlev⟩ := D.ball
  let F := fun x => L (f x) + (0,c)
  let G := fun y => g (L.symm (y - (0,c)))
  have hright : Function.RightInverse G F := by
    intro y
    simp only [G,F,hr _,ContinuousLinearEquiv.apply_symm_apply,sub_add_cancel]
  refine ⟨F,G,(L.contDiff.comp hf).add contDiff_const,
    hg.comp (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)),?_,hright,hlev,?_⟩
  · intro x
    simp only [F,G,add_sub_cancel_right,ContinuousLinearEquiv.symm_apply_apply,hl x]
  · intro z hz
    apply (hlev _).2.mp
    change level φ A b (F (G (z,b))) = 0
    rw [hright]
    exact H.flat z hz

end Cap

namespace Cap

/-- A smooth ambient recovery formula both certifies the embedding and
reflects all subset plots. -/
lemma recover {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
    {S : Set E} {i : X → F} (hi : Continuous i) (j : S → X) (hj : Continuous j)
    {f : E → F} {g : F → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (forward : ∀ x, i (j x) = f x.val) (back : ∀ x, g (i (j x)) = x.val) :
    IsEmbedding j ∧ ∀ x, matchesAt (ambient Subtype.val) (ambient i) j x := by
  constructor
  · apply IsEmbedding.of_comp hj (hg.continuous.comp hi)
    rw [show (g ∘ i) ∘ j = Subtype.val from funext back]
    exact IsEmbedding.subtypeVal
  intro z n s p x _
  constructor
  · intro h
    have k := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) hf.contDiffOn
    obtain ⟨U,ho,hx,l,hl,he⟩ := k
    exact ⟨U,ho,hx,l,hl,he.mono fun y hy => hy.trans (forward (p y)).symm⟩
  · intro h
    have k := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) hg.contDiffOn
    obtain ⟨U,ho,hx,l,hl,he⟩ := k
    exact ⟨U,ho,hx,l,hl,he.mono fun y hy => hy.trans (back (p y))⟩

abbrev Region (d : ℕ) (φ : ℝ → ℝ) (A b : ℝ) :=
  {p : V d × ℝ // level φ A b p ≤ 0}

abbrev Flat (d : ℕ) (A b e : ℝ) := {z : V d // ‖z‖^2 ≤ A-b-e}

variable {φ : ℝ → ℝ} {A b c e : ℝ}

def base (H : Data φ A b c e) (z : Flat d A b e) : Region d φ A b :=
  ⟨(z.val,b),(H.flat _ z.property).le⟩

theorem realizeWith {M : Closed.{u} d} {W Y : Body.{u} (d+1)} {P : Face W L}
    {Q : Face Y M} {a : Framing L 0 (d+1)}
    (Z : Step P Q a) (H : Data φ A b c e)
    (F : V (d+1) → V d × ℝ) (G : V d × ℝ → V (d+1))
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hl : Function.LeftInverse G F) (hr : Function.RightInverse G F)
    (hlev : ∀ x, (level φ A b (F x) ≤ 0 ↔ ‖x‖ ≤ 1) ∧
        (level φ A b (F x) = 0 ↔ ‖x‖ = 1)) :
    ∃ (J : Region d φ A b → Y.X) (K : Flat d A b e → M.X),
      IsEmbedding J ∧ range J = range Z.glue.block ∧
      (∀ x, matchesAt (ambient Subtype.val) (charts Y.smooth) J x) ∧
      IsEmbedding K ∧ (∀ x, matchesAt (ambient Subtype.val) (charts M.smooth) K x) ∧
      (∀ z, Q.map (K z) = J (base H z)) ∧
      ∀ (x : Flat d A b e) (h : ‖G (x.val,b)‖ = 1),
        K x = Z.endMap.insert (⟨G (x.val,b),h⟩,⟨0,by simp⟩) := by
  have hflat (x : V d) (hx : ‖x‖^2 ≤ A-b-e) : ‖G (x,b)‖ = 1 := by
    apply (hlev _).2.mp
    rw [hr]
    exact H.flat _ hx
  let o : Disk 0 := ⟨0,by simp⟩
  let j : Region d φ A b → Handle 0 (d+1) := fun p =>
    (o,⟨G p.val, (hlev _).1.mp (by rw [hr]; exact p.property)⟩)
  let k : Flat d A b e → Wall (d+1) 0 := fun z =>
    (⟨G (z.val,b),hflat _ z.property⟩,o)
  have hj : Continuous j := by
    unfold j
    exact continuous_const.prodMk ((hG.continuous.comp continuous_subtype_val).subtype_mk _)
  have hk : Continuous k := by
    unfold k
    exact ((hG.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).subtype_mk _).prodMk continuous_const
  obtain ⟨je,js⟩ := recover
    (i := fun p : Handle 0 (d+1) => (p.1.val,p.2.val)) (by fun_prop) j hj
    (f := fun p => ((0 : V 0),G p)) (g := fun p => F p.2)
    (contDiff_const.prodMk hG) (hF.comp contDiff_snd) (fun _ => rfl) (fun p => hr p.val)
  obtain ⟨ke,ks⟩ := recover
    (i := fun p : Wall (d+1) 0 => (p.1.val,p.2.val)) (by fun_prop) k hk
    (f := fun z => (G (z,b),(0 : V 0))) (g := fun p => (F p.1).1)
    ((hG.comp (contDiff_id.prodMk contDiff_const)).prodMk contDiff_const)
    (hF.comp contDiff_fst).fst (fun _ => rfl) (fun z => congrArg Prod.fst (hr (z.val,b)))
  refine ⟨Z.glue.block ∘ j,Z.endMap.insert ∘ k,Z.glue.blockEmb.comp je,?_,?_,
    Z.endMap.inserted.comp ke,?_,fun z => Z.newEnd (k z),fun _ _ => rfl⟩
  · have surj : Function.Surjective j := by
      intro p
      refine ⟨⟨F p.2.val,(hlev _).1.mpr p.2.property⟩,Prod.ext (Subsingleton.elim _ _)
        (Subtype.ext (hl p.2.val))⟩
    rw [range_comp,surj.range_eq,image_univ]
  · intro z n s f x hx
    have empty (i : Sphere 0) : False := by
      have h := i.property
      rw [Subsingleton.elim i.val 0,norm_zero] at h
      exact zero_ne_one h
    have h := Z.glue.added (j z)
      (by rintro ⟨p,_,_⟩; exact empty p.1.1)
      (by rintro ⟨p,_⟩; exact empty p.1)
    exact (js z n s f x hx).trans (h n s (j ∘ f) x (congrArg j hx))
  · intro z n s f x hx
    exact (ks z n s f x hx).trans
      (Z.endMap.insertSmooth (k z) n s (k ∘ f) x (congrArg k hx))

lemma chooseProfile (h : b < A) :
    ∃ (φ : ℝ → ℝ) (c e : ℝ), Data φ A b c e := by
  obtain ⟨φ,hs,_,hb,_⟩ := DRound.exists_rounding ((A-b)/8) (by linarith)
  exact ⟨φ,(b+A)/2,(A-b)/8,by constructor <;> first | assumption | linarith⟩

end Cap

/-- Extract actual unit-sphere coordinates for the selected ball foot.
The inverse coordinate map extends smoothly to the ambient vector space. -/
theorem ballFoot {M : Closed.{u} d} {W Y : Body.{u} (d+1)} {P : Face W L}
    {Q : Face Y M} {a : Framing L 0 (d+1)}
    (Z : Step P Q a) (b : Framing M 1 d) (i : Sphere 1)
    (hi : ∀ x : Disk d, Q.map (b.a (i,x)) ∈ range Z.glue.block) :
    ∃ (f : V d → V (d+1)) (g : V (d+1) → V d),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ ∀ x : Disk d,
        g (f x.val) = x.val ∧ ∃ h : ‖f x.val‖ = 1,
          Z.endMap.insert (⟨f x.val,h⟩,⟨0,by simp⟩) = b.a (i,x) := by
  let o : Disk 0 := ⟨0,by simp⟩
  have hit (x : Disk d) : ∃ y : Sphere (d+1), Z.endMap.insert (y,o) = b.a (i,x) := by
    obtain ⟨p,hp⟩ := hi x
    obtain ⟨u,hu⟩ := Z.endMap.quotientMap.surjective (b.a (i,x))
    cases u with
    | inl l =>
      change Z.endMap.keep l = _ at hu
      rw [← hu,Z.oldEnd] at hp
      obtain ⟨z,_⟩ := (Z.glue.meet _ _).mp hp.symm
      have h := z.1.property
      rw [Subsingleton.elim z.1.val 0,norm_zero] at h
      exact (zero_ne_one h).elim
    | inr p =>
      refine ⟨p.1,?_⟩
      rw [show (p.1,o) = p from Prod.ext rfl (Subsingleton.elim _ _)]
      exact hu
  choose y hy using hit
  let j := fun x => (y x,o)
  let l := fun x : Disk d => (i,x)
  have eq : Z.endMap.insert ∘ j = b.a ∘ l := funext hy
  have el : IsEmbedding l := IsEmbedding.of_comp (by unfold l; fun_prop)
    continuous_snd IsEmbedding.id
  have ej : IsEmbedding j := (Z.endMap.inserted.of_comp_iff).mp (eq.symm ▸ b.emb.comp el)
  have cy : Continuous y := continuous_fst.comp ej.continuous
  have iy : Function.Injective y := fun _ _ h => ej.injective (congrArg (fun v => (v,o)) h)
  have test : ∀ n (s : Set (SmoothManifolds.ModelData.Euclidean n))
      (p : s → Disk d) (x : s), ambient Subtype.val s p x ↔
        ambient (fun z => (y z).val) s p x := by
    intro n s p x
    have h := (b.smooth _ n s (l ∘ p) x rfl)
    rw [← Function.comp_assoc,← eq,Function.comp_assoc,
      ← Z.endMap.insertSmooth _ n s (j ∘ p) x rfl] at h
    constructor
    · rintro ⟨U,ho,hx,G,hG,eG⟩
      obtain ⟨T,ht,hy',F,hF,eF⟩ := h.mp
        ⟨U,ho,hx,fun z => (i.val,G z),contDiffOn_const.prodMk hG,
          eG.mono fun z hz => congrArg (Prod.mk i.val) hz⟩
      exact ⟨T,ht,hy',Prod.fst ∘ F,hF.fst,eF.mono fun z hz => congrArg Prod.fst hz⟩
    · rintro ⟨U,ho,hx,G,hG,eG⟩
      obtain ⟨T,ht,hy',F,hF,eF⟩ := h.mpr
        ⟨U,ho,hx,fun z => (G z,o.val),hG.prodMk contDiffOn_const,
          eG.mono fun z hz => congrArg (fun v => (v,o.val)) hz⟩
      exact ⟨T,ht,hy',Prod.snd ∘ F,hF.snd,eF.mono fun z hz => congrArg Prod.snd hz⟩
  let : CompactSpace (Disk d) := isCompact_iff_compactSpace.mp (by
    simpa only [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V d) 1)
  obtain ⟨f,hf,ef⟩ := Surgery.Radial.extendPlot (X := Disk d) Subtype.val
    continuous_subtype_val Subtype.val_injective (fun z => (y z).val)
    (fun n s p x => (test n s p x).mp)
  obtain ⟨g,hg,eg⟩ := Surgery.Radial.extendPlot (fun z => (y z).val)
    (continuous_subtype_val.comp cy) (Subtype.val_injective.comp iy) Subtype.val
    (fun n s p x => (test n s p x).mpr)
  refine ⟨f,g,hf,hg,fun x => ?_⟩
  rw [ef]
  exact ⟨eg x,(y x).property,hy x⟩

namespace Cap

variable {φ : ℝ → ℝ} {A b c e : ℝ}

/-- Near the middle of the disk the defining equation is exactly the
flat equation, including for points varying in the height direction. -/
lemma flatGerm (H : Data φ A b c e) :
    ∀ᶠ p : V d × ℝ in 𝓝 (0,b), level φ A b p = 0 → p.2 = b := by
  let w := fun p : V d × ℝ => (A - p.2 - ‖p.1‖^2) - (p.2 - b)
  have hw : Continuous w := by unfold w; fun_prop
  have he : e < w (0,b) := by
    simp only [w,norm_zero]; linarith [H.pos,H.low,H.high]
  filter_upwards [hw.continuousAt.preimage_mem_nhds (Ioi_mem_nhds he)] with p hp h
  have hw' : e < w p := hp
  have hn : p.2-b-(A-p.2-‖p.1‖^2) ≤ -e := by unfold w at hw'; linarith
  have hn' : p.2-b-(A-p.2-‖p.1‖^2) ≤ 0 := by linarith [H.pos]
  unfold level at h
  dsimp only at h
  rw [(H.profile _).2.2.2 (by rw [abs_of_nonpos hn']; linarith),abs_of_nonpos hn'] at h
  linarith

/-- Choose the ambient ball coordinates to center the actual parametrized
foot. Its local expression has invertible derivative, with unrestricted sign. -/
theorem centerFoot (H : Data φ A b c e) {f : V d → V (d+1)} {g : V (d+1) → V d}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ x : Disk d, g (f x.val) = x.val ∧ ‖f x.val‖ = 1) :
    ∃ (F : V (d+1) → V d × ℝ) (G : V d × ℝ → V (d+1))
      (u : V d → V d) (L : V d ≃L[ℝ] V d),
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧ Function.LeftInverse G F ∧
      Function.RightInverse G F ∧
      (∀ x, (level φ A b (F x) ≤ 0 ↔ ‖x‖ ≤ 1) ∧
        (level φ A b (F x) = 0 ↔ ‖x‖ = 1)) ∧
      ContDiff ℝ ∞ u ∧ u 0 = 0 ∧ HasFDerivAt u (L : V d →L[ℝ] V d) 0 ∧
      ∀ᶠ x in 𝓝 (0 : V d), F (f x) = (u x,b) := by
  obtain ⟨P,Q,hP,hQ,hl,hr,hlev,flat⟩ := roundedBall (d := d) H
  have eq : ‖f 0‖ = ‖Q (0,b)‖ :=
    (hfg ⟨0,by simp⟩).2.trans (flat 0 (by
      rw [norm_zero]; linarith [H.low,H.high,H.pos])).symm
  obtain ⟨R,hR⟩ : ∃ R : V (d+1) ≃ₗᵢ[ℝ] V (d+1), R (f 0) = Q (0,b) :=
    ⟨_,Submodule.reflection_sub eq⟩
  let F := P ∘ R
  let G := R.symm ∘ Q
  have hF : ContDiff ℝ ∞ F := hP.comp R.toContinuousLinearEquiv.contDiff
  have hG : ContDiff ℝ ∞ G := R.symm.toContinuousLinearEquiv.contDiff.comp hQ
  have left : Function.LeftInverse G F := fun x => by simp only [G,F,Function.comp_apply,hl _,R.symm_apply_apply]
  have right : Function.RightInverse G F := fun x => by simp only [G,F,Function.comp_apply,R.apply_symm_apply,hr _]
  have lev (x) : (level φ A b (F x) ≤ 0 ↔ ‖x‖ ≤ 1) ∧
      (level φ A b (F x) = 0 ↔ ‖x‖ = 1) := by simpa only [F,Function.comp_apply,R.norm_map] using hlev (R x)
  have h0 : F (f 0) = (0,b) := by unfold F; rw [Function.comp_apply,hR,hr]
  let u := fun x => (F (f x)).1
  have hu : ContDiff ℝ ∞ u := (hF.comp hf).fst
  have he : ∀ᶠ x in 𝓝 (0 : V d), F (f x) = (u x,b) ∧ g (f x) = x := by
    have ht : Tendsto (F ∘ f) (𝓝 0) (𝓝 (0,b)) := h0 ▸ (hF.comp hf).continuous.continuousAt
    filter_upwards [ht.eventually (flatGerm H),Metric.closedBall_mem_nhds (0 : V d) one_pos] with x hx h
    rw [Metric.mem_closedBall,dist_zero_right] at h
    have hh := hfg ⟨x,h⟩
    exact ⟨Prod.ext rfl (hx ((lev _).2.mpr hh.2)),hh.1⟩
  let v := fun y => g (G (y,b))
  have hv : ContDiff ℝ ∞ v := hg.comp (hG.comp (contDiff_id.prodMk contDiff_const))
  have inv : v ∘ u =ᶠ[𝓝 (0 : V d)] id := by
    filter_upwards [he] with x hx
    change g (G (u x,b)) = x
    rw [← hx.1,left,hx.2]
  have derivU := (hu.differentiable (by simp) 0).hasFDerivAt
  have hI := (((hv.differentiable (by simp) (u 0)).hasFDerivAt.comp 0 derivU).congr_of_eventuallyEq
    inv.symm).unique (hasFDerivAt_id (𝕜 := ℝ) (0 : V d))
  let D := fderiv ℝ u 0
  have inj : Function.Injective D := by
    have l : Function.LeftInverse (fderiv ℝ v (u 0)) D := fun x => DFunLike.congr_fun hI x
    exact l.injective
  have bij : Function.Bijective D := ⟨inj,
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inj⟩
  exact ⟨F,G,u,(LinearEquiv.ofBijective D.toLinearMap bij).toContinuousLinearEquiv,
    hF,hG,left,right,lev,hu,congrArg Prod.fst h0,derivU,he.mono fun _ h => h.1⟩

/-- Straighten the actual ball end in a flat cap chart. The family on
the whole small disk has a smooth inverse chart at each time, and
its values lie strictly inside the flat face. -/
theorem footChart {M : Closed.{u} d} {W Y : Body.{u} (d+1)} {P : Face W L}
    {Q : Face Y M} {z : Framing L 0 (d+1)}
    (Z : Step P Q z) (a : Framing M 1 d) (i : Sphere 1)
    (hi : ∀ x : Disk d, Q.map (a.a (i,x)) ∈ range Z.glue.block)
    (H : Data φ A b c e) :
    ∃ (F : V (d+1) → V d × ℝ) (G : V d × ℝ → V (d+1))
      (r : ℝ) (B : ℝ × V d → V d) (T : V d ≃L[ℝ] V d),
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧ Function.LeftInverse G F ∧
      Function.RightInverse G F ∧
      (∀ x, (level φ A b (F x) ≤ 0 ↔ ‖x‖ ≤ 1) ∧
        (level φ A b (F x) = 0 ↔ ‖x‖ = 1)) ∧
      0 < r ∧ r ≤ 1 ∧ ContDiff ℝ ∞ B ∧
      (∀ x : Disk d, ‖x.val‖ ≤ r → ∃ h : ‖G (B (0,x.val),b)‖ = 1,
        Z.endMap.insert (⟨G (B (0,x.val),b),h⟩,⟨0,by simp⟩) = a.a (i,x)) ∧
      (∀ x, B (1,x) = T x) ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        (∀ x : V d, ‖x‖ ≤ r → ‖B (t,x)‖^2 < A-b-e ∧ ‖G (B (t,x),b)‖ = 1) ∧
        ∃ j : OpenPartialHomeomorph (ℝ × V d) (ℝ × V d),
          (∀ x ∈ Metric.closedBall (0:V d) r, (t,x) ∈ j.source) ∧
          (j : ℝ × V d → ℝ × V d) = (fun p => (p.1,B p)) ∧
          ContDiffOn ℝ ∞ j.symm j.target := by
  obtain ⟨f,g,hf,hg,hfg⟩ := ballFoot Z a i hi
  obtain ⟨F,G,v,T,hF,hG,hl,hr,hlev,hv,h0,hd,he⟩ :=
    centerFoot H hf hg (fun x => ⟨(hfg x).1,(hfg x).2.choose⟩)
  let B := fun p : ℝ × V d => v p.2 + p.1 • (v 0 + T p.2 - v p.2)
  have hB : ContDiff ℝ ∞ B := by
    have ht : ContDiff ℝ ∞ T := T.contDiff
    unfold B
    fun_prop
  obtain ⟨s,hs,_,hj⟩ := straighten isOpen_univ (mem_univ _) hv.contDiffOn T hd
  let δ := Real.sqrt (A-b-e)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by linarith [H.pos,H.low,H.high])
  have hsmall : ∀ᶠ x in 𝓝 (0:V d), F (f x) = (v x,b) ∧ ‖v x‖ < δ ∧ ‖T x‖ < δ := by
    exact he.and (((hv.continuous.norm.continuousAt).eventually
      (Iio_mem_nhds (show ‖v 0‖ < δ by rwa [h0,norm_zero]))).and
      ((T.continuous.norm.continuousAt).eventually
      (Iio_mem_nhds (show ‖T 0‖ < δ by rwa [map_zero,norm_zero]))))
  obtain ⟨r,hr',hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show {x | F (f x) = (v x,b) ∧ ‖v x‖ < δ ∧ ‖T x‖ < δ} ∈ 𝓝 (0:V d) from hsmall)
  let R := min 1 (min s r)
  have rs : R ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have rr : R ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have good (x : V d) (hx : ‖x‖ ≤ R) :
      F (f x) = (v x,b) ∧ ‖v x‖ < δ ∧ ‖T x‖ < δ :=
    hu (by rw [Metric.mem_closedBall,dist_zero_right]; exact hx.trans rr)
  refine ⟨F,G,R,B,T,hF,hG,hl,hr,hlev,lt_min one_pos (lt_min hs hr'),min_le_left _ _,hB,?_,?_,?_⟩
  · intro x hx
    have eq : G (B (0,x.val),b) = f x.val := by
      simp only [B,zero_smul,add_zero,← (good _ hx).1,hl _]
    rw [eq]
    exact (hfg x).2
  · intro x
    simp [B,h0]
  · intro t ht
    obtain ⟨j,hj',eq,sm⟩ := hj t ht
    refine ⟨?_,j,fun x hx => hj' x (Metric.closedBall_subset_closedBall rs hx),eq,sm⟩
    intro x hx
    obtain ⟨_,h1,h2⟩ := good x hx
    have hvx : v x ∈ Metric.ball 0 δ := by rwa [Metric.mem_ball,dist_zero_right]
    have htx : T x ∈ Metric.ball 0 δ := by rwa [Metric.mem_ball,dist_zero_right]
    have htx' := convex_ball (0:V d) δ hvx htx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [Metric.mem_ball,dist_zero_right] at htx'
    have eq : B (t,x) = (1-t) • v x + t • T x := by
      simp only [B,h0,zero_add,smul_sub,sub_smul,one_smul]
      abel
    have small : ‖B (t,x)‖^2 < A-b-e := by
      rw [eq]
      exact (Real.lt_sqrt (norm_nonneg _)).mp htx'
    refine ⟨small,(hlev _).2.mp ?_⟩
    rw [hr]
    exact H.flat _ small.le

end Cap
/-- Choose the orthogonal factor by normalizing the images of the
eigenbasis of T* T. No choice of orientation on either end is needed. -/
theorem frame (T : V d ≃L[ℝ] V d) :
    ∃ R : V d ≃ₗᵢ[ℝ] V d, ∀ x, 0 ≤ inner ℝ (T x) (R x) := by
  let U := T.toLinearEquiv.toLinearMap
  have h := (LinearMap.isPositive_adjoint_comp_self U).isSymmetric
  have hd : Module.finrank ℝ (V d) = d := by simp [V]
  let B := h.eigenvectorBasis hd
  let w := fun i => ‖T (B i)‖⁻¹ • T (B i)
  have hn (i) : ‖T (B i)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (by simpa using B.orthonormal.ne_zero i)
  have hw : Orthonormal ℝ w := by
    constructor
    · intro i
      rw [show w i = _ from rfl, norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (hn i)]
    · intro i j hij
      have he : inner ℝ (T (B i)) (T (B j)) = 0 := by
        change inner ℝ (U (B i)) (U (B j)) = 0
        rw [← LinearMap.adjoint_inner_left]
        have e : LinearMap.adjoint U (U (B i)) = (h.eigenvalues hd i) • B i :=
          h.apply_eigenvectorBasis hd i
        rw [e,real_inner_smul_left,B.orthonormal.inner_eq_zero hij,mul_zero]
      simp only [w,real_inner_smul_left,real_inner_smul_right,he,mul_zero]
  let C := OrthonormalBasis.mk hw
    (hw.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hd])).ge
  let R := B.equiv C (Equiv.refl _)
  have re (i) : T (B i) = ‖T (B i)‖ • R (B i) := by
    simp only [R,OrthonormalBasis.equiv_apply_basis,Equiv.refl_apply,C,
      OrthonormalBasis.coe_mk,w,smul_inv_smul₀ (hn i)]
  refine ⟨R,fun x => ?_⟩
  have eq := congrArg T (B.sum_repr' x)
  rw [← eq,map_sum,sum_inner]
  apply Finset.sum_nonneg
  intro i _
  rw [map_smul,real_inner_smul_left,re,real_inner_smul_left,R.inner_map_map]
  nlinarith [mul_nonneg (norm_nonneg (T (B i))) (sq_nonneg (inner ℝ (B i) x))]

lemma interpolate_inj (T : V d ≃L[ℝ] V d) (R : V d ≃ₗᵢ[ℝ] V d)
    (h : ∀ x, 0 ≤ inner ℝ (T x) (R x)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Function.Injective (fun x => (1-t) • T x + t • R x) := by
  intro x y he
  have hz : (1-t) • T (x-y) + t • R (x-y) = 0 := by
    rw [map_sub,map_sub,smul_sub,smul_sub]
    change (1-t) • T x + t • R x = (1-t) • T y + t • R y at he
    rw [← sub_eq_zero] at he
    convert he using 1
    abel
  rcases ht.1.eq_or_lt with ht0|ht0
  · subst t
    simpa [sub_eq_zero] using hz
  have hi := congrArg (fun z => inner ℝ z (R (x-y))) hz
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,R.norm_map,
    inner_zero_left] at hi
  by_contra hn
  have hp := mul_pos ht0 (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (h (x-y))) hp).ne' hi

namespace Feet
open SmoothManifolds.ModelData
open AttachTransport

variable {M : Closed.{u} d}

local instance finiteEnds : Finite (Sphere 1) := by
  let f : Sphere 1 → Bool := fun p => decide (0 < p.val 0)
  have sign (p : Sphere 1) : p.val 0 = 1 ∨ p.val 0 = -1 := by
    have h := p.property
    rw [show ‖p.val‖ = |p.val 0| by simp [PiLp.norm_eq_of_L2,Real.sqrt_sq_eq_abs],
      abs_eq (by norm_num : (0:ℝ) ≤ 1)] at h
    exact h
  apply Finite.of_injective f
  intro p q he
  apply Subtype.ext
  apply PiLp.ext
  intro j
  rw [Subsingleton.elim j 0]
  rcases sign p with hp|hp <;> rcases sign q with hq|hq <;> simp [f,hp,hq] at he ⊢ <;> linarith

/-- A smooth family of parametrized disks, including inverse germs on the rim. -/
structure DiskPath (M : Closed.{u} d) where
  map : unitInterval → Disk d → M.X
  emb : ∀ t, IsEmbedding (map t)
  smooth : ∀ t z, matchesAt (ambient Subtype.val) (charts M.smooth) (map t) z
  joint : ∀ n (s : Set (Euclidean n)) (p : s → unitInterval × Disk d) x,
    ambient (fun z => (z.1.val,z.2.val)) s p x →
    charts M.smooth s (fun y => map (p y).1 (p y).2) x

open Classical in
def replace (a : Framing M 1 d) (i : Sphere 1) (b : DiskPath M)
    (t : unitInterval) (p : Wall 1 d) : M.X :=
  if p.1 = i then b.map t p.2 else a.a p

lemma fixedSide (a : Framing M 1 d) (i : Sphere 1) (b : DiskPath M)
    (t : unitInterval) (p : Wall 1 d) (h : p.1 ≠ i) :
    replace a i b t p = a.a p := by simp [replace,h]

lemma movingSide (a : Framing M 1 d) (i : Sphere 1) (b : DiskPath M)
    (t : unitInterval) (p : Wall 1 d) (h : p.1 = i) :
    replace a i b t p = b.map t p.2 := by simp [replace,h]

lemma locally {X : Type*} [TopologicalSpace X] {p : X → Sphere 1} {x : X}
    (h : ContinuousAt p x) : ∀ᶠ y in 𝓝 x, p y = p x :=
  h.preimage_mem_nhds ((isOpen_discrete {p x}).mem_nhds (mem_singleton _))

lemma emb (a : Framing M 1 d) (i : Sphere 1) (b : DiskPath M)
    (t : unitInterval) (apart : ∀ p : Wall 1 d, p.1 ≠ i → ∀ z, a.a p ≠ b.map t z) :
    IsEmbedding (replace a i b t) := by
  let : T2Space M.X := M.smooth.topologicalManifold.hausdorff
  let : CompactSpace (Disk d) := Surgery.Radial.ballCompact
  have hc : Continuous (replace a i b t) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have h := locally (continuous_fst.continuousAt (x := p))
    by_cases hp : p.1 = i
    · apply ((b.emb t).continuous.comp continuous_snd).continuousAt.congr
      exact h.mono fun y hy => (movingSide a i b t y (hy.trans hp)).symm
    · apply a.emb.continuous.continuousAt.congr
      exact h.mono fun y hy => (fixedSide a i b t y (fun hh => hp (hy.symm.trans hh))).symm
  apply (hc.isClosedEmbedding _).isEmbedding
  intro p q he
  by_cases hp : p.1 = i
  · rw [movingSide _ _ _ _ _ hp] at he
    by_cases hq : q.1 = i
    · rw [movingSide _ _ _ _ _ hq] at he
      exact Prod.ext (hp.trans hq.symm) ((b.emb t).injective he)
    rw [fixedSide _ _ _ _ _ hq] at he
    exact (apart q hq _ he.symm).elim
  rw [fixedSide _ _ _ _ _ hp] at he
  by_cases hq : q.1 = i
  · rw [movingSide _ _ _ _ _ hq] at he
    exact (apart p hp _ he).elim
  rw [fixedSide _ _ _ _ _ hq] at he
  exact a.emb.injective he

lemma firstLocal {n : ℕ} {s : Set (Euclidean n)} {p : s → Wall 1 d} {x : s}
    (h : wallPlots 1 d s p x) : ∀ᶠ y in 𝓝 x, (p y).1 = (p x).1 := by
  obtain ⟨U,ho,hx,G,hG,e⟩ := h
  apply locally
  apply IsEmbedding.subtypeVal.continuousAt_iff.mpr
  exact ((hG.fst.continuousOn.continuousAt (ho.mem_nhds hx)).comp
    continuous_subtype_val.continuousAt).congr (e.mono fun y hy => congrArg Prod.fst hy)

lemma plots (a : Framing M 1 d) (i : Sphere 1) (b : DiskPath M)
    (t : unitInterval) (he : IsEmbedding (replace a i b t)) :
    ∀ z, matchesAt (wallPlots 1 d) (charts M.smooth) (replace a i b t) z := by
  intro z n s p x _
  constructor
  · intro hp
    have h := firstLocal hp
    by_cases hx : (p x).1 = i
    · apply CollarComparison.charts_congr
        ((b.smooth t _ n s (Prod.snd ∘ p) x rfl).mp ?_)
      · exact h.mono fun y hy => (movingSide a i b t (p y) (hy.trans hx)).symm
      obtain ⟨U,ho,hu,G,hG,e⟩ := hp
      exact ⟨U,ho,hu,Prod.snd ∘ G,hG.snd,e.mono fun y hy => congrArg Prod.snd hy⟩
    · exact CollarComparison.charts_congr ((a.smooth _ n s p x rfl).mp hp)
        (h.mono fun y hy => (fixedSide a i b t (p y) (fun hh => hx (hy.symm.trans hh))).symm)
  · intro hp
    have cp : ContinuousAt p x := he.continuousAt_iff.mpr hp.1
    have h := locally cp.fst
    by_cases hx : (p x).1 = i
    · have hb : charts M.smooth s (b.map t ∘ (Prod.snd ∘ p)) x :=
        CollarComparison.charts_congr hp (h.mono fun y hy =>
          movingSide a i b t (p y) (hy.trans hx))
      obtain ⟨U,ho,hu,G,hG,e⟩ := (b.smooth t _ n s (Prod.snd ∘ p) x rfl).mpr hb
      refine ⟨U,ho,hu,fun y => (i.val,G y),contDiffOn_const.prodMk hG,?_⟩
      filter_upwards [h,e] with y hy ey
      exact Prod.ext (congrArg Subtype.val (hy.trans hx).symm) ey
    · exact (a.smooth _ n s p x rfl).mpr (CollarComparison.charts_congr hp
        (h.mono fun y hy => fixedSide a i b t (p y) (fun hh => hx (hy.symm.trans hh))))

theorem combine (a : Framing M 1 d) (i : Sphere 1) (b : DiskPath M)
    (apart : ∀ t (p : Wall 1 d), p.1 ≠ i → ∀ z, a.a p ≠ b.map t z) :
    ∃ c : unitInterval → Framing M 1 d, Isotopy c ∧ ∀ t, (c t).a = replace a i b t := by
  let c : unitInterval → Framing M 1 d := fun t =>
    ⟨a.dim,replace a i b t,emb a i b t (apart t),plots a i b t (emb a i b t (apart t))⟩
  refine ⟨c,?_,fun _ => rfl⟩
  rintro n s p x ⟨U,ho,hx,G,hG,e⟩
  have hp : wallPlots 1 d s (Prod.snd ∘ p) x :=
    ⟨U,ho,hx,Prod.snd ∘ G,hG.snd,e.mono fun y hy => congrArg Prod.snd hy⟩
  have h := firstLocal hp
  by_cases hi : (p x).2.1 = i
  · have hb := b.joint n s (fun y => ((p y).1,(p y).2.2)) x
      ⟨U,ho,hx,fun y => ((G y).1,(G y).2.2),hG.fst.prodMk hG.snd.snd,
        e.mono fun y hy => congrArg (fun q => (q.1,q.2.2)) hy⟩
    exact CollarComparison.charts_congr hb (h.mono fun y hy =>
      (movingSide a i b (p y).1 (p y).2 (hy.trans hi)).symm)
  · exact CollarComparison.charts_congr ((a.smooth _ n s _ x rfl).mp hp)
      (h.mono fun y hy => (fixedSide a i b (p y).1 (p y).2 (fun h' => hi (hy.symm.trans h'))).symm)

variable {W Y : Body.{u} (d+1)} {P : Face W L} {Q : Face Y M}
  {z : Framing L 0 (d+1)}

/-- A family of parametrizations on the unit sphere with a local smooth
recovery formula for the full disk in each time slice. -/
structure Family (d : ℕ) where
  w : ℝ × V d → V (d+1)
  sm : ContDiff ℝ ∞ w
  unit : ∀ t : unitInterval, ∀ x : Disk d, ‖w (t.val,x.val)‖ = 1
  inverse : ∀ t : unitInterval, ∃ (U : Set (V (d+1))) (g : V (d+1) → V d),
    IsOpen U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ x : Disk d, w (t.val,x.val) ∈ U ∧ g (w (t.val,x.val)) = x.val

def Family.sphere (D : Family d) (t : unitInterval) (x : Disk d) : Wall (d+1) 0 :=
  (⟨D.w (t.val,x.val),D.unit t x⟩,⟨0,by simp⟩)

def Family.path (D : Family d) (Z : Step P Q z) : DiskPath M where
  map t := Z.endMap.insert ∘ D.sphere t
  emb t := by
    let : CompactSpace (Disk d) := Surgery.Radial.ballCompact
    apply Z.endMap.inserted.comp
    have hc : Continuous (D.sphere t) := by
      have h := D.sm.continuous
      unfold sphere
      fun_prop
    apply (hc.isClosedEmbedding _).isEmbedding
    intro x y h
    obtain ⟨_,g,_,_,he⟩ := D.inverse t
    exact Subtype.ext (((he x).2.symm.trans
      (congrArg (fun p : Wall (d+1) 0 => g p.1.val) h)).trans (he y).2)
  smooth t p := by
    intro n s f x _
    refine Iff.trans ?_ (Z.endMap.insertSmooth _ n s (D.sphere t ∘ f) x rfl)
    constructor
    · intro h
      let A := fun v : V d => (D.w (t.val,v),(0:V 0))
      have hA : ContDiff ℝ ∞ A :=
        (D.sm.comp (contDiff_const.prodMk contDiff_id)).prodMk contDiff_const
      exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) hA.contDiffOn
    · rintro ⟨U,ho,hx,F,hF,e⟩
      obtain ⟨V,h,hv,hs,he⟩ := D.inverse t
      have h₁ : ambient (fun y : Disk d => D.w (t.val,y.val)) s f x :=
        ⟨U,ho,hx,Prod.fst ∘ F,hF.fst,e.mono fun y hy => congrArg Prod.fst hy⟩
      obtain ⟨B,hB,hx',l,hl,el⟩ := Surgery.Radial.ambient_comp h₁ hv (he (f x)).1 hs
      exact ⟨B,hB,hx',l,hl,el.mono fun y hy => hy.trans (he (f y)).2⟩
  joint n s p x h := by
    apply (Z.endMap.insertSmooth _ n s (fun y => D.sphere (p y).1 (p y).2) x rfl).mp
    have hA : ContDiff ℝ ∞ (fun v => (D.w v,(0:V 0))) := D.sm.prodMk contDiff_const
    exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) hA.contDiffOn

theorem move (D : Family d) (Z : Step P Q z) (a : Framing M 1 d) (i : Sphere 1)
    (hother : ∀ p : Wall 1 d, p.1 ≠ i → Q.map (a.a p) ∈ range Z.glue.old)
    (hstart : ∀ x, Z.endMap.insert (D.sphere 0 x) = a.a (i,x)) :
    ∃ c : unitInterval → Framing M 1 d, Isotopy c ∧ (c 0).a = a.a ∧
      (∀ t x, (c t).a (i,x) = Z.endMap.insert (D.sphere t x)) ∧
      ∀ t (p : Wall 1 d), p.1 ≠ i → (c t).a p = a.a p := by
  have apart (t : unitInterval) (p : Wall 1 d) (hp : p.1 ≠ i) (x : Disk d) :
      a.a p ≠ (D.path Z).map t x := by
    intro he
    obtain ⟨q,hq⟩ := hother p hp
    change a.a p = Z.endMap.insert (D.sphere t x) at he
    rw [he,Z.newEnd] at hq
    obtain ⟨w,_⟩ := (Z.glue.meet _ _).mp hq
    have h := w.1.property
    rw [Subsingleton.elim w.1.val 0,norm_zero] at h
    exact zero_ne_one h
  obtain ⟨c,hc,ec⟩ := combine a i (D.path Z) apart
  refine ⟨c,hc,?_,?_,?_⟩
  · funext p
    rw [ec]
    by_cases hp : p.1 = i
    · rw [movingSide _ _ _ _ _ hp]
      exact (hstart p.2).trans (congrArg a.a (Prod.ext hp.symm rfl))
    exact fixedSide _ _ _ _ _ hp
  · intro t x
    rw [ec]
    exact movingSide _ _ _ _ _ rfl
  · intro t p hp
    rw [ec]
    exact fixedSide _ _ _ _ _ hp

lemma small {r : ℝ} (hr : 0 < r) (x : Disk d) : ‖r • x.val‖ ≤ r := by
  rw [norm_smul,Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le x.property

/-- Transfer local inverses from the chart plane to the sphere. -/
def inChart {F : V (d+1) → V d × ℝ} {G : V d × ℝ → V (d+1)}
    (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (hfg : Function.RightInverse G F)
    {b r : ℝ} (hr : 0 < r) (B : ℝ × V d → V d) (hs : ContDiff ℝ ∞ B)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ x : V d, ‖x‖ ≤ r → ‖G (B (t,x),b)‖ = 1)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, ∃ (U : Set (V d)) (g : V d → V d),
      IsOpen U ∧ ContDiffOn ℝ ∞ g U ∧ ∀ x : V d, ‖x‖ ≤ r →
        B (t,x) ∈ U ∧ g (B (t,x)) = x) : Family d where
  w p := G (B (p.1,r • p.2),b)
  sm := by fun_prop
  unit t x := hu t.val t.property _ (small hr x)
  inverse t := by
    obtain ⟨U,g,ho,hg',he⟩ := hi _ t.property
    let f := fun v => (F v).1
    have cf : ContDiff ℝ ∞ f := hf.fst
    refine ⟨f ⁻¹' U,fun y => r⁻¹ • g (f y),ho.preimage cf.continuous,?_,?_⟩
    · exact (contDiffOn_const (c := r⁻¹)).smul (hg'.comp cf.contDiffOn (fun _ h => h))
    · intro x
      obtain ⟨hm,hx⟩ := he _ (small hr x)
      simp only [mem_preimage,f,hfg _,hx,inv_smul_smul₀ hr.ne',hm,and_self]

lemma planeInverse (B : ℝ × V d → V d) (r t : ℝ)
    (j : OpenPartialHomeomorph (ℝ × V d) (ℝ × V d))
    (hj : ∀ x ∈ Metric.closedBall (0:V d) r, (t,x) ∈ j.source)
    (eq : (j : ℝ × V d → ℝ × V d) = fun p => (p.1,B p))
    (hs : ContDiffOn ℝ ∞ j.symm j.target) :
    ∃ (U : Set (V d)) (g : V d → V d), IsOpen U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ x : V d, ‖x‖ ≤ r → B (t,x) ∈ U ∧ g (B (t,x)) = x := by
  let f := fun y : V d => (t,y)
  have cf : ContDiff ℝ ∞ f := contDiff_const.prodMk contDiff_id
  refine ⟨f ⁻¹' j.target,fun y => (j.symm (f y)).2,j.open_target.preimage cf.continuous,
    (hs.comp cf.contDiffOn (fun _ h => h)).snd,?_⟩
  intro x hx
  have h := hj x (by rwa [Metric.mem_closedBall,dist_zero_right])
  have e : f (B (t,x)) = j (t,x) := by rw [eq]
  simp only [mem_preimage,e,j.left_inv h]
  exact ⟨j.map_source h,trivial⟩

def mix (T : V d ≃L[ℝ] V d) (R : V d ≃ₗᵢ[ℝ] V d) (p : ℝ × V d) :=
  (1-p.1) • T p.2 + p.1 • R p.2

lemma mixInverse (T : V d ≃L[ℝ] V d) (R : V d ≃ₗᵢ[ℝ] V d)
    (h : ∀ x, 0 ≤ inner ℝ (T x) (R x)) (r t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ (U : Set (V d)) (g : V d → V d), IsOpen U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ x : V d, ‖x‖ ≤ r → mix T R (t,x) ∈ U ∧ g (mix T R (t,x)) = x := by
  let m : V d →ₗ[ℝ] V d := (1-t) • T.toLinearEquiv.toLinearMap + t • R.toLinearEquiv.toLinearMap
  have hin : Function.Injective m := interpolate_inj T R h ht
  let e := (LinearEquiv.ofBijective m
    ⟨hin, (LinearMap.injective_iff_surjective (f := m)).mp hin⟩).toContinuousLinearEquiv
  exact ⟨univ,e.symm,isOpen_univ,e.symm.contDiff.contDiffOn,fun x _ =>
    ⟨mem_univ _,e.symm_apply_apply x⟩⟩

lemma mixBound (T : V d ≃L[ℝ] V d) (R : V d ≃ₗᵢ[ℝ] V d)
    {t w : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {x : V d} (hx : ‖x‖^2 ≤ w) (hy : ‖T x‖^2 ≤ w) :
    ‖mix T R (t,x)‖^2 ≤ w := by
  have h : mix T R (t,x) ∈ Metric.closedBall 0 (Real.sqrt w) :=
    convex_closedBall (0 : V d) (Real.sqrt w)
      (show T x ∈ Metric.closedBall 0 (Real.sqrt w) by
        rw [Metric.mem_closedBall,dist_zero_right]; exact Real.le_sqrt_of_sq_le hy)
      (show R x ∈ Metric.closedBall 0 (Real.sqrt w) by
        rw [Metric.mem_closedBall,dist_zero_right,R.norm_map]; exact Real.le_sqrt_of_sq_le hx)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [Metric.mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _)
    ((sq_nonneg _).trans hx)] at h
  exact h

/-- A finite sequence of isotopies, with intermediate full parametrizations. -/
inductive Chain : Framing M 1 d → Framing M 1 d → Prop
  | path {a b : Framing M 1 d} (u : unitInterval → Framing M 1 d)
      (hu : Isotopy u) (start : (u 0).a = a.a) (finish : (u 1).a = b.a) : Chain a b
  | trans {a b c : Framing M 1 d} : Chain a b → Chain b c → Chain a c

/-- The chosen end is a round disk in the very coordinates which
identify the fresh ball with the cap. The root end keeps its parametrization
up to a concentric restriction. -/
def Normal (Z : Step P Q z) (a a' : Framing M 1 d) (i : Sphere 1)
    (φ : ℝ → ℝ) (A b e : ℝ) : Prop :=
  ∃ (F : V (d+1) → V d × ℝ) (G : V d × ℝ → V (d+1)) (r : ℝ)
    (R : V d ≃ₗᵢ[ℝ] V d),
    ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧ Function.LeftInverse G F ∧
    Function.RightInverse G F ∧
    (∀ x, (Cap.level φ A b (F x) ≤ 0 ↔ ‖x‖ ≤ 1) ∧
      (Cap.level φ A b (F x) = 0 ↔ ‖x‖ = 1)) ∧
    0 < r ∧ r ≤ 1 ∧ r^2 < A-b-e ∧
    (∀ x : Disk d, ∃ h : ‖G (r • R x.val,b)‖ = 1,
      a'.a (i,x) = Z.endMap.insert (⟨G (r • R x.val,b),h⟩,⟨0,by simp⟩)) ∧
    ∀ p : Wall 1 d, p.1 ≠ i → ∃ y : Disk d,
      y.val = r • p.2.val ∧ a'.a p = a.a (p.1,y)

set_option maxHeartbeats 800000 in
theorem normalize (Z : Step P Q z) (a : Framing M 1 d) (i : Sphere 1)
    (hi : ∀ x : Disk d, Q.map (a.a (i,x)) ∈ range Z.glue.block)
    (ho : ∀ p : Wall 1 d, p.1 ≠ i → Q.map (a.a p) ∈ range Z.glue.old)
    {φ : ℝ → ℝ} {A b c e : ℝ} (H : Cap.Data φ A b c e) :
    ∃ a', Chain a a' ∧ Normal Z a a' i φ A b e := by
  obtain ⟨F,G,s,B,T,hF,hG,hl,hr,hlev,hs,hs',hB,hstart,hend,ht⟩ :=
    Cap.footChart Z a i hi H
  have hw : 0 < A-b-e := by linarith [H.pos,H.low,H.high]
  obtain ⟨r,hp,hu⟩ := exists_between (lt_min hs (Real.sqrt_pos.mpr hw))
  obtain ⟨hrs,hδ⟩ := lt_min_iff.mp hu
  have hr2 := (Real.lt_sqrt hp.le).mp hδ
  have hr1 := hrs.le.trans hs'
  obtain ⟨u,hU,h₀,hsh⟩ := Surgery.shrinkAttachment a r hp hr1
  have hu1 (p : Wall 1 d) : ∃ y : Disk d, y.val = r • p.2.val ∧
      (u 1).a p = a.a (p.1,y) := by simpa using hsh 1 p
  have other (p : Wall 1 d) (h : p.1 ≠ i) :
      Q.map ((u 1).a p) ∈ range Z.glue.old := by
    obtain ⟨y,_,hy⟩ := hu1 p
    rw [hy]; exact ho (p.1,y) h
  let D := inChart hF hG hr (b := b) hp B hB
    (fun t h x hx => ((ht t h).1 x (hx.trans hrs.le)).2)
    (fun t h => by
      obtain ⟨j,hj,eq,sm⟩ := (ht t h).2
      exact planeInverse B r t j
        (fun x hx => hj x (Metric.closedBall_subset_closedBall hrs.le hx)) eq sm)
  have start (x : Disk d) : Z.endMap.insert (D.sphere 0 x) = (u 1).a (i,x) := by
    obtain ⟨y,hy,ey⟩ := hu1 (i,x)
    have hys : ‖y.val‖ ≤ s := by rw [hy]; exact (small hp x).trans hrs.le
    obtain ⟨h,he⟩ := hstart y hys
    rw [ey,← he]
    exact congrArg Z.endMap.insert (Prod.ext (Subtype.ext
      (congrArg (fun v => G (B (0,v),b)) hy.symm)) rfl)
  obtain ⟨v,hv,ev,ev',fixv⟩ := move D Z (u 1) i other start
  obtain ⟨R,hR⟩ := frame T
  have hm : ContDiff ℝ ∞ (mix T R) := by unfold mix; fun_prop
  let E := inChart hF hG hr (b := b) hp (mix T R) hm
    (fun t h x hx => by
      have htx := ((ht 1 ⟨zero_le_one,le_rfl⟩).1 x (hx.trans hrs.le)).1
      rw [hend] at htx
      have hball := mixBound T R h ((pow_le_pow_left₀ (norm_nonneg _) hx 2).trans hr2.le) htx.le
      apply (hlev _).2.mp
      rw [hr]
      exact H.flat _ hball)
    (fun t h => mixInverse T R hR r t h)
  have start' (x : Disk d) : Z.endMap.insert (E.sphere 0 x) = (v 1).a (i,x) := by
    rw [ev']
    apply congrArg Z.endMap.insert
    refine Prod.ext (Subtype.ext ?_) rfl
    change G (mix T R (0,r • x.val),b) = G (B (1,r • x.val),b)
    simp [mix,hend]
  obtain ⟨w,hw',ew,ew',fixw⟩ := move E Z (v 1) i
    (fun p h => by rw [fixv _ _ h]; exact other p h) start'
  refine ⟨w 1,Chain.trans (.path u hU (by rw [h₀]) rfl)
    (.trans (.path v hv ev rfl) (.path w hw' ew rfl)),
    F,G,r,R,hF,hG,hl,hr,hlev,hp,hr1,hr2,?_,?_⟩
  · intro x
    have he : E.w (1,x.val) = G (r • R x.val,b) := by
      change G (mix T R (1,r • x.val),b) = _
      simp [mix]
    refine ⟨he ▸ E.unit 1 x,?_⟩
    rw [ew']
    exact congrArg Z.endMap.insert (Prod.ext (Subtype.ext he) rfl)
  · intro p h
    rw [fixw _ _ h,fixv _ _ h]
    exact hu1 p

def trivialChange : Change 1 d where
  block := Homeomorph.refl _
  foot := Homeomorph.refl _
  blockSmooth := by intro _ _ _ _ _ _; rfl
  footSmooth := by intro _ _ _ _ _ _; rfl
  onWall := fun _ => rfl
  onFree := fun _ => Iff.rfl

variable {I : Closed.{u} d} {D : Cobordism I M} {E : Cobordism I N}

/-- Extend a single move with compact support in any open neighborhood
of its track. Relabel only the old summand, keeping the actual rounded
target, the block, and the whole area outside the outgoing collar. -/
theorem transportPath (cd : Collared D) {a b : Framing M 1 d}
    (T : Step D.outgoing E.outgoing a)
    (v : unitInterval → Framing M 1 d) (hv : Isotopy v)
    (h₀ : (v 0).a = a.a) (h₁ : (v 1).a = b.a)
    (U : Set M.X) (ho : IsOpen U) (hu : ∀ t p, (v t).a p ∈ U) :
    ∃ (S : Step D.outgoing E.outgoing b)
      (H : unitInterval × M.X → M.X) (K : Set M.X),
      IsAmbientIsotopy M.smooth H ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ t x, x ∉ K → H (t,x) = x) ∧ (∀ t p, H (t,a.a p) = (v t).a p) ∧
      S.glue.block = T.glue.block ∧ EqOn S.glue.old T.glue.old (range cd.right.j)ᶜ := by
  let : CompactSpace D.W.X := D.compact
  obtain ⟨H,K,hH,hK,hsub,hfix,hmove⟩ := Surgery.extendAttachment v hv U ho hu
  rw [h₀] at hmove
  obtain ⟨F,χ,r,δ,hχ,hδ,_,hr,h1,h0,hj,hout,_⟩ :=
    Surgery.CollarLift.lift cd hH
  obtain ⟨e,he,hp⟩ := Surgery.CollarLift.lift_homeo cd.right.product hH hχ F hj
    (Surgery.CollarLift.off_collar cd hH hr h0 hj hout)
  obtain ⟨g,hg,hg'⟩ := Surgery.CollarLift.endMap hH
  have marked (x) : e (D.outgoing.map x) = D.outgoing.map (g x) := by
    have h := hj x ⟨0,le_rfl,cd.right.pos⟩
    rw [cd.right.base,show χ (0:ℝ) = 1 from h1 0 hδ.le,cd.right.base] at h
    rw [he,hg]; exact h
  have foot (p) : g (a.a p) = b.a (trivialChange.foot p) := by
    rw [hg,hmove,h₁]; rfl
  obtain ⟨S,hs,hs'⟩ := Surgery.Remark.step trivialChange g foot hg' e hp
    (Surgery.CollarLift.smooth_equiv hp).2 marked T
  refine ⟨S,H,K,hH,hK,hsub,hfix,hmove,hs',?_⟩
  intro x hx
  have ex : e x = x := by rw [he]; exact hout x hx
  have ex' : e.symm x = x := e.symm_apply_eq.mpr ex.symm
  rw [hs,Function.comp_apply,ex']

theorem Chain.transport (cd : Collared D) {a b : Framing M 1 d}
    (h : Chain a b) (T : Step D.outgoing E.outgoing a) :
    ∃ S : Step D.outgoing E.outgoing b, S.glue.block = T.glue.block ∧
      EqOn S.glue.old T.glue.old (range cd.right.j)ᶜ := by
  induction h with
  | path v hv h₀ h₁ =>
    obtain ⟨S,_,_,_,_,_,_,_,hb,he⟩ := transportPath cd T v hv h₀ h₁ univ
      isOpen_univ (fun _ _ => mem_univ _)
    exact ⟨S,hb,he⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨S,hs,h⟩ := ih₁ T
    obtain ⟨R,hr,k⟩ := ih₂ S
    exact ⟨R,hr.trans hs,k.trans h⟩

variable {C : Cobordism I L}

/-- Pull a neighborhood of the incoming end of the intermediate cobordism
back to a uniform strip of the original collar. -/
lemma incomingStrip (c : Collared C) (Z : Step C.outgoing D.outgoing z)
    (hz : Z.glue.old ∘ C.incoming.map = D.incoming.map)
    {U : Set D.W.X} (ho : IsOpen U) (hu : range D.incoming.map ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
      Z.glue.old (c.left.j (x,s)) ∈ U := by
  let : CompactSpace I.X := I.closed.1
  have hsub : range C.incoming.map ⊆ Z.glue.old ⁻¹' U := by
    rintro _ ⟨x,rfl⟩
    exact hu ⟨x,(congrFun hz x).symm⟩
  obtain ⟨b,hb,h⟩ := DCollar.shorten (X := I.toBody) c.left
    (ho.preimage Z.glue.oldEmb.continuous) hsub
  obtain ⟨K,_,hK,hj⟩ := h b hb le_rfl
  refine ⟨K.width,K.pos,fun x s hs => ?_⟩
  obtain ⟨t,ht,eq⟩ := hj (x,⟨s.val,s.property.1,hs⟩)
  rw [show t = s from Subtype.ext ht] at eq
  exact hK ⟨_,eq⟩

/-- Normalize the selected tube in the given cobordism. The handle map
is unchanged on its entire domain, including the rounded zone. -/
theorem normalizedStep (c : Collared C) (Z : Step C.outgoing D.outgoing z)
    {a : Framing M 1 d} (T : Step D.outgoing E.outgoing a)
    (hz : Z.glue.old ∘ C.incoming.map = D.incoming.map)
    (ht : T.glue.old ∘ D.incoming.map = E.incoming.map)
    (i : Sphere 1) (hi : ∀ x : Disk d, D.outgoing.map (a.a (i,x)) ∈ range Z.glue.block)
    (ho : ∀ p : Wall 1 d, p.1 ≠ i → D.outgoing.map (a.a p) ∈ range Z.glue.old)
    {φ : ℝ → ℝ} {A b u e : ℝ} (H : Cap.Data φ A b u e) :
    ∃ (a' : Framing M 1 d) (S : Step D.outgoing E.outgoing a'),
      Normal Z a a' i φ A b e ∧ S.glue.block = T.glue.block ∧
      S.glue.old ∘ D.incoming.map = E.incoming.map ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
        S.glue.old (Z.glue.old (c.left.j (x,s))) =
          T.glue.old (Z.glue.old (c.left.j (x,s))) := by
  obtain ⟨l,r,_,_,hd⟩ := DCollar.disjoint D.incoming D.outgoing D.separate
  let cd : Collared D := ⟨l,r⟩
  obtain ⟨a',hh,hn⟩ := normalize Z a i hi ho H
  obtain ⟨S,hb,hfix⟩ := hh.transport cd T
  have sub : range D.incoming.map ⊆ range l.j := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,⟨0,le_rfl,l.pos⟩),l.base x⟩
  obtain ⟨ε,he,hε⟩ := incomingStrip c Z hz l.product.1.isOpen_range sub
  refine ⟨a',S,hn,hb,?_,ε,he,fun x s hs => hfix (disjoint_left.mp hd (hε x s hs))⟩
  rw [← ht]
  funext x
  apply hfix
  exact disjoint_left.mp hd ⟨(x,⟨0,le_rfl,l.pos⟩),l.base x⟩

theorem Normal.marking {a a' : Framing M 1 d} {i : Sphere 1} {Z : Step P Q z}
    {φ : ℝ → ℝ} {A b u e : ℝ} (H : Cap.Data φ A b u e)
    (hn : Normal Z a a' i φ A b e) :
    ∃ (J : Cap.Region d φ A b → Y.X) (r : ℝ) (R : V d ≃ₗᵢ[ℝ] V d),
      IsEmbedding J ∧ range J = range Z.glue.block ∧
      (∀ x, matchesAt (ambient Subtype.val) (charts Y.smooth) J x) ∧
      0 < r ∧ r ≤ 1 ∧ r^2 < A-b-e ∧
      (∀ x : Disk d, ∃ p : Cap.Region d φ A b,
        p.val = (r • R x.val,b) ∧ Q.map (a'.a (i,x)) = J p) ∧
      ∀ p : Wall 1 d, p.1 ≠ i → ∃ y : Disk d,
        y.val = r • p.2.val ∧ a'.a p = a.a (p.1,y) := by
  obtain ⟨F,G,r,R,hF,hG,hl,hr,hlev,hp,hle,hsmall,hfoot,hother⟩ := hn
  obtain ⟨J,K,hj,eq,js,_,_,eb,hk⟩ := Cap.realizeWith Z H F G hF hG hl hr hlev
  refine ⟨J,r,R,hj,eq,js,hp,hle,hsmall,?_,hother⟩
  intro x
  have h : ‖r • R x.val‖ ≤ r := by
    rw [norm_smul,Real.norm_of_nonneg hp.le,R.norm_map]
    exact mul_le_of_le_one_right hp.le x.property
  let y : Cap.Flat d A b e :=
    ⟨r • R x.val,(pow_le_pow_left₀ (norm_nonneg _) h 2).trans hsmall.le⟩
  obtain ⟨hy,he⟩ := hfoot x
  refine ⟨Cap.base H y,rfl,?_⟩
  rw [← eb]
  exact congrArg Q.map (he.trans (hk y hy).symm)

/-- Recover the opposite attaching map in the original outgoing level.
It is defined on the entire disk before the concentric restriction. -/
theorem rootDisk (Z : Step P Q z) (a : Framing M 1 d) (j : Sphere 1)
    (ho : ∀ x : Disk d, Q.map (a.a (j,x)) ∈ range Z.glue.old) :
    ∃ f : Disk d → L.X, IsEmbedding f ∧
      (∀ x, matchesAt (ambient Subtype.val) (charts L.smooth) f x) ∧
      ∀ x, Q.map (a.a (j,x)) = Z.glue.old (P.map (f x)) := by
  have kept (x : Disk d) : ∃ y : complement z, Z.endMap.keep y = a.a (j,x) := by
    obtain ⟨p,hp⟩ := Z.endMap.quotientMap.surjective (a.a (j,x))
    cases p with
    | inl y => exact ⟨y,hp⟩
    | inr y =>
      change Z.endMap.insert y = _ at hp
      obtain ⟨q,hq⟩ := ho x
      rw [← hp,Z.newEnd] at hq
      obtain ⟨w,_⟩ := (Z.glue.meet _ _).mp hq
      have h := w.1.property
      rw [Subsingleton.elim w.1.val 0,norm_zero] at h
      exact (zero_ne_one h).elim
  choose g hg using kept
  let k := fun x : Disk d => (j,x)
  have ek : IsEmbedding k := IsEmbedding.of_comp (by unfold k; fun_prop)
    continuous_snd IsEmbedding.id
  have eg : IsEmbedding g := by
    apply Z.endMap.kept.of_comp_iff.mp
    rw [show Z.endMap.keep ∘ g = a.a ∘ k from funext hg]
    exact a.emb.comp ek
  refine ⟨Subtype.val ∘ g,IsEmbedding.subtypeVal.comp eg,?_,fun x => ?_⟩
  · intro y n s p x _
    have h := (Z.endMap.keepSmooth _ n s (g ∘ p) x rfl).symm
    rw [← Function.comp_assoc,show Z.endMap.keep ∘ g = a.a ∘ k from funext hg,
      Function.comp_assoc,← a.smooth _ n s (k ∘ p) x rfl] at h
    refine Iff.trans ?_ h
    constructor
    · rintro ⟨U,hU,hx,G,hG,e⟩
      exact ⟨U,hU,hx,fun z => (j.val,G z),contDiffOn_const.prodMk hG,
        e.mono fun _ h => congrArg (Prod.mk j.val) h⟩
    · rintro ⟨U,hU,hx,G,hG,e⟩
      exact ⟨U,hU,hx,Prod.snd ∘ G,hG.snd,e.mono fun _ h => congrArg Prod.snd h⟩
  · rw [← hg,Z.oldEnd]; rfl

/-- The marked presentation after normalization. Both attaching equations
use the original block in the given final cobordism. -/
theorem standardForm (c : Collared C) (Z : Step C.outgoing D.outgoing z)
    {a : Framing M 1 d} (T : Step D.outgoing E.outgoing a)
    (hz : Z.glue.old ∘ C.incoming.map = D.incoming.map)
    (ht : T.glue.old ∘ D.incoming.map = E.incoming.map)
    (hends : ∃ i : Sphere 1, ∀ p, D.outgoing.map (a.a p) ∈
      (@ite (Set D.W.X) (p.1 = i) (Classical.propDecidable _)
        (range Z.glue.block) (range Z.glue.old)))
    {φ : ℝ → ℝ} {A b u e : ℝ} (H : Cap.Data φ A b u e) :
    ∃ (i : Sphere 1) (a' : Framing M 1 d) (S : Step D.outgoing E.outgoing a')
      (J : Cap.Region d φ A b → D.W.X) (r : ℝ) (R : V d ≃ₗᵢ[ℝ] V d),
      S.glue.block = T.glue.block ∧ S.glue.old ∘ D.incoming.map = E.incoming.map ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
        S.glue.old (Z.glue.old (c.left.j (x,s))) =
          T.glue.old (Z.glue.old (c.left.j (x,s)))) ∧
      IsEmbedding J ∧ range J = range Z.glue.block ∧
      (∀ x, matchesAt (ambient Subtype.val) (charts D.W.smooth) J x) ∧
      0 < r ∧ r ≤ 1 ∧ r^2 < A-b-e ∧
      (∀ x : Disk d, ∃ p : Cap.Region d φ A b, p.val = (r • R x.val,b) ∧
        D.outgoing.map (a'.a (i,x)) = J p ∧
        T.glue.block (wall (i,x)) = S.glue.old (J p)) ∧
      ∀ j : Sphere 1, j ≠ i → ∃ f : Disk d → L.X, IsEmbedding f ∧
        (∀ x, matchesAt (ambient Subtype.val) (charts L.smooth) f x) ∧
        ∀ x : Disk d, ∃ y : Disk d, y.val = r • x.val ∧
          D.outgoing.map (a'.a (j,x)) = Z.glue.old (C.outgoing.map (f y)) ∧
          T.glue.block (wall (j,x)) = S.glue.old (Z.glue.old (C.outgoing.map (f y))) := by
  classical
  obtain ⟨i,h⟩ := hends
  have hi (x : Disk d) : D.outgoing.map (a.a (i,x)) ∈ range Z.glue.block := by
    simpa using h (i,x)
  have ho (p : Wall 1 d) (hp : p.1 ≠ i) : D.outgoing.map (a.a p) ∈ range Z.glue.old := by
    simpa [hp] using h p
  obtain ⟨a',S,hn,eq,hs,he⟩ := normalizedStep c Z T hz ht i hi ho H
  obtain ⟨J,r,R,hj,hj',hjs,hr,hr',hb,hcap,hroot⟩ := Normal.marking H hn
  have wallEq (p : Wall 1 d) :
      T.glue.block (wall p) = S.glue.old (D.outgoing.map (a'.a p)) := by
    rw [← eq]
    exact ((S.glue.meet _ _).mpr ⟨p,rfl,rfl⟩).symm
  refine ⟨i,a',S,J,r,R,eq,hs,he,hj,hj',hjs,hr,hr',hb,?_,?_⟩
  · intro x
    obtain ⟨p,hp,hq⟩ := hcap x
    exact ⟨p,hp,hq,(wallEq _).trans (congrArg S.glue.old hq)⟩
  · intro j hji
    obtain ⟨f,hf,hf',ef⟩ := rootDisk Z a j (fun x => ho (j,x) hji)
    refine ⟨f,hf,hf',fun x => ?_⟩
    obtain ⟨y,hy,ey⟩ := hroot (j,x) hji
    have hq := (congrArg D.outgoing.map ey).trans (ef y)
    exact ⟨y,hy,hq,(wallEq _).trans (congrArg S.glue.old hq)⟩

end Feet

/-- Absorb the normalized cap and tube, comparing the given rounding
with the model for exactly the same attaching map. -/
theorem cancel_conditional : uniqueStepType.{u} → cancelType.{u} := by
  intro compare d hd A L M N C D E c z Z a T hz ht ends
  obtain ⟨φ,u₀,e,H⟩ := Cap.chooseProfile (show (1:ℝ)/4 < 1/2 by norm_num)
  obtain ⟨i,a',S,J,r,R,_,hs,⟨δ,hδ,hS⟩,hj,heq,hjs,hp,hr,hgap,cap,root⟩ :=
    Feet.standardForm c Z T hz ht ends H
  -- The model needs the markings on D. The extra wall equalities in
  -- standardForm record their images under the given block map in E.
  obtain ⟨B,hb,ε,hε,hB⟩ :=
    modelStep hd c Z hz H.pos H.low H.high H.smooth H.profile J hj heq hjs
      a' i R r hp hr hgap
      (fun x => by
        obtain ⟨p,hp',h,_⟩ := cap x
        exact ⟨p,hp',h⟩)
      (fun j hji => by
        obtain ⟨f,hf,hfs,h⟩ := root j hji
        refine ⟨f,hf,hfs,fun x => ?_⟩
        obtain ⟨y,hy,eq,_⟩ := h x
        exact ⟨y,hy,eq⟩)
  obtain ⟨F,g,hF,hg,hout,U,ho,hu,agree⟩ := compare hd S B hs hb
  obtain ⟨η,hη,hU⟩ := Feet.incomingStrip c Z hz ho hu
  refine ⟨F,g,hF,hg,hout,?_,fun b => carry hg b⟩
  refine ⟨min δ (min η ε),lt_min hδ (lt_min hη hε),fun x s h => ?_⟩
  obtain ⟨hδ',h'⟩ := lt_min_iff.mp h
  obtain ⟨hη',hε'⟩ := lt_min_iff.mp h'
  rw [← hS x s hδ']
  exact (agree (hU x s hη')).trans (hB x s hε')

end JointTopology.BallTube

universe v8_closure_650ef62f3d330485_u0
theorem _root_.«JointTopology».«BallTube».«cancel» : _root_.«JointTopology».«BallTube».«cancelType».{v8_closure_650ef62f3d330485_u0} :=
  @_root_.«JointTopology».«BallTube».«cancel_conditional».{v8_closure_650ef62f3d330485_u0} (@_root_.«JointTopology».«BallTube».«uniqueStep».{v8_closure_650ef62f3d330485_u0})
theorem _root_.«JointTopology».«BallTube».«height» : _root_.«JointTopology».«BallTube».«heightType» :=
  @_root_.«JointTopology».«BallTube».«height_conditional»
theorem _root_.«JointTopology».«BallTube».«shrink» : _root_.«JointTopology».«BallTube».«shrinkType».{v8_closure_650ef62f3d330485_u0} :=
  @_root_.«JointTopology».«BallTube».«shrink_conditional».{v8_closure_650ef62f3d330485_u0}
