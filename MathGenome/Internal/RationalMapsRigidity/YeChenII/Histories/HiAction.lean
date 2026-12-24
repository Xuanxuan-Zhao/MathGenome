import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiAction
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiContinuation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Uniform
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Algebra.Module.Cardinality

open Set Filter Function Metric
open scoped Topology

noncomputable section

namespace YeChenII

open HiActionSpec HiRescaledSpec RatdefsSpec LimitSpec
open CoverdefsSpec DegreeDefsSpec GermSpec
open private rescaledKernel_domain rescaledLimit_nonconstant derivative_regular_degree
  plane_holomorphic_analytic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
open private kernel_radius_bound from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiExitShift
open private exists_other_mem_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Embedding
open private biholomorphic_cover from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Uniform
open private kernelRadiusContinuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnKernel
open private degree_one_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

abbrev rescaledFiberDomain : rescaledFiberDomain_type := rescaledFiberDomain_value

abbrev affineFiberGroup : affineFiberGroup_type := affineFiberGroup_value

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}

private theorem action_history (hs : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) :
    HasRescaledHistory h := hs.elim And.left And.left

private theorem action_domain (α : ℝ)
    (hs : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    (ha : h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀) :
    let C := rescaledFiberDomain_value h α
    C ⊆ (HiRescaledSpec.RescaledHistory.kernel h) ∧ IsOpen C ∧ IsConnected C ∧ IsSimplyConnected C := by
  have hh := action_history hs
  have hb := rescaledKernel_domain hh
  have hf : DiskSpec.HolomorphicOn (HiRescaledSpec.RescaledHistory.kernel h) h.F := hh.2.2.2.2.2.2.1.1
  rcases hs with hp | hs
  · have hα := ha hp.2.1
    rw [rescaledFiberDomain_value, hp.2.1]
    have ho : IsOpen ((HiRescaledSpec.RescaledHistory.kernel h) ∩ h.F ⁻¹' DiskSpec.disk 0 α) :=
      ContinuousOn.isOpen_inter_preimage
        (fun z hz => (hf.2 z hz).continuousAt.continuousWithinAt) hf.1 isOpen_ball
    have hz : (0 : ℂ) ∈ (HiRescaledSpec.RescaledHistory.kernel h) :=
      mem_connectedComponentIn hh.2.2.2.1.2.1
    have hm : (0 : ℂ) ∈ (HiRescaledSpec.RescaledHistory.kernel h) ∩ h.F ⁻¹' DiskSpec.disk 0 α :=
      ⟨hz, by simpa [DiskSpec.disk, dist_zero_right] using hα.1⟩
    exact ⟨(connectedComponentIn_subset _ _).trans inter_subset_left, ho.connectedComponentIn,
      isConnected_connectedComponentIn_iff.mpr hm,
      positiveSourceSimplyConnected h hp α hα.1 hα.2⟩
  · have he : rescaledFiberDomain_value h α = (HiRescaledSpec.RescaledHistory.kernel h) := by
      rcases ht : h.terminal with _ | ⟨c,p,y,t,j⟩
      · exact (by simpa [ht] using hs.2 : False).elim
      · simp [rescaledFiberDomain_value, ht]
    rw [he]
    exact ⟨Subset.rfl, hb.1, hb.2, smallerSourceSimplyConnected h hs⟩

private theorem action_hyperbolic (α : ℝ)
    (hs : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    (ha : h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀) :
    IsPlaneHyperbolic (rescaledFiberDomain_value h α) := by
  let C := rescaledFiberDomain_value h α
  obtain ⟨hsub, ho, hc, hsc⟩ := action_domain α hs ha
  have hh := action_history hs
  obtain ⟨hB, l, hl, hbound⟩ := kernel_radius_bound hh.2.2.2.1
    (hh.2.2.1.choose_spec.2.2.mono fun _ hn => hn.1)
  have hproper : C ≠ univ := by
    intro he
    have heB : (HiRescaledSpec.RescaledHistory.kernel h) = univ := univ_subset_iff.mp (he ▸ hsub)
    have hz : (0 : ℂ) ∈ (HiRescaledSpec.RescaledHistory.kernel h) := by simp [heB]
    obtain ⟨g, hg⟩ := hB.2 0 hz
    have hr := (pointedDiskCover_radius (M := .plane) hg).2
    have hbnd := hbound 0 hz
    rw [show frontier (HiRescaledSpec.RescaledHistory.kernel h) = ∅ by rw [heB, frontier_univ],
      infDist_empty] at hbnd
    exact (not_le_of_gt (mul_pos hl hr)) hbnd
  refine ⟨ho, fun z hz => ?_⟩
  obtain ⟨F, G, hb, _, hG, _⟩ :=
    normalized_riemann_pair C ⟨hc.nonempty, ho, hc.isPreconnected⟩ hsc hproper z hz
  have hcover := biholomorphic_cover (f := G) (g := F)
    ⟨hb.2.1, hb.1, hb.2.2.2.1, hb.2.2.1, hb.2.2.2.2.2, hb.2.2.2.2.1⟩
  refine ⟨G, hz, ?_, hG⟩
  change IsPlaneHolomorphicCover DiskSpec.unitDisk (connectedComponentIn C z) G
  rw [hc.isPreconnected.connectedComponentIn hz]
  exact hcover

private def affineMap (p : ℝ × ℂ) (z : ℂ) : ℂ := (p.1 : ℂ) * z + p.2

private def affineInv (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1⁻¹, -(p.1 : ℂ)⁻¹ * p.2)

private theorem affine_deriv (a b z : ℂ) :
    HasDerivAt (fun w : ℂ => a * w + b) a z := by
  simpa using ((hasDerivAt_id z).const_mul a).add_const b

private theorem affine_holomorphic {C : Set ℂ} (ho : IsOpen C) (a b : ℂ) :
    DiskSpec.HolomorphicOn C (fun z => a * z + b) :=
  ⟨ho, fun z _ => (affine_deriv a b z).differentiableAt⟩

private theorem affine_injective {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    Injective (fun z : ℂ => a * z + b) :=
  fun _ _ he => mul_left_cancel₀ ha (add_right_cancel he)

private theorem affine_inverse_apply {p : ℝ × ℂ} (hp : p.1 ≠ 0) (z : ℂ) :
    affineMap (affineInv p) (affineMap p z) = z ∧
    affineMap p (affineMap (affineInv p) z) = z := by
  have hn : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hp
  simp only [affineMap, affineInv, Complex.ofReal_inv]
  constructor <;> field_simp <;> ring

private theorem affine_group_maps {C : Set ℂ} {F : ℂ → ℂ} {p : ℝ × ℂ}
    (hp : p ∈ affineFiberGroup_value C F) : MapsTo (affineMap p) C C :=
  fun _ hx => hp.2.1 ▸ mem_image_of_mem _ hx

private theorem affine_group_inv {C : Set ℂ} {F : ℂ → ℂ} {p : ℝ × ℂ}
    (hp : p ∈ affineFiberGroup_value C F) : affineInv p ∈ affineFiberGroup_value C F := by
  have hm : MapsTo (affineMap (affineInv p)) C C := by
    intro z hz
    have hpc : affineMap p '' C = C := hp.2.1
    obtain ⟨x, hx, he⟩ := show z ∈ affineMap p '' C by rwa [hpc]
    rw [← he, (affine_inverse_apply hp.1 x).1]
    exact hx
  refine ⟨inv_ne_zero hp.1, Subset.antisymm (image_subset_iff.mpr hm) ?_, ?_⟩
  · intro z hz
    exact ⟨affineMap p z, affine_group_maps hp hz, (affine_inverse_apply hp.1 z).1⟩
  · intro z hz
    exact ((hp.2.2 (hm hz)).trans (congrArg F (affine_inverse_apply hp.1 z).2)).symm

private theorem action_regular (hh : HasRescaledHistory h) :
    {z ∈ (HiRescaledSpec.RescaledHistory.kernel h) | deriv h.F z = 0}.Countable := by
  have hf : Holomorphic (M := .plane) (N := .plane) (HiRescaledSpec.RescaledHistory.kernel h) h.F :=
    hh.2.2.2.2.2.2.1.1
  have hn := rescaledLimit_nonconstant hh
  apply (Germs.discrete_critical hf hn).2.mono
  intro z hz
  exact (Germs.derivative_order () () hf hn hz.1 trivial trivial).2.mpr hz.2

private theorem affine_group_reality (hh : HasRescaledHistory h)
    {C : Set ℂ} (hsub : C ⊆ (HiRescaledSpec.RescaledHistory.kernel h)) (ho : IsOpen C) (hne : C.Nonempty)
    {a b : ℂ} (ha : a ≠ 0) (hC : (fun z : ℂ => a * z + b) '' C = C)
    (he : EqOn h.F (fun z => h.F (a * z + b)) C) :
    ∃ s : ℝ, (s : ℂ) = a ∧ (s, b) ∈ affineFiberGroup_value C h.F := by
  let T := fun z : ℂ => a * z + b
  let R := {z ∈ (HiRescaledSpec.RescaledHistory.kernel h) | deriv h.F z = 0}
  obtain ⟨w, hwC, hwR⟩ := ((action_regular hh).dense_compl ℂ).inter_open_nonempty _ ho hne
  obtain ⟨z, hz, hzw⟩ := show w ∈ T '' C by rwa [hC]
  have hw : deriv h.F w ≠ 0 := fun hd => hwR ⟨hsub hwC, hd⟩
  have hcont : Continuous T := by dsimp [T]; fun_prop
  have hf : DiskSpec.HolomorphicOn (HiRescaledSpec.RescaledHistory.kernel h) h.F := hh.2.2.2.2.2.2.1.1
  have hreg : IsOpen (C ∩ {w | deriv h.F w ≠ 0}) :=
    ((plane_holomorphic_analytic hf).deriv.continuousOn.mono hsub).isOpen_inter_preimage
      ho isOpen_compl_singleton
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (ho.inter (hreg.preimage hcont)) z
    ⟨hz, by
      change T z ∈ C ∩ {w | deriv h.F w ≠ 0}
      rw [hzw]
      exact ⟨hwC, hw⟩⟩
  have hv : DiskSpec.disk z r ⊆ C := fun _ hx => (hball hx).1
  obtain ⟨s, c, hs, hp⟩ := rescaledLocalRelation_affine hh
    (show IsRescaledLocalRelation (RescaledLag.zero h) (DiskSpec.disk z r) T from
      ⟨⟨z, r, hr, rfl⟩, hv.trans hsub,
        ⟨affine_holomorphic isOpen_ball a b, (affine_injective ha b).injOn⟩,
        fun _ hx => ⟨hsub (hball hx).2.1, (hball hx).2.2⟩,
        h.F, hh.2.2.2.2.2.2.1, he.mono hv⟩)
  have hloc : T =ᶠ[𝓝 z] fun x => (s : ℂ) * x + c :=
    (show ∀ᶠ x in 𝓝 z, x ∈ DiskSpec.disk z r from ball_mem_nhds z hr).mono hp
  have ha' : (s : ℂ) = a :=
    ((affine_deriv a b z).deriv.symm.trans
      (hloc.deriv_eq.trans (affine_deriv (s : ℂ) c z).deriv)).symm
  exact ⟨s, ha', hs, by simpa only [ha'] using hC, by simpa only [ha'] using he⟩

private theorem affine_eval_continuous : Continuous (fun q : (ℝ × ℂ) × ℂ => affineMap q.1 q.2) := by
  unfold affineMap
  fun_prop

private theorem affine_group_discrete {C : Set ℂ} {F : ℂ → ℂ}
    (hf : Holomorphic (M := .plane) (N := .plane) C F)
    (hn : ComponentwiseNonconstant C F) (hne : C.Nonempty) :
    IsDiscrete (affineFiberGroup_value C F) := by
  obtain ⟨x, hx⟩ := hne
  have ho : IsOpen C := hf.1
  obtain ⟨y, hy, hyx⟩ := exists_other_mem_open ho hx
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  have isolate (w : ℂ) (hw : w ∈ C) :
      ∃ V : Set ℂ, IsOpen V ∧ affineMap p w ∈ V ∧
        ∀ z ∈ V, z ∈ C → F z = F w → z = affineMap p w := by
    let S := {z ∈ C | F z = F w}
    have hm : affineMap p w ∈ S := ⟨affine_group_maps hp hw, (hp.2.2 hw).symm⟩
    obtain ⟨V, hV, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
      (Germs.discrete_fibers (M := .plane) (N := .plane) (F w) hf hn).1 _ hm
    have hv : affineMap p w ∈ V :=
      (show affineMap p w ∈ V ∩ S by rw [he]; simp).1
    exact ⟨V, hV, hv, fun z hz hc hF => mem_singleton_iff.mp
      (he ▸ (show z ∈ V ∩ S from ⟨hz, hc, hF⟩))⟩
  obtain ⟨V, hV, hpV, hisoV⟩ := isolate x hx
  obtain ⟨W, hW, hpW, hisoW⟩ := isolate y hy
  let U := (fun q => affineMap q x) ⁻¹' V ∩ (fun q => affineMap q y) ⁻¹' W
  have hU : IsOpen U := (hV.preimage (affine_eval_continuous.comp
    (continuous_id.prodMk continuous_const))).inter (hW.preimage
      (affine_eval_continuous.comp (continuous_id.prodMk continuous_const)))
  refine ⟨U, hU, Subset.antisymm ?_ ?_⟩
  · rintro q ⟨⟨hqV, hqW⟩, hq⟩
    have ex := hisoV _ hqV (affine_group_maps hq hx) (hq.2.2 hx).symm
    have ey := hisoW _ hqW (affine_group_maps hq hy) (hq.2.2 hy).symm
    change (q.1 : ℂ) * x + q.2 = (p.1 : ℂ) * x + p.2 at ex
    change (q.1 : ℂ) * y + q.2 = (p.1 : ℂ) * y + p.2 at ey
    have hmul : ((q.1 : ℂ) - (p.1 : ℂ)) * (y - x) = 0 := by linear_combination ey - ex
    have e : (q.1 : ℂ) = (p.1 : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hyx))
    exact mem_singleton_iff.mpr (Prod.ext (Complex.ofReal_injective e) (by simpa [e] using ex))
  · rintro q hq
    rw [mem_singleton_iff.mp hq]
    exact ⟨⟨hpV, hpW⟩, hp⟩

private theorem affine_group_radius {C : Set ℂ} {F : ℂ → ℂ}
    (hH : IsPlaneHyperbolic C) {p : ℝ × ℂ} (hp : p ∈ affineFiberGroup_value C F)
    {z : ℂ} (hz : z ∈ C) :
    0 < planeCoveringRadius C z ∧
      |p.1| = planeCoveringRadius C (affineMap p z) / planeCoveringRadius C z := by
  have hhol (q : ℝ × ℂ) : Holomorphic (M := .plane) (N := .plane) C (affineMap q) :=
    affine_holomorphic hH.1 _ _
  have hnorm (q : ℝ × ℂ) (x : ℂ) :
      derivativeNorm (M := .plane) (N := .plane) (affineMap q) x = |q.1| := by
    change ‖deriv (fun w : ℂ => (q.1 : ℂ) * w + q.2) x‖ = _
    rw [(affine_deriv (q.1 : ℂ) q.2 x).deriv, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨g, hg⟩ := hH.2 z hz
  have hr := (pointedDiskCover_radius (M := .plane) hg).2
  have he₁ := coveringRadius_comp_le (M := .plane) (N := .plane)
    hH hH (hhol p) (affine_group_maps hp) z hz
  have he₂ := coveringRadius_comp_le (M := .plane) (N := .plane)
    hH hH (hhol (affineInv p)) (affine_group_maps (affine_group_inv hp)) _
    (affine_group_maps hp hz)
  rw [hnorm] at he₁ he₂
  rw [(affine_inverse_apply hp.1 z).1] at he₂
  change |p.1⁻¹| * planeCoveringRadius C (affineMap p z) ≤ planeCoveringRadius C z at he₂
  rw [abs_inv, ← div_eq_inv_mul] at he₂
  have ha : 0 < |p.1| := abs_pos.mpr hp.1
  change |p.1| * planeCoveringRadius C z ≤ planeCoveringRadius C (affineMap p z) at he₁
  have he := he₁.antisymm (by
    have hh := (div_le_iff₀ ha).mp he₂
    simpa [mul_comm] using hh)
  exact ⟨hr, (eq_div_iff hr.ne').mpr he⟩

private theorem affine_group_limit {C : Set ℂ} {F : ℂ → ℂ}
    (ho : IsOpen C) (hf : ContinuousOn F C)
    {p : ℕ → ℝ × ℂ} {q : ℝ × ℂ} (hq : q.1 ≠ 0)
    (hp : ∀ n, p n ∈ affineFiberGroup_value C F) (ht : Tendsto p atTop (𝓝 q)) :
    q ∈ affineFiberGroup_value C F := by
  have hi : Tendsto (fun n => affineInv (p n)) atTop (𝓝 (affineInv q)) := by
    have h₁ := continuous_fst.continuousAt.tendsto.comp ht
    have h₂ := continuous_snd.continuousAt.tendsto.comp ht
    have hi₁ := h₁.inv₀ hq
    have hc : ((q.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq
    have hi₂ := ((Complex.continuous_ofReal.continuousAt.tendsto.comp h₁).inv₀ hc).neg.mul h₂
    exact hi₁.prodMk_nhds hi₂
  have eval {s : ℕ → ℝ × ℂ} {r : ℝ × ℂ} (hs : Tendsto s atTop (𝓝 r)) (z : ℂ) :
      Tendsto (fun n => affineMap (s n) z) atTop (𝓝 (affineMap r z)) :=
    affine_eval_continuous.continuousAt.tendsto.comp (hs.prodMk_nhds tendsto_const_nhds)
  have hm : MapsTo (affineMap q) C C := by
    intro z hz
    have hv := (eval hi (affineMap q z)).eventually_mem
      (ho.mem_nhds (show affineMap (affineInv q) (affineMap q z) ∈ C from
        (affine_inverse_apply hq z).1.symm ▸ hz))
    obtain ⟨n, hn⟩ := hv.exists
    have hh := affine_group_maps (hp n) hn
    rwa [(affine_inverse_apply (hp n).1 _).2] at hh
  have hmi : MapsTo (affineMap (affineInv q)) C C := by
    intro z hz
    have hv := (eval ht (affineMap (affineInv q) z)).eventually_mem
      (ho.mem_nhds (show affineMap q (affineMap (affineInv q) z) ∈ C from
        (affine_inverse_apply hq z).2.symm ▸ hz))
    obtain ⟨n, hn⟩ := hv.exists
    have hh := affine_group_maps (affine_group_inv (hp n)) hn
    rwa [(affine_inverse_apply (hp n).1 _).1] at hh
  refine ⟨hq, Subset.antisymm (image_subset_iff.mpr hm) ?_, ?_⟩
  · intro z hz
    exact ⟨_, hmi hz, (affine_inverse_apply hq z).2⟩
  · intro z hz
    have hfz := (hf.continuousAt (ho.mem_nhds (hm hz))).tendsto.comp (eval ht z)
    have he : (fun n => F (affineMap (p n) z)) =ᶠ[atTop] (fun _ : ℕ => F z) :=
      Eventually.of_forall fun n => ((hp n).2.2 hz).symm
    exact (tendsto_nhds_unique hfz (tendsto_const_nhds.congr' he.symm)).symm

private theorem affine_group_proper {C : Set ℂ} {F : ℂ → ℂ}
    (hH : IsPlaneHyperbolic C) (hf : ContinuousOn F C)
    (hd : IsDiscrete (affineFiberGroup_value C F))
    {K : Set ℂ} (hK : IsCompact K) (hKC : K ⊆ C) :
    {p ∈ affineFiberGroup_value C F | ∃ z ∈ K, affineMap p z ∈ K}.Finite := by
  let S := {p ∈ affineFiberGroup_value C F | ∃ z ∈ K, affineMap p z ∈ K}
  by_cases he : K.Nonempty
  swap
  · exact (finite_empty : (∅ : Set (ℝ × ℂ)).Finite).subset
      (fun _ hp => (he (let ⟨z, hz, _⟩ := hp.2; ⟨z, hz⟩)).elim)
  let R := planeCoveringRadius C
  have hcont := (kernelRadiusContinuous hH).mono hKC
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn he hcont
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn he hcont
  have hpos (z : ℂ) (hz : z ∈ K) : 0 < R z := by
    obtain ⟨g, hg⟩ := hH.2 z (hKC hz)
    exact (pointedDiskCover_radius (M := .plane) hg).2
  have hb {p : ℝ × ℂ} (hp : p ∈ S) :
      R x / R y ≤ |p.1| ∧ |p.1| ≤ R y / R x := by
    obtain ⟨z, hz, hpz⟩ := hp.2
    rw [(affine_group_radius hH hp.1 (hKC hz)).2]
    exact ⟨(div_le_div_of_nonneg_left (hpos x hx).le (hpos z hz) (hmax hz)).trans
        (div_le_div_of_nonneg_right (hmin hpz) (hpos z hz).le),
      (div_le_div_of_nonneg_right (hmax hpz) (hpos z hz).le).trans
        (div_le_div_of_nonneg_left (hpos y hy).le (hpos x hx) (hmin hz))⟩
  have hb' : Bornology.IsBounded S := by
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    let A := R y / R x
    have hA : 0 ≤ A := (div_pos (hpos y hy) (hpos x hx)).le
    have hMp : 0 ≤ M := (norm_nonneg x).trans (hM x hx)
    refine isBounded_iff_forall_norm_le.mpr ⟨max A (M + A * M), ?_⟩
    intro p hp
    obtain ⟨z, hz, hpz⟩ := hp.2
    have hp₂ : ‖p.2‖ ≤ M + A * M := calc
      ‖p.2‖ = ‖affineMap p z - (p.1 : ℂ) * z‖ := by simp [affineMap]
      _ ≤ ‖affineMap p z‖ + ‖(p.1 : ℂ) * z‖ := norm_sub_le _ _
      _ ≤ M + A * M := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        exacts [hM _ hpz, (hb hp).2, hM _ hz]
    change max ‖p.1‖ ‖p.2‖ ≤ _
    rw [Real.norm_eq_abs]
    exact max_le_max (hb hp).2 hp₂
  have hclosed : IsClosed S := by
    apply IsSeqClosed.isClosed
    intro p q hp ht
    have habs : Tendsto (fun n => |(p n).1|) atTop (𝓝 |q.1|) :=
      (continuous_abs.comp continuous_fst).continuousAt.tendsto.comp ht
    have hq : q.1 ≠ 0 := abs_pos.mp ((div_pos (hpos x hx) (hpos y hy)).trans_le
      (ge_of_tendsto' habs fun n => (hb (hp n)).1))
    have hqΓ := affine_group_limit hH.1 hf hq (fun n => (hp n).1) ht
    choose z hz hzp using fun n => (hp n).2
    obtain ⟨w, hw, k, hk, hzw⟩ := hK.isSeqCompact hz
    have ht' := ht.comp hk.tendsto_atTop
    have hlim : Tendsto (fun n => affineMap (p (k n)) (z (k n))) atTop
        (𝓝 (affineMap q w)) :=
      affine_eval_continuous.continuousAt.tendsto.comp (ht'.prodMk_nhds hzw)
    exact ⟨hqΓ, w, hw, hK.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun n => hzp (k n))⟩
  exact (isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hb'⟩).finite (hd.mono fun _ h => h.1)

private theorem action_nonconstant {C : Set ℂ} (hh : HasRescaledHistory h)
    (hCB : C ⊆ (HiRescaledSpec.RescaledHistory.kernel h)) (ho : IsOpen C) (hc : IsConnected C) :
    ComponentwiseNonconstant C h.F := by
  have hf : Holomorphic (M := .plane) (N := .plane) (HiRescaledSpec.RescaledHistory.kernel h) h.F := hh.2.2.2.2.2.2.1.1
  intro x hx he
  have hs := hc.isPreconnected.subset_connectedComponentIn hx (Subset.rfl : C ⊆ C)
  have hloc : h.F =ᶠ[𝓝 x] fun _ => h.F x := (show ∀ᶠ w in 𝓝 x, w ∈ C from ho.mem_nhds hx).mono fun _ hz => he (hs hz)
  have heq := (plane_holomorphic_analytic hf).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (rescaledKernel_domain hh).2.isPreconnected (hCB hx) hloc
  exact rescaledLimit_nonconstant hh x (hCB hx) (heq.mono (connectedComponentIn_subset _ _))

theorem rescaledFiberGroup_geometry : rescaledFiberGroup_geometry_type := by
  intro d f u h α hs ha
  let C := rescaledFiberDomain_value h α
  let Γ := affineFiberGroup_value C h.F
  change _ ∧ ((1, 0) : ℝ × ℂ) ∈ Γ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  obtain ⟨hsub, ho, hc, _⟩ := action_domain α hs ha
  have hh := action_history hs
  have hf : Holomorphic (M := .plane) (N := .plane) C h.F :=
    ⟨ho, fun z hz => hh.2.2.2.2.2.2.1.1.2 z (hsub hz)⟩
  have hH := action_hyperbolic α hs ha
  have hd := affine_group_discrete hf (action_nonconstant hh hsub ho hc) hc.nonempty
  refine ⟨fun _ _ => affine_group_reality hh hsub ho hc.nonempty, ?_, ?_,
    fun p hp => affine_group_inv hp, hd, fun p hp z hz => affine_group_radius hH hp hz,
    fun _ hK hKC => affine_group_proper hH
      (fun z hz => (hf.2 z hz).continuousAt.continuousWithinAt) hd hK hKC⟩
  · exact ⟨one_ne_zero, by simp, by simp [EqOn]⟩
  · intro p hp q hq
    have he : (fun z : ℂ => (((p.1 * q.1 : ℝ)) : ℂ) * z + ((p.1 : ℂ) * q.2 + p.2)) =
        affineMap p ∘ affineMap q := by
      funext z
      simp only [affineMap, comp_apply, Complex.ofReal_mul]
      ring
    refine ⟨mul_ne_zero hp.1 hq.1, ?_, ?_⟩
    · have hpC : affineMap p '' C = C := hp.2.1
      have hqC : affineMap q '' C = C := hq.2.1
      rw [he]
      change (fun x => affineMap p (affineMap q x)) '' C = C
      rw [← image_image (affineMap p) (affineMap q), hqC, hpC]
    · intro z hz
      exact (hq.2.2 hz).trans (hp.2.2 (affine_group_maps hq hz)) |>.trans
        (congrArg h.F (congrFun he z).symm)

private theorem zero_lag_patch (hh : HasRescaledHistory h)
    {C : Set ℂ} (hCB : C ⊆ (HiRescaledSpec.RescaledHistory.kernel h)) {z : ℂ} {r : ℝ} (hr : 0 < r)
    {T : ℂ → ℂ} (hsub : ball z r ⊆ C) (hT : DiskSpec.UnivalentOn (ball z r) T)
    (hTC : MapsTo T (ball z r) C) (hreg : ∀ x ∈ ball z r, deriv h.F (T x) ≠ 0)
    (he : EqOn h.F (h.F ∘ T) (ball z r)) :
    IsRescaledLocalRelation (RescaledLag.zero h) (ball z r) T :=
  ⟨⟨z, r, hr, rfl⟩, hsub.trans hCB, hT,
    fun w hw => ⟨hCB (hTC hw), hreg w hw⟩, h.F, hh.2.2.2.2.2.2.1, he⟩

private theorem action_regular_fiber
    (α : ℝ) (hs : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    (ha : h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀)
    {z w : ℂ} (hz : z ∈ rescaledFiberDomain_value h α)
    (hw : w ∈ rescaledFiberDomain_value h α) (he : h.F z = h.F w)
    (hdz : deriv h.F z ≠ 0) (hdw : deriv h.F w ≠ 0) :
    ∃ p ∈ affineFiberGroup_value (rescaledFiberDomain_value h α) h.F, affineMap p z = w := by
  let C := rescaledFiberDomain_value h α
  obtain ⟨hCB, ho, hc, _⟩ := action_domain α hs ha
  have hh := action_history hs
  have hfB : Holomorphic (M := .plane) (N := .plane) (HiRescaledSpec.RescaledHistory.kernel h) h.F := hh.2.2.2.2.2.2.1.1
  have hf : Holomorphic (M := .plane) (N := .plane) C h.F :=
    ⟨ho, fun x hx => hfB.2 x (hCB hx)⟩
  have hloc (x : ℂ) (hx : x ∈ C) (hd : deriv h.F x ≠ 0) :=
    Germs.local_inverse (M := .plane) (N := .plane) hf hx
      (derivative_regular_degree hfB (rescaledLimit_nonconstant hh) (hCB hx) hd)
  obtain ⟨Wz, Vz, gz, hzW, _, _, hfWz, _, _, _, hlz, _⟩ := hloc z hz hdz
  obtain ⟨Ww, Vw, gw, hwW, hvw, hwC, hfWw, hgw, _, hgwW, hlw, hrw⟩ := hloc w hw hdw
  let T := gw ∘ h.F
  have hTw : T z = w := by simpa [T, he] using hlw hwW
  have hcontF : ContinuousOn h.F C := fun x hx => (hf.2 x hx).continuousAt.continuousWithinAt
  have hV : IsOpen (C ∩ h.F ⁻¹' Vw) := hcontF.isOpen_inter_preimage ho hgw.1
  have hTd : Holomorphic (M := .plane) (N := .plane) (C ∩ h.F ⁻¹' Vw) T :=
    Germs.holomorphic_comp (⟨hV, fun x hx => hf.2 x hx.1⟩ :
      Holomorphic (M := .plane) (N := .plane) (C ∩ h.F ⁻¹' Vw) h.F) hgw (fun _ hx => hx.2)
  have hTz : z ∈ C ∩ h.F ⁻¹' Vw := ⟨hz, by change h.F z ∈ Vw; rwa [he]⟩
  have hR : IsOpen (C ∩ {w | deriv h.F w ≠ 0}) :=
    (plane_holomorphic_analytic hf).deriv.continuousOn.isOpen_inter_preimage ho
      isOpen_compl_singleton
  have hU : IsOpen (((C ∩ h.F ⁻¹' Vw) ∩ T ⁻¹' (C ∩ {w | deriv h.F w ≠ 0})) ∩ Wz) :=
    (ContinuousOn.isOpen_inter_preimage
      (fun x hx => (hTd.2 x hx).continuousAt.continuousWithinAt) hV hR).inter hfWz.1
  obtain ⟨r, hr, hD⟩ := Metric.isOpen_iff.mp hU z ⟨⟨hTz, by
      change T z ∈ C ∩ {w | deriv h.F w ≠ 0}
      rw [hTw]
      exact ⟨hw, hdw⟩⟩, hzW⟩
  have hsub : ball z r ⊆ C := fun x hx => (hD hx).1.1.1
  have hTC : MapsTo T (ball z r) C := fun x hx => hwC (hgwW (hD hx).1.1.2)
  have heq : EqOn h.F (h.F ∘ T) (ball z r) := fun x hx => (hrw (hD hx).1.1.2).symm
  have hT : DiskSpec.UnivalentOn (ball z r) T := by
    refine ⟨⟨isOpen_ball, fun x hx => hTd.2 x (hD hx).1.1⟩, ?_⟩
    intro x hx y hy exy
    exact hlz.injOn (hD hx).2 (hD hy).2 ((heq hx).trans ((congrArg h.F exy).trans (heq hy).symm))
  have hrel := zero_lag_patch hh hCB hr hsub hT hTC (fun _ hx => (hD hx).1.2.2) heq
  obtain ⟨a, b, hab, hcoeff, hC, hF⟩ := rescaledZeroLagRelation_automorphism α hs ha hrel hsub hTC
  exact ⟨(a, b), ⟨hab, hC, hF⟩,
    (hcoeff (mem_ball_self hr)).symm.trans hTw⟩

private theorem action_full_fiber
    (α : ℝ) (hs : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    (ha : h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀)
    {z w : ℂ} (hz : z ∈ rescaledFiberDomain_value h α)
    (hw : w ∈ rescaledFiberDomain_value h α) (he : h.F z = h.F w) :
    ∃ p ∈ affineFiberGroup_value (rescaledFiberDomain_value h α) h.F, affineMap p z = w := by
  classical
  let C := rescaledFiberDomain_value h α
  let Γ := affineFiberGroup_value C h.F
  obtain ⟨hCB, ho, hc, _⟩ := action_domain α hs ha
  have hh := action_history hs
  have hf : Holomorphic (M := .plane) (N := .plane) C h.F :=
    ⟨ho, fun x hx => hh.2.2.2.2.2.2.1.1.2 x (hCB hx)⟩
  have hn := action_nonconstant hh hCB ho hc
  have hdense := ((action_regular hh).image h.F).dense_compl ℂ
  obtain ⟨r, hr, hzr⟩ := Metric.isOpen_iff.mp ho z hz
  obtain ⟨s, hsp, hws⟩ := Metric.isOpen_iff.mp ho w hw
  let K := closedBall z (r / 2) ∪ closedBall w (s / 2)
  have hK : IsCompact K := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hKC : K ⊆ C := union_subset
    ((closedBall_subset_ball (half_lt_self hr)).trans hzr)
    ((closedBall_subset_ball (half_lt_self hsp)).trans hws)
  let S := {p ∈ Γ | ∃ x ∈ K, affineMap p x ∈ K}
  have hS : S.Finite := (rescaledFiberGroup_geometry α hs ha).2.2.2.2.2.2 K hK hKC
  let E : Set (ℂ × ℂ) := ⋃ p ∈ S, {xy | affineMap p xy.1 = xy.2}
  have hE : IsClosed E := hS.isClosed_biUnion fun p _ =>
    isClosed_eq (affine_eval_continuous.comp (continuous_const.prodMk continuous_fst)) continuous_snd
  have hm : (z,w) ∈ closure E := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let δ := min (ε / 2) (min (r / 2) (s / 2))
    have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos hr) (half_pos hsp))
    have hzK : ball z δ ⊆ K := fun x hx =>
      Or.inl (mem_closedBall.mpr ((mem_ball.mp hx).le.trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hwK : ball w δ ⊆ K := fun x hx =>
      Or.inr (mem_closedBall.mpr ((mem_ball.mp hx).le.trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    let V := h.F '' ball z δ ∩ h.F '' ball w δ
    have hVo : IsOpen V := (Germs.open_image (M := .plane) (N := .plane) hf hn
      isOpen_ball (hzK.trans hKC)).inter
      (Germs.open_image (M := .plane) (N := .plane) hf hn isOpen_ball (hwK.trans hKC))
    have hVn : V.Nonempty :=
      ⟨h.F z, mem_image_of_mem _ (mem_ball_self hδ),
        he.symm ▸ mem_image_of_mem h.F (mem_ball_self hδ)⟩
    obtain ⟨t, htV, ht⟩ := hdense.inter_open_nonempty V hVo hVn
    obtain ⟨⟨x, hx, hxt⟩, ⟨y, hy, hyt⟩⟩ := htV
    have reg {v : ℂ} (hv : v ∈ K) (het : h.F v = t) : deriv h.F v ≠ 0 :=
      fun hd => ht ⟨v, ⟨hCB (hKC hv), hd⟩, het⟩
    obtain ⟨p, hp, hpy⟩ := action_regular_fiber α hs ha
      (hKC (hzK hx)) (hKC (hwK hy)) (hxt.trans hyt.symm)
      (reg (hzK hx) hxt) (reg (hwK hy) hyt)
    refine ⟨(x,y), ?_, ?_⟩
    · exact mem_iUnion₂.mpr ⟨p, ⟨hp, x, hzK hx, hpy.symm ▸ hwK hy⟩, hpy⟩
    · rw [dist_comm, Prod.dist_eq, max_lt_iff]
      have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      exact ⟨(mem_ball.mp hx).trans hδε, (mem_ball.mp hy).trans hδε⟩
  rw [hE.closure_eq] at hm
  obtain ⟨p, hp, hpzw⟩ := mem_iUnion₂.mp hm
  exact ⟨p, hp.1, hpzw⟩

private theorem affine_group_degree {C : Set ℂ} {F : ℂ → ℂ}
    (hf : Holomorphic (M := .plane) (N := .plane) C F)
    (hn : ComponentwiseNonconstant C F) {p : ℝ × ℂ} (hp : p ∈ affineFiberGroup_value C F)
    {z : ℂ} (hz : z ∈ C) : planeLocalDegree F z = planeLocalDegree F (affineMap p z) := by
  have hT : Holomorphic (M := .plane) (N := .plane) C (affineMap p) :=
    affine_holomorphic hf.1 _ _
  have ha : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hp.1
  have hi : InjOn (affineMap p) C := (affine_injective ha p.2).injOn
  have hnc : ComponentwiseNonconstant C (affineMap p) := by
    intro x hx he
    have ho : IsOpen (connectedComponentIn C x) := hf.1.connectedComponentIn
    have hxc := mem_connectedComponentIn hx
    obtain ⟨y, hy, hyx⟩ := exists_other_mem_open ho hxc
    exact hyx (hi (connectedComponentIn_subset _ _ hy) hx (he hy))
  have hcomp := Germs.degree_comp hT hf (affine_group_maps hp) hnc hn hz
  rw [degree_one_of_injOn hT hi hz, one_mul] at hcomp
  change planeLocalDegree (F ∘ affineMap p) z = planeLocalDegree F (affineMap p z) at hcomp
  have hloc : F =ᶠ[𝓝 z] F ∘ affineMap p := (show ∀ᶠ x in 𝓝 z, x ∈ C from hf.1.mem_nhds hz).mono fun _ hx => hp.2.2 hx
  have hez : F z = F (affineMap p z) := hp.2.2 hz
  have he : (fun w => F w - F z) =ᶠ[𝓝 z] fun w => F (affineMap p w) - F (affineMap p z) :=
    hloc.mono fun x hx => congrArg₂ (· - ·) hx hez
  have heq : planeLocalDegree F z = planeLocalDegree (F ∘ affineMap p) z :=
    congrArg ENat.toNat (analyticOrderAt_congr he)
  exact heq.trans hcomp

private theorem action_halfturn
    (α : ℝ) (hs : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    (ha : h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀)
    {z : ℂ} (hz : z ∈ rescaledFiberDomain_value h α) :
    deriv h.F z = 0 ↔ ((-1 : ℝ), z + z) ∈ affineFiberGroup_value (rescaledFiberDomain_value h α) h.F := by
  let C := rescaledFiberDomain_value h α
  let p : ℝ × ℂ := (-1, z + z)
  let T := affineMap p
  have hT (w : ℂ) : T w = z + (z - w) := by simp [T, p, affineMap]; ring
  have ht0 : T z = z := by simp [hT]
  obtain ⟨hCB, ho, hc, _⟩ := action_domain α hs ha
  have hh := action_history hs
  have hf : Holomorphic (M := .plane) (N := .plane) (HiRescaledSpec.RescaledHistory.kernel h) h.F := hh.2.2.2.2.2.2.1.1
  have hTf : Continuous T := affine_eval_continuous.comp (continuous_const.prodMk continuous_id)
  constructor
  · intro hz'
    have hd := (Germs.derivative_order () () hf (rescaledLimit_nonconstant hh)
      (hCB hz) trivial trivial).2.mpr hz'
    have hloc := (rescaledLimit_degree hh z (hCB hz)).2 hd.2
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hloc.and (ho.mem_nhds hz))
    have hm : MapsTo T (ball z r) (ball z r) := by
      intro w hw
      rw [mem_ball, dist_eq_norm, hT, add_sub_cancel_left, ← norm_neg, neg_sub]
      simpa only [mem_ball, dist_eq_norm] using hw
    have hR : IsOpen (ball z r ∩ {w | deriv h.F w ≠ 0}) :=
      ((plane_holomorphic_analytic hf).deriv.continuousOn.mono
        fun _ hx => hCB (hball hx).2).isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
    obtain ⟨y, hy, hyr⟩ := ((action_regular hh).dense_compl ℂ).inter_open_nonempty _
      isOpen_ball ⟨z, mem_ball_self hr⟩
    have hyR : y ∈ ball z r ∩ {w | deriv h.F w ≠ 0} :=
      ⟨hy, fun h0 => hyr ⟨hCB (hball hy).2, h0⟩⟩
    have htT : T (T y) = y := by rw [hT, hT]; ring
    obtain ⟨ε, hε, hD⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter (hR.preimage hTf))
      (T y) ⟨hm hy, by
        change T (T y) ∈ ball z r ∩ {w | deriv h.F w ≠ 0}
        rwa [htT]⟩
    have hsub : ball (T y) ε ⊆ C := fun _ hx => (hball (hD hx).1).2
    have hTC : MapsTo T (ball (T y) ε) C := fun _ hx => (hball (hD hx).2.1).2
    have hTh : DiskSpec.UnivalentOn (ball (T y) ε) T :=
      ⟨affine_holomorphic isOpen_ball _ _, (affine_injective (by simp [p]) p.2).injOn⟩
    have hrel := zero_lag_patch hh hCB hε hsub hTh hTC (fun _ hx => (hD hx).2.2)
      (fun x hx => by simpa only [comp_apply, hT] using (hball (hD hx).1).1.symm)
    obtain ⟨a, b, ha', he, hC, hF⟩ := rescaledZeroLagRelation_automorphism α hs ha hrel hsub hTC
    have hlocEq : T =ᶠ[𝓝 (T y)] fun x => (a : ℂ) * x + b :=
      Filter.eventually_of_mem (ball_mem_nhds (T y) hε) he
    have hSlope : (p.1 : ℂ) = (a : ℂ) :=
      (affine_deriv (p.1 : ℂ) p.2 (T y)).deriv.symm.trans
        (hlocEq.deriv_eq.trans (affine_deriv (a : ℂ) b (T y)).deriv)
    have hb : p.2 = b := by
      have hvalue := he (mem_ball_self hε)
      change (p.1 : ℂ) * T y + p.2 = (a : ℂ) * T y + b at hvalue
      rw [hSlope] at hvalue
      exact add_left_cancel hvalue
    have hp : p = (a, b) := Prod.ext (Complex.ofReal_injective hSlope) hb
    change p ∈ affineFiberGroup_value C h.F
    rw [hp]
    exact ⟨ha', hC, hF⟩
  · intro hp
    have he : h.F =ᶠ[𝓝 z] h.F ∘ T := (show ∀ᶠ x in 𝓝 z, x ∈ C from ho.mem_nhds hz).mono (fun _ hx => hp.2.2 hx)
    have hFT : DifferentiableAt ℂ h.F (T z) := ht0.symm ▸ hf.2 z (hCB hz)
    have hd := (hFT.hasDerivAt.comp z (affine_deriv (p.1 : ℂ) p.2 z)).deriv
    change deriv (h.F ∘ T) z = deriv h.F (T z) * (p.1 : ℂ) at hd
    have hz' := he.deriv_eq.trans hd
    rw [ht0] at hz'
    simp [p] at hz'
    linear_combination hz' / 2

theorem rescaledFiberGroup_fibers : rescaledFiberGroup_fibers_type := by
  intro d f u h α hs ha
  obtain ⟨hCB, ho, hc, _⟩ := action_domain α hs ha
  have hh := action_history hs
  have hf : Holomorphic (M := .plane) (N := .plane) (rescaledFiberDomain_value h α) h.F :=
    ⟨ho, fun z hz => hh.2.2.2.2.2.2.1.1.2 z (hCB hz)⟩
  refine ⟨?_, fun z hz => action_halfturn α hs ha hz⟩
  intro z hz w hw he
  obtain ⟨p, hp, hpw⟩ := action_full_fiber α hs ha hz hw he
  exact ⟨⟨p, hp, hpw⟩, hpw ▸ affine_group_degree hf (action_nonconstant hh hCB ho hc) hp hz⟩

end YeChenII
