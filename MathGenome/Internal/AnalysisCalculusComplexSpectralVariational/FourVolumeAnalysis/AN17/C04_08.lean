import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C04_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C04_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeLaws

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.LSAdd
noncomputable section
namespace FourVolumeAnalysis.AN17
open Set D04 Brouwer
open Specs.FourVolumeAnalysis.AN17 (LSApprox lsDegreeValue)
universe u
set_option maxHeartbeats 800000

private abbrev J := Icc (0 : ℝ) 1

section
variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {V : Set Y}

private def coord (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] : Y ≃L[ℝ] E (Module.finrank ℝ Y) :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

private lemma hom (ho : IsOpen V) (hb : Bornology.IsBounded V)
    (H : ℝ × Y → Y) (hc : ContinuousOn H (J ×ˢ closure V))
    (ha : ∀ t ∈ J, ∀ x ∈ frontier V, H (t,x) ≠ 0)
    (s : ℝ) (hs : s ∈ J) (t : ℝ) (ht : t ∈ J) :
    finiteDegree (fun x => H (s,x)) V 0 = finiteDegree (fun x => H (t,x)) V 0 := by
  let C := coord Y
  apply degree_homotopy (U := C '' V) (fun p => C (H (p.1,C.symm p.2))) (fun _ => C 0)
    (C.toHomeomorph.isOpenMap _ ho)
    ((hb.isCompact_closure.image C.continuous).isBounded.subset (image_mono subset_closure))
    _ continuous_const.continuousOn _ s hs t ht
  · apply C.continuous.comp_continuousOn
    apply hc.comp (show Continuous (fun p : ℝ × E (Module.finrank ℝ Y) =>
      (p.1,C.symm p.2)) by fun_prop).continuousOn
    rw [← show C '' closure V = closure (C '' V) from C.toHomeomorph.image_closure V]
    rintro ⟨r,z⟩ ⟨hr,x,hx,rfl⟩
    exact ⟨hr,by simpa using hx⟩
  · intro r hr
    rw [← show C '' frontier V = frontier (C '' V) from C.toHomeomorph.image_frontier V]
    rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    exact ha r hr x hx (by simpa using C.injective he)

end

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {T : ↥(closure U) → X}

private lemma closeApprox {Y : Submodule ℝ X} {S : X → Y} (h : LSApprox U T Y S)
    (x : ↥(closure U)) (hx : x.val ∈ frontier U) :
    (S x : X) ∈ Metric.ball (T x) ‖x.val - T x‖ := by
  obtain ⟨_,r,d,hr,hlt,hs,hb⟩ := h
  rw [Metric.mem_ball,dist_eq_norm_sub]
  linarith [hs x,hb x hx]

theorem lsDegree_normalization :
    Specs.FourVolumeAnalysis.AN17.lsDegree_normalization.{u} := by
  intro X _ _ _ U ho hb h0
  let Y : Submodule ℝ X := ⊥
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
  have h : LSApprox U (fun _ => 0) Y (fun _ => 0) := by
    refine ⟨continuous_const.continuousOn,0,r,le_rfl,by simpa using hr,by simp,?_⟩
    intro x hx
    rw [ho.frontier_eq] at hx
    rw [← dist_eq_norm_sub]
    exact le_of_not_gt (fun e => hx.2 (hs e))
  rw [lsDegree_eq _ _ ho hb h]
  let C := coord Y
  let V := (Subtype.val : Y → X) ⁻¹' U
  have hv : Bornology.IsBounded V := isometry_subtype_coe.antilipschitzWith.isBounded_preimage hb
  change degree (C ∘ (fun x => x - 0) ∘ C.symm) (C '' V) (C 0) = 1
  rw [show C ∘ (fun x => x - 0) ∘ C.symm = id by ext x; simp]
  exact degree_id (C.toHomeomorph.isOpenMap _ (ho.preimage continuous_subtype_val))
    ((hv.isCompact_closure.image C.continuous).isBounded.subset (image_mono subset_closure))
    ⟨0,h0,rfl⟩

-- A finite positive lower bound also exists for the infinite empty-boundary gap.
-- The same approximant and subspace work simultaneously on every slice.
private lemma jointApprox {H : J × ↥(closure U) → X} (hc : CompactHomotopy U H)
    (ha : ∀ t (x : ↥(closure U)), x.val ∈ frontier U → x.val ≠ H (t,x)) :
    ∃ (Y : Submodule ℝ X) (_ : FiniteDimensional ℝ Y) (P : ℝ × X → Y),
      ContinuousOn P (J ×ˢ closure U) ∧
      ∀ t : J, LSApprox U (fun x => H (t,x)) Y (fun x => P (t.val,x)) := by
  classical
  have hg := boundaryGap_pos hc (fun t x => ha t ⟨x.val,frontier_subset_closure x.property⟩ x.property)
  obtain ⟨d,hd,hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hg
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp hd)
  obtain ⟨_,Y,F,_,hy,_,hs,hf,hr,he⟩ := compactMap_approximation hc (d / 4) (by positivity)
  let Q : J × ↥(closure U) → Y := fun p => ⟨F p,hs (hr (mem_range_self p))⟩
  have cq : Continuous Q := hf.subtype_mk _
  let P : ℝ × X → Y := fun p => if h : p ∈ J ×ˢ closure U then
    Q (⟨p.1,h.1⟩,⟨p.2,h.2⟩) else 0
  have cp : ContinuousOn P (J ×ˢ closure U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have c := cq.comp (show Continuous (fun p : ↥(J ×ˢ closure U) =>
      (⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2⟩) : ↥(J ×ˢ closure U) → J × ↥(closure U))
      by fun_prop)
    convert c using 1
    funext p
    simp only [domRestrict_apply,P,dite_eq_left p.property,Function.comp_apply]
  refine ⟨Y,hy,P,cp,fun t => ⟨cp.comp' (continuous_const.prodMk continuous_id).continuousOn
    (fun x hx => ⟨t.property,hx⟩),d / 4 / 2,d,by positivity,by linarith,?_,?_⟩⟩
  · intro x
    have h : (t.val,x.val) ∈ J ×ˢ closure U := ⟨t.property,x.property⟩
    simp only [P,dite_eq_left h]
    exact he (t,x)
  · intro x hx
    have hh : (d : ENNReal) ≤ ‖x.val - H (t,x)‖ₑ := hd'.le.trans ((iInf_le _ t).trans (iInf_le _ (⟨x.val,hx⟩ : ↥(frontier U))))
    simpa using ENNReal.toReal_mono enorm_ne_top hh

theorem lsDegree_homotopy :
    Specs.FourVolumeAnalysis.AN17.lsDegree_homotopy.{u} := by
  intro X _ _ _ U T ho hb hc ha s t
  obtain ⟨Y,hy,P,cp,hp⟩ := jointApprox hc ha
  rw [lsDegree_eq _ _ ho hb (hp s),lsDegree_eq _ _ ho hb (hp t)]
  apply hom (ho.preimage continuous_subtype_val)
    (isometry_subtype_coe.antilipschitzWith.isBounded_preimage hb)
    (fun p : ℝ × Y => p.2 - P (p.1,p.2.val)) _ _ s.val s.property t.val t.property
  · exact continuous_snd.continuousOn.sub (cp.comp'
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun p h => ⟨h.1,continuous_subtype_val.closure_preimage_subset U h.2⟩))
  · intro r hr x hx e
    have hf : x.val ∈ frontier U := continuous_subtype_val.frontier_preimage_subset U hx
    have hm := closeApprox (hp ⟨r,hr⟩) ⟨_,frontier_subset_closure hf⟩ hf
    have eq : P (r,x.val) = x := (sub_eq_zero.mp e).symm
    simp only [eq,Metric.mem_ball,dist_eq_norm_sub,lt_self_iff_false] at hm

theorem lsDegree_continuation :
    Specs.FourVolumeAnalysis.AN17.lsDegree_continuation.{u} := by
  intro X _ _ _ U T ho hb hc ha h0 t
  have hs : CompactMap (fun x => T (t,x)) := by
    refine ⟨hc.1.comp (continuous_const.prodMk continuous_id),hc.2.closure_of_subset ?_⟩
    rintro _ ⟨x,rfl⟩
    exact subset_closure (mem_range_self (t,x))
  apply lsDegree_exists_fixed ho hb hs (ha t)
  rw [← lsDegree_homotopy ho hb hc ha ⟨0,le_rfl,zero_le_one⟩ t]
  exact h0

theorem leraySchauder_degree :
    Specs.FourVolumeAnalysis.AN17.leraySchauder_degree.{u} :=
  ⟨lsApprox_exists, lsDegree_eq, lsDegree_normalization, lsDegree_additive,
    lsDegree_exists_fixed, lsDegree_homotopy, lsDegree_continuation⟩

end FourVolumeAnalysis.AN17
