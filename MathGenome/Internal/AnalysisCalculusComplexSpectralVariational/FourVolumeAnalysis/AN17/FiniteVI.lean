import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.RestrictionContinuity
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C04_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D02_01
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual

open VariationalNotes.Existence Filter Topology
namespace FourVolumeAnalysis.AN17

private lemma hilbertVI {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (C : Set H) (hn : C.Nonempty) (hc : IsCompact C)
    (hv : Convex ℝ C) (G : H → H →L[ℝ] ℝ) (hg : Continuous G) :
    ∃ x ∈ C, ∀ y ∈ C, 0 ≤ G x (y - x) := by
  let := FiniteDimensional.complete ℝ H
  let P := realProjection C hn hc.isClosed hv
  obtain ⟨_, hp, hvar, _, hlip⟩ := projectionClosedConvex C hn hc.isClosed hv
  let g := fun x => (InnerProductSpace.toDual ℝ H).symm (G x)
  have hgc : Continuous g := (InnerProductSpace.toDual ℝ H).symm.continuous.comp hg
  let T : C → C := fun x => ⟨P (x.val - g x.val), (hp _).1⟩
  have ht : Continuous T :=
    (hlip.continuous.comp ((continuous_id.sub hgc).comp continuous_subtype_val)).subtype_mk _
  obtain ⟨x, hx⟩ := brouwerFixedPoint H C hn hc hv T ht
  have he : x.val = P (x.val - g x.val) := congrArg Subtype.val hx.symm
  refine ⟨x.val, x.property, fun y hy => ?_⟩
  have h := ((hvar _ _).mp he).2 y hy
  rw [sub_sub_cancel_left, inner_neg_left, neg_nonpos] at h
  exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := G x.val) (x := y - x.val)) ▸ h

private lemma compactVI {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : Set E) (hn : C.Nonempty) (hc : IsCompact C)
    (hv : Convex ℝ C) (G : E → E →L[ℝ] ℝ) (hg : Continuous G) :
    ∃ x ∈ C, ∀ y ∈ C, 0 ≤ G x (y - x) := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (by simp [H])
  let F := fun z : H => (G (e.symm z)).comp e.symm.toContinuousLinearMap
  have hf : Continuous F := (hg.comp e.symm.continuous).clm_comp continuous_const
  obtain ⟨_, ⟨x,hx,rfl⟩, h⟩ := hilbertVI (e '' C) (hn.image e) (hc.image e.continuous)
    (hv.linear_image e.toLinearEquiv.toLinearMap) F hf
  refine ⟨x,hx,fun y hy => ?_⟩
  have h' := h (e y) ⟨y,hy,rfl⟩
  change 0 ≤ G (e.symm (e x)) (e.symm (e y - e x)) at h'
  simpa using h'

private lemma truncatedVI {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : Set E) (hz : (0 : E) ∈ C) (hc : IsClosed C)
    (hv : Convex ℝ C) (G : E → E →L[ℝ] ℝ) (hg : Continuous G)
    (R : ℝ) (hr : 0 < R) (hout : ∀ x ∈ C, R ≤ ‖x‖ → 0 < G x x) :
    ∃ x ∈ C, ‖x‖ < R ∧ ∀ y ∈ C, 0 ≤ G x (y - x) := by
  let := FiniteDimensional.proper_real E
  have h0 : (0 : E) ∈ C ∩ Metric.closedBall 0 R := ⟨hz, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨x,hx,h⟩ := compactVI _ ⟨0,h0⟩ ((isCompact_closedBall _ _).inter_left hc)
    (hv.inter (convex_closedBall _ _)) G hg
  have hxR : ‖x‖ < R := by
    by_contra! hle
    have hneg := h 0 h0
    rw [zero_sub, map_neg, neg_nonneg] at hneg
    exact (hout x hx.1 hle).not_ge hneg
  refine ⟨x,hx.1,hxR,fun y hy => ?_⟩
  have ht : Continuous (fun t : ℝ => ‖x + t • (y - x)‖) :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖x + t • (y - x)‖ < R :=
    ((ht.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using hxR))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hone : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,ht0,ht1,htR⟩ := (hpos.and (hone.and hsmall)).exists
  have hi := h _ ⟨hv.add_smul_sub_mem hx.1 hy ⟨ht0.le,ht1.le⟩,
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact htR.le)⟩
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hi
  exact nonneg_of_mul_nonneg_right hi ht0

theorem finiteVI :
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X), IsClosed K → Convex ℝ K → ∀ x₀ ∈ K,
    ∀ (A : X → X →L[ℝ] ℝ),
    (∀ u v : X, 0 ≤ (A v - A u) (v - u)) →
    (∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (A '' s)) →
    (∀ x y z : X, Continuous fun t : ℝ => A (x + t • y) z) →
    (∀ b : ℝ, ∃ r : ℝ, ∀ x ∈ K, r ≤ ‖x - x₀‖ → b ≤ A x (x - x₀) / ‖x - x₀‖) →
    ∀ ℓ : X →L[ℝ] ℝ, ∃ R : ℝ, 0 < R ∧
      (∀ x ∈ K, R ≤ ‖x - x₀‖ → 0 < (A x - ℓ) (x - x₀)) ∧
      ∀ S : Set X, S.Finite → S ⊆ K → ∃ u ∈ K, ‖u - x₀‖ < R ∧
        ∀ v ∈ S, 0 ≤ (A u - ℓ) (v - u) := by
  intro X _ _ K hc hv x₀ h₀ A hm hb hh hco ℓ
  obtain ⟨r,hr⟩ := hco (‖ℓ‖ + 1)
  let R := max 1 r
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hout : ∀ x ∈ K, R ≤ ‖x - x₀‖ → 0 < (A x - ℓ) (x - x₀) := by
    intro x hx hxR
    have hp := hR.trans_le hxR
    have hbnd := (le_div_iff₀ hp).mp (hr x hx ((le_max_right _ _).trans hxR))
    rw [sub_apply, sub_pos]
    calc
      _ ≤ ‖ℓ (x - x₀)‖ := le_abs_self _
      _ ≤ ‖ℓ‖ * ‖x - x₀‖ := ℓ.le_opNorm _
      _ < (‖ℓ‖ + 1) * ‖x - x₀‖ := mul_lt_mul_of_pos_right (lt_add_one _) hp
      _ ≤ _ := hbnd
  refine ⟨R,hR,hout,?_⟩
  intro S hfin hK
  let L := Submodule.span ℝ ((fun v => v - x₀) '' S)
  have : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (hfin.image _)
  let f := fun z : L => x₀ + z.val
  have hf : Continuous f := continuous_const.add continuous_subtype_val
  let C := f ⁻¹' K
  have hz : (0 : L) ∈ C := by simpa [C,f] using h₀
  have hconv : Convex ℝ C := (hv.translate_preimage_right x₀).linear_preimage L.subtype
  let G := fun z : L => (A (f z) - ℓ).domRestrict L
  have hg : Continuous G := (continuous_restriction A hm hb hh ℓ L).comp hf
  have he (z : L) : f z - x₀ = z.val := add_sub_cancel_left _ _
  have ho : ∀ z ∈ C, R ≤ ‖z‖ → 0 < G z z := by
    intro z hz' hzr
    have h := hout (f z) hz'
    rw [he] at h
    exact h hzr
  obtain ⟨z,hz',hzR,hi⟩ := truncatedVI C hz (hc.preimage hf) hconv G hg R hR ho
  refine ⟨f z,hz',by rw [he]; exact hzR,?_⟩
  intro v hvS
  let w : L := ⟨v - x₀, Submodule.subset_span ⟨v,hvS,rfl⟩⟩
  have hw : f w = v := add_sub_cancel _ _
  have hwC : w ∈ C := show f w ∈ K from hw.symm ▸ hK hvS
  have h := hi w hwC
  change 0 ≤ (A (f z) - ℓ) (w.val - z.val) at h
  rwa [← he w, ← he z, sub_sub_sub_cancel_right, hw] at h

end FourVolumeAnalysis.AN17
