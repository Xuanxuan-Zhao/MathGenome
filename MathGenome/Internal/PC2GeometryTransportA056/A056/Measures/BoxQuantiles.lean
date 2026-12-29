import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BoxQuantiles
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set Filter Topology
noncomputable section
namespace A056.BoxQuantiles
variable {n : ℕ}

theorem compact_base (b : Box n) : IsCompact b.base := by
  let e := PiLp.homeomorph 2 (fun _ : Fin n => ℝ)
  have he : b.base = e ⁻¹' Icc (e b.left) (e b.right) := by
    ext x
    exact forall_and
  rw [he]
  exact e.isCompact_preimage.mpr isCompact_Icc

theorem measurable_region (B : Finset (Box n)) : MeasurableSet (region B) := by
  unfold region
  apply Finset.measurableSet_biUnion
  intro b _
  exact measurableSet_Icc.prod (compact_base b).measurableSet

variable (B : Finset (Box n))

theorem area_integral (h : volume (region B) = 1) :
    Integrable (area B) ∧ (∫ x, area B x) = 1 := by
  have hm := measurable_region B
  let f := (region B).indicator (1 : ℝ × E n → ℝ)
  have hf : Integrable f (volume.prod volume) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (by change volume (region B) ≠ ⊤; simp [h]))
  have e : area B = fun x => ∫ y, f (x,y) := by
    funext x
    rw [area, ← integral_indicator_one (measurable_prodMk_left hm)]
    rfl
  rw [e]
  refine ⟨hf.integral_prod_left, ?_⟩
  rw [← integral_prod f hf]
  change (∫ p, (region B).indicator 1 p) = (1 : ℝ)
  rw [integral_indicator_one hm, Measure.real, h, ENNReal.toReal_one]

private theorem inverse_exists (hi : Integrable (area B)) (ht : (∫ x, area B x) = 1) :
    ∃ a : ℝ → ℝ, ∀ u ∈ Ioo (0 : ℝ) 1, cumulative B (a u) = u := by
  have hc : Continuous (cumulative B) := by
    have hh := intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) 0
    convert hh.add (continuous_const (y := cumulative B 0)) using 1
    funext x
    simp only [cumulative, ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
      Pi.add_apply, sub_add_cancel]
  have hb : Tendsto (cumulative B) atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id
  have he : Tendsto (cumulative B) atTop (𝓝 1) := by
    rw [← ht]
    exact (aecover_Iic tendsto_id).integral_tendsto_of_countably_generated hi
  have hs : ∀ u : ℝ, ∃ x, u ∈ Ioo (0 : ℝ) 1 → cumulative B x = u := by
    intro u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · obtain ⟨x,hx⟩ := (hb.eventually (gt_mem_nhds hu.1)).exists
      obtain ⟨y,hy⟩ := (he.eventually (lt_mem_nhds hu.2)).exists
      obtain ⟨z,hz⟩ := intermediate_value_univ x y hc (show u ∈ _ from ⟨le_of_lt hx, le_of_lt hy⟩)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  exact Classical.axiomOfChoice hs

private def cuts : Set ℝ :=
  (fun b : Box n => cumulative B b.lo) '' (B : Set (Box n)) ∪
  (fun b : Box n => cumulative B b.hi) '' (B : Set (Box n))

private theorem constant_area {x y : ℝ}
    (h : ∀ z ∈ uIcc x y, cumulative B z ∉ cuts B) : area B y = area B x := by
  have he (b : Box n) (hb : b ∈ B) : y ∈ Icc b.lo b.hi ↔ x ∈ Icc b.lo b.hi := by
    have hl : b.lo ∉ uIcc x y := fun hm => h _ hm (.inl ⟨b,hb,rfl⟩)
    have hr : b.hi ∉ uIcc x y := fun hm => h _ hm (.inr ⟨b,hb,rfl⟩)
    simp only [mem_uIcc, mem_Icc] at *
    grind
  unfold area
  congr 1
  ext p
  simp only [mem_preimage, region, mem_iUnion, mem_prod]
  exact exists_congr fun b => exists_congr fun hb => and_congr_left' (he b hb)

theorem existence : existenceSpec := by
  intro n _ B hb
  obtain ⟨hi, ht⟩ := area_integral B hb
  obtain ⟨a, ha⟩ := inverse_exists B hi ht
  have hn : ∀ x, 0 ≤ area B x := fun _ => measureReal_nonneg
  have hm : Monotone (cumulative B) := by
    intro x y hxy
    exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall hn)
      (Eventually.of_forall (Iic_subset_Iic.mpr hxy))
  have hf : (cuts B).Finite :=
    (B.finite_toSet.image _).union (B.finite_toSet.image _)
  have hs : ∀ l r : ℝ, Ioo l r ⊆ good (cuts B) → ∀ u ∈ Ioo l r, ∀ v ∈ Ioo l r,
      area B (a v) = area B (a u) ∧ v - u = (a v - a u) * area B (a u) := by
    intro l r H u hu v hv
    have eu := ha u (H hu).1
    have ev := ha v (H hv).1
    have hc : ∀ z ∈ uIcc (a u) (a v), cumulative B z ∉ cuts B := by
      intro z hz
      have hz' := hm.mapsTo_uIcc hz
      rw [eu, ev] at hz'
      exact (H (ordConnected_Ioo.uIcc_subset hu hv hz')).2
    refine ⟨constant_area B hc, ?_⟩
    have he : EqOn (area B) (fun _ => area B (a u)) (uIcc (a u) (a v)) :=
      fun _ hz => constant_area B fun z h => hc z (uIcc_subset_uIcc left_mem_uIcc hz h)
    calc
      v - u = cumulative B (a v) - cumulative B (a u) := by rw [eu, ev]
      _ = _ := by
        unfold cumulative
        rw [intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
          intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_eq_mul]
  have hp : ∀ u ∈ good (cuts B), 0 < area B (a u) := by
    intro u hu
    have ho : IsOpen (good (cuts B)) := isOpen_Ioo.sdiff hf.isClosed
    obtain ⟨l,r,hlu,H⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hu)
    obtain ⟨v,huv,hvr⟩ := exists_between hlu.2
    have he := (hs l r H u hlu v ⟨hlu.1.trans huv,hvr⟩).2
    exact lt_of_le_of_ne (hn _) fun e => by rw [← e, mul_zero] at he; linarith
  refine ⟨cuts B,a,hf,?_,ha,hp,?_⟩
  · intro u hu v hv h
    by_contra! hn'
    have e := hm hn'
    rw [ha _ hu, ha _ hv] at e
    exact h.not_ge e
  · intro l r H u hu v hv
    obtain ⟨e,f⟩ := hs l r H u hu v hv
    exact ⟨e, by rw [f, mul_div_cancel_right₀ _ (hp u (H hu)).ne']; ring⟩

theorem interpolation : interpolationSpec := by
  intro n B C D F a b ha hb t ht
  have ht₀ := ht.1
  have ht₁ := sub_pos.mpr ht.2
  have hm : StrictMonoOn (height a b t) (Ioo 0 1) := by
    intro x hx y hy hxy
    exact add_lt_add (mul_lt_mul_of_pos_left (ha.increasing hx hy hxy) ht₁)
      (mul_lt_mul_of_pos_left (hb.increasing hx hy hxy) ht₀)
  refine ⟨hm, ?_, ?_⟩
  · intro I J hI hJ hd
    exact disjoint_image_image fun x hx y hy e =>
      disjoint_left.mp hd hx ((hm.injOn (hI hx) (hJ hy) e).symm ▸ hy)
  intro l r hs u hu
  have hD : Ioo l r ⊆ good D :=
    fun _ hv => ⟨(hs hv).1, fun h => (hs hv).2 (.inl h)⟩
  have hF : Ioo l r ⊆ good F :=
    fun _ hv => ⟨(hs hv).1, fun h => (hs hv).2 (.inr h)⟩
  let m := (1-t) / area B (a u) + t / area C (b u)
  have hp : 0 < m := add_pos (div_pos ht₁ (ha.positive _ (hD hu)))
    (div_pos ht₀ (hb.positive _ (hF hu)))
  let f := fun v : ℝ => height a b t u + (v-u)*m
  have he : EqOn (height a b t) f (Ioo l r) := by
    intro v hv
    unfold f height m
    rw [(ha.affine l r hD u hu v hv).2, (hb.affine l r hF u hu v hv).2]
    ring
  have hc : Continuous f := by unfold f; fun_prop
  have hf : StrictMono f := fun _ _ h =>
    add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right h _) hp) _
  have him : height a b t '' Ioo l r = Ioo (f l) (f r) :=
    (image_congr he).trans (hc.image_Ioo_of_strictMono hf)
  refine ⟨him, ?_⟩
  rw [him, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr (hf (hu.1.trans hu.2)).le)]
  change f r - f l = (r-l)*m
  unfold f
  ring

end A056.BoxQuantiles
