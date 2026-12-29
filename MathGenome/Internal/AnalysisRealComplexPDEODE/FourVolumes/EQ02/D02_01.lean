import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_01
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Ring

open Set MeasureTheory Filter
open scoped Topology unitInterval
namespace FourVolumes.EQ02.D02_01
universe u

private theorem simultaneous {X : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    {J : Set ℝ} (g h : ℝ → X → ℝ)
    (hc : ∀ᵐ t ∂volume.restrict J, Continuous (g t) ∧ Continuous (h t))
    (hle : ∀ x, ∀ᵐ t ∂volume.restrict J, g t x ≤ h t x) :
    ∀ᵐ t ∂volume.restrict J, ∀ x, g t x ≤ h t x := by
  obtain ⟨D, hd, hD⟩ := TopologicalSpace.exists_countable_dense X
  have ha : ∀ᵐ t ∂volume.restrict J, ∀ x ∈ D, g t x ≤ h t x :=
    (ae_ball_iff hd).2 fun x _ => hle x
  filter_upwards [hc, ha] with t ht hb x
  exact le_on_closure hb ht.1.continuousOn ht.2.continuousOn (hD x)

theorem commonBound : Spec.commonBound.{u} := by
  intro E _ _ _ J B f m hc hm
  have ha := simultaneous (J := J) (fun t (x : B) => ‖f t x‖) (fun t _ => m t)
    (hc.mono fun t ht => ⟨(continuousOn_iff_continuous_domRestrict.mp ht).norm,
      continuous_const⟩) (fun x => hm x x.2)
  exact ha.mono fun _ ht x hx => ht ⟨x, hx⟩

theorem commonLipschitz : Spec.commonLipschitz.{u} := by
  intro E _ _ _ J B f l hc hl
  have ha := simultaneous (J := J) (fun t (p : B × B) => ‖f t p.1 - f t p.2‖)
    (fun t p => l t * ‖(p.1 : E) - p.2‖) (by
      filter_upwards [hc] with t ht
      have h := continuousOn_iff_continuous_domRestrict.mp ht
      exact ⟨((h.comp continuous_fst).sub (h.comp continuous_snd)).norm,
        continuous_const.mul ((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm⟩)
    (fun p => hl p.1 p.1.2 p.2 p.2.2)
  exact ha.mono fun _ ht p hp => ht (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)

private theorem patch {E : Type u} [NormedAddCommGroup E] {J : Set ℝ} {B : Set E}
    (P : ℝ → Set E → ℝ → Prop) (hk : IsCompact (J ×ˢ B))
    (hl : ∀ z ∈ J ×ˢ B, ∃ A : Set ℝ, ∃ S : Set E,
      MeasurableSet A ∧ A ∈ 𝓝[J] z.1 ∧ S ∈ 𝓝 z.2 ∧
      ∃ m : ℝ → ℝ, IntegrableOn m A volume ∧ (∀ᵐ t ∂volume.restrict A, 0 ≤ m t) ∧
        ∀ᵐ t ∂volume.restrict A, P t S (m t)) :
    ∃ M : ℝ → ℝ, IntegrableOn M J volume ∧ (∀ᵐ t ∂volume.restrict J, 0 ≤ M t) ∧
      ∀ᵐ t ∂volume.restrict J, ∀ x ∈ B, ∃ S ∈ 𝓝 x, ∃ c ≤ M t, P t S c := by
  classical
  by_cases hb : B.Nonempty
  · have hj : MeasurableSet J := by
      have h := hk.image continuous_fst
      rw [fst_image_prod J hb] at h
      exact h.isClosed.measurableSet
    let K := J ×ˢ B
    choose A S ha hA hS hm using fun z : K => hl z z.2
    choose m hi _hn hp using hm
    obtain ⟨s, hs⟩ := hk.elim_nhdsWithin_subcover'
      (fun z hz => A ⟨z, hz⟩ ×ˢ interior (S ⟨z, hz⟩)) (by
        rintro ⟨t,x⟩ hz
        rw [nhdsWithin_prod_eq]
        exact prod_mem_prod (hA ⟨_, hz⟩)
          (mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr (hS ⟨_, hz⟩))))
    let g := fun z : K => (A z).indicator (m z)
    have hg (z : K) : Integrable (g z) volume := (integrable_indicator_iff (ha z)).2 (hi z)
    refine ⟨fun t => ∑ z ∈ s, ‖g z t‖,
      (integrable_finsetSum s (f := fun z t => ‖g z t‖) (fun z _ => (hg z).norm)).integrableOn,
      Eventually.of_forall fun t => Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
    have hall : ∀ᵐ t ∂volume, ∀ z ∈ s, t ∈ A z → P t (S z) (m z t) :=
      (ae_ball_iff s.countable_toSet).2 fun z _ => (ae_restrict_iff' (ha z)).mp (hp z)
    filter_upwards [ae_restrict_mem hj, ae_restrict_of_ae hall] with t ht ht' x hx
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp (hs (show (t,x) ∈ K from ⟨ht,hx⟩))
    refine ⟨S z, mem_interior_iff_mem_nhds.mp hzx.2, m z t, ?_, ht' z hz hzx.1⟩
    apply le_trans _ (Finset.single_le_sum (f := fun i => ‖g i t‖)
      (fun _ _ => norm_nonneg _) hz)
    rw [show g z t = m z t from indicator_of_mem hzx.1 _]
    exact le_abs_self _
  · refine ⟨fun _ => 0, integrableOn_zero, Eventually.of_forall fun _ => le_rfl,
      Eventually.of_forall fun _ x hx => ?_⟩
    exact (hb ⟨x,hx⟩).elim

theorem compactBound : Spec.compactBound.{u} := by
  intro E _ _ _ J B f hk hl
  obtain ⟨M, hi, hn, hp⟩ := patch (fun t S c => ∀ x ∈ S, ‖f t x‖ ≤ c) hk hl
  refine ⟨M, hi, hn, hp.mono ?_⟩
  intro t ht x hx
  obtain ⟨S, hs, c, hc, h⟩ := ht x hx
  exact (h x (mem_of_mem_nhds hs)).trans hc

/-- Subdivide a segment inside the convex slice without enlarging the rate. -/
private theorem alongSegment {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} (hb : Convex ℝ B) (f : E → E) (L : ℝ)
    (hl : ∀ x ∈ B, ∃ S ∈ 𝓝 x, ∃ c ≤ L, ∀ p ∈ S ×ˢ S,
      ‖f p.1 - f p.2‖ ≤ c * ‖p.1 - p.2‖)
    {x y : E} (hx : x ∈ B) (hy : y ∈ B) : ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  let γ : I → E := fun a => x + (a : ℝ) • (y - x)
  have hγ : Continuous γ := continuous_const.add (continuous_subtype_val.smul continuous_const)
  have h0 : γ 0 = x := by simp [γ]
  have h1 : γ 1 = y := by simp [γ, add_comm x]
  choose S hs c hc he using fun a : I => hl (γ a) (hb.add_smul_sub_mem hx hy a.2)
  obtain ⟨t, ht, mono, ⟨N, hN⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun a => γ ⁻¹' interior (S a)) (fun _ => isOpen_interior.preimage hγ)
      (fun a _ => mem_iUnion.mpr ⟨a, mem_interior_iff_mem_nhds.mpr (hs a)⟩)
  have bound (n : ℕ) : ‖f x - f (γ (t n))‖ ≤ L * ((t n : ℝ) * ‖x - y‖) := by
    induction n with
    | zero => simp [ht, h0]
    | succ n ih =>
      obtain ⟨a, ha⟩ := sub n
      have h := mono (Nat.le_succ n)
      have hu : γ (t n) ∈ S a := interior_subset (ha (left_mem_Icc.mpr h))
      have hv : γ (t (n+1)) ∈ S a := interior_subset (ha (right_mem_Icc.mpr h))
      have len : ‖γ (t n) - γ (t (n+1))‖ =
          ((t (n+1) : ℝ) - (t n : ℝ)) * ‖x - y‖ := by
        rw [norm_sub_rev]
        unfold γ
        rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (show (t n : ℝ) ≤ t (n+1) from h)), norm_sub_rev y x]
      have step : ‖f (γ (t n)) - f (γ (t (n+1)))‖ ≤
          L * ‖γ (t n) - γ (t (n+1))‖ :=
        (he a (γ (t n), γ (t (n+1))) ⟨hu,hv⟩).trans
          (mul_le_mul_of_nonneg_right (hc a) (norm_nonneg _))
      rw [len] at step
      refine (norm_sub_le_norm_sub_add_norm_sub _ (f (γ (t n))) _).trans
        ((add_le_add ih step).trans ?_)
      exact le_of_eq (by ring)
  simpa [hN N le_rfl, h1] using bound N

theorem compactLipschitz : Spec.compactLipschitz.{u} := by
  intro E _ _ _ J B f hk hb hl
  obtain ⟨L, hi, hn, hp⟩ := patch (fun t S c => ∀ p ∈ S ×ˢ S,
    ‖f t p.1 - f t p.2‖ ≤ c * ‖p.1 - p.2‖) hk hl
  exact ⟨L, hi, hn, hp.mono fun t ht _ h => alongSegment hb (f t) (L t) ht h.1 h.2⟩

end FourVolumes.EQ02.D02_01
