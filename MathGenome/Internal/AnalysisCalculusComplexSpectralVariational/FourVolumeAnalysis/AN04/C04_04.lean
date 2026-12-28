import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C04_04
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.AnalyticArcs
import Mathlib.Analysis.Analytic.IsolatedZeros

open Set Metric Complex Filter D12Complex D12Complex.Reflection D12Complex.AnalyticArcs
open scoped Topology
namespace FourVolumeAnalysis.AN04

theorem reflectDisk : ReflectionSpec.disk := by
  intro a r f ha hr hf hc hb
  obtain ⟨h, e, l, _⟩ := schwarz_reflection a r f ha hr hf hc hb
  exact ⟨h, e, l⟩

private theorem starBall {a z : ℂ} {r : ℝ} (ha : a.im = 0)
    (hz : z ∈ ball a r) : star z ∈ ball a r := by
  change dist (star z) a < r
  rw [← show star a = a from conj_eq_iff_im.mpr ha, dist_star_star]
  exact hz

private theorem realSymmetry {a : ℂ} {r : ℝ} {q : ℂ → ℂ}
    (ha : a.im = 0) (hr : 0 < r)
    (hd : ∀ z ∈ ball a r, DifferentiableAt ℂ q z)
    (hb : ∀ z ∈ ball a r, z.im = 0 → (q z).im = 0) :
    ∀ z ∈ ball a r, q z = star (q (star z)) := by
  let p := fun z : ℂ => star (q (star z))
  have hq : DifferentiableOn ℂ q (ball a r) :=
    fun z hz => (hd z hz).differentiableWithinAt
  have hp : DifferentiableOn ℂ p (ball a r) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    simpa only [p, Function.comp_def, starRingEnd_apply, star_star] using
      (hd _ (starBall ha hz)).conj_conj
  suffices EqOn q p (ball a r) from fun _ hz => this hz
  apply (hq.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_mem_closure
    (hp.analyticOnNhd isOpen_ball) (convex_ball a r).isPreconnected (mem_ball_self hr)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨t, ht, hlt⟩ := exists_between (lt_min hr hε)
  let b := a + (t : ℂ)
  have hd' : dist b a = t := by simp [b, dist_eq_norm, abs_of_pos ht]
  have hba : b ≠ a := dist_pos.mp (hd'.symm ▸ ht : 0 < dist b a)
  have hi : b.im = 0 := by simp [b, ha]
  refine ⟨b, ⟨?_, hba⟩, by rw [dist_comm, hd']; exact lt_of_lt_of_le hlt (min_le_right _ _)⟩
  change q b = star (q (star b))
  rw [show star b = b from conj_eq_iff_im.mpr hi]
  exact (show star (q b) = q b from conj_eq_iff_im.mpr
    (hb b (by rw [mem_ball, hd']; exact lt_of_lt_of_le hlt (min_le_left _ _)) hi)).symm

private theorem regular {U X : Set ℂ} {γ η : ℂ → ℂ}
    (h : BiholomorphicPair U X γ η) : RegularParam U γ :=
  ⟨h.1, h.2.2.2.2.1.injOn, fun _ hz => (biholomorphic_deriv_ne_zero h hz).1⟩

theorem reflectArcs : ReflectionSpec.arcs := by
  intro s U X V Y Ω γ η ψ κ f hγ hψ hs hf hc hb a ha
  have hac : a ∈ closureFor s U := by
    refine ⟨ha.1, ?_⟩
    change 0 ≤ (coordinate s a).im
    cases s <;> simp [coordinate, show a.im = 0 from ha.2]
  obtain ⟨b, hbV, he⟩ := hb (mem_image_of_mem γ ha)
  have hy : f (γ a) ∈ Y := he ▸ hψ.2.2.1 hbV.1
  -- Restrict only the source chart. Continuity up to the arc controls
  -- the image even though the map on the opposite side is unspecified.
  have hcont : ContinuousOn (f ∘ γ) (closureFor s U) :=
    hc.comp (fun z hz => (hγ.1.2 z hz.1).continuousAt.continuousWithinAt)
      (fun z hz => mem_image_of_mem γ hz)
  obtain ⟨δ, hδ, hδY⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hcont a hac).preimage_mem_nhdsWithin (hψ.2.1.1.mem_nhds hy))
  let A := ball a δ ∩ U
  have haA : a ∈ realTrace A := ⟨⟨mem_ball_self hδ, ha.1⟩, ha.2⟩
  have hr := regular hγ
  have hrA : RegularParam A γ :=
    ⟨⟨isOpen_ball.inter hr.1.1, fun z hz => hr.1.2 z hz.2⟩,
      hr.2.1.mono inter_subset_right, fun z hz => hr.2.2 z hz.2⟩
  have hS : γ '' sideFor s A ⊆ γ '' sideFor s U :=
    image_mono (fun _ hz => ⟨hz.1.2, hz.2⟩)
  have hC : γ '' closureFor s A ⊆ γ '' closureFor s U :=
    image_mono (fun _ hz => ⟨hz.1.2, hz.2⟩)
  have hB : γ '' realTrace A ⊆ γ '' realTrace U :=
    image_mono (fun _ hz => ⟨hz.1.2, hz.2⟩)
  let H := fun (t : Bool) (Ξ : Set ℂ) (g : ℂ → ℂ) =>
    BiholomorphicPair Ω Ξ f g ∧ InjOn f (γ '' realTrace U) ∧
    ∀ x ∈ γ '' sideFor s U, f x ∈ Y → f x ∈ ψ '' sideFor t V
  have hex : ∃ W F, ExtendsAcrossFor s A γ f a W F ∧
      ((∃ t Ξ g, H t Ξ g) → deriv F (γ a) ≠ 0) := by
    by_cases h : ∃ t Ξ g, H t Ξ g
    · obtain ⟨t, Ξ, g, hp, hi, hm⟩ := h
      have hside : MapsTo f (γ '' sideFor s A) (ψ '' sideFor t V) := by
        rintro _ ⟨z, hz, rfl⟩
        apply hm _ (hS (mem_image_of_mem γ hz))
        exact hδY ⟨hz.1.1, hz.1.2, (show 0 < (coordinate s z).im from hz.2).le⟩
      obtain ⟨W, F, hw, hd⟩ := analytic_arc_conformal_extension_sides s t A V Ω Ξ γ ψ f g
        hrA (regular hψ) (hS.trans hs) hp (hc.mono hC) (hb.mono_left hB)
        (hi.mono hB) hside a haA
      exact ⟨W, F, hw, fun _ => hd⟩
    · obtain ⟨W, F, hw⟩ := analytic_arc_extension_sides s A V Ω γ ψ f
        hrA (regular hψ) (hS.trans hs) hf (hc.mono hC) (hb.mono_left hB) a haA
      exact ⟨W, F, hw, fun h' => (h h').elim⟩
  obtain ⟨W, F, ⟨hw, hF, hWA, hag⟩, hd⟩ := hex
  have hagU : EqOn F f (W ∩ γ '' closureFor s U) := by
    rintro x ⟨hx, z, hz, rfl⟩
    obtain ⟨y, hyA, hey⟩ := hWA hx
    have : y = z := hr.2.1 hyA.2 hz.1 hey
    subst y
    exact hag ⟨hx, mem_image_of_mem γ (show z ∈ closureFor s A from ⟨hyA, hz.2⟩)⟩
  have hyF : (F ∘ γ) a ∈ Y := by
    rw [Function.comp_apply, hagU ⟨hw, mem_image_of_mem γ hac⟩]
    exact hy
  have cg := (hγ.1.2 a ha.1).continuousAt
  obtain ⟨r, hpos, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hγ.1.1.mem_nhds ha.1)
    (inter_mem (cg.preimage_mem_nhds (hF.1.mem_nhds hw))
      (((hF.2 _ hw).continuousAt.comp cg).preimage_mem_nhds (hψ.2.1.1.mem_nhds hyF))))
  refine ⟨W, F, r, ⟨hw, hF, hWA.trans (image_mono inter_subset_right), hagU⟩,
    hpos, fun _ hz => (hsub hz).1, fun _ hz => (hsub hz).2.1,
    fun _ hz => (hsub hz).2.2, ?_, fun t Ξ g hp hi hm => hd ⟨t, Ξ, g, hp, hi, hm⟩⟩
  let q := κ ∘ F ∘ γ
  have dq : ∀ z ∈ ball a r, DifferentiableAt ℂ q z := by
    intro z hz
    obtain ⟨hu, hw', hy'⟩ := hsub hz
    exact (hψ.2.1.2 _ hy').comp z ((hF.2 _ hw').comp z (hγ.1.2 z hu))
  have bq : ∀ z ∈ ball a r, z.im = 0 → (q z).im = 0 := by
    intro z hz hi
    have hc' : z ∈ closureFor s U := by
      refine ⟨(hsub hz).1, ?_⟩
      change 0 ≤ (coordinate s z).im
      cases s <;> simp [coordinate, hi]
    obtain ⟨w, hwV, ew⟩ := hb (mem_image_of_mem γ
      (show z ∈ realTrace U from ⟨(hsub hz).1, hi⟩))
    change (κ (F (γ z))).im = 0
    rw [hagU ⟨(hsub hz).2.1, mem_image_of_mem γ hc'⟩, ← ew, hψ.2.2.2.2.1 hwV.1]
    exact hwV.2
  intro z hz hi
  have hz' := hsub (starBall ha.2 hz)
  have hc' : star z ∈ closureFor s U := by
    refine ⟨hz'.1, ?_⟩
    change 0 ≤ (coordinate s (star z)).im
    cases s <;> simp [coordinate] at hi ⊢ <;> exact hi.le
  change q z = _
  rw [realSymmetry ha.2 hpos dq bq z hz]
  change star (κ (F (γ (star z)))) = _
  rw [hagU ⟨hz'.2.1, mem_image_of_mem γ hc'⟩]

end FourVolumeAnalysis.AN04
