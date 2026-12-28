import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCore
import Mathlib.Topology.CompactOpen
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

noncomputable section
namespace JointTopology.DCore
open HandleData CoreData Set Topology Filter
universe u v
variable {k q : ℕ}

/- In radii a,b, the endpoint is (a / max a (1 - b/2), max 0 (b - 2(1-a))).
The two branches meet where the first radius reaches one and the second
reaches zero. The first denominator is at least 1/2. At b = 0 the vector
in the second disk is continuous by the bound on its norm. -/
private def scale (p : Handle k q) : ℝ := max ‖p.1.val‖ (1 - ‖p.2.val‖ / 2)

private lemma pos (p : Handle k q) : 0 < scale p :=
  lt_of_lt_of_le (by linarith [p.2.property] : 0 < 1 - ‖p.2.val‖ / 2) (le_max_right _ _)

private def first (p : Handle k q) : V k := (scale p)⁻¹ • p.1.val

private lemma norm_first (p : Handle k q) :
    ‖first p‖ = ‖p.1.val‖ / scale p := by
  rw [first, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pos p)),
    div_eq_mul_inv, mul_comm]

private def second (p : Handle k q) : V q :=
  (max 0 (‖p.2.val‖ - 2 * (1 - ‖p.1.val‖)) / ‖p.2.val‖) • p.2.val

private lemma bound (p : Handle k q) : ‖second p‖ ≤ ‖p.2.val‖ := by
  by_cases h : p.2.val = 0
  · simp [second, h]
  rw [second, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (le_max_left _ _) (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]
  exact max_le (norm_nonneg _) (by linarith [p.1.property])

private lemma contSecond : Continuous (second (k := k) (q := q)) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : p.2.val = 0
  · rw [ContinuousAt, show second p = 0 by simp [second, h]]
    apply squeeze_zero_norm bound
    have hc : Continuous (fun z : Handle k q => ‖z.2.val‖) := by fun_prop
    simpa [h] using hc.continuousAt (x := p) |>.tendsto
  · unfold second
    have hn := norm_ne_zero_iff.mpr h
    fun_prop (disch := assumption)

private def retract (p : Handle k q) : Handle k q :=
  (⟨first p, by
    rw [norm_first, div_le_iff₀ (pos p), one_mul]
    exact le_max_left _ _⟩, ⟨second p, (bound p).trans p.2.property⟩)

private lemma contRetract : Continuous (retract (k := k) (q := q)) := by
  have hc : Continuous (first (k := k) (q := q)) := by
    have hs : Continuous (scale (k := k) (q := q)) := by unfold scale; fun_prop
    exact (hs.inv₀ (fun p => (pos p).ne')).smul (by fun_prop)
  exact (hc.subtype_mk _).prodMk (contSecond.subtype_mk _)

private lemma lands (p : Handle k q) : retract p ∈ range wall ∪ core k q := by
  rcases le_total (1 - ‖p.2.val‖ / 2) ‖p.1.val‖ with h|h
  · left
    have he : ‖first p‖ = 1 := by
      rw [norm_first, div_eq_iff (pos p).ne', one_mul, scale, max_eq_left h]
    exact ⟨(⟨first p, he⟩, (retract p).2), rfl⟩
  · right
    change second p = 0
    have he : ‖p.2.val‖ - 2 * (1 - ‖p.1.val‖) ≤ 0 := by linarith
    simp [second, max_eq_left he]

private lemma fixes (p : Handle k q) (hp : p ∈ range wall ∪ core k q) :
    retract p = p := by
  have hor : ‖p.1.val‖ = 1 ∨ p.2.val = 0 := by
    rcases hp with ⟨z,rfl⟩|h
    · exact Or.inl z.1.property
    · exact Or.inr h
  apply Prod.ext <;> apply Subtype.ext
  · change first p = _
    have hs : scale p = 1 := by
      rcases hor with h|h
      · rw [scale, h, max_eq_left (by linarith [norm_nonneg p.2.val])]
      · simpa [scale, h] using max_eq_right p.1.property
    simp [first, hs]
  · change second p = _
    by_cases h : p.2.val = 0
    · simp [second, h]
    simp [second, hor.resolve_right h,
      div_self (norm_ne_zero_iff.mpr h)]

private def blend (t : unitInterval) (x y : Disk k) : Disk k :=
  ⟨(1 - t.val) • x.val + t.val • y.val, by
    have h := convex_closedBall (0 : V k) 1
      (x := x.val) (by simpa [Metric.mem_closedBall] using x.property)
      (y := y.val) (by simpa [Metric.mem_closedBall] using y.property)
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val)
    simpa [Metric.mem_closedBall] using h⟩

private lemma blend_self (t : unitInterval) (x : Disk k) : blend t x x = x := by
  apply Subtype.ext
  simp [blend, ← add_smul]

private def motion (z : unitInterval × Handle k q) : Handle k q :=
  (blend z.1 z.2.1 (retract z.2).1, blend z.1 z.2.2 (retract z.2).2)

private theorem strongMotion : Strong (range wall ∪ core k q) motion := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hr : Continuous (fun z : unitInterval × Handle k q => retract z.2) :=
      contRetract.comp continuous_snd
    have hb {d : ℕ} (f g : unitInterval × Handle k q → Disk d) (hf : Continuous f)
        (hg : Continuous g) : Continuous (fun z => blend z.1 (f z) (g z)) := by
      unfold blend
      fun_prop
    exact (hb _ _ continuous_snd.fst hr.fst).prodMk (hb _ _ continuous_snd.snd hr.snd)
  · intro p
    apply Prod.ext <;> apply Subtype.ext <;> simp [motion, blend]
  · intro p
    have he : motion (1,p) = retract p := by
      apply Prod.ext <;> apply Subtype.ext <;> simp [motion, blend]
    rw [he]
    exact lands p
  · intro t p hp
    simp [motion, fixes p hp, blend_self]

/-- Extend the same motion across any attaching quotient. -/
theorem coreDeformation : CoreData.coreDeformation.{u,v} := by
  classical
  intro k q
  have hm := strongMotion (k := k) (q := q)
  refine ⟨motion, hm, ?_⟩
  intro X Y _ _ old block emb quot meet
  let G : unitInterval × Y → Y := fun z =>
    if h : z.2 ∈ range block then block (motion (z.1, h.choose)) else z.2
  have hb (t : unitInterval) (p : Handle k q) :
      G (t, block p) = block (motion (t,p)) := by
    have h : block p ∈ range block := ⟨p,rfl⟩
    dsimp only [G]
    rw [dite_eq_left h, emb.injective h.choose_spec]
  have ho (t : unitInterval) (x : X) : G (t,old x) = old x := by
    by_cases h : old x ∈ range block
    · obtain ⟨p,hp⟩ := h
      rw [← hp, hb, hm.2.2.2 t p (Or.inl ((meet p).mp ⟨x,hp.symm⟩))]
    · exact dite_eq_right h
  refine ⟨G, ⟨?_, ?_, ?_, ?_⟩, ho, hb⟩
  · apply quot.continuous_lift_prod_right
    have co : Continuous old := quot.continuous.comp continuous_inl
    have hc := ((co.comp (continuous_snd : Continuous
      (Prod.snd : unitInterval × X → X))).sumElim (emb.continuous.comp hm.1)).comp
        Homeomorph.prodSumDistrib.continuous
    apply hc.congr
    rintro ⟨t,x|p⟩
    · exact (ho t x).symm
    · exact (hb t p).symm
  · intro y
    obtain ⟨x|p,rfl⟩ := quot.surjective y
    · exact ho _ x
    · change G (0,block p) = block p
      rw [hb, hm.2.1]
  · intro y
    obtain ⟨x|p,rfl⟩ := quot.surjective y
    · exact Or.inl ⟨x,(ho 1 x).symm⟩
    · change G (1,block p) ∈ _
      rw [hb]
      rcases hm.2.2.1 p with h|h
      · exact Or.inl ((meet _).mpr h)
      · exact Or.inr ⟨_,h,rfl⟩
  · rintro t y (⟨x,rfl⟩|⟨p,hp,rfl⟩)
    · exact ho t x
    · rw [hb, hm.2.2.2 t p (Or.inr hp)]

end JointTopology.DCore
