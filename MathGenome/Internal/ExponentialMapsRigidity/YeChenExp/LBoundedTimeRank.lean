import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LBoundedTimeRank
import Mathlib.Topology.Algebra.OpenSubgroup

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSeparateTimes
noncomputable section

open Filter Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.Limits
open Specs.YeChenExp.LReturns
open Specs.YeChenExp.LBoundedTimeRank

private def timeRepresentative {U : FreeUltrafilter} (t : SignedTime U) : ℕ → ℤ :=
  Quotient.out t

private theorem timeRepresentative_spec {U : FreeUltrafilter} (t : SignedTime U) :
    (timeRepresentative t : SignedTime U) = t :=
  Quotient.out_eq t

private theorem time_add_le {U : FreeUltrafilter} {a b c d : SignedTime U}
    (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  rw [← timeRepresentative_spec a, ← timeRepresentative_spec b] at hab
  rw [← timeRepresentative_spec c, ← timeRepresentative_spec d] at hcd
  rw [← timeRepresentative_spec a, ← timeRepresentative_spec b,
    ← timeRepresentative_spec c, ← timeRepresentative_spec d]
  exact Germ.coe_le.mpr ((Germ.coe_le.mp hab).mp <| (Germ.coe_le.mp hcd).mono
    fun _ hcd hab => add_le_add hab hcd)

private theorem time_neg_le {U : FreeUltrafilter} {a b : SignedTime U}
    (hab : a ≤ b) : -b ≤ -a := by
  rw [← timeRepresentative_spec a, ← timeRepresentative_spec b] at hab ⊢
  exact Germ.coe_le.mpr ((Germ.coe_le.mp hab).mono fun _ h => neg_le_neg h)

private def boundedTimeSubgroup {U : FreeUltrafilter} (T : AddSubgroup (SignedTime U))
    (u : SignedTime U) : AddSubgroup T where
  carrier := boundedReturnTimes T u
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro s t ⟨k, hsk, hks⟩ ⟨m, htm, hmt⟩
    refine ⟨k + m, ?_, ?_⟩
    · change -((k + m) • u) ≤ (s : SignedTime U) + (t : SignedTime U)
      simpa only [add_nsmul, neg_add_rev, add_comm] using time_add_le hsk htm
    · change (s : SignedTime U) + (t : SignedTime U) ≤ (k + m) • u
      simpa only [add_nsmul] using time_add_le hks hmt
  neg_mem' := by
    rintro t ⟨k, hkt, htk⟩
    refine ⟨k, time_neg_le htk, ?_⟩
    change -(t : SignedTime U) ≤ k • u
    simpa only [neg_neg] using time_neg_le hkt

private theorem timeRatio_exists {U : FreeUltrafilter} {v : ℕ → ℕ}
    (hv : PositiveTime U v) (t : SignedTime U) {k : ℕ}
    (h₁ : -(k • signedOfNat U v) ≤ t) (h₂ : t ≤ k • signedOfNat U v) :
    ∃ x : ℝ, (timeRatio t (signedOfNat U v)).Tendsto (𝓝 x) := by
  rw [← timeRepresentative_spec t] at h₁ h₂ ⊢
  let f : ℕ → ℝ := fun n => (timeRepresentative t n : ℝ) / (v n : ℝ)
  change ∃ x : ℝ, Tendsto f (freeFilter U) (𝓝 x)
  have hmem : ∀ᶠ n in freeFilter U, f n ∈ Icc (-(k : ℝ)) (k : ℝ) := by
    filter_upwards [Germ.coe_le.mp h₁, Germ.coe_le.mp h₂, hv] with n hn₁ hn₂ hvn
    have hvn' : 0 < (v n : ℝ) := by exact_mod_cast hvn
    change -(k • (v n : ℤ)) ≤ timeRepresentative t n at hn₁
    change timeRepresentative t n ≤ k • (v n : ℤ) at hn₂
    refine ⟨(le_div_iff₀ hvn').2 ?_, (div_le_iff₀ hvn').2 ?_⟩
    · rw [neg_mul]
      exact_mod_cast (by simpa only [nsmul_eq_mul] using hn₁ :
        -((k : ℤ) * (v n : ℤ)) ≤ timeRepresentative t n)
    · exact_mod_cast (by simpa only [nsmul_eq_mul] using hn₂ :
        timeRepresentative t n ≤ (k : ℤ) * (v n : ℤ))
  obtain ⟨x, _, hx⟩ := (isCompact_Icc (α := ℝ)).ultrafilter_le_nhds' (U.1.map f)
    (show Icc (-(k : ℝ)) (k : ℝ) ∈ U.1.map f from hmem)
  exact ⟨x, hx⟩

private theorem timeRatio_add {U : FreeUltrafilter} {u s t : SignedTime U} {x y : ℝ}
    (hs : (timeRatio s u).Tendsto (𝓝 x)) (ht : (timeRatio t u).Tendsto (𝓝 y)) :
    (timeRatio (s + t) u).Tendsto (𝓝 (x + y)) := by
  rw [← timeRepresentative_spec u] at hs ht ⊢
  rw [← timeRepresentative_spec s] at hs ⊢
  rw [← timeRepresentative_spec t] at ht ⊢
  apply Germ.coe_tendsto.mpr
  simpa only [← add_div, ← Int.cast_add] using (Germ.coe_tendsto.mp hs).add
    (Germ.coe_tendsto.mp ht)

private theorem timeRatio_zero {U : FreeUltrafilter} (u : SignedTime U) :
    (timeRatio 0 u).Tendsto (𝓝 0) := by
  rw [← timeRepresentative_spec u]
  apply Germ.coe_tendsto.mpr
  simpa only [Int.cast_zero, zero_div] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) (freeFilter U) (𝓝 0))

private theorem time_le_of_small_ratio {U : FreeUltrafilter} {v : ℕ → ℕ}
    (hv : PositiveTime U v) {t : SignedTime U} {x : ℝ}
    (h : (timeRatio t (signedOfNat U v)).Tendsto (𝓝 x)) (hx : |x| < 1) :
    -signedOfNat U v ≤ t ∧ t ≤ signedOfNat U v := by
  rw [← timeRepresentative_spec t] at h ⊢
  let f : ℕ → ℝ := fun n => (timeRepresentative t n : ℝ) / (v n : ℝ)
  change Tendsto f (freeFilter U) (𝓝 x) at h
  obtain ⟨hx₁, hx₂⟩ := abs_lt.mp hx
  have hb : ∀ᶠ n in freeFilter U, -(v n : ℤ) ≤ timeRepresentative t n ∧
      timeRepresentative t n ≤ (v n : ℤ) := by
    filter_upwards [h.eventually_const_lt hx₁, h.eventually_lt_const hx₂, hv] with n h₁ h₂ hn
    have hn' : 0 < (v n : ℝ) := by exact_mod_cast hn
    have hl := (lt_div_iff₀ hn').mp h₁
    have hr := (div_lt_iff₀ hn').mp h₂
    simp only [neg_mul, one_mul] at hl hr
    exact ⟨by exact_mod_cast hl.le, by exact_mod_cast hr.le⟩
  exact ⟨Germ.coe_le.mpr (hb.mono fun _ hn => hn.1),
    Germ.coe_le.mpr (hb.mono fun _ hn => hn.2)⟩

private theorem germ_limit_unique {l : Filter ℕ} [l.NeBot] (g : Germ l ℝ) {x y : ℝ}
    (hx : g.Tendsto (𝓝 x)) (hy : g.Tendsto (𝓝 y)) : x = y := by
  induction g using Germ.inductionOn with
  | h f => exact tendsto_nhds_unique (Germ.coe_tendsto.mp hx) (Germ.coe_tendsto.mp hy)

/-- The bounded signed times embed as a discrete integer submodule of the time and
displacement plane, using uniform displacement separation at the base return. -/
theorem bounded_time_rank_conditional
    (separated : Specs.YeChenExp.LSeparateTimes.return_displacements_separated_type) :
    bounded_time_rank_type := by
  classical
  intro c μ U r d a hdata A T hT S P Q β hS hPQ hβ hchart u hu
  let _ : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨H, v, hvu, hvpos, hveff, _⟩ := hu
  let B := boundedTimeSubgroup T (u : SignedTime U)
  have hlimit (t : B) : ∃ x : ℝ,
      (timeRatio ((t : T) : SignedTime U) (u : SignedTime U)).Tendsto (𝓝 x) := by
    obtain ⟨k, hk₁, hk₂⟩ := t.property
    rw [← hvu] at hk₁ hk₂ ⊢
    exact timeRatio_exists hvpos _ hk₁ hk₂
  choose α hα using hlimit
  let e : B →+ (ℝ × ℝ) :=
    { toFun := fun t => (α t, β t)
      map_zero' := by
        change (α 0, β (0 : T)) = (0, 0)
        rw [map_zero, germ_limit_unique _ (hα 0) (timeRatio_zero (u : SignedTime U))]
      map_add' := by
        intro s t
        change (α (s + t), β ((s : T) + (t : T))) = (α s + α t, β s + β t)
        rw [map_add, germ_limit_unique _ (hα (s + t)) (timeRatio_add (hα s) (hα t))] }
  refine ⟨B, rfl, e, ?_, fun t => ⟨hα t, rfl⟩, ?_⟩
  · intro s t h
    exact Subtype.ext (hβ (congrArg Prod.snd h))
  let L := e.range.toIntSubmodule
  change (∀ x₀ x₁ y₀ y₁ : ℝ,
      ((L : Set (ℝ × ℝ)) ∩ (Icc x₀ x₁ ×ˢ Icc y₀ y₁)).Finite) ∧
    DiscreteTopology L ∧ Module.Finite ℤ L ∧ Module.Free ℤ L ∧ Module.finrank ℤ L ≤ 2
  obtain ⟨η, hη, hsep⟩ := separated hdata T hT S P Q β hS hPQ hchart v hvpos hveff
  have small_eq_zero {w : L} (hw : ‖(w : ℝ × ℝ)‖ < min 1 η) : w = 0 := by
    obtain ⟨t, ht⟩ : (w : ℝ × ℝ) ∈ e.range := w.property
    rw [← ht, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hw
    have htα : (timeRatio ((t : T) : SignedTime U) (signedOfNat U v)).Tendsto (𝓝 (α t)) := by
      exact (congrArg (fun b : SignedTime U =>
        (@timeRatio U ((t : T) : SignedTime U) b).Tendsto (𝓝 (α t))) hvu).mpr (hα t)
    obtain ⟨ht₁, ht₂⟩ := time_le_of_small_ratio hvpos htα (hw.1.trans_le (min_le_left ..))
    have hv₁ : -signedOfNat U v ≤ 0 := Germ.coe_le.mpr
      (Eventually.of_forall fun n => by change -(v n : ℤ) ≤ 0; omega)
    have hv₂ : (0 : SignedTime U) ≤ signedOfNat U v := Germ.coe_le.mpr
      (Eventually.of_forall fun n => by change 0 ≤ (v n : ℤ); omega)
    have htzero : (t : T) = 0 := by
      by_contra hne
      have hgap := hsep (t : T) 0 hne ht₁ ht₂ hv₁ hv₂
      rw [map_zero, sub_zero] at hgap
      exact (not_lt_of_ge hgap) (hw.2.trans_le (min_le_right ..))
    have htzero' : t = 0 := Subtype.ext htzero
    apply Subtype.ext
    simpa [htzero'] using ht.symm
  have hd : DiscreteTopology L := by
    apply discreteTopology_iff_isOpen_singleton_zero.mpr
    have heq : ((↑) : L → ℝ × ℝ) ⁻¹' Metric.ball 0 (min 1 η) = {0} := by
      ext w
      simp only [mem_preimage, Metric.mem_ball, dist_zero_right, mem_singleton_iff]
      exact ⟨small_eq_zero, fun h => by rw [h]; simpa using lt_min zero_lt_one hη⟩
    rw [← heq]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  have : DiscreteTopology e.range := hd
  have hclosed : IsClosed (L : Set (ℝ × ℝ)) :=
    AddSubgroup.isClosed_of_discreteTopology (U := e.range)
  refine ⟨fun x₀ x₁ y₀ y₁ => ?_, hd, inferInstance, inferInstance, ?_⟩
  · rw [inter_comm]
    exact Metric.finite_isBounded_inter_isClosed (isDiscrete_iff_discreteTopology.mpr hd)
      (isCompact_Icc.prod isCompact_Icc).isBounded hclosed
  · have hspan : Submodule.span ℤ (L : Set (ℝ × ℝ)) = L := Submodule.span_eq L
    have hrank := Real.finrank_eq_int_finrank_of_discrete (s := (L : Set (ℝ × ℝ)))
      (hspan.symm ▸ hd)
    change Module.finrank ℝ (Submodule.span ℝ (L : Set (ℝ × ℝ))) =
      Module.finrank ℤ (Submodule.span ℤ (L : Set (ℝ × ℝ))) at hrank
    rw [hspan] at hrank
    rw [← hrank]
    simpa [Module.finrank_prod] using
      (Submodule.span ℝ (L : Set (ℝ × ℝ))).finrank_le

end YeChenExp

theorem _root_.«YeChenExp».«bounded_time_rank» : _root_.«Specs».«YeChenExp».«LBoundedTimeRank».«bounded_time_rank_type» :=
  @_root_.«YeChenExp».«bounded_time_rank_conditional» (@_root_.«YeChenExp».«return_displacements_separated»)
