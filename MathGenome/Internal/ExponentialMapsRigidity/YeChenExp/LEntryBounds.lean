import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LEntryBounds
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntries
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace YeChenExp

private theorem continuous_expIterate (c : ℂ) (j : ℕ) : Continuous ((f c)^[j]) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_iterate c j x).continuousAt

private theorem firstEntryTime_of_pos {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ}
    {r : ℕ → ℝ} {α : ℝ} {n : ℕ} {x : ℂ} (hE : FirstEntrySource c Γ μ E)
    (hx : x ∈ E) (hr : 0 < r n) (hα : 0 < α) :
    let Q := orbitFirstEntryTime c r α n x
    1 ≤ Q ∧ ‖(f c)^[Q] x‖ ≤ α * r n ∧
      ∀ j : ℕ, 1 ≤ j → j < Q → α * r n < ‖(f c)^[j] x‖ := by
  let hits : Set ℕ := {k | 1 ≤ k ∧ ‖(f c)^[k] x‖ ≤ α * r n}
  obtain ⟨k, hk, hsmall⟩ := (hE.2.2.2.2.1 x hx).2.2.2 (α * r n) (mul_pos hα hr) 1
  have hne : hits.Nonempty := ⟨k, hk, hsmall.le⟩
  change 1 ≤ sInf hits ∧ ‖(f c)^[sInf hits] x‖ ≤ α * r n ∧ _
  have hhit : 1 ≤ sInf hits ∧ ‖(f c)^[sInf hits] x‖ ≤ α * r n := Nat.sInf_mem hne
  refine ⟨hhit.1, hhit.2, ?_⟩
  intro j hj hjQ
  exact lt_of_not_ge fun h => Nat.notMem_of_lt_sInf hjQ (show j ∈ hits from ⟨hj, h⟩)

theorem firstEntryTime : Specs.YeChenExp.LEntryBounds.firstEntryTime_spec := by
  intro c Γ E μ U r α hE hr hα n x hx
  exact firstEntryTime_of_pos hE hx (hr.1 n) (zero_lt_one.trans hα.1.1)

theorem measurableFirstEntry : Specs.YeChenExp.LEntryBounds.measurableFirstEntry_spec := by
  intro c r α n
  let hits (k : ℕ) : Set ℂ := {x | 1 ≤ k ∧ ‖(f c)^[k] x‖ ≤ α * r n}
  have measurable_hits (k : ℕ) : MeasurableSet (hits k) := by
    by_cases hk : 1 ≤ k
    · simpa only [hits, hk, true_and] using
        (measurableSet_le ((continuous_expIterate c k).norm.measurable) measurable_const :
          MeasurableSet {x : ℂ | ‖(f c)^[k] x‖ ≤ α * r n})
    · simp [hits, hk]
  let Q := orbitFirstEntryTime c r α n
  have Q_def (x : ℂ) : Q x = sInf {k | x ∈ hits k} := rfl
  have measurable_Q : Measurable Q := by
    apply measurable_to_countable'
    intro k
    cases k with
    | zero =>
      have heq : Q ⁻¹' {0} = (⋃ j : ℕ, hits j)ᶜ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, Q_def]
        rw [Nat.sInf_eq_zero]
        simp [hits, Set.eq_empty_iff_forall_notMem]
      rw [heq]
      exact (MeasurableSet.iUnion measurable_hits).compl
    | succ k =>
      have heq : Q ⁻¹' {k + 1} = hits (k + 1) \ ⋃ j : Iio (k + 1), hits j := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_iUnion, Q_def]
        constructor
        · intro h
          have hne := Nat.nonempty_of_sInf_eq_succ h
          have hmem := Nat.sInf_mem hne
          rw [h] at hmem
          refine ⟨hmem, ?_⟩
          rintro ⟨j, hj⟩
          exact (not_le_of_gt j.property) (h ▸ Nat.sInf_le (show j.val ∈ {l | x ∈ hits l} from hj))
        · rintro ⟨hk, hprev⟩
          have hle := Nat.sInf_le (show k + 1 ∈ {j | x ∈ hits j} from hk)
          refine hle.antisymm (le_of_not_gt fun hlt => ?_)
          have hmem : sInf {j | x ∈ hits j} ∈ {j | x ∈ hits j} :=
            Nat.sInf_mem ⟨k + 1, hk⟩
          exact hprev ⟨⟨_, hlt⟩, hmem⟩
      rw [heq]
      exact (measurable_hits _).diff (MeasurableSet.iUnion fun j => measurable_hits j)
  refine ⟨measurable_Q, ?_⟩
  intro s hs
  have heq : rescaledFirstEntry c r α n ⁻¹' s =
      ⋃ j : ℕ, (Q ⁻¹' {j}) ∩ (fun x => (f c)^[j] x / (r n : ℂ)) ⁻¹' s := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    change (f c)^[Q x] x / (r n : ℂ) ∈ s ↔ _
    exact ⟨fun h => ⟨Q x, rfl, h⟩, fun ⟨j, hj, h⟩ => hj.symm ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun j => (measurable_Q (measurableSet_singleton j)).inter
    (((continuous_expIterate c j).div_const (r n : ℂ)).measurable hs)

private theorem initialOrbit_separated {c : ℂ} {E : Set ℂ}
    (hc : c ≠ 0) (hbounded : Bornology.IsBounded E) (hzero : 0 ∉ closure E) (N : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ j ≤ N, ∀ x ∈ E, d ≤ ‖(f c)^[j] x‖ := by
  by_cases hne : E.Nonempty
  swap
  · exact ⟨1, zero_lt_one, fun j hj x hx => (hne ⟨x, hx⟩).elim⟩
  have norm_pos (j : ℕ) (x : ℂ) (hx : x ∈ closure E) : 0 < ‖(f c)^[j] x‖ := by
    apply norm_pos_iff.mpr
    cases j with
    | zero => simpa using (show x ≠ 0 from fun h => hzero (h ▸ hx))
    | succ j => exact iterate_ne_zero hc (Nat.succ_pos j) x
  have single (j : ℕ) : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ E, d ≤ ‖(f c)^[j] x‖ := by
    obtain ⟨y, hy, hymin⟩ := hbounded.isCompact_closure.exists_isMinOn hne.closure
      (continuous_expIterate c j).norm.continuousOn
    exact ⟨_, norm_pos j y hy, fun x hx => hymin (subset_closure hx)⟩
  induction N with
  | zero =>
    obtain ⟨d, hd, hdE⟩ := single 0
    exact ⟨d, hd, fun j hj => Nat.eq_zero_of_le_zero hj ▸ hdE⟩
  | succ N ih =>
    obtain ⟨d, hd, hdE⟩ := ih
    obtain ⟨e, he, heE⟩ := single (N + 1)
    refine ⟨min d e, lt_min hd he, ?_⟩
    intro j hj x hx
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact (min_le_left d e).trans (hdE j (Nat.le_of_lt_succ hj) x hx)
    · exact (min_le_right d e).trans (heE x hx)

theorem firstEntryTimeUniform : Specs.YeChenExp.LEntryBounds.firstEntryTimeUniform_spec := by
  intro c Γ E μ U r α hc hE hα N
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  obtain ⟨d, hd, hsep⟩ := initialOrbit_separated hc hE.1 hE.2.2.2.1 N
  refine ⟨d / α, div_pos hd hαpos, ?_⟩
  intro n hr hn x hx
  obtain ⟨_, hhit, _⟩ := firstEntryTime_of_pos hE hx hr hαpos
  by_contra! hQ
  have hthreshold : α * r n < d := by
    rw [mul_comm]
    exact (lt_div_iff₀ hαpos).mp hn
  exact hthreshold.not_ge ((hsep _ hQ x hx).trans hhit)

theorem firstEntryRecordBounds : Specs.YeChenExp.LEntryBounds.firstEntryRecordBounds_spec := by
  intro c Γ E μ U r α hc hE hα ε hε
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  obtain ⟨hbdd, hlim⟩ := hE.2.2.2.2.2.2
  have hsmall : ∀ᶠ k : ℕ in atTop,
      BddAbove ((fun x => entryRecordGap c x k) '' E) ∧
        sSup ((fun x => entryRecordGap c x k) '' E) < ε :=
    hbdd.and (hlim.eventually (gt_mem_nhds hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  obtain ⟨d₁, hd₁, htime⟩ := firstEntryTimeUniform hc hE hα N
  obtain ⟨d₀, hd₀, hsep⟩ := initialOrbit_separated hc hE.1 hE.2.2.2.1 0
  refine ⟨min (d₀ / α) d₁, lt_min (div_pos hd₀ hαpos) hd₁, ?_⟩
  intro n hr hn x hx
  let Q := orbitFirstEntryTime c r α n x
  obtain ⟨hQ, hhit, hprev⟩ := firstEntryTime_of_pos hE hx hr hαpos
  have hQpos : 0 < Q := hQ
  have hearly : ∀ j < Q, α * r n < ‖(f c)^[j] x‖ := by
    intro j hj
    cases j with
    | zero =>
      have hthreshold : α * r n < d₀ := by
        rw [mul_comm]
        exact (lt_div_iff₀ hαpos).mp (lt_of_lt_of_le hn (min_le_left _ _))
      exact hthreshold.trans_le (hsep 0 le_rfl x hx)
    | succ j => exact hprev _ (Nat.succ_le_succ (Nat.zero_le j)) hj
  have hnorm : ‖rescaledFirstEntry c r α n x‖ = ‖(f c)^[Q] x‖ / r n := by
    change ‖(f c)^[Q] x / (r n : ℂ)‖ = _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  refine ⟨hearly, ?_, ?_⟩
  · obtain ⟨hbounded, hlarge⟩ :=
      hN Q (htime n hr (hn.trans_le (min_le_right _ _)) x hx).le
    have hgap : entryRecordGap c x Q < ε := (le_csSup hbounded ⟨x, hx, rfl⟩).trans_lt hlarge
    let m := (Finset.range Q).inf' ⟨0, Finset.mem_range.mpr hQpos⟩
      (fun j => ‖(f c)^[j] x‖)
    have hm : α * r n < m := (Finset.lt_inf'_iff _).mpr
      (fun j hj => hearly j (Finset.mem_range.mp hj))
    have hmod : 0 < ‖(f c)^[Q] x‖ := norm_pos_iff.mpr (iterate_ne_zero hc hQpos x)
    change Specs.YeChenExp.LEntries.entryRecordGap c x Q < ε at hgap
    unfold Specs.YeChenExp.LEntries.entryRecordGap at hgap
    rw [dite_eq_left hQpos] at hgap
    have hlog : Real.log (m / ‖(f c)^[Q] x‖) ≤ ε :=
      (le_max_right _ _).trans hgap.le
    have hratio := (Real.log_le_iff_le_exp (div_pos ((mul_pos hαpos hr).trans hm) hmod)).mp hlog
    have hmul : α * r n ≤ ‖(f c)^[Q] x‖ * Real.exp ε :=
      hm.le.trans (by simpa [mul_comm] using (div_le_iff₀ hmod).mp hratio)
    rw [hnorm, le_div_iff₀ hr, Real.exp_neg]
    calc
      α * (Real.exp ε)⁻¹ * r n = (α * r n) * (Real.exp ε)⁻¹ := by ring
      _ ≤ (‖(f c)^[Q] x‖ * Real.exp ε) * (Real.exp ε)⁻¹ :=
        mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (Real.exp_pos ε).le)
      _ = ‖(f c)^[Q] x‖ := mul_inv_cancel_right₀ (Real.exp_pos ε).ne' _
  · rw [hnorm, div_le_iff₀ hr]
    exact hhit

end YeChenExp
