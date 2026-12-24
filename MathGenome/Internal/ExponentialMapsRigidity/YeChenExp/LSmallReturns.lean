import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSmallReturns
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LBranchBounds
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntryBounds
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Limits
import Mathlib.Topology.UniformSpace.UniformApproximation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInfimum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallCrossing
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open CWidthDef LEntries LMarkedBranches LSmallCrossing Scales
open private B_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss

private theorem return_width_antitone (c x : ℂ) (Γ : Set ℂ) (q m : ℕ) :
    Antitone (CWidthDef.relativeWidth c Γ x q m) := by
  intro i j hij
  unfold CWidthDef.relativeWidth
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply Finset.prod_le_prod_of_subset_of_le_one₀
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    exact ⟨hk.1, hk.2.trans_le hij⟩
  · intro k _
    exact (B_bounds ENNReal.toReal_nonneg).1.le
  · intro k _ _
    exact (B_bounds ENNReal.toReal_nonneg).2

private theorem return_effective_of_le {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {i j : ℕ → ℕ} (hi : i ∈ effectiveTimes c U r)
    (h : ∀ᶠ n in freeFilter U, j n ≤ i n) : j ∈ effectiveTimes c U r := by
  obtain ⟨δ, hδ, hi⟩ := hi
  exact ⟨δ, hδ, (hi.and h).mono fun n hn => hn.1.trans (b_antitone c hn.2)⟩

private theorem choose_return_rows {c : ℂ} {U : FreeUltrafilter} {r η : ℕ → ℝ}
    {Q : ℕ → ℕ} {W : ℕ → ℕ → ℝ}
    (hη : ∀ h, 0 < η h)
    (hwidth : ∀ i ∈ {i ∈ effectiveTimes c U r | ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ Q n},
      0 < limUnder (freeFilter U) (fun n => (W n (i n) : EReal)) ∧
      Tendsto (fun n => (W n (i n) : EReal)) (freeFilter U)
        (𝓝 (limUnder (freeFilter U) (fun n => (W n (i n) : EReal)))))
    (hinf : (⨅ i : {i ∈ effectiveTimes c U r | ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ Q n},
      limUnder (freeFilter U) (fun n => (W n (i.1 n) : EReal))) = 0) :
    ∃ i : ℕ → ℕ → ℕ, ∀ h, i h ∈ effectiveTimes c U r ∧
      ∀ᶠ n in freeFilter U, 1 ≤ i h n ∧ i h n ≤ Q n ∧ W n (i h n) < η h := by
  suffices ∀ h, ∃ i : ℕ → ℕ, i ∈ effectiveTimes c U r ∧
      ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ Q n ∧ W n (i n) < η h by
    choose i hi using this
    exact ⟨i, hi⟩
  intro h
  have hh : (0 : EReal) < (η h : EReal) := EReal.coe_pos.mpr (hη h)
  have hlt := hinf ▸ hh
  obtain ⟨i, hi⟩ := iInf_lt_iff.mp hlt
  have he := (hwidth i i.2).2.eventually_lt_const hi
  refine ⟨i, i.2.1, ?_⟩
  filter_upwards [i.2.2, he] with n hn hlt
  exact ⟨hn.1, hn.2, EReal.coe_lt_coe_iff.mp hlt⟩

private theorem return_pair_lim {V U : FreeUltrafilter} {X : Type*} [TopologicalSpace X]
    {f : ℕ → X} {a : X} (hf : Tendsto f (freeFilter U) (𝓝 a)) :
    Tendsto (fun p : ℕ × ℕ => f p.2) (jointFilter (freeFilter V) (freeFilter U)) (𝓝 a) := by
  intro s hs
  exact Filter.eventually_curry_iff.mpr (Eventually.of_forall fun _ => hf hs)

private theorem return_outer_lim {V U : FreeUltrafilter} {η : ℕ → ℝ}
    (hf : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => η p.1) (jointFilter (freeFilter V) (freeFilter U)) (𝓝 0) := by
  intro s hs
  exact Filter.eventually_curry_iff.mpr <|
    (show ∀ᶠ h in freeFilter V, η h ∈ s from (hf.mono_left V.2) hs).mono fun h hh => Eventually.of_forall fun _ => hh

private theorem return_history_selection
    (infimum : LInfimum.markedWidthInfimum_type) (crossing : smallCrossing_type)
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ}
    (hreg : MRegime.MRegime c μ) (hΓ : CPuzzleDef.PuzzleBoundary c Γ) (hr : IsScale U r)
    (hE : FirstEntrySource c Γ μ E) (hα : IsEntryRadius c U r α)
    (hν : IsEntryDistributionLimit c U r α E ν)
    (m : ℕ) {w : ℂ} {x : ℕ → ℂ} (hx : IsMarkedEntrySequence c U r α E ν w x)
    (V : FreeUltrafilter) (η : ℕ → ℝ) (hη : ∀ h, 0 < η h)
    (hηlim : Tendsto η atTop (𝓝 0)) :
    let L := jointFilter (freeFilter V) (freeFilter U)
    let Q n := orbitFirstEntryTime c r α n (x n)
    let W n := CWidthDef.relativeWidth c Γ (x n) (Q n) m
    let y n := CPuzzleDef.lagPoint c (x n) (Q n)
    ∃ (i D : ℕ → ℕ → ℕ) (h : ℕ × ℕ → ℕ → ℂ → ℂ) (d : ℝ), 0 < d ∧
      (∀ h, i h ∈ effectiveTimes c U r ∧ D h ∈ effectiveTimes c U r ∧
        ∀ᶠ n in freeFilter U, 1 ≤ D h n ∧ D h n ≤ i h n ∧ i h n ≤ Q n ∧
          W n (i h n) < η h) ∧
      (∀ᶠ p in L, CInverse.IsLagInverse c
        (CPuzzleDef.lagPiece c Γ (x p.2) (Q p.2) m (D p.1 p.2))
        (D p.1 p.2) (y p.2 (D p.1 p.2)) (CWidthDef.relativeTerminal (y p.2 0))
        ((2 * d) * η p.1) (h p (D p.1 p.2))) ∧
      TendstoUniformlyOn (fun p z => CWidthDef.affineInverseBranch
        (CWidthDef.relativeTerminalInv (y p.2 0)) (h p (D p.1 p.2)) ((η p.1 : ℂ) * z) / (η p.1 : ℂ))
        id L (closedBall 0 d) ∧
      TendstoUniformlyOn (fun p z => CWidthDef.affineForwardIterate c (D p.1 p.2)
        (CWidthDef.relativeTerminal (y p.2 0)) (CWidthDef.relativeTerminalInv (y p.2 0))
        ((η p.1 : ℂ) * z) / (η p.1 : ℂ))
        id L (closedBall 0 d) := by
  classical
  dsimp only
  let L := jointFilter (freeFilter V) (freeFilter U)
  let Q n := orbitFirstEntryTime c r α n (x n)
  let W n := CWidthDef.relativeWidth c Γ (x n) (Q n) m
  let y n := CPuzzleDef.lagPoint c (x n) (Q n)
  obtain ⟨_, hwidth, hinf, _⟩ := infimum hreg hΓ hr hE hα hν m hx
  obtain ⟨i, hi⟩ := choose_return_rows hη hwidth hinf
  obtain ⟨δ, hδ, hrecord⟩ := firstEntryRecordBounds hΓ.1 hE hα 1 zero_lt_one
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  have horbit : ∀ᶠ n in freeFilter U, 1 ≤ Q n ∧ CPuzzleDef.PuzzleAdmissible c Γ (x n) (Q n) m ∧
      ∀ j, 1 ≤ j → j ≤ Q n → α * r n ≤ ‖y n j‖ := by
    filter_upwards [hr.2.eventually_lt_const hδ] with n hn
    refine ⟨(firstEntryTime hE hr hα n (x n) (hx.2.1 n)).1, ?_, ?_⟩
    · intro j hj
      change (Exp.f c)^[m + j] ((Exp.f c)^[Q n - j] (x n)) ∉ Γ
      rw [← iterate_add_apply, Nat.add_assoc, Nat.add_comm j, Nat.sub_add_cancel hj]
      exact (hE.2.2.2.2.1 _ (hx.2.1 n)).2.2.1 _
    · intro j hj hjQ
      exact ((hrecord n (hr.1 n) hn (x n) (hx.2.1 n)).1 (Q n - j) (show Q n - j < Q n by omega)).le
  have hrows : ∀ᶠ p in L, 1 ≤ i p.1 p.2 ∧ i p.1 p.2 ≤ Q p.2 ∧
      W p.2 (i p.1 p.2) < η p.1 :=
    Filter.eventually_curry_iff.mpr (Eventually.of_forall fun h => (hi h).2)
  have hinput : ∀ᶠ p in L, 1 ≤ Q p.2 ∧
      CPuzzleDef.PuzzleAdmissible c Γ (x p.2) (Q p.2) m ∧
      0 < η p.1 ∧ W p.2 (Q p.2) < η p.1 ∧
      ∀ j, 1 ≤ j → j ≤ Q p.2 → α * r p.2 ≤ ‖y p.2 j‖ := by
    have horbit' : ∀ᶠ p in L, 1 ≤ Q p.2 ∧ CPuzzleDef.PuzzleAdmissible c Γ (x p.2) (Q p.2) m ∧
        ∀ j, 1 ≤ j → j ≤ Q p.2 → α * r p.2 ≤ ‖y p.2 j‖ :=
      Filter.eventually_curry_iff.mpr (Eventually.of_forall fun _ => horbit)
    filter_upwards [hrows, horbit'] with p hp ho
    exact ⟨ho.1, ho.2.1, hη p.1,
      (return_width_antitone c (x p.2) Γ (Q p.2) m hp.2.1).trans_lt hp.2.2, ho.2.2⟩
  have hmark : Tendsto (fun p : ℕ × ℕ => y p.2 0 / (r p.2 : ℂ)) L (𝓝 w) := by
    exact return_pair_lim (V := V) hx.2.2
  have hv := return_outer_lim (V := V) (U := U) hηlim
  let unpack := Nat.pairEquiv.symm
  let v k := η (unpack k).1
  have hc := crossing hreg hΓ hr hE hα hν w hx.1 (some V) m α
    (fun k => x (unpack k).2) (fun k => Q (unpack k).2) v hαpos
  have hunpack : Tendsto unpack (historyFilter U (some V)) L := by
    change map unpack (map Nat.pairEquiv L) ≤ L
    rw [Filter.map_map, Nat.pairEquiv.symm_comp_self, Filter.map_id]
  have hcross := hc
    (hunpack.eventually hinput)
    (hmark.comp hunpack)
    (hv.comp hunpack)
  obtain ⟨_, _, p, b, l, K, d, _, hd, hband, _, _, _, _, _, _, h, I, D, hshift, _, hconv⟩ :=
    hcross
  let t := Nat.pairEquiv
  have ht : Tendsto t L (historyFilter U (some V)) := tendsto_map
  have hb := ht.eventually hband
  have hs := ht.eventually hshift
  have hle : ∀ᶠ p in L, 1 ≤ D (t p) ∧ D (t p) ≤ i p.1 p.2 := by
    filter_upwards [hb, hs, hrows] with p hb hs hp
    have hIl := Finset.mem_Icc.mp hs.2.2.2.1
    have hIDl := Finset.mem_Icc.mp hs.2.2.2.2.1
    have hpositive := hs.2.2.2.2.2.2.2.1
    have hlpos : 1 ≤ l (t p) := by omega
    have hwl : η p.1 ≤ W p.2 (l (t p)) := by
      have hlmem : l (t p) ∈ Finset.Icc (b (t p)) (l (t p)) :=
        Finset.mem_Icc.mpr ⟨hIl.1.trans hIl.2, le_rfl⟩
      simpa [v, unpack, t, W, innerIndex, Nat.pairEquiv, uncurry, Nat.unpair_pair] using ((hb.2.2.2.2.2.2.2 _).mpr hlmem).2.2.1
    have hli : l (t p) < i p.1 p.2 := by
      by_contra! h
      have hmono := return_width_antitone c (x p.2) Γ (Q p.2) m h
      exact (not_lt_of_ge (hwl.trans hmono)) hp.2.2
    omega
  let D' j n := if 1 ≤ D (t (j,n)) ∧ D (t (j,n)) ≤ i j n then D (t (j,n)) else 1
  have hD' : ∀ᶠ p in L, D' p.1 p.2 = D (t p) :=
    hle.mono fun p hp => ite_eq_left hp
  have hDrow (j : ℕ) : ∀ᶠ n in freeFilter U, 1 ≤ D' j n ∧ D' j n ≤ i j n ∧
      i j n ≤ Q n ∧ W n (i j n) < η j := by
    filter_upwards [(hi j).2] with n hn
    dsimp only [D']
    split_ifs with htest
    · exact ⟨htest.1, htest.2, hn.2⟩
    · exact ⟨le_rfl, hn⟩
  refine ⟨i, D', fun p => h (t p), d, hd, fun j =>
    ⟨(hi j).1, return_effective_of_le (hi j).1 ((hDrow j).mono fun _ hn => hn.2.1),
      hDrow j⟩, ?_, ?_, ?_⟩
  · filter_upwards [hs, hD'] with p hs hD
    rw [hD]
    have hle := (Finset.mem_Icc.mp hs.2.2.2.2.1).2
    simpa [unpack, t, y, v, Nat.pairEquiv, uncurry, Nat.unpair_pair] using hs.2.1 (D (t p)) (by omega)
  all_goals
    have hchosen := hconv 1 zero_lt_one
    simp only [one_mul, max_self, div_one, Metric.tendstoUniformlyOn_iff] at hchosen
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
  · filter_upwards [hD', ht.eventually (hchosen.1 ε hε)] with p hp hb z hz
    simpa [hp, t, unpack, y, v, Nat.pairEquiv, uncurry, Nat.unpair_pair] using hb z hz
  · filter_upwards [hD', ht.eventually (hchosen.2 ε hε)] with p hp hb z hz
    simpa [hp, t, unpack, y, v, Nat.pairEquiv, uncurry, Nat.unpair_pair] using hb z hz


private theorem return_transport {ι : Type*} {L : Filter ι} {a : ι → ℂ}
    {H : ι → ℂ → ℂ} {d A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : ∀ᶠ p in L, A ≤ ‖a p‖ ∧ ‖a p‖ ≤ B)
    (hH : TendstoUniformlyOn H id L (closedBall 0 d)) :
    TendstoUniformlyOn (fun p z => a p * H p (z / a p)) id L (closedBall 0 (A * d)) := by
  rw [Metric.tendstoUniformlyOn_iff] at hH ⊢
  intro ε hε
  filter_upwards [ha, hH (ε / B) (div_pos hε hB)] with p hp hbound z hz
  have hanz : a p ≠ 0 := norm_pos_iff.mp (hA.trans_le hp.1)
  have hz' : z / a p ∈ closedBall (0 : ℂ) d := by
    rw [mem_closedBall, dist_zero_right, norm_div, div_le_iff₀ (hA.trans_le hp.1)]
    exact (mem_closedBall_zero_iff.mp hz).trans (by
      have hd : 0 ≤ d := by nlinarith [norm_nonneg z, mem_closedBall_zero_iff.mp hz]
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hp.1 hd)
  have he := hbound (z / a p) hz'
  simp only [id_eq, dist_eq_norm] at he ⊢
  nth_rw 1 [show z = a p * (z / a p) by field_simp]
  rw [← mul_sub, norm_mul]
  exact (mul_le_mul_of_nonneg_right hp.2 (norm_nonneg _)).trans_lt <|
    (mul_lt_mul_of_pos_left he hB).trans_le (by rw [mul_div_cancel₀ _ hB.ne'])

private theorem return_branch_transport {c y z₀ : ℂ} {U : Set ℂ} {j : ℕ}
    {r ρ : ℝ} {h : ℂ → ℂ} (hr : r ≠ 0) (hz₀ : z₀ ≠ 0)
    (hh : CInverse.IsLagInverse c U j y (CWidthDef.relativeTerminal z₀) ρ h) :
    let a := z₀ / (r : ℂ)
    let g := fun z => h ((z - a) / a) / (r : ℂ)
    let S := ball a (‖a‖ * ρ)
    Base.UnivalentOn S g ∧ g a = y / (r : ℂ) ∧
      EqOn (rescaledIterate c (fun _ => r) (fun _ => j) 0 ∘ g) id S := by
  dsimp only
  let a := z₀ / (r : ℂ)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have ha : a ≠ 0 := div_ne_zero hz₀ hr'
  have hto {z : ℂ} (hz : z ∈ ball a (‖a‖ * ρ)) :
      (z - a) / a ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball, dist_zero_right, norm_div, div_lt_iff₀ (norm_pos_iff.mpr ha)]
    simpa [dist_eq_norm, mul_comm] using hz
  change Base.UnivalentOn (ball a (‖a‖ * ρ)) (fun z => h ((z - a) / a) / (r : ℂ)) ∧ _
  refine ⟨⟨⟨isOpen_ball, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro z hz
    exact ((((hh.2.2.1.1.2 _ (hto hz))).comp z
      ((differentiableAt_id.sub_const a).div_const a))).div_const (r : ℂ)
  · intro z hz t ht he
    exact sub_left_inj.mp <| (div_left_inj' ha).mp <|
      hh.2.2.1.2 (hto hz) (hto ht) ((div_left_inj' hr').mp he)
  · simp [hh.2.1]
  · intro z hz
    have he := hh.2.2.2.2 (hto hz)
    change (Exp.f c)^[j] (h ((z - a) / a)) = z₀ * (1 + (z - a) / a) at he
    simp only [Function.comp_apply, id_eq]
    change (Exp.f c)^[j] ((r : ℂ) * (h ((z - a) / a) / (r : ℂ))) / (r : ℂ) = z
    rw [show (r : ℂ) * (h ((z - a) / a) / (r : ℂ)) = h ((z - a) / a) by field_simp, he]
    have hz₀' : z₀ = a * (r : ℂ) := (div_mul_cancel₀ z₀ hr').symm
    rw [hz₀']
    field_simp
    ring

private theorem return_normalized_inverse {z₀ r η z : ℂ} {h : ℂ → ℂ}
    (hr : r ≠ 0) (hη : η ≠ 0) (hz₀ : z₀ ≠ 0) :
    let a := z₀ / r
    (h ((a + η * z - a) / a) / r - a) / η =
      a * (CWidthDef.affineInverseBranch (CWidthDef.relativeTerminalInv z₀) h (η * (z / a)) / η) := by
  dsimp [CWidthDef.affineInverseBranch, CWidthDef.relativeTerminalInv]
  rw [show z₀ / r + η * z - z₀ / r = η * z by ring,
      show η * z / (z₀ / r) = η * (z / (z₀ / r)) by ring]
  field_simp

private theorem return_normalized_forward {c : ℂ} {j : ℕ} {z₀ r η z : ℂ}
    (hr : r ≠ 0) (hη : η ≠ 0) (hz₀ : z₀ ≠ 0) :
    let a := z₀ / r
    ((Exp.f c)^[j] (r * (a + η * z)) / r - a) / η =
      a * (CWidthDef.affineForwardIterate c j (CWidthDef.relativeTerminal z₀) (CWidthDef.relativeTerminalInv z₀)
        (η * (z / a)) / η) := by
  dsimp [CWidthDef.affineForwardIterate, CWidthDef.relativeTerminal, CWidthDef.relativeTerminalInv, Function.comp_apply]
  rw [show r * (z₀ / r + η * z) = z₀ * (1 + η * (z / (z₀ / r))) by field_simp]
  field_simp


private theorem return_univalent_restrict {f : ℂ → ℂ} {S T : Set ℂ}
    (h : Base.UnivalentOn T f) (hs : IsOpen S) (hst : S ⊆ T) :
    Base.UnivalentOn S f :=
  ⟨⟨hs, fun z hz => h.1.2 z (hst hz)⟩, h.2.mono hst⟩

private theorem return_normalization_limits {ι : Type*} {L : Filter ι}
    {a : ι → ℂ} {w : ℂ} {η : ι → ℝ} {γ : ι → ℂ → ℂ} {d : ℝ}
    (hd : 0 < d) (hη : ∀ p, 0 < η p) (hηlim : Tendsto η L (𝓝 0))
    (ha : Tendsto a L (𝓝 w))
    (hγ : ∀ᶠ p in L, Base.UnivalentOn (ball (a p) (d * η p)) (γ p))
    (hnorm : TendstoLocallyUniformlyOn
      (fun p z => (γ p (a p + (η p : ℂ) * z) - a p) / (η p : ℂ)) id L (ball 0 d)) :
    Tendsto (fun p => γ p (a p)) L (𝓝 w) ∧
      Tendsto (fun p => deriv (γ p) (a p)) L (𝓝 1) := by
  let N p z := (γ p (a p + (η p : ℂ) * z) - a p) / (η p : ℂ)
  have hz : (0 : ℂ) ∈ ball 0 d := mem_ball_self hd
  have hc := hnorm.tendsto_at hz
  have hc' : Tendsto (fun p => N p 0) L (𝓝 0) := hc
  have hηc : Tendsto (fun p => (η p : ℂ)) L (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hηlim
  have hval := ha.add (hηc.mul hc')
  constructor
  · simp only [mul_zero, add_zero] at hval
    convert hval using 1
    funext p
    dsimp [N]
    rw [mul_zero, add_zero, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (hη p).ne')]
    ring
  · have hdiff : ∀ᶠ p in L, DifferentiableOn ℂ (N p) (ball 0 d) := by
      filter_upwards [hγ] with p hp z hz
      have hmem : a p + (η p : ℂ) * z ∈ ball (a p) (d * η p) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (hη p)]
        have hh := mem_ball_zero_iff.mp hz
        simpa [mul_comm] using mul_lt_mul_of_pos_left hh (hη p)
      apply DifferentiableAt.differentiableWithinAt
      exact (((hp.1.2 _ hmem).comp z
        ((differentiableAt_id.const_mul (η p : ℂ)).const_add (a p))).sub_const (a p)).div_const _
    have hder := (hnorm.deriv hdiff isOpen_ball).tendsto_at hz
    have heq : ∀ᶠ p in L, deriv (N p) 0 = deriv (γ p) (a p) := by
      filter_upwards [hγ] with p hp
      have hm := hp.1.2 _ (mem_ball_self (mul_pos hd (hη p)))
      have hlin : HasDerivAt (fun z : ℂ => a p + (η p : ℂ) * z) (η p : ℂ) 0 := by
        simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (η p : ℂ)).const_add (a p))
      have hcomp := (show HasDerivAt (γ p) (deriv (γ p) (a p))
          (a p + (η p : ℂ) * 0) by simpa using hm.hasDerivAt).comp 0 hlin
      change deriv (N p) 0 = _
      rw [show deriv (N p) 0 = _ from ((hcomp.sub_const (a p)).div_const (η p : ℂ)).deriv,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hη p).ne')]
    exact (show Tendsto (fun p => deriv (N p) 0) L (𝓝 1) by simpa only [Function.comp_apply, deriv_id] using hder).congr' heq

private theorem return_diagonal {V U : FreeUltrafilter}
    {P : ℕ × ℕ → Prop} {b s : ℕ × ℕ → ℂ} {w : ℂ}
    (hP : ∀ᶠ p in jointFilter (freeFilter V) (freeFilter U), P p)
    (hb : Tendsto b (jointFilter (freeFilter V) (freeFilter U)) (𝓝 w))
    (hs : Tendsto s (jointFilter (freeFilter V) (freeFilter U)) (𝓝 1)) :
    ∃ k : ℕ → ℕ, (∀ᶠ n in freeFilter U, P (k n, n)) ∧
      Tendsto (fun n => b (k n, n)) (freeFilter U) (𝓝 w) ∧
      Tendsto (fun n => s (k n, n)) (freeFilter U) (𝓝 1) := by
  let A (j : ℕ) := {p | P p ∧ dist (b p) w < 1 / ((j : ℝ) + 1) ∧
    dist (s p) 1 < 1 / ((j : ℝ) + 1)}
  have hA : Antitone A := by
    intro i j hij p hp
    have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact ⟨hp.1, hp.2.1.trans_le hle, hp.2.2.trans_le hle⟩
  have hlarge (j : ℕ) : A j ∈ jointFilter (freeFilter V) (freeFilter U) := by
    exact hP.and (((Metric.tendsto_nhds.mp hb) _ (by positivity)).and
      ((Metric.tendsto_nhds.mp hs) _ (by positivity)))
  obtain ⟨h, _, _, _, hk⟩ := diagonal_product_rows V U A 0 hA (fun j _ => hlarge j)
  let k n := h (diagonalIndex (fun j => {n | (h j, n) ∈ A j}) n)
  refine ⟨k, (hk 1 one_pos).mono fun _ hn => hn.1, ?_, ?_⟩
  all_goals
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨j : ℕ, hj⟩ := exists_nat_gt (1 / ε)
    have hjpos : 0 < j := by exact_mod_cast (lt_trans (one_div_pos.mpr hε) hj)
    have he : 1 / ((j : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hj
      nlinarith
  · exact (hk j hjpos).mono fun _ hn => hn.2.1.trans he
  · exact (hk j hjpos).mono fun _ hn => hn.2.2.trans he


private theorem return_deriv_eq {F f g : ℂ → ℂ} {a : ℂ} {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ)
    (hf : Base.UnivalentOn (ball a R) f) (hg : Base.UnivalentOn (ball a ρ) g)
    (hF : DifferentiableAt ℂ F (f a)) (hmark : f a = g a)
    (hFf : EqOn (F ∘ f) id (ball a R))
    (hFg : EqOn (F ∘ g) id (ball a ρ)) :
    deriv f a = deriv g a := by
  have hdf := hF.hasDerivAt.comp a ((hf.1.2 a (mem_ball_self hR)).hasDerivAt)
  have hF' : HasDerivAt F (deriv F (f a)) (g a) := hmark ▸ hF.hasDerivAt
  have hdg := hF'.comp a ((hg.1.2 a (mem_ball_self hρ)).hasDerivAt)
  have heqf : (F ∘ f) =ᶠ[𝓝 a] id := (show ∀ᶠ z in 𝓝 a, z ∈ ball a R from ball_mem_nhds a hR).mono hFf
  have heqg : (F ∘ g) =ᶠ[𝓝 a] id := (show ∀ᶠ z in 𝓝 a, z ∈ ball a ρ from ball_mem_nhds a hρ).mono hFg
  have hf1 := (hdf.congr_of_eventuallyEq heqf.symm).deriv
  have hg1 := (hdg.congr_of_eventuallyEq heqg.symm).deriv
  rw [deriv_id] at hf1 hg1
  have hne : deriv F (f a) ≠ 0 := by
    intro he
    simp [he] at hf1
  exact mul_left_cancel₀ hne (hf1.symm.trans hg1)

private theorem return_fixed_point {U : FreeUltrafilter}
    {F J : ℕ → ℂ → ℂ} {a : ℕ → ℂ} {w : ℂ} {R : ℝ}
    (hR : 0 < R) (ha : Tendsto a (freeFilter U) (𝓝 w))
    (hb : Tendsto (fun n => J n (a n)) (freeFilter U) (𝓝 w))
    (hs : Tendsto (fun n => deriv (J n) (a n)) (freeFilter U) (𝓝 1))
    (hJ : ∀ᶠ n in freeFilter U,
      Base.UnivalentOn (ball (a n) R) (J n) ∧
        EqOn (F n ∘ J n) id (ball (a n) R)) :
    ∃ d : ℝ, 0 < d ∧ ∃ G : ℂ → ℂ, Base.UnivalentOn (ball w d) G ∧ G w = w ∧
      CompactConvergesOn (freeFilter U) (fun _ => univ) (ball w d) F G := by
  let : (freeFilter U).NeBot := inferInstanceAs (NeBot U.1.toFilter)
  let O n := ball (a n) R
  let T := ball w (R / 2)
  have hw : w ∈ T := mem_ball_self (half_pos hR)
  have hT : D12Complex.IsDomain T :=
    ⟨⟨w, hw⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩
  have hsub : ∀ᶠ n in freeFilter U, T ⊆ O n := by
    filter_upwards [Metric.tendsto_nhds.mp ha _ (half_pos hR)] with n hn z hz
    have hz' := mem_ball.mp hz
    have hle := dist_triangle z w (a n)
    rw [dist_comm w] at hle
    exact mem_ball.mpr (by linarith)
  have hmarks : ∀ᶠ n in freeFilter U, Base.UnivalentOn (O n) (J n) ∧
      J n (a n) ∈ closedBall w 1 ∧ deriv (J n) (a n) ∈ closedBall (1 : ℂ) (1 / 2) := by
    filter_upwards [hJ, hb (closedBall_mem_nhds w zero_lt_one),
      hs (closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))] with n hj hb hs
    exact ⟨hj.1, hb, hs⟩
  have hzero : (0 : ℂ) ∉ closedBall (1 : ℂ) (1 / 2) := by
    norm_num [mem_closedBall, dist_comm (0 : ℂ)]
  obtain ⟨J₀, hJu, _, hJder, hconv⟩ := koebe_marked_ultralimit U O T J a w
    (closedBall w 1) (closedBall 1 (1 / 2)) hT hw ha (isCompact_closedBall _ _)
    (isCompact_closedBall _ _) hzero hmarks (fun K _ hK => hsub.mono fun n hn => hK.trans hn)
  have hJa : Tendsto (fun n => J n (a n)) (freeFilter U) (𝓝 (J₀ w)) := by
    apply (hconv.2.2 (isCompact_closedBall w (R / 4))
       (closedBall_subset_ball (by linarith))).2.tendsto_comp
    · exact (hJu.1.2 w hw).continuousAt.continuousWithinAt
    · exact tendsto_nhdsWithin_iff.mpr ⟨ha, ha (closedBall_mem_nhds w (show 0 < R / 4 by linarith))⟩
  have hJw : J₀ w = w := tendsto_nhds_unique hJa hb
  obtain ⟨V, G, g, hV, _, hpair, hgi, hg, _⟩ :=
    inverseOnCompacta (freeFilter U) O T J J₀ hconv hJu.2
  have hwim : w ∈ J₀ '' T := ⟨w, hw, hJw⟩
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp (hpair.2.1.1.mem_nhds hwim)
  have hGw : G w = w := by simpa only [hJw] using hpair.2.2.2.2.1 hw
  refine ⟨d, hd, G, return_univalent_restrict
    ⟨hpair.2.1, hpair.2.2.2.2.2.injOn⟩ isOpen_ball hsub, hGw, ?_⟩
  intro K hK hKD
  obtain ⟨hdom, hlim⟩ := hg.2.2 hK (hKD.trans hsub)
  refine ⟨Eventually.of_forall (fun _ => subset_univ K), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  filter_upwards [hJ, hgi, hdom, hlim ε hε] with n hj hi hdom hlim z hz
  have hz' := hdom hz
  have hh := hj.2 (hV n (hi.2.2.2.1 hz')).1
  have heq : F n z = g n z := by
    simpa only [Function.comp_apply, id_eq, hi.2.2.2.2.2 hz'] using hh
  exact heq ▸ hlim z hz


private theorem return_iterate_differentiable (c : ℂ) (r : ℕ → ℝ) (j : ℕ → ℕ) (n : ℕ) :
    Differentiable ℂ (rescaledIterate c r j n) := by
  have hf : Differentiable ℂ (Exp.f c) := fun z => (hasDerivAt_f c z).differentiableAt
  have hscale : Differentiable ℂ (fun z : ℂ => (r n : ℂ) * z) := by fun_prop
  exact ((hf.iterate (j n)).comp hscale).div_const _

set_option maxHeartbeats 1200000 in
theorem smallReturns_conditional
    (infimum : LInfimum.markedWidthInfimum_type) (crossing : smallCrossing_type) :
    LSmallReturns.smallReturns_type := by
  classical
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hx V η hη _ hηlim
  dsimp only
  let L := jointFilter (freeFilter V) (freeFilter U)
  let Q n := orbitFirstEntryTime c r α n (x n)
  let W n := relativeWidth c Γ (x n) (Q n) m
  let a n := rescaledFirstEntry c r α n (x n)
  let y n := CPuzzleDef.lagPoint c (x n) (Q n)
  have ha_eq (n : ℕ) : a n = y n 0 / (r n : ℂ) := by
    simp [a, y, Q, LEntries.rescaledFirstEntry, CPuzzleDef.lagPoint]
  have hw : ‖w‖ = α := (entrySupportCircle hreg.1.1 hE hr hα hν).2.2.2 hx.1
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  let A := α / 2
  let B := 2 * α
  have hA : 0 < A := half_pos hαpos
  have hB : 0 < B := mul_pos zero_lt_two hαpos
  have ha : Tendsto a (freeFilter U) (𝓝 w) := hx.2.2
  have haL : Tendsto (fun p : ℕ × ℕ => a p.2) L (𝓝 w) := return_pair_lim ha
  have hmod : Tendsto (fun p : ℕ × ℕ => ‖a p.2‖) L (𝓝 α) := hw ▸ haL.norm
  have hab : ∀ᶠ p in L, A ≤ ‖a p.2‖ ∧ ‖a p.2‖ ≤ B := by
    filter_upwards [hmod.eventually_const_lt (show A < α from half_lt_self hαpos),
      hmod.eventually_lt_const (show α < B by dsimp [B]; linarith)] with p h₁ h₂
    exact ⟨h₁.le, h₂.le⟩
  obtain ⟨i, D, h, d, hd, hrows, hlag, hinv, hforward⟩ :=
    return_history_selection infimum crossing hreg hΓ hr hE hα hν m hx V η hη hηlim
  let γ (p : ℕ × ℕ) (z : ℂ) := h p (D p.1 p.2) ((z - a p.2) / a p.2) / (r p.2 : ℂ)
  let d' := A * d
  have hd' : 0 < d' := mul_pos hA hd
  have hbranch : ∀ᶠ p in L,
      Base.UnivalentOn (ball (a p.2) (d' * η p.1)) (γ p) ∧
      γ p (a p.2) = rescaledLagPoint c (x p.2) (r p.2) (Q p.2) (D p.1 p.2) ∧
      EqOn (rescaledIterate c r (D p.1) p.2 ∘ γ p) id (ball (a p.2) (d' * η p.1)) := by
    filter_upwards [hab, hlag] with p hp hl
    have hz : y p.2 0 ≠ 0 := by
      intro hzero
      have hh : a p.2 = 0 := by simp [ha_eq, hzero]
      rw [hh, norm_zero] at hp
      exact hA.not_ge hp.1
    obtain ⟨hu, hm, he⟩ := return_branch_transport (hr.1 p.2).ne' hz hl
    simp only [← ha_eq] at hu hm he
    have hsub : ball (a p.2) (d' * η p.1) ⊆
        ball (a p.2) (‖a p.2‖ * ((2 * d) * η p.1)) := by
      apply ball_subset_ball
      calc
        d' * η p.1 = A * (d * η p.1) := by dsimp [d']; ring
        _ ≤ ‖a p.2‖ * ((2 * d) * η p.1) := mul_le_mul hp.1
          (mul_le_mul_of_nonneg_right (by linarith) (hη p.1).le)
          (mul_nonneg hd.le (hη p.1).le) (norm_nonneg _)
    exact ⟨return_univalent_restrict hu isOpen_ball hsub, hm, fun z hz => he (hsub hz)⟩
  have hnorm : TendstoLocallyUniformlyOn
      (fun p z => (γ p (a p.2 + (η p.1 : ℂ) * z) - a p.2) / (η p.1 : ℂ))
      id L (ball 0 d') := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    apply TendstoUniformlyOn.mono _ ball_subset_closedBall
    have ht := return_transport hA hB hab hinv
    rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
    intro ε hε
    filter_upwards [hab, ht ε hε] with p hp he z hz
    have hy : y p.2 0 ≠ 0 := by
      intro hn
      have hh : a p.2 = 0 := by simp [ha_eq, hn]
      rw [hh, norm_zero] at hp
      exact hA.not_ge hp.1
    simpa only [γ, ha_eq, return_normalized_inverse (Complex.ofReal_ne_zero.mpr (hr.1 p.2).ne')
      (Complex.ofReal_ne_zero.mpr (hη p.1).ne') hy] using he z hz
  have hfnorm : TendstoLocallyUniformlyOn
      (fun p z => (rescaledIterate c r (D p.1) p.2 (a p.2 + (η p.1 : ℂ) * z) -
        a p.2) / (η p.1 : ℂ)) id L (ball 0 d') := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    apply TendstoUniformlyOn.mono _ ball_subset_closedBall
    have ht := return_transport hA hB hab hforward
    rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
    intro ε hε
    filter_upwards [hab, ht ε hε] with p hp he z hz
    have hy : y p.2 0 ≠ 0 := by
      intro hn
      have hh : a p.2 = 0 := by simp [ha_eq, hn]
      rw [hh, norm_zero] at hp
      exact hA.not_ge hp.1
    change dist (id z) (((Exp.f c)^[D p.1 p.2] ((r p.2 : ℂ) *
      (a p.2 + (η p.1 : ℂ) * z)) / (r p.2 : ℂ) - a p.2) / (η p.1 : ℂ)) < ε
    rw [ha_eq, return_normalized_forward (Complex.ofReal_ne_zero.mpr (hr.1 p.2).ne')
      (Complex.ofReal_ne_zero.mpr (hη p.1).ne') hy]
    simpa only [ha_eq] using he z hz
  refine ⟨i, D, γ, d', hd', hrows, hbranch, hnorm, hfnorm, ?_⟩
  intro j hj
  by_contra hfail
  have hle : ∀ᶠ p in L, D p.1 p.2 ≤ j p.2 := by
    have hEq : (jointUltrafilter V.1 U.1).toFilter = L := jointUltrafilter_toFilter V.1 U.1
    change ¬ ∀ᶠ p in L, j p.2 < D p.1 p.2 at hfail
    rw [← hEq] at hfail ⊢
    exact (Ultrafilter.eventually_not.mpr hfail).mono fun _ h => le_of_not_gt h
  have hD (k : ℕ) : ∀ᶠ n in freeFilter U, 1 ≤ D k n ∧ D k n ≤ Q n :=
    ((hrows k).2.2).mono fun _ hn => ⟨hn.1, hn.2.1.trans hn.2.2.1⟩
  have hDL : ∀ᶠ p in L, 1 ≤ D p.1 p.2 ∧ D p.1 p.2 ≤ Q p.2 :=
    Filter.eventually_curry_iff.mpr (Eventually.of_forall hD)
  have hηL : Tendsto (fun p : ℕ × ℕ => η p.1) L (𝓝 0) :=
    return_outer_lim (V := V) (U := U) hηlim
  have hγL : ∀ᶠ p : ℕ × ℕ in L, Base.UnivalentOn (ball (a p.2) (d' * η p.1)) (γ p) :=
    hbranch.mono fun _ h => h.1
  have hmarks := return_normalization_limits (L := L) (a := fun p : ℕ × ℕ => a p.2)
    (η := fun p : ℕ × ℕ => η p.1) (γ := γ) hd' (fun p => hη p.1) hηL haL hγL hnorm
  obtain ⟨k, hk, hbk, hsk⟩ := return_diagonal (V := V) (U := U)
    ((hle.and hDL).and hbranch) hmarks.1 hmarks.2
  let e n := D (k n) n
  have he : e ∈ effectiveTimes c U r :=
    return_effective_of_le hj (hk.mono fun _ hn => hn.1.1)
  have hepos : ∀ᶠ n in freeFilter U, 1 ≤ e n := hk.mono fun _ hn => hn.1.2.1
  obtain ⟨_, hwidth, _, hjQ⟩ := infimum hreg hΓ hr hE hα hν m hx
  have hjpos : ∀ᶠ n in freeFilter U, 1 ≤ j n :=
    hk.mono fun _ hn => hn.1.2.1.trans hn.1.1
  have hjW := hwidth j ⟨hj, hjpos.and ((hjQ j hj).mono fun _ hn => hn.le)⟩
  obtain ⟨δ, hδ, hδW⟩ := EReal.exists_between_coe_real hjW.1
  have hδpos : 0 < δ := EReal.coe_pos.mp hδ
  have hW : ∀ᶠ n in freeFilter U, δ ≤ W n (e n) := by
    filter_upwards [hk, hjW.2.eventually_const_lt hδW] with n hk hw
    exact (EReal.coe_lt_coe_iff.mp hw).le.trans
      (return_width_antitone c (x n) Γ (Q n) m hk.1.1)
  obtain ⟨H, c₀, C, _, hc₀, _, hbounds⟩ :=
    markedRescaledBranchBounds c μ Γ E m U r α ν w hreg hΓ hE hr hα
  let R := c₀ * min 1 δ
  have hR : 0 < R := mul_pos hc₀ (lt_min zero_lt_one hδpos)
  let F := rescaledIterate c r e
  have hJ : ∀ᶠ n in freeFilter U, ∃ J : ℂ → ℂ,
      Base.UnivalentOn (ball (a n) R) J ∧ EqOn (F n ∘ J) id (ball (a n) R) ∧
      J (a n) = γ (k n, n) (a n) ∧ deriv J (a n) = deriv (γ (k n, n)) (a n) := by
    filter_upwards [hk, hW, hbounds x hx] with n hk hW hbound
    obtain ⟨ρ, g, hbg, _⟩ := hbound
    have hcenter : LMarkedBranches.rescaledLagPoint c (x n) (r n)
        (LEntries.orbitFirstEntryTime c r α n (x n)) 0 = a n :=
      rescaledLagPoint_firstEntry c r α n (x n)
    obtain ⟨_, _, _, hu, hm, hi, _, _, _⟩ := hbg.2.2 (e n) hk.1.2.1 hk.1.2.2
    rw [hcenter] at hu hm hi
    let J := rescaledHistoryBranch (r n) (a n) g (e n)
    have hsub : ball (a n) R ⊆ ball (a n) (c₀ * min 1 (W n (e n))) :=
      ball_subset_ball (mul_le_mul_of_nonneg_left (min_le_min le_rfl hW) hc₀.le)
    have hJu := return_univalent_restrict hu isOpen_ball hsub
    have hJi : EqOn (F n ∘ J) id (ball (a n) R) := fun _ hz => hi (hsub hz)
    have hJm : J (a n) = γ (k n, n) (a n) := hm.trans hk.2.2.1.symm
    exact ⟨J, hJu, hJi, hJm, return_deriv_eq hR (mul_pos hd' (hη (k n))) hJu hk.2.1
      (return_iterate_differentiable c r e n _ ) hJm hJi hk.2.2.2⟩
  let J (n : ℕ) := if hn : ∃ J : ℂ → ℂ, Base.UnivalentOn (ball (a n) R) J ∧
        EqOn (F n ∘ J) id (ball (a n) R) ∧
        J (a n) = γ (k n, n) (a n) ∧ deriv J (a n) = deriv (γ (k n, n)) (a n)
      then Classical.choose hn else id
  have hJgood : ∀ᶠ n in freeFilter U,
      Base.UnivalentOn (ball (a n) R) (J n) ∧ EqOn (F n ∘ J n) id (ball (a n) R) ∧
      J n (a n) = γ (k n, n) (a n) ∧ deriv (J n) (a n) = deriv (γ (k n, n)) (a n) := by
    filter_upwards [hJ] with n hn
    simpa only [J, dite_eq_left hn] using Classical.choose_spec hn
  obtain ⟨d₀, hd₀, G, hGu, hGm, hGc⟩ := return_fixed_point hR ha
    (hbk.congr' (hJgood.mono fun _ hn => hn.2.2.1.symm))
    (hsk.congr' (hJgood.mono fun _ hn => hn.2.2.2.symm))
    (hJgood.mono fun _ hn => ⟨hn.1, hn.2.1⟩)
  exact hα.2 ⟨w, Or.inl ⟨e, he, hepos, d₀, hd₀, G, hGu, hGm, hGc⟩, hw⟩

end YeChenExp

theorem _root_.«YeChenExp».«smallReturns» : _root_.«Specs».«YeChenExp».«LSmallReturns».«smallReturns_type» :=
  @_root_.«YeChenExp».«smallReturns_conditional» (@_root_.«YeChenExp».«markedWidthInfimum») (@_root_.«YeChenExp».«smallCrossing»)
