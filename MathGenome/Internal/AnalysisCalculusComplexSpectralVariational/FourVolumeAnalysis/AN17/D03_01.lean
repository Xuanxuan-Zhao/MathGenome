import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.TightCase
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SplitCase
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D03_01

open MeasureTheory Filter Metric Topology Set

namespace FourVolumeAnalysis.AN17

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

private theorem ball_le (μ : Measure (E d)) [IsFiniteMeasure μ] (r : ℝ) (x : E d) :
    μ.real (ball x r) ≤ concentration μ r := by
  apply le_ciSup (f := fun y => μ.real (ball y r)) _ x
  exact ⟨μ.real univ, by rintro _ ⟨y, rfl⟩; exact measureReal_mono (subset_univ _)⟩

private theorem q_nonneg (μ : Measure (E d)) [IsFiniteMeasure μ] (r : ℝ) :
    0 ≤ concentration μ r := measureReal_nonneg.trans (ball_le μ r 0)

private theorem q_mono (μ : Measure (E d)) [IsFiniteMeasure μ] :
    Monotone (concentration μ) := by
  intro r s h
  exact ciSup_le fun y => (measureReal_mono (ball_subset_ball h)).trans (ball_le μ s y)

private theorem completeSplit (μ : ℕ → Measure (E d)) [∀ j, IsFiniteMeasure (μ j)]
    {m a : ℝ} (h : splitting μ m a) : Specs.FourVolumeAnalysis.AN17.fullSplit μ m a := by
  obtain ⟨y,r,R,hr,tr,tg,ti,ta,to'⟩ := h
  obtain ⟨sep,_,tv⟩ := splitRestrictions μ y r R (fun j => (hr j).2) tg ta
  exact ⟨y,r,R,hr,tr,tg,ti,ta,to',sep,tv⟩

theorem concentrationTrichotomy : Specs.FourVolumeAnalysis.AN17.concentrationTrichotomyType := by
  intro d μ _ m hm mass
  let F := fun j (k : ℕ) => concentration (μ j) k
  have mem (j : ℕ) : F j ∈ Set.univ.pi (fun _ : ℕ => Icc 0 m) := by
    intro k _
    refine ⟨q_nonneg (μ j) k, ?_⟩
    exact ciSup_le fun y => (measureReal_mono (subset_univ _)).trans_eq (mass j)
  obtain ⟨Q,hQ,φ,hφ,t⟩ := (isCompact_univ_pi (fun _ => isCompact_Icc)).tendsto_subseq mem
  have lim := tendsto_pi_nhds.mp t
  have mono : Monotone Q := by
    intro i k hik
    exact le_of_tendsto_of_tendsto (lim i) (lim k)
      (Eventually.of_forall fun j => q_mono (μ (φ j)) (Nat.cast_le.mpr hik))
  have bd : BddAbove (range Q) := ⟨m, by rintro _ ⟨k,rfl⟩; exact (hQ k trivial).2⟩
  have ha := tendsto_atTop_ciSup mono bd
  refine ⟨φ,Q,⨆ k, Q k,hφ,fun k _ => lim k,ha,
    (hQ 0 trivial).1.trans (le_ciSup bd 0),ciSup_le (fun k => (hQ k trivial).2),?_,?_,?_⟩
  · intro e
    rw [e] at ha
    exact tightCase (fun j => μ (φ j)) m Q hm (fun j => mass _) (fun k _ => lim k) ha
  · intro e r _
    obtain ⟨k,hk⟩ := exists_nat_gt r
    have eq : Q k = 0 := le_antisymm ((le_ciSup bd k).trans_eq e) (hQ k trivial).1
    have tk := lim k
    rw [eq] at tk
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tk
      (fun j => q_nonneg (μ (φ j)) r) (fun j => q_mono (μ (φ j)) hk.le)
  · intro hp hl
    obtain ⟨ψ,hψ,hs⟩ := splitCase (fun j => μ (φ j)) m _ Q hm (fun j => mass _)
      (fun k _ => lim k) ha hp hl
    exact ⟨ψ,hψ,completeSplit _ hs⟩

private theorem q_scale (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c : ℝ} (hc : 0 < c) (h : ∀ s, ν.real s = c * μ.real s) (r : ℝ) :
    concentration μ r = concentration ν r / c := by
  apply le_antisymm
  · apply ciSup_le
    intro y
    rw [le_div_iff₀' hc, ← h]
    exact ball_le ν r y
  · rw [div_le_iff₀' hc]
    apply ciSup_le
    intro y
    rw [h]
    exact mul_le_mul_of_nonneg_left (ball_le μ r y) hc.le

private theorem unscale {f g c : ℕ → ℝ} {x : ℝ} (hg : Tendsto g atTop (𝓝 x))
    (tc : Tendsto c atTop (𝓝 1)) (h : ∀ j, f j = g j / c j) :
    Tendsto f atTop (𝓝 x) := by
  have t := hg.div tc one_ne_zero
  rw [div_one] at t
  exact t.congr' (Eventually.of_forall fun j => (h j).symm)

private theorem transferSplit (μ ν : ℕ → Measure (E d))
    [∀ j, IsFiniteMeasure (μ j)] [∀ j, IsFiniteMeasure (ν j)]
    {c : ℕ → ℝ} (hc : ∀ j, 0 < c j) (tc : Tendsto c atTop (𝓝 1))
    (h : ∀ j s, (ν j).real s = c j * (μ j).real s)
    {m a : ℝ} (hs : Specs.FourVolumeAnalysis.AN17.fullSplit ν m a) :
    Specs.FourVolumeAnalysis.AN17.fullSplit μ m a := by
  obtain ⟨y,r,R,hr,tr,tg,ti,ta,to',_⟩ := hs
  have eq (j : ℕ) (s : Set (E d)) : (μ j).real s = (ν j).real s / c j :=
    (eq_div_iff (hc j).ne').mpr ((mul_comm _ _).trans (h j s).symm)
  apply completeSplit
  exact ⟨y,r,R,hr,tr,tg,unscale ti tc (fun j => eq j _),
    unscale ta tc (fun j => eq j _),unscale to' tc (fun j => eq j _)⟩

theorem concentrationTrichotomyLimit :
    Specs.FourVolumeAnalysis.AN17.concentrationTrichotomyLimitType := by
  intro d μ _ m hm tm
  obtain ⟨N,hN⟩ := eventually_atTop.1 (tm.eventually (lt_mem_nhds hm))
  let M := fun j : ℕ => (μ (j + N)).real univ
  have hp (j : ℕ) : 0 < M j := hN (j + N) (Nat.le_add_left _ _)
  let c := fun j => m / M j
  have hc (j : ℕ) : 0 < c j := div_pos hm (hp j)
  have tc : Tendsto c atTop (𝓝 1) := by
    have tM : Tendsto M atTop (𝓝 m) := tm.comp (tendsto_add_atTop_nat N)
    have t := (tendsto_const_nhds (x := m)).div tM hm.ne'
    rw [div_self hm.ne'] at t
    exact t
  let ν := fun j => (c j).toNNReal • μ (j + N)
  have scale (j : ℕ) (s : Set (E d)) : (ν j).real s = c j * (μ (j + N)).real s := by
    simp only [ν, measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (hc j).le]
  have mass (j : ℕ) : (ν j).real univ = m := by
    rw [scale]
    exact div_mul_cancel₀ m (hp j).ne'
  obtain ⟨φ,Q,a,hφ,lim,ha,hl,hu,ht,hv,hs⟩ := concentrationTrichotomy ν m hm mass
  have tc' : Tendsto (fun j => c (φ j)) atTop (𝓝 1) := tc.comp hφ.tendsto_atTop
  have eq (r : ℝ) (j : ℕ) := q_scale (μ (φ j + N)) (ν (φ j)) (hc _) (scale _) r
  refine ⟨fun j => φ j + N,Q,a,fun _ _ h => Nat.add_lt_add_right (hφ h) N,
    fun k hk => unscale (lim k hk) tc' (eq k),ha,hl,hu,?_,?_,?_⟩
  · intro e
    obtain ⟨y,hy⟩ := ht e
    refine ⟨y, fun ε hε => ?_⟩
    obtain ⟨R,hR,hball⟩ := hy (ε / 2) (half_pos hε)
    refine ⟨R,hR,?_⟩
    have tl := tc'.mul_const (m - ε)
    rw [one_mul] at tl
    filter_upwards [hball, tl.eventually (gt_mem_nhds (show m - ε < m - ε / 2 by linarith))]
      with j hj hj'
    rw [scale] at hj
    exact lt_of_mul_lt_mul_left (hj'.trans hj) (hc (φ j)).le
  · intro e r hr
    exact unscale (hv e r hr) tc' (eq r)
  · intro h₁ h₂
    obtain ⟨ψ,hψ,hfull⟩ := hs h₁ h₂
    exact ⟨ψ,hψ,transferSplit (fun j => μ (φ (ψ j) + N)) (fun j => ν (φ (ψ j)))
      (c := fun j => c (φ (ψ j))) (fun j => hc _) (tc'.comp hψ.tendsto_atTop)
      (fun j => scale _) hfull⟩

end FourVolumeAnalysis.AN17
