import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMovementLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDiscreteDissipation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCurveCompactness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTWeakControls
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_01

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace A056.Transport
noncomputable section
universe u
variable {Z : Type u} [MetricSpace Z] {F : Z → EReal} {x : Z} {τ : ℝ} {X : ℕ → Z}

private abbrev μpos := volume.restrict (Ioi (0 : ℝ))

private theorem speedPos (ht : 0 < τ) (X : ℕ → Z) (r : ℝ) : 0 ≤ meshSpeed X τ r := by
  simp only [meshSpeed, meshControl]
  split <;> positivity

private theorem energyBound (ht : 0 < τ) (hx : F x ≠ ⊤)
    (hX : MinimizingSteps F x τ X) (k : ℕ) :
    F (X k) ≠ ⊤ ∧ (F (X k)).toReal ≤ (F x).toReal := by
  induction k with
  | zero => rw [hX.1]; exact ⟨hx, le_rfl⟩
  | succ k ih =>
    have h := (hX.2 k).2 _ ih.1
    simp [stepCost] at h
    exact ⟨(hX.2 k).1, (le_add_of_nonneg_right (by positivity)).trans (h.trans ih.2)⟩

private theorem speedBound (h : IsEnergy F) (hn : ∀ y, 0 ≤ F y)
    (hc : ∀ c : ℝ, IsCompact {y | F y ≤ (c : EReal)}) (hx : F x ≠ ⊤)
    (ht : 0 < τ) (hX : MinimizingSteps F x τ X) :
    MemLp (meshSpeed X τ) 2 μpos ∧
      (∫ r, meshSpeed X τ r ^ 2 ∂μpos) ≤ 2 * (F x).toReal := by
  obtain ⟨hm, _, hd, _⟩ := (discreteDissipation h hn hc hx ht).2 X hX
  let a := meshSpeed X τ
  let A := fun r => a r ^ 2
  let D := fun r => A r + meshSlope F X τ r ^ 2
  let S := fun k : ℕ => Ioc 0 (k * τ)
  have cov : AECover μpos atTop S := by
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const ht).eventually
        (eventually_ge_atTop r)] with k hk
      exact ⟨hr,hk⟩
    · exact fun k => measurableSet_Ioc
  have hi (k : ℕ) : IntegrableOn A (S k) volume := by
    apply (show IntegrableOn D (S k) volume from (hd k).1).mono'
      (hm.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun r => by simp [D,A,a,Real.norm_eq_abs,sq_nonneg]
  have hb : ∀ᶠ k in atTop, (∫ r in S k, A r ∂μpos) ≤ 2 * (F x).toReal := by
    apply Eventually.of_forall
    intro k
    rw [μpos, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show S k ⊆ Ioi 0 from fun _ hr => hr.1)]
    refine (integral_mono (hi k) (show IntegrableOn D (S k) volume from (hd k).1)
      (fun r => le_add_of_nonneg_right (sq_nonneg _))).trans ?_
    change (∫ r in Ioc 0 (k * τ), meshSpeed X τ r ^ 2 + meshSlope F X τ r ^ 2) ≤ _
    linarith [(hd k).2, EReal.toReal_nonneg (hn (X k))]
  have ia : Integrable A μpos := cov.integrable_of_integral_bounded_of_nonneg_ae _
    (fun k => (hi k).restrict) (ae_of_all _ fun _ => sq_nonneg _) hb
  exact ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ia,
    le_of_tendsto (cov.integral_tendsto_of_countably_generated ia) hb⟩

private theorem intervalBound {a : ℝ → ℝ} {C s t : ℝ} (ha : MemLp a 2 μpos)
    (hp : ∀ r, 0 ≤ a r) (hb : (∫ r, a r ^ 2 ∂μpos) ≤ C) (hst : s ≤ t) :
    (∫ r in Ioc s t, a r ∂μpos) ≤ Real.sqrt C * Real.sqrt (t-s) := by
  let : IsFiniteMeasure (μpos.restrict (Ioc s t)) := ⟨by simp⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μpos.restrict (Ioc s t))
    (f := a) (g := fun _ => 1) Real.HolderConjugate.two_two
    (ae_of_all _ hp) (ae_of_all _ fun _ => zero_le_one)
    (by simpa using ha.restrict (Ioc s t)) (memLp_const _)
  simp only [mul_one, one_pow, ← Real.sqrt_eq_rpow, Real.rpow_two,
    setIntegral_const, smul_eq_mul] at h
  refine h.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · exact (setIntegral_le_integral ha.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).trans hb
  · rw [← Real.volume_real_Ioc_of_le hst]
    exact ENNReal.toReal_mono (show volume (Ioc s t) ≠ ⊤ by simp [Real.volume_Ioc]) (Measure.restrict_le_self _)

private theorem meshEstimate (ht : 0 < τ) (X : ℕ → Z) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    dist (meshCurve X τ s) (meshCurve X τ t) ≤
      ∫ r in Ioc (s-τ) t, meshSpeed X τ r ∂μpos := by
  rw [μpos, Measure.restrict_restrict measurableSet_Ioc, inter_comm,
    ← Measure.restrict_restrict measurableSet_Ioi]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro r hr
    have hn : ¬ (⌊r / τ⌋₊ : ℝ) * τ < r :=
      not_lt.mpr ((not_lt.mp hr).trans (by positivity))
    simp [meshSpeed, meshControl, hn])]
  exact meshIncrement X ht hs hst

private theorem meshError (ht : 0 < τ) {C s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ha : MemLp (meshSpeed X τ) 2 μpos)
    (hb : (∫ r, meshSpeed X τ r ^ 2 ∂μpos) ≤ C) :
    dist (meshCurve X τ s) (meshCurve X τ t) ≤
      Real.sqrt C * Real.sqrt τ + ∫ r in Ioc s t, meshSpeed X τ r ∂μpos := by
  have hi (u v : ℝ) : IntegrableOn (meshSpeed X τ) (Ioc u v) μpos := by
    let : IsFiniteMeasure (μpos.restrict (Ioc u v)) := ⟨by simp⟩
    exact (ha.restrict _).integrable (by norm_num)
  have hle := sub_le_self s ht.le
  have he := meshEstimate ht X hs hst
  rw [← Ioc_union_Ioc_eq_Ioc hle hst, setIntegral_union
    (disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1)
    measurableSet_Ioc (hi _ _) (hi _ _)] at he
  have h' := intervalBound ha (speedPos ht X) hb hle
  rw [sub_sub_cancel] at h'
  exact he.trans (add_le_add_left h' _)

private theorem envelopeAE {m : ℝ → ℝ} (h : LocallyLipschitzOn (Ioi 0) m) (ht : 0 < τ) :
    ∀ᵐ r, 0 < r → r ≤ τ → DifferentiableAt ℝ m r := by
  have H (n : ℕ) : ∀ᵐ r, r ∈ uIcc (1 / (n+1 : ℝ)) τ → DifferentiableAt ℝ m r := by
    have sub : uIcc (1 / (n+1 : ℝ)) τ ⊆ Ioi 0 := by
      intro r hr
      exact lt_of_lt_of_le (lt_min (by positivity) ht) hr.1
    obtain ⟨_,hl⟩ := (h.mono sub).exists_lipschitzOnWith_of_compact isCompact_uIcc
    exact hl.absolutelyContinuousOnInterval.ae_differentiableAt
  filter_upwards [ae_all_iff.mpr H] with r hr
  intro hp hle
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
  exact hr n (Icc_subset_uIcc ⟨hn.le, hle⟩)

private theorem nearbySlope (h : IsEnergy F) (hn : ∀ y, 0 ≤ F y)
    (hc : ∀ c : ℝ, IsCompact {y | F y ≤ (c : EReal)}) (hx : F x ≠ ⊤)
    (ht : 0 < τ) (hX : MinimizingSteps F x τ X) :
    ∀ᵐ t ∂μpos, ∃ y, dist y (meshCurve X τ t) ≤ Real.sqrt (2 * τ * (F x).toReal) ∧
      descendingSlope F y ≤ ENNReal.ofReal (meshSlope F X τ t) := by
  have H (k : ℕ) : ∀ᵐ t, t ≠ k * τ ∧
      (0 < t - k * τ → t - k * τ ≤ τ →
      DifferentiableAt ℝ (stepEnvelope F (X k)) (t - k * τ)) := by
    have he := stepEnvelopeTheorem h hn hc (energyBound ht hx hX k).1
    exact (Measure.ae_ne volume (k * τ)).and
      ((measurePreserving_sub_right volume (k * τ)).quasiMeasurePreserving.ae
        (envelopeAE he.2.2.2 ht))
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (ae_all_iff.mpr H)]
    with t hp hd
  let k := ⌊t / τ⌋₊
  let r := t - k * τ
  have hlo : (k : ℝ) * τ < t := lt_of_le_of_ne
    ((le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (le_of_lt hp) ht.le))) (hd k).1.symm
  have hhi : t < (k + 1 : ℝ) * τ := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have hr : 0 < r := sub_pos.mpr hlo
  have hr' : r ≤ τ := by unfold r; linarith
  obtain ⟨hf,hb⟩ := energyBound ht hx hX k
  obtain ⟨ex,bound,_⟩ := stepEnvelopeTheorem h hn hc hf
  obtain ⟨y,hy⟩ := ex r hr
  obtain ⟨_,hdist,hsl,hder⟩ := bound r hr y hy
  refine ⟨y, ?_, hsl.trans ?_⟩
  · change dist y (X k) ≤ _
    rw [dist_comm]
    apply Real.le_sqrt_of_sq_le
    exact hdist.trans (mul_le_mul (by gcongr) hb (EReal.toReal_nonneg (hn _)) (by positivity))
  · apply ENNReal.ofReal_le_ofReal
    unfold meshSlope
    rw [meshControl_cell ht ⟨hlo,hhi⟩]
    change dist (X k) y / r ≤ Real.sqrt (-2 * deriv (stepEnvelope F (X k)) r)
    rw [hder ((hd k).2 hr hr')]
    apply Real.le_sqrt_of_sq_le
    exact le_of_eq (by field_simp)

private theorem slopeLimit {σ : ℕ → ℝ} {Y : ℕ → ℕ → Z} {f : ℝ → Z}
    (h : IsEnergy F) (hn : ∀ y, 0 ≤ F y)
    (hc : ∀ c : ℝ, IsCompact {y | F y ≤ (c : EReal)}) (hx : F x ≠ ⊤)
    (hg : LowerSemicontinuous (descendingSlope F))
    (ht : ∀ j, 0 < σ j) (hz : Tendsto σ atTop (𝓝 0))
    (hX : ∀ j, MinimizingSteps F x (σ j) (Y j))
    (hu : ∀ t : ℝ, 0 ≤ t → Tendsto (fun j => meshCurve (Y j) (σ j) t) atTop (𝓝 (f t))) :
    ∀ᵐ t ∂μpos, descendingSlope F (f t) ≤
      liminf (fun j => ENNReal.ofReal (meshSlope F (Y j) (σ j) t)) atTop := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_all_iff.mpr (fun j => nearbySlope h hn hc hx (ht j) (hX j))] with t ht' hall
  choose y hy using hall
  have hl : Tendsto y atTop (𝓝 (f t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hs := ((hz.const_mul 2).mul_const (F x).toReal).sqrt
    simp only [mul_zero, zero_mul, Real.sqrt_zero] at hs
    have H := hs.add (tendsto_iff_dist_tendsto_zero.mp (hu t (le_of_lt ht')))
    rw [zero_add] at H
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun j => (dist_triangle _ _ _).trans (add_le_add_left (hy j).1 _)) H
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hl.eventually (hg (f t) b hb)] with j hj
  exact hj.le.trans (hy j).2

private theorem limitControl {σ : ℕ → ℝ} {Y : ℕ → ℕ → Z} {f : ℝ → Z} {a : ℝ → ℝ}
    {C : ℝ} (ht : ∀ j, 0 < σ j) (hz : Tendsto σ atTop (𝓝 0))
    (hu : ∀ t : ℝ, 0 ≤ t → Tendsto (fun j => meshCurve (Y j) (σ j) t) atTop (𝓝 (f t)))
    (hb : ∀ j, MemLp (meshSpeed (Y j) (σ j)) 2 μpos ∧
      (∫ r, meshSpeed (Y j) (σ j) r ^ 2 ∂μpos) ≤ C)
    (hw : WeakControlLimit μpos (fun j => meshSpeed (Y j) (σ j)) a)
    {s t : ℝ} (hs : 0 ≤ s) : IsACControl 2 f s t a := by
  have hμ : volume.restrict (Ioo s t) ≤ μpos :=
    Measure.restrict_mono (fun _ hr => hs.trans_lt hr.1) le_rfl
  refine ⟨hw.1.mono_measure hμ, ae_mono hμ hw.2.1, ?_⟩
  intro u hu' v hv huv
  have hp := hs.trans hu'.1
  have hl := hw.2.2.2.1 (Ioc u v) measurableSet_Ioc
    (lt_of_le_of_lt (Measure.restrict_le_self _) (by simp [Real.volume_Ioc]))
  have he := (hz.sqrt.const_mul (Real.sqrt C)).add hl
  simp only [Real.sqrt_zero, mul_zero, zero_add] at he
  have H := le_of_tendsto_of_tendsto ((hu u hp).dist (hu v (hp.trans huv))) he
    (Eventually.of_forall fun j => meshError (ht j) hp huv (hb j).1 (hb j).2)
  rw [intervalIntegral.integral_of_le huv]
  rwa [μpos, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (show Ioc u v ⊆ Ioi 0 from fun _ hr => hp.trans_lt hr.1)] at H

theorem movementLimit : Expected.movementLimit.{u} := by
  intro Z inst F x τ X h hn hc hx hg ht hz hX
  let C := 2 * (F x).toReal
  let U := fun j => meshCurve (X j) (τ j)
  let A := fun j => meshSpeed (X j) (τ j)
  have hb (j : ℕ) : MemLp (A j) 2 μpos ∧ (∫ r, A j r ^ 2 ∂μpos) ≤ C :=
    speedBound h hn hc hx (ht j) (hX j)
  have hk : ∀ T : ℝ, 0 < T → ∃ K : Set Z, IsCompact K ∧
      ∀ j, ∀ t ∈ Icc 0 T, U j t ∈ K := by
    intro T _
    refine ⟨_, hc (F x).toReal, ?_⟩
    intro j t _
    obtain ⟨hf,he⟩ := energyBound (ht j) hx (hX j) ⌊t / τ j⌋₊
    change F (U j t) ≤ _
    rw [← EReal.coe_toReal (show F (U j t) ≠ ⊤ from hf) (h.2 _)]
    exact EReal.coe_le_coe_iff.mpr he
  have modU (j : ℕ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      dist (U j s) (U j t) ≤ Real.sqrt C * Real.sqrt (|s-t| + 2 * τ j) := by
    have hle := (sub_le_self s (ht j).le).trans hst
    refine (meshEstimate (ht j) (X j) hs hst).trans
      ((intervalBound (hb j).1 (speedPos (ht j) _) (hb j).2 hle).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    linarith [neg_le_abs (s-t), ht j]
  obtain ⟨φ,f,hφ,hf,hU⟩ := curveCompactness τ U ht hz hk (by
    intro T _
    refine ⟨Real.sqrt C, ?_⟩
    intro j t h₁ s h₂
    rcases le_total t s with hts|hst
    · exact modU j t s h₁.1 hts
    · rw [dist_comm, abs_sub_comm]
      exact modU j s t h₂.1 hst)
  obtain ⟨ψ,hψ,a,hw⟩ := weakControls (Ioi 0) (A ∘ φ)
    (fun j => (hb (φ j)).1) (fun j => ae_of_all _ (speedPos (ht (φ j)) _))
    ⟨C, fun j => (hb (φ j)).2⟩
  let ρ := φ ∘ ψ
  have hρ : StrictMono ρ := hφ.comp hψ
  have conv (T : ℝ) : TendstoUniformlyOn (U ∘ ρ) f atTop (Icc 0 T) :=
    fun u hu => hψ.tendsto_atTop.eventually (hU T u hu)
  have lim (t : ℝ) (hp : 0 ≤ t) : Tendsto (fun j => U (ρ j) t) atTop (𝓝 (f t)) :=
    (conv t).tendsto_at ⟨hp,le_rfl⟩
  have h0 : f 0 = x := by
    apply tendsto_nhds_unique (lim 0 le_rfl)
    exact tendsto_const_nhds.congr (fun j => by simp [U, meshCurve, (hX (ρ j)).1])
  have hz' := hz.comp hρ.tendsto_atTop
  refine ⟨ρ,f,a,hρ,h0,hf,conv,fun j => (hb (ρ j)).1,hw,?_,?_⟩
  · intro s t hs _
    have ha : IsACControl 2 f s t a :=
      limitControl (Y := X ∘ ρ) (fun j => ht (ρ j)) hz' lim (fun j => hb (ρ j)) hw hs
    exact ⟨ha,⟨a,ha⟩,(metricSpeed_minimal (by norm_num : (1 : ℝ≥0∞) ≤ 2) ha).2.2⟩
  · exact slopeLimit h hn hc hx hg (fun j => ht (ρ j)) hz' (fun j => hX (ρ j)) lim

end
end A056.Transport
