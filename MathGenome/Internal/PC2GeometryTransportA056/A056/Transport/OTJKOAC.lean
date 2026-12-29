import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOAC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_08
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTWeakControls
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTWpLSC

open MeasureTheory Filter Set Topology A056.Transport
noncomputable section
namespace A056.OT.JKO
variable {n : ℕ} {τ : ℝ} {μ : ℕ → Law n}

private def speed (τ : ℝ) (μ : ℕ → Law n) (t : ℝ) : ℝ :=
  Wp (curve τ μ t) (μ (⌊t / τ⌋₊ + 1)) / τ

private lemma speed_pos (h : 0 < τ) (μ : ℕ → Law n) (t : ℝ) :
    0 ≤ speed τ μ t := div_nonneg (wp_nonneg _ _) h.le

private lemma cell (h : 0 < τ) (μ : ℕ → Law n) (j : ℕ) :
    let S := Ico (j * τ) ((↑(j+1 : ℕ) : ℝ) * τ)
    MemLp (speed τ μ) 2 (volume.restrict S) ∧
    (∫ r in S, speed τ μ r) = Wp (μ j) (μ (j+1)) ∧
    (∫ r in S, speed τ μ r ^ 2) = 2 * penalty τ (μ j) (μ (j+1)) := by
  intro S
  have he : speed τ μ =ᵐ[volume.restrict S] fun _ => Wp (μ j) (μ (j+1)) / τ := by
    refine (ae_restrict_iff' measurableSet_Ico).2 ?_
    filter_upwards with t ht
    have hj := (Nat.floor_eq_iff (div_nonneg
      ((mul_nonneg (Nat.cast_nonneg j) h.le).trans ht.1) h.le)).2
      (show (j : ℝ) ≤ t / τ ∧ t / τ < j + 1 from
        ⟨(le_div_iff₀ h).2 ht.1, (div_lt_iff₀ h).2 (by simpa using ht.2)⟩)
    simp only [speed, curve, hj]
  have hv : volume.real S = τ := by
    simp [S, Real.volume_real_Ico, add_mul, max_eq_left h.le]
  refine ⟨MemLp.ae_eq he.symm (memLp_const _), ?_, ?_⟩
  · rw [MeasureTheory.integral_congr_ae he, setIntegral_const, hv, smul_eq_mul]
    field_simp
  · have he2 : (fun t => speed τ μ t ^ 2) =ᵐ[volume.restrict S] fun _ => (Wp (μ j) (μ (j+1)) / τ)^2 := he.pow_const 2
    rw [MeasureTheory.integral_congr_ae he2, setIntegral_const, hv, smul_eq_mul, penalty]
    field_simp

private lemma grid (h : 0 < τ) (μ : ℕ → Law n) (k : ℕ) :
    MemLp (speed τ μ) 2 (volume.restrict (Ico 0 (k * τ))) ∧
    (∫ r in Ico 0 (k * τ), speed τ μ r ^ 2) = 2 * action τ μ k := by
  induction k with
  | zero => simp [action]
  | succ k ih =>
    have hc := cell h μ k
    have hl : (k : ℝ) * τ ≤ ↑(k+1 : ℕ) * τ := by push_cast; nlinarith
    rw [← Ico_union_Ico_eq_Ico (mul_nonneg (Nat.cast_nonneg k) h.le) hl,
      Measure.restrict_union Ico_disjoint_Ico_same measurableSet_Ico]
    refine ⟨ih.1.add_measure hc.1, ?_⟩
    rw [integral_add_measure ih.1.integrable_sq hc.1.integrable_sq, ih.2, hc.2.2]
    simp [action, Finset.sum_range_succ, mul_add]

private lemma mesh_le (h : 0 < τ) {t : ℝ} (ht : 0 ≤ t) :
    (⌊t / τ⌋₊ : ℝ) * τ ≤ t :=
  (le_div_iff₀ h).mp (Nat.floor_le (div_nonneg ht h.le))

private lemma mesh_lt (h : 0 < τ) (t : ℝ) :
    t < (↑(⌊t / τ⌋₊ + 1 : ℕ) : ℝ) * τ := by
  push_cast
  exact (div_lt_iff₀ h).mp (Nat.lt_floor_add_one _)

private lemma local_bound (h : 0 < τ) (μ : ℕ → Law n) (T : ℝ) :
    MemLp (speed τ μ) 2 (volume.restrict (Icc 0 T)) ∧
    (∫ r in Icc 0 T, speed τ μ r ^ 2) ≤ 2 * action τ μ (⌊T / τ⌋₊ + 1) := by
  have hg := grid h μ (⌊T / τ⌋₊ + 1)
  rw [← restrict_Ico_eq_restrict_Icc]
  have sub := Ico_subset_Ico_right (b := (0 : ℝ)) (mesh_lt h T).le
  refine ⟨hg.1.mono_measure (Measure.restrict_mono sub le_rfl), ?_⟩
  exact (setIntegral_mono_set hg.1.integrable_sq
    (Eventually.of_forall fun r => sq_nonneg _) (Eventually.of_forall fun _ hx => sub hx)).trans_eq hg.2

private lemma grid_dist (h : 0 < τ) (μ : ℕ → Law n) {i j : ℕ} (hij : i ≤ j) :
    Wp (μ i) (μ j) ≤ ∫ r in Ico (i * τ) (j * τ), speed τ μ r := by
  induction j, hij using Nat.le_induction with
  | base => simp [← show dist (μ i) (μ i) = Wp (μ i) (μ i) from rfl]
  | succ k hik ih =>
    have hl : (k : ℝ) * τ ≤ ↑(k+1 : ℕ) * τ := by push_cast; nlinarith
    have hi : (i : ℝ) * τ ≤ k * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hik) h.le
    have hm : MemLp (speed τ μ) 2 (volume.restrict (Ico (i * τ) (k * τ))) :=
      (grid h μ k).1.mono_measure (Measure.restrict_mono
        (Ico_subset_Ico_left (mul_nonneg (Nat.cast_nonneg i) h.le)) le_rfl)
    have hc := cell h μ k
    rw [← Ico_union_Ico_eq_Ico hi hl, Measure.restrict_union Ico_disjoint_Ico_same measurableSet_Ico,
      integral_add_measure (hm.integrable one_le_two) (hc.1.integrable one_le_two), hc.2.1]
    exact (wp_triangle _ (μ k) _).trans (add_le_add ih le_rfl)

private lemma increment (h : 0 < τ) (μ : ℕ → Law n) {s t B : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hb : action τ μ (⌊s / τ⌋₊ + 1) ≤ B) :
    Wp (curve τ μ s) (curve τ μ t) ≤
      Real.sqrt (B * (2 * τ)) + ∫ r in Ico s t, speed τ μ r := by
  let i := ⌊s / τ⌋₊
  let j := ⌊t / τ⌋₊
  have hij : i ≤ j := Nat.floor_mono (div_le_div_of_nonneg_right hst h.le)
  change Wp (μ i) (μ j) ≤ _
  rcases hij.eq_or_lt with he | hl
  · rw [he, ← show dist (μ j) (μ j) = Wp (μ j) (μ j) from rfl, dist_self]
    exact add_nonneg (Real.sqrt_nonneg _) (MeasureTheory.integral_nonneg (speed_pos h μ))
  have hp : penalty τ (μ i) (μ (i+1)) ≤ B := by
    have ha : 0 ≤ action τ μ i :=
      Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (by positivity)
    change action τ μ (i+1) ≤ B at hb
    rw [action, Finset.sum_range_succ] at hb
    exact (le_add_of_nonneg_left ha).trans hb
  have hjump := Real.le_sqrt_of_sq_le ((div_le_iff₀ (by positivity : 0 < 2 * τ)).mp
    (show Wp (μ i) (μ (i+1)) ^ 2 / (2 * τ) ≤ B from hp))
  refine (wp_triangle _ (μ (i+1)) _).trans (add_le_add hjump ((grid_dist h μ hl).trans ?_))
  have hm : MemLp (speed τ μ) 2 (volume.restrict (Ico s t)) :=
    (local_bound h μ t).1.mono_measure (Measure.restrict_mono
      (show Ico s t ⊆ Icc 0 t from fun _ hx => ⟨hs.trans hx.1, hx.2.le⟩) le_rfl)
  exact setIntegral_mono_set (hm.integrable one_le_two) (Eventually.of_forall (speed_pos h μ))
    (Eventually.of_forall fun _ hx =>
      ⟨(mesh_lt h s).le.trans hx.1, hx.2.trans_le (mesh_le h (hs.trans hst))⟩)

private lemma bound {V : E n → ℝ} {m : Law n} {δ : ℕ → ℝ} {u : ℕ → ℕ → Law n}
    (hu : ∀ i, IsSequence V (δ i) m (u i)) (hd : Tendsto δ atTop (𝓝 0)) (T : ℝ) :
    ∃ B : ℝ, ∀ i, ∀ s ∈ Icc 0 T, action (δ i) (u i) (⌊s / δ i⌋₊ + 1) ≤ B := by
  obtain ⟨M, hM⟩ := hd.bddAbove_range
  let α := 1 / (8 * (T + M))
  refine ⟨if T + M = 0 then 0 else 2 * ((freeEnergy V m.law).toReal +
    2 * α * (secondMoment m.law).toReal + Real.log (gaussianMass n α).toReal), ?_⟩
  intro i s hs
  have ht := (hu i).1.2.2.1
  have hk : (↑(⌊s / δ i⌋₊ + 1 : ℕ) : ℝ) * δ i ≤ T + M := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ((mesh_le ht hs.1).trans hs.2) (hM (mem_range_self i))
  exact (uniform_estimates (hu i) _ _ hk).1.2

theorem limit_ac2 : Spec.limit_ac2 := by
  intro n V m δ u f hu hd hf
  let v := fun i => speed (δ i) (u i)
  have hp (i : ℕ) : 0 < δ i := (hu i).1.2.2.1
  have hv (T : ℝ) (hT : 0 ≤ T) : ∃ C : ℝ, ∀ i, (∫ r in Icc 0 T, v i r ^ 2) ≤ C := by
    obtain ⟨B,hB⟩ := bound hu hd T
    exact ⟨2 * B, fun i => (local_bound (hp i) (u i) T).2.trans
      (mul_le_mul_of_nonneg_left (hB i T ⟨hT, le_rfl⟩) (by norm_num))⟩
  obtain ⟨φ,hφ,g,hg⟩ := localWeakControls v
    (fun T _ i => (local_bound (hp i) (u i) T).1)
    (fun _ _ i => Eventually.of_forall (speed_pos (hp i) (u i))) hv
  intro a b ha hab
  have hw := hg b (ha.trans hab)
  have sub : Ioo a b ⊆ Icc 0 b := fun _ hx => ⟨ha.trans hx.1.le, hx.2.le⟩
  have hm := Measure.restrict_mono sub (le_refl (volume : Measure ℝ))
  refine ⟨g, hw.1.mono_measure hm, ae_mono hm hw.2.1, ?_⟩
  intro s hs t ht hst
  have hs0 := ha.trans hs.1
  have ht0 := ha.trans ht.1
  obtain ⟨B,hB⟩ := bound hu hd b
  have hi := hw.2.2.2.1 (Ico s t) measurableSet_Ico (measure_lt_top _ _)
  have sub' : Ico s t ⊆ Icc 0 b := fun _ hx => ⟨hs0.trans hx.1, hx.2.le.trans ht.2⟩
  simp only [Measure.restrict_restrict_of_subset sub', Function.comp_apply] at hi
  have he : Tendsto (fun i => Real.sqrt (B * (2 * δ (φ i)))) atTop (𝓝 0) := by
    simpa using (((hd.comp hφ.tendsto_atTop).const_mul (2 : ℝ)).const_mul B).sqrt
  have hsum := EReal.tendsto_coe.mpr (he.add hi)
  rw [zero_add] at hsum
  rw [intervalIntegral.integral_of_le hst, ← integral_Ico_eq_integral_Ioc]
  apply EReal.coe_le_coe_iff.mp
  let w := fun i => curve (δ (φ i)) (u (φ i))
  refine (wp_le_liminf (μ := fun i => w i s) (ν := fun i => w i t)
    ((hf s hs0).comp hφ.tendsto_atTop) ((hf t ht0).comp hφ.tendsto_atTop)).trans ?_
  refine (liminf_le_liminf ?_).trans_eq hsum.liminf_eq
  exact Eventually.of_forall fun i => EReal.coe_le_coe_iff.mpr
    (increment (hp (φ i)) (u (φ i)) hs0 hst (hB (φ i) s ⟨hs0, hs.2⟩))

end A056.OT.JKO
