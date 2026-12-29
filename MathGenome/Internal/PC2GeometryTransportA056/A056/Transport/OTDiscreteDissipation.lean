import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDiscreteDissipation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTStepEnvelope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

open MeasureTheory Set Filter
open scoped Topology
namespace A056.Transport
noncomputable section
universe u
variable {Z : Type u} [MetricSpace Z] {F : Z → EReal} {x y : Z} {τ : ℝ}

private theorem envelopeIntegral (h : IsEnergy F) (hn : ∀ y, 0 ≤ F y)
    (hc : ∀ c : ℝ, IsCompact {y | F y ≤ (c : EReal)}) (hx : F x ≠ ⊤) (ht : 0 < τ) :
    let g := fun r => Real.sqrt (-2 * deriv (stepEnvelope F x) r) ^ 2
    IntegrableOn g (Ioc 0 τ) ∧
      (∫ r in Ioc 0 τ, g r) = -2 * (stepEnvelope F x τ - (F x).toReal) := by
  intro g
  let m := stepEnvelope F x
  obtain ⟨ex, bound, lim, lip⟩ := stepEnvelopeTheorem h hn hc hx
  have eq (r : ℝ) (hr : 0 < r) : g r = -2 * deriv m r := by
    apply Real.sq_sqrt
    by_cases hd : DifferentiableAt ℝ m r
    · obtain ⟨z, hz⟩ := ex r hr
      rw [(bound r hr z hz).2.2.2 hd, neg_div, neg_mul_neg]
      positivity
    · rw [deriv_zero_of_not_differentiableAt hd, mul_zero]
  have cut (e : ℝ) (he : 0 < e) (le : e ≤ τ) :
      IntegrableOn g (Ioc e τ) ∧ (∫ r in Ioc e τ, g r) = -2 * (m τ - m e) := by
    have sub : uIcc e τ ⊆ Ioi 0 := by
      rw [uIcc_of_le le]
      exact fun r hr => he.trans_le hr.1
    obtain ⟨K,hK⟩ := (lip.mono sub).exists_lipschitzOnWith_of_compact isCompact_uIcc
    have ac := hK.absolutelyContinuousOnInterval
    have E : EqOn g (fun r => -2 * deriv m r) (Ioc e τ) :=
      fun r hr => eq r (he.trans hr.1)
    constructor
    · exact IntegrableOn.congr_fun (ac.intervalIntegrable_deriv.1.const_mul (-2 : ℝ)) E.symm measurableSet_Ioc
    · rw [setIntegral_congr_fun measurableSet_Ioc E, integral_const_mul,
        ← intervalIntegral.integral_of_le le, ac.integral_deriv_eq_sub]
  let φ := fun e : ℝ => if 0 < e ∧ e ≤ τ then Ioc e τ else ∅
  have cov : AECover (volume.restrict (Ioc 0 τ)) (𝓝[>] 0) φ := by
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr.1)]
        with e he er
      rw [show φ e = Ioc e τ from ite_eq_left ⟨he, le_trans (le_of_lt er) hr.2⟩]
      exact ⟨er,hr.2⟩
    · intro e
      unfold φ
      split <;> simp
  have hi : ∀ e, IntegrableOn g (φ e) (volume.restrict (Ioc 0 τ)) := by
    intro e
    unfold φ
    split
    · next he => exact (cut e he.1 he.2).1.restrict
    · simp
  have hl : Tendsto (fun e => ∫ r in φ e, g r ∂volume.restrict (Ioc 0 τ))
      (𝓝[>] 0) (𝓝 (-2 * (m τ - (F x).toReal))) := by
    refine (tendsto_const_nhds.mul (tendsto_const_nhds.sub lim)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
      with e he et
    have he' : 0 < e := he
    have et' : e ≤ τ := le_of_lt et
    rw [show φ e = Ioc e τ from ite_eq_left ⟨he', et'⟩, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_left he'.le), (cut e he' et').2]
  have hi' := cov.integrable_of_integral_tendsto_of_nonneg_ae _ hi
    (ae_of_all _ fun r => sq_nonneg _) hl
  exact ⟨hi', cov.integral_eq_of_tendsto _ hi' hl⟩

theorem measurable_meshControl {g : ℕ → ℝ → ℝ} (hg : ∀ k, Measurable (g k)) :
    Measurable (meshControl τ g) := by
  let G := fun p : ℝ × ℕ => if p.2 * τ < p.1 then g p.2 (p.1 - p.2 * τ) else 0
  have hm : Measurable G := by
    apply measurable_from_prod_countable_left
    intro k
    dsimp [G]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      ((hg k).comp (measurable_id.sub measurable_const)) measurable_const
  have hf : Measurable (fun t : ℝ => ⌊t / τ⌋₊) :=
    (Nat.floor_mono (R := ℝ)).measurable.comp (measurable_id.div_const τ)
  exact hm.comp (measurable_id.prodMk hf)

theorem meshControl_cell (ht : 0 < τ) {k : ℕ} {t : ℝ}
    (h : t ∈ Ioo (k * τ) ((↑k + 1) * τ)) (g : ℕ → ℝ → ℝ) :
    meshControl τ g t = g k (t - k * τ) := by
  have tp := lt_of_le_of_lt (by positivity : 0 ≤ (k : ℝ) * τ) h.1
  have hf := (Nat.floor_eq_iff (div_nonneg tp.le ht.le) (n := k)).mpr
    ⟨(le_div_iff₀ ht).mpr h.1.le, (div_lt_iff₀ ht).mpr h.2⟩
  simp [meshControl, hf, h.1]

private theorem translateCell (ht : 0 < τ) {k : ℕ} {f g : ℝ → ℝ}
    (hi : IntegrableOn g (Ioc 0 τ))
    (he : ∀ t ∈ Ioo (k * τ) ((↑k + 1) * τ), f t = g (t - k * τ)) :
    IntegrableOn f (Ioc (k * τ) ((↑(k+1 : ℕ)) * τ)) ∧
    (∫ t in Ioc (k * τ) ((↑(k+1 : ℕ)) * τ), f t) = ∫ t in Ioc 0 τ, g t := by
  rw [Nat.cast_add, Nat.cast_one]
  have hab : (k : ℝ) * τ ≤ (k + 1 : ℝ) * τ := by linarith
  have ae : f =ᵐ[volume.restrict (Ioc (k * τ) ((↑k + 1) * τ))] fun t => g (t - k * τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (Measure.ae_ne volume ((↑k + 1) * τ))] with t ht' hn
    exact he t ⟨ht'.1, lt_of_le_of_ne ht'.2 hn⟩
  constructor
  · apply IntegrableOn.congr_fun_ae _ ae.symm
    have tr := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hi).comp_sub_right
      (k * τ)
    rw [zero_add, show τ + k * τ = ((k : ℝ) + 1) * τ by ring] at tr
    exact tr.1
  · rw [integral_congr_ae ae, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_right g, sub_self,
      show ((k : ℝ) + 1) * τ - k * τ = τ by ring, intervalIntegral.integral_of_le ht.le]

private theorem joinCells {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hi : IntegrableOn f (Ioc a b)) (hj : IntegrableOn f (Ioc b c)) :
    IntegrableOn f (Ioc a c) ∧ (∫ r in Ioc a c, f r) =
      (∫ r in Ioc a b, f r) + ∫ r in Ioc b c, f r := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact ⟨hi.union hj, setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ =>
    (not_lt_of_ge h₁.2) h₂.1) measurableSet_Ioc hi hj⟩

private theorem meshDist (X : ℕ → Z) (ht : 0 < τ) {n m : ℕ} (h : n ≤ m) :
    IntegrableOn (meshSpeed X τ) (Ioc (n * τ) (m * τ)) ∧
    dist (X n) (X m) ≤ ∫ r in Ioc (n * τ) (m * τ), meshSpeed X τ r := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    let d := dist (X k) (X (k+1))
    obtain ⟨hi,he⟩ := translateCell (k := k) (f := meshSpeed X τ) (g := fun _ => d / τ)
      ht (integrableOn_const (by simp [Real.volume_Ioc])) (fun t h => meshControl_cell ht h
        (fun j _ => dist (X j) (X (j+1)) / τ))
    have hh : (∫ _ in Ioc 0 τ, d / τ) = d := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht.le, sub_zero]
      field_simp
    obtain ⟨hi',he'⟩ := joinCells (by gcongr : (n : ℝ) * τ ≤ k * τ)
      (by gcongr; omega : (k : ℝ) * τ ≤ (↑(k+1 : ℕ)) * τ) ih.1 hi
    refine ⟨hi', ?_⟩
    rw [he',he,hh]
    exact (dist_triangle _ (X k) _).trans (add_le_add_left ih.2 _)

theorem meshIncrement (X : ℕ → Z) (ht : 0 < τ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (meshCurve X τ s) (meshCurve X τ t) ≤ ∫ r in Ioc (s - τ) t, meshSpeed X τ r := by
  let n := ⌊s / τ⌋₊
  let m := ⌊t / τ⌋₊
  have hm : n ≤ m := Nat.floor_mono (div_le_div_of_nonneg_right hst ht.le)
  have hi : IntegrableOn (meshSpeed X τ) (Ioc (s - τ) t) := by
    have hp := (meshDist X ht (Nat.zero_le (m+1))).1
    rw [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] at hp
    have hz : IntegrableOn (meshSpeed X τ) (Ioc (s - τ) 0) := by
      refine IntegrableOn.congr_fun (integrableOn_const (C := (0 : ℝ)) (by simp [Real.volume_Ioc])) ?_ measurableSet_Ioc
      intro r hr
      have hn : ¬ (⌊r / τ⌋₊ : ℝ) * τ < r := not_lt.mpr (hr.2.trans (by positivity))
      simp [meshSpeed, meshControl, hn]
    apply (hz.union hp).mono_set
    intro r hr
    rcases le_or_gt r 0 with h|h
    · exact Or.inl ⟨hr.1,h⟩
    · exact Or.inr ⟨h,hr.2.trans ((div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (t / τ))).le⟩
  refine (meshDist X ht hm).2.trans (setIntegral_mono_set hi ?_ ?_)
  · apply ae_of_all
    intro r
    simp only [meshSpeed, meshControl, Pi.zero_apply]
    split <;> positivity
  · have h₁ : s < ((n : ℝ) + 1) * τ := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
    have h₂ : (m : ℝ) * τ ≤ t := (le_div_iff₀ ht).mp
      (Nat.floor_le (div_nonneg (hs.trans hst) ht.le))
    exact ae_of_all _ fun _ hr => ⟨lt_of_le_of_lt (by linarith : s - τ ≤ n * τ) hr.1,
      hr.2.trans h₂⟩

theorem discreteDissipation : Expected.discreteDissipation.{u} := by
  intro Z inst F x τ h hn hc hx ht
  constructor
  · let D := {z // F z ≠ ⊤}
    have ex : ∀ z : D, ∃ w : D, StepMin F z.val τ w.val := by
      intro z
      obtain ⟨w, hw⟩ := (stepEnvelopeTheorem h hn hc z.property).1 τ ht
      exact ⟨⟨w,hw.1⟩,hw⟩
    choose nextStep hnext using ex
    let Y : ℕ → D := Nat.rec ⟨x,hx⟩ (fun _ z => nextStep z)
    exact ⟨fun k => (Y k).val, rfl, fun k => hnext (Y k)⟩
  intro X hX
  refine ⟨measurable_meshControl (fun _ => measurable_const),
    measurable_meshControl (fun k => (measurable_const.mul
      (measurable_deriv (stepEnvelope F (X k)))).sqrt), ?_,
    fun _ _ hs hst => meshIncrement X ht hs hst⟩
  intro k
  induction k with
  | zero => simp [hX.1]
  | succ k ih =>
    have hf : F (X k) ≠ ⊤ := by
      cases k with
      | zero => rwa [hX.1]
      | succ j => exact (hX.2 j).1
    let d := dist (X k) (X (k+1))
    let g := fun r => Real.sqrt (-2 * deriv (stepEnvelope F (X k)) r) ^ 2
    let f := fun r => meshSpeed X τ r ^ 2 + meshSlope F X τ r ^ 2
    obtain ⟨hi,he⟩ := envelopeIntegral h hn hc hf ht
    have ci : IntegrableOn (fun _ => (d / τ)^2) (Ioc 0 τ) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    obtain ⟨hj,ej⟩ := translateCell (k := k) (f := f) (g := fun r => (d / τ)^2 + g r)
      ht (ci.add hi) (by
        intro r hr
        unfold f meshSpeed meshSlope
        rw [meshControl_cell ht hr, meshControl_cell ht hr]
        )
    obtain ⟨hall,eall⟩ := joinCells (by positivity : 0 ≤ (k : ℝ) * τ)
      (by gcongr; omega : (k : ℝ) * τ ≤ (↑(k+1 : ℕ)) * τ) ih.1 hj
    refine ⟨hall, ?_⟩
    change (F (X (k+1))).toReal + 1/2 * (∫ r in Ioc 0 ((↑(k+1 : ℕ)) * τ), f r) = _
    change (∫ r in Ioc 0 τ, g r) = _ at he
    rw [(hX.2 k).value, stepCost] at he
    rw [integral_add ci hi, he, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le ht.le, sub_zero] at ej
    have prev : (F (X k)).toReal + 1/2 * (∫ r in Ioc 0 (k * τ), f r) = _ := ih.2
    rw [eall, ej, ← prev]
    unfold d
    field_simp
    ring

end
end A056.Transport
