import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PhasePerimeter
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PerimeterScaling
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LocalBVCompact
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ConstantDistribution

noncomputable section
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
namespace A056
namespace Phase
open BV PerimeterScaling Smoothing
variable {n : ℕ} {U : Set (E n)}

lemma rigidity {u : E n → ℝ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hu : L1Loc U u) (hz : bvVariation u U = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict U, u x = c := by
  apply constantFunction U u ho hc ((locallyIntegrableOn_iff ho.isLocallyClosed).2
    (fun K hs hk => hu K hk hs))
  intro v φ hφ hk hs
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have bound (w : E n) : (∫ x in U, u x * fderiv ℝ φ x w) ≤ 0 := by
    let X := fun _ : E n => w
    have ht : IsBVTest U (φ • X) :=
      ⟨h1.smul contDiff_const,hk.smul_right,(tsupport_smul_subset_left φ X).trans hs⟩
    obtain ⟨C,hC⟩ := ht.2.1.exists_bound_of_continuous ht.1.continuous
    have h := action_le (u := u) (by rw [hz]; simp) ht
      (show 0 < max C 1 by positivity) (fun x => (hC x).trans (le_max_left _ _))
    rw [hz,ENNReal.toReal_zero,mul_zero,← action_eq _ ht.2.2] at h
    have hd (x : E n) : divergence (φ • X) x = fderiv ℝ φ x w := by
      rw [div_smul h1 contDiff_const]
      simp [divergence]
    simpa only [hd] using h
  have h := bound (-v)
  simp only [map_neg,mul_neg,integral_neg] at h
  have eq := le_antisymm (bound v) (neg_nonpos.mp h)
  simp only [Pi.zero_apply,byFunction,List.length_singleton,pow_one,diff,smul_eq_mul,
    one_mul,neg_mul,integral_neg]
  rw [show (fun x => fderiv ℝ φ x v * u x) = (fun x => u x * fderiv ℝ φ x v)
    from funext fun _ => mul_comm _ _,eq,neg_zero]

lemma mono {u : E n → ℝ} {V : Set (E n)} (hs : V ⊆ U) :
    bvVariation u V ≤ bvVariation u U := by
  refine iSup_le fun X => iSup_le fun h => iSup_le fun b => ?_
  have H : IsBVTest U X := ⟨h.1,h.2.1,h.2.2.trans hs⟩
  refine le_iSup_of_le X (le_iSup_of_le H (le_iSup_of_le b ?_))
  rw [action_eq _ h.2.2,action_eq _ H.2.2]

lemma exclude {s : ℕ → Set (E n)} {u : E n → ℝ} {c : ℝ} {b : ℝ≥0∞}
    (ho : IsOpen U) (hf : volume U ≠ ⊤) (hb : 0 < b)
    (h : TendstoL1Loc U (fun j => characteristic (s j)) u)
    (hc : ∀ᵐ x ∂volume.restrict U, u x = c)
    (hpos : ∀ j, b ≤ volume (s j ∩ U)) (hneg : ∀ j, b ≤ volume (U \ s j)) : False := by
  obtain ⟨K,hK,hk,hs⟩ := ho.measurableSet.exists_isCompact_sdiff_lt hf hb.ne'
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  let g := fun j x => ‖characteristic (s j) x - c‖
  have he : u =ᵐ[volume.restrict K] fun _ => c :=
    ae_mono (Measure.restrict_mono hK le_rfl) hc
  have ht : Tendsto (fun j => ∫ x in K, g j x) atTop (𝓝 0) := by
    refine (h.2.2 K hk hK).congr' (Eventually.of_forall fun j => integral_congr_ae ?_)
    filter_upwards [he] with x hx
    simp only [g,hx]
  have t := (ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (2 : ℝ))).mul ht)).add
    (tendsto_const_nhds (x := volume (U \ K)))
  simp only [mul_zero,ENNReal.ofReal_zero,zero_add] at t
  apply hs.not_ge
  apply ge_of_tendsto t
  refine Eventually.of_forall fun j => ?_
  let A := {x | 1/2 ≤ g j x}
  have hA : b ≤ volume ((A ∩ K) ∪ (U \ K)) := by
    rcases le_total c (1/2) with hl|hl
    · apply (hpos j).trans
      apply measure_mono
      rintro x ⟨hx,hu⟩
      by_cases hy : x ∈ K
      · refine Or.inl ⟨?_,hy⟩
        change 1/2 ≤ ‖characteristic (s j) x - c‖
        rw [characteristic,indicator_of_mem hx,Real.norm_eq_abs]
        exact le_trans (by linarith : (1:ℝ)/2 ≤ 1-c) (le_abs_self _)
      exact Or.inr ⟨hu,hy⟩
    · apply (hneg j).trans
      apply measure_mono
      rintro x ⟨hu,hx⟩
      by_cases hy : x ∈ K
      · refine Or.inl ⟨?_,hy⟩
        change 1/2 ≤ ‖characteristic (s j) x - c‖
        rw [characteristic,indicator_of_notMem hx,zero_sub,norm_neg,Real.norm_eq_abs]
        exact hl.trans (le_abs_self _)
      exact Or.inr ⟨hu,hy⟩
  refine hA.trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
  rw [← Measure.restrict_apply' hk.measurableSet]
  have hi : Integrable (g j) (volume.restrict K) :=
    ((h.1 j K hk hK).integrable.sub (integrable_const c)).norm
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => norm_nonneg _) hi (1/2)
  change 1/2 * (volume.restrict K).real A ≤ _ at hm
  rw [measureReal_def] at hm
  exact (ENNReal.ofReal_toReal (measure_ne_top (volume.restrict K) A)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (by linarith))

lemma unit (U : Set (E n)) (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : volume U ≠ ⊤) (b : ℝ≥0∞) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : Set (E n), L1Loc U (characteristic s) →
      b ≤ volume (s ∩ U) → b ≤ volume (U \ s) →
      ENNReal.ofReal c ≤ bvVariation (characteristic s) U := by
  by_contra! bad
  let d := fun j : ℕ => (1 : ℝ) / (j + 1)
  choose s hi hp hm hv using fun j => bad (d j) (by unfold d; positivity)
  let v := fun j => characteristic (s j)
  have bound (V : Set (E n)) (_ : IsOpen V) (hk : IsCompact (closure V))
      (hs : closure V ⊆ U) :
      ∃ C : ℝ, ∀ j, (∫ x in V, ‖v j x‖) ≤ C ∧ bvVariation (v j) V ≤ ENNReal.ofReal C := by
    have : IsFiniteMeasure (volume.restrict V) :=
      isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hk.measure_lt_top).ne
    refine ⟨max (volume.real V) 1, fun j => ⟨?_,?_⟩⟩
    · apply le_trans _ (le_max_left _ _)
      have hi' : IntegrableOn (v j) V := (hi j _ hk hs).mono_set subset_closure
      have e : (∫ _ : E n in V, (1:ℝ)) = volume.real V := by simp
      rw [← e]
      apply integral_mono hi'.norm (integrable_const _)
      intro x
      by_cases hx : x ∈ s j <;> simp [v,characteristic,hx]
    · apply (mono (subset_closure.trans hs)).trans
      apply (hv j).le.trans
      apply ENNReal.ofReal_le_ofReal
      apply le_trans _ (le_max_right _ _)
      unfold d
      exact div_le_self (by norm_num) (by simp)
  obtain ⟨φ,u,hφ,ht⟩ := compactness ho v hi bound
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he := ENNReal.tendsto_ofReal (hd.comp hφ.tendsto_atTop)
  rw [ENNReal.ofReal_zero] at he
  have hz : bvVariation u U = 0 := by
    apply le_zero_iff.mp
    refine (lsc ht (Subset.rfl)).trans ?_
    exact (liminf_le_liminf (Eventually.of_forall fun j => (hv (φ j)).le)).trans he.liminf_eq.le
  obtain ⟨c,heq⟩ := rigidity ho hc ht.2.1 hz
  exact exclude (s := s ∘ φ) ho hf hb ht heq (fun j => hp (φ j)) (fun j => hm (φ j))

lemma zoomVariation [NeZero n] (x : E n) {r : ℝ} (hr : 0 < r) (s : Set (E n)) :
    bvVariation (characteristic (zoom x hr '' s)) (zoom x hr '' U) ≤
      (ENNReal.ofReal r ^ (n-1))⁻¹ * bvVariation (characteristic s) U := by
  refine iSup_le fun X => iSup_le fun h => iSup_le fun b => ?_
  have ht := pullTest x hr h
  rw [action_eq _ h.2.2,actionPull x hr s h.1,← action_eq _ ht.2.2,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (by rw [ENNReal.inv_ne_top]; positivity)]
  apply mul_le_mul_right
  refine le_iSup_of_le (X ∘ zoom x hr) (le_iSup_of_le ht ?_)
  exact le_iSup_of_le (show ∀ y, ‖(X ∘ zoom x hr) y‖ ≤ 1 from fun y => b _) le_rfl

end Phase

open PerimeterScaling in
theorem phasePerimeter : phasePerimeterSpec := by
  intro n hn a ha
  let B := ball (0 : E n) 1
  have hb : 0 < ENNReal.ofReal a * volume B :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ha).ne' (measure_ball_pos _ _ one_pos).ne'
  obtain ⟨c,hc,H⟩ := Phase.unit B isOpen_ball (convex_ball _ _).isPreconnected
    measure_ball_ne_top _ hb
  refine ⟨c,hc,?_⟩
  rintro Ω s ho hs μ ⟨D,hD,rfl⟩ x r hr hsub hp hm
  rw [← ((bvVariation_theorem ho hD.1).2.1 D hD).2.2 _ isOpen_ball hsub]
  let f := zoom x hr
  have eq : f '' ball x r = B := by
    ext z
    obtain ⟨y,rfl⟩ := f.surjective z
    rw [f.injective.mem_set_image]
    change y ∈ ball x r ↔ r⁻¹ • (y - x) ∈ ball (0 : E n) 1
    rw [mem_ball,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),inv_mul_lt_iff₀ hr,mul_one,dist_eq_norm]
  have hns : NullMeasurableSet (f '' s) (euclideanVolume n) := by
    rw [f.image_eq_preimage_symm]
    apply hs.2.1.preimage
    refine ⟨f.symm.measurable,?_⟩
    rw [mappedVolume x hr]
    intro A hA
    simp [hA]
  have scale (A : Set (E n)) (h : ENNReal.ofReal a * volume (ball x r) ≤ volume A) :
      ENNReal.ofReal a * volume B ≤ volume (f '' A) := by
    rw [← eq,show (f : E n → E n) = η x r from rfl,volumeScaling x hr,volumeScaling x hr,
      mul_left_comm]
    exact mul_le_mul_right h _
  have p := scale _ hp
  have m := scale _ hm
  rw [image_inter f.injective,eq] at p
  rw [image_sdiff f.injective,eq] at m
  have z := H _ (charLoc hns) p m
  rw [← eq] at z
  have t := z.trans (Phase.zoomVariation x hr s)
  rw [mul_comm]
  refine (mul_le_mul_right t _).trans ?_
  rw [ENNReal.mul_inv_cancel_left (by positivity) (by finiteness)]

end A056
