import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D03_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_D03_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRecoverContinuous
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRecoverEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTLimitGeodesic

open MeasureTheory Filter Topology
open scoped unitInterval
noncomputable section
namespace A056.OT
namespace Stability

variable {X Z : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {i : X → Z} {m : ProbabilityMeasure X}

private lemma pull (hi : Isometry i) (μ : ProbabilityMeasure Z)
    (h : relativeEntropy μ (m.map i) ≠ ⊤) :
    ∃ a : Pp X 2 (by norm_num), a.law.map i = μ := by
  have := m.nonempty
  have := μ.nonempty
  obtain ⟨_, _, F, hf, _, ran, _⟩ := wpEmbedding hi 2 (by norm_num)
  have mem : LimitGeo.liftLaw μ ∈ Set.range F := by
    rw [ran]
    exact LimitGeo.supported hi m μ h
  obtain ⟨a, ha⟩ := mem
  exact ⟨a, by rw [← hf, ha]; rfl⟩

private lemma narrow (μ m : ProbabilityMeasure Z) (r : ℕ → Z → ℝ)
    (ν : ℕ → ProbabilityMeasure Z) (rc : ∀ j, Continuous (r j)) (rp : ∀ j x, 0 ≤ r j x)
    (hν : ∀ j, m.toMeasure.withDensity (fun x => ENNReal.ofReal (r j x)) = (ν j).toMeasure)
    (hμ : m.toMeasure.withDensity (fun x => ENNReal.ofReal (entropyDensity μ m x)) = μ.toMeasure)
    (hl : Tendsto (fun j => ∫ x, |entropyDensity μ m x - r j x| ∂m.toMeasure)
      atTop (𝓝 0)) : Tendsto ν atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g := entropyDensity μ m
  have gi : Integrable g m.toMeasure := Measure.integrable_toReal_rnDeriv
  have gm : Measurable g := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have gp (x) : 0 ≤ g x := ENNReal.toReal_nonneg
  have ht := hl.mul_const ‖f‖
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_dist tendsto_const_nhds
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => dist_nonneg) ?_)
  intro j
  have ri : Integrable (r j) m.toMeasure :=
    (rc j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have prod {u : Z → ℝ} (hu : Integrable u m.toMeasure) :
      Integrable (fun x => u x * f x) m.toMeasure :=
    hu.mul_bdd f.continuous.aestronglyMeasurable (Eventually.of_forall f.norm_coe_le_norm)
  change dist (∫ x, f x ∂μ.toMeasure) (∫ x, f x ∂(ν j).toMeasure) ≤ _
  rw [Real.dist_eq, ← hμ, ← hν j,
    integral_withDensity_eq_integral_toReal_smul gm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (rc j).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [← show g = entropyDensity μ m from rfl, ENNReal.toReal_ofReal (gp _),
    ENNReal.toReal_ofReal (rp j _), smul_eq_mul]
  rw [← integral_sub (prod gi) (prod ri), ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((prod gi).sub (prod ri)).abs ((gi.sub ri).abs.mul_const _) ?_)
  intro x
  simp only [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using f.norm_coe_le_norm x) (abs_nonneg _)

private def Regular (i : X → Z) (m : ProbabilityMeasure X) (a : Pp X 2 (by norm_num)) :=
  ∃ r : Z → ℝ, Continuous r ∧ (∀ x, 0 ≤ r x) ∧
    (∫ x, r x ∂(m.map i).toMeasure) = 1 ∧
    (m.map i).toMeasure.withDensity (fun x => ENNReal.ofReal (r x)) = (a.law.map i).toMeasure

private lemma approximate (hi : Isometry i) (a : Pp X 2 (by norm_num))
    (ha : relativeEntropy a.law m < ⊤) :
    ∃ u : ℕ → Pp X 2 (by norm_num), (∀ j, Regular i m (u j)) ∧
      (∀ j, relativeEntropy (u j).law m ≠ ⊤) ∧
      Tendsto (fun j => (u j).law.map i) atTop (𝓝 (a.law.map i)) ∧
      Tendsto (fun j => relativeEntropy (u j).law m) atTop (𝓝 (relativeEntropy a.law m)) := by
  obtain ⟨r, ν, rc, rp, rn, hw, hd, hl, he⟩ := recoverEntropy (a.law.map i) (m.map i)
    (by rwa [relativeEntropy_map_isometry hi])
  have hf (j) : relativeEntropy (ν j) (m.map i) ≠ ⊤ := by
    rw [relativeEntropy_density _ _ (rc j).measurable.aemeasurable
      (Eventually.of_forall (rp j)) (hw j), integral_real
      ((Real.Continuous.mul_log (rc j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    exact EReal.coe_ne_top _
  choose u hu using fun j => pull hi (ν j) (hf j)
  have eq (j) : relativeEntropy (u j).law m = relativeEntropy (ν j) (m.map i) := by
    rw [← relativeEntropy_map_isometry hi, hu]
  refine ⟨u, fun j => ⟨r j, rc j, rp j, rn j, by rw [hu]; exact hw j⟩,
    fun j => by rw [eq]; exact hf j, ?_, ?_⟩
  · simp_rw [hu]
    exact narrow _ _ r ν rc rp hw hd hl
  · simp_rw [eq]
    rwa [relativeEntropy_map_isometry hi] at he

variable {Y : ℕ → Type*} [∀ j, MetricSpace (Y j)] [∀ j, CompactSpace (Y j)]
  [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
  {e : ∀ j, Y j → Z} {n : ∀ j, ProbabilityMeasure (Y j)} {K : ℝ}

private lemma moving (hi : Isometry i) (he : ∀ j, Isometry (e j))
    (hm : Tendsto (fun j => (n j).map (e j)) atTop (𝓝 (m.map i)))
    (a : Pp X 2 (by norm_num)) (ha : Regular i m a) :
    ∃ u : ∀ j, Pp (Y j) 2 (by norm_num),
      (∀ j, relativeEntropy (u j).law (n j) < ⊤) ∧
      Tendsto (fun j => (u j).law.map (e j)) atTop (𝓝 (a.law.map i)) ∧
      Tendsto (fun j => relativeEntropy (u j).law (n j)) atTop (𝓝 (relativeEntropy a.law m)) := by
  obtain ⟨r, rc, rp, rn, hw⟩ := ha
  obtain ⟨_, μ, seqLaw, hμ, hs, hl, _, ht⟩ := recoverContinuous _ _ hm r rc rp rn
  have eq : μ.law = a.law.map i := ProbabilityMeasure.toMeasure_injective (hμ.trans hw)
  rw [eq] at hl ht
  rw [relativeEntropy_map_isometry hi] at ht
  let P := fun j => relativeEntropy (seqLaw j).law ((n j).map (e j)) ≠ ⊤
  have hp : ∀ᶠ j in atTop, P j := by
    filter_upwards [hs] with j hj
    unfold P
    rw [hj.2.2]
    exact EReal.coe_ne_top _
  have pick (j) : ∃ b : Pp (Y j) 2 (by norm_num),
      relativeEntropy b.law (n j) < ⊤ ∧ (P j → b.law.map (e j) = (seqLaw j).law) := by
    by_cases h : P j
    · obtain ⟨b, hb⟩ := pull (he j) (seqLaw j).law h
      refine ⟨b, ?_, fun _ => hb⟩
      rw [← relativeEntropy_map_isometry (he j), hb]
      exact lt_top_iff_ne_top.mpr h
    · refine ⟨LimitGeo.liftLaw (n j), ?_, fun h' => (h h').elim⟩
      change relativeEntropy (n j) (n j) < ⊤
      rw [relativeEntropy_self]
      simp
  choose u hu hu' using pick
  refine ⟨u, hu, hl.congr' ?_, ht.congr' ?_⟩
  · filter_upwards [hp] with j hj
    exact (hu' j hj).symm
  · filter_upwards [hp] with j hj
    rw [← relativeEntropy_map_isometry (he j) (u j).law, hu' j hj]

private def Joined (m : ProbabilityMeasure X) (K : ℝ) (a b : Pp X 2 (by norm_num)) :=
  ∃ γ : I → Pp X 2 (by norm_num), γ 0 = a ∧ γ 1 = b ∧ Spec.entropyPath m K γ

private lemma along (hc : WeakCDInfinity K m) (a b : Pp X 2 (by norm_num))
    (ha : relativeEntropy a.law m < ⊤) (hb : relativeEntropy b.law m < ⊤) :
    Joined m K a b := by
  obtain ⟨γ, ⟨h0, h1, hg⟩, ht⟩ := hc.2.2 a b
    ⟨lt_of_lt_of_le (by simp) (relativeEntropy_nonneg _ _), ha⟩
    ⟨lt_of_lt_of_le (by simp) (relativeEntropy_nonneg _ _), hb⟩
  refine ⟨γ, h0, h1, ?_⟩
  unfold Spec.entropyPath
  rw [h0, h1]
  exact ⟨hg, ht⟩

private lemma pass (hi : Isometry i) (he : ∀ j, Isometry (e j))
    (hm : Tendsto (fun j => (n j).map (e j)) atTop (𝓝 (m.map i)))
    (a b : Pp X 2 (by norm_num))
    (ha : relativeEntropy a.law m ≠ ⊤) (hb : relativeEntropy b.law m ≠ ⊤)
    (u v : ∀ j, Pp (Y j) 2 (by norm_num))
    (hu : Tendsto (fun j => (u j).law.map (e j)) atTop (𝓝 (a.law.map i)))
    (hv : Tendsto (fun j => (v j).law.map (e j)) atTop (𝓝 (b.law.map i)))
    (eu : Tendsto (fun j => relativeEntropy (u j).law (n j)) atTop (𝓝 (relativeEntropy a.law m)))
    (ev : Tendsto (fun j => relativeEntropy (v j).law (n j)) atTop (𝓝 (relativeEntropy b.law m)))
    (h : ∀ j, Joined (n j) K (u j) (v j)) : Joined m K a b := by
  unfold Joined at h
  choose γ h0 h1 hg using h
  refine limitGeodesic hi he m n K a b γ hm hg ?_ ?_ ha hb ?_ ?_
  · simpa only [h0] using hu
  · simpa only [h1] using hv
  · simpa only [h0] using eu
  · simpa only [h1] using ev

end Stability
open Stability

theorem compactStability : Spec.compactStability := by
  intro Z X Y _ _ _ _ _ _ _ _ _ _ _ _ i e hi he _ _ geo m n K pos _ hm hc
  refine ⟨geo, pos, ?_⟩
  intro a b ha hb
  obtain ⟨u, ru, fu, lu, eu⟩ := approximate hi a ha.2
  obtain ⟨v, rv, fv, lv, ev⟩ := approximate hi b hb.2
  have h (k : ℕ) : Joined m K (u k) (v k) := by
    obtain ⟨p, fp, lp, ep⟩ := moving hi he hm _ (ru k)
    obtain ⟨q, fq, lq, eq⟩ := moving hi he hm _ (rv k)
    exact pass hi he hm _ _ (fu k) (fv k) p q lp lq ep eq
      (fun j => along (hc j) _ _ (fp j) (fq j))
  obtain ⟨γ, h0, h1, hg⟩ := pass (Y := fun _ => X) (e := fun _ => i)
    (n := fun _ => m) hi (fun _ => hi) tendsto_const_nhds a b ha.2.ne hb.2.ne
    u v lu lv eu ev h
  unfold Spec.entropyPath at hg
  rw [h0, h1] at hg
  exact ⟨γ, ⟨h0, h1, hg.1⟩, hg.2⟩

end A056.OT
