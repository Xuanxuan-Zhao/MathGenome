import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TruncationPrescription
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RareDivisors
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailLimits
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory TopologicalSpace
open scoped BigOperators Topology ENNReal

namespace ArithmeticShiftLaws.TruncationPrescription

noncomputable section

abbrev KernelConditions := TruncationPrescriptionSpec.KernelConditions
abbrev affineReading := TruncationPrescriptionSpec.affineReading
abbrev liftLabel := TruncationPrescriptionSpec.liftLabel
abbrev liftTruncation := TruncationPrescriptionSpec.liftTruncation

private theorem truncated_subtail (J f : ℕ → ℂ) (D K n : ℕ) (hDK : D ≤ K) :
    divisorSubtail J f (Set.Iic K) D n =
      truncatedConvolution J f K n - truncatedConvolution J f D n := by
  classical
  have hfilter :
      (n.divisors.filter (· ≤ K)).filter (· ≤ D) =
        n.divisors.filter (· ≤ D) := by
    ext r
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hDK⟩, h.2⟩⟩
  have htail :
      (n.divisors.filter (· ≤ K)).filter (fun r => ¬ r ≤ D) =
        n.divisors.filter (fun r => D < r ∧ r ∈ Set.Iic K) := by
    ext r
    simp only [Finset.mem_filter, Set.mem_Iic, not_le]
    tauto
  have h := Finset.sum_filter_add_sum_filter_not (n.divisors.filter (· ≤ K))
    (fun r => r ≤ D) (fun r => J r * f (n / r))
  rw [hfilter, htail] at h
  unfold divisorSubtail RareDivisorsSpec.divisorSubtail truncatedConvolution
    TailCriteriaSpec.truncatedConvolution
  apply eq_sub_of_add_eq
  rw [add_comm]
  convert h using 2
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext r
  simp only [Finset.mem_filter]


private theorem affine_truncated_subtail (a c d : ℕ+) (b : ℤ) (default : ℂ)
    (J f : ℕ → ℂ) (D K n : ℕ) (hDK : D ≤ K) :
    affineSubtail a c d b J f (Set.Iic K) D n =
      affineReading a b c d default (truncatedConvolution J f K) n -
        affineReading a b c d default (truncatedConvolution J f D) n := by
  let z : ℤ := ((a : ℕ) : ℤ) * n + b
  change ScaleReadingsSpec.signedScaleReading 0 c d (divisorSubtail J f (Set.Iic K) D) z =
    ScaleReadingsSpec.signedScaleReading default c d (truncatedConvolution J f K) z -
      ScaleReadingsSpec.signedScaleReading default c d (truncatedConvolution J f D) z
  unfold ScaleReadingsSpec.signedScaleReading CoreSpec.signedExtension
  by_cases hz : 0 < z
  · by_cases hd : (d : ℕ) ∣ z.toNat
    · simp [hz, hd, scaleReading_eq, truncated_subtail J f D K _ hDK]
    · simp [hz, hd, scaleReading_eq]
  · simp [hz]

private theorem all_restrictions_eventually {P : ℕ → Set ℕ → Prop}
    (h : ∀ S : ℕ → Set ℕ, ∀ᶠ D in atTop, P D (S D)) :
    ∀ᶠ D in atTop, ∀ S, P D S := by
  classical
  let S (D : ℕ) : Set ℕ :=
    if hD : ∃ S, ¬ P D S then Classical.choose hD else Set.univ
  filter_upwards [h S] with D hD s
  by_contra hbad
  have hex : ∃ s, ¬ P D s := ⟨s, hbad⟩
  exact Classical.choose_spec hex (by simpa only [S, dite_eq_left hex] using hD)

theorem affineTruncationBounds : TruncationPrescriptionSpec.affineTruncationBoundsStatement := by
  intro N f J a b c d default hN hJ
  dsimp only
  have htail (S : ℕ → ℕ → Set ℕ) (ε : ℝ) (hε : 0 < ε) :
      TailEventsNegligible N
        (fun j D => {n | ε < ‖affineSubtail a c d b J (f j) (S j D) D n‖}) := by
    rcases hJ with ⟨α, J₀, J₁, hα, hα', rfl, hf, hJ₀, hJ₁⟩ | hrare
    · exact affineSubtail_mixed α N J₀ J₁ f S a c d b hα hα' hN hf hJ₀ hJ₁ ε hε
    · exact affineSubtail_rare N J f S a c d b hN hrare ε hε
  constructor
  · intro ε hε η hη
    simpa only [affineSubtail_univ a c d b default, affineReading,
      TruncationPrescriptionSpec.affineReading, Complex.dist_eq] using
        (TailLimits.tailEvents_iff N hN.1 _).mp (htail (fun _ _ => Set.univ) ε hε) η hη
  · intro ε hε η hη
    have h (S : ℕ → Set ℕ) := (TailLimits.tailEvents_iff N hN.1 _).mp
      (htail (fun _ D => S D) ε hε) η hη
    have hu := all_restrictions_eventually
      (P := fun D S => ∀ᶠ j in atTop, (CoreSpec.uniformPrefix (N j) (hN.1 j) : Measure ℕ)
        {n | ε < ‖affineSubtail a c d b J (f j) S D n‖} ≤ η) h
    filter_upwards [hu] with D hD K hDK
    simpa only [affine_truncated_subtail a c d b default J _ D K _ hDK, Complex.dist_eq] using
      hD (Set.Iic K)

private theorem scaleReading_liftLabel (c d r : ℕ+) (f : ℕ → ℂ) (n : ℕ) :
    ScaleReadingsSpec.scaleReading (liftLabel c d r).1 (liftLabel c d r).2 f n =
      if (d : ℕ) ∣ n then
        ShiftLawSpec.divisibilityLift r f ((c : ℕ) * (n / (d : ℕ))) else 0 := by
  let g := Nat.gcd (c : ℕ) (r : ℕ)
  let C := (c : ℕ) / g
  let R := (r : ℕ) / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ c.pos
  have hc : g * C = (c : ℕ) := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hr : g * R = (r : ℕ) := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  rw [show ScaleReadingsSpec.scaleReading (liftLabel c d r).1 (liftLabel c d r).2 f n = _
    from scaleReading_eq f _ _ n]
  change (if (d : ℕ) * R ∣ n then f (C * n / ((d : ℕ) * R)) else 0) = _
  by_cases hd : (d : ℕ) ∣ n
  · obtain ⟨q, rfl⟩ := hd
    rw [ite_eq_left (Nat.dvd_mul_right _ _), Nat.mul_div_cancel_left _ d.pos]
    unfold ShiftLawSpec.divisibilityLift
    have hCR : C.Coprime R := Nat.gcd_div_gcd_div_gcd_of_pos_left c.pos
    have hcop : R.Coprime C := hCR.symm
    have hmul : C * ((d : ℕ) * q) = (d : ℕ) * (C * q) := by ac_rfl
    simp only [← hc, ← hr, Nat.mul_assoc g C q, Nat.mul_dvd_mul_iff_left hg,
      Nat.mul_div_mul_left _ _ hg, Nat.mul_dvd_mul_iff_left d.pos, hcop.dvd_mul_left, hmul,
      Nat.mul_div_mul_left _ _ d.pos]
  · rw [ite_eq_right hd, ite_eq_right (fun h => hd ((Nat.dvd_mul_right _ _).trans h))]

private theorem liftTruncation_eq (J f : ℕ → ℂ) (c d : ℕ+) (D n : ℕ) (hn : 0 < n) :
    liftTruncation J c d D (fun p => ScaleReadingsSpec.scaleReading p.1 p.2 f n) =
      ScaleReadingsSpec.scaleReading c d (truncatedConvolution J f D) n := by
  classical
  unfold liftTruncation TruncationPrescriptionSpec.liftTruncation
  rw [show ScaleReadingsSpec.scaleReading c d (truncatedConvolution J f D) n = _
    from scaleReading_eq (truncatedConvolution J f D) c d n]
  by_cases hd : (d : ℕ) ∣ n
  · rw [ite_eq_left hd, Nat.mul_div_assoc _ hd]
    let k := (c : ℕ) * (n / (d : ℕ))
    have hk : 0 < k :=
      Nat.mul_pos c.pos (Nat.div_pos (Nat.le_of_dvd hn hd) d.pos)
    calc
      _ = TailLimitsSpec.liftSum J D (fun r => ShiftLawSpec.divisibilityLift (1 * r) f k) := by
        simp only [scaleReading_liftLabel, hd, ite_true, one_mul, k]
      _ = _ := by
        simpa [ShiftLawSpec.divisibilityLift] using TailLimits.liftSum_divisibility J f 1 D k hk
  · rw [ite_eq_right hd]
    unfold TailLimitsSpec.liftSum
    apply Finset.sum_eq_zero
    intro r _
    split
    · rename_i hr
      have h := scaleReading_liftLabel c d ⟨r, hr⟩ f n
      rw [ite_eq_right hd] at h
      exact (congrArg (J r * ·) h).trans (mul_zero _)
    · rfl

private theorem prefix_nonpositive_eventually (N : ℕ → ℕ) (hN : CoreSpec.IsCutoffSequence N)
    (a : ℕ+) (b : ℤ) (η : ℝ≥0∞) (hη : 0 < η) :
    ∀ᶠ j in atTop, (CoreSpec.uniformPrefix (N j) (hN.1 j) : Measure ℕ)
      {n | ((a : ℕ) : ℤ) * n + b ≤ 0} ≤ η := by
  by_cases htop : η = ∞
  · simp [htop]
  let H := b.natAbs + 1
  let F := Finset.range H
  have hsub : {n : ℕ | ((a : ℕ) : ℤ) * n + b ≤ 0} ⊆ (F : Set ℕ) := by
    intro n hn
    change ((a : ℕ) : ℤ) * n + b ≤ 0 at hn
    have ha : (1 : ℤ) ≤ (a : ℕ) := by exact_mod_cast a.pos
    have hn' : (n : ℤ) ≤ ((a : ℕ) : ℤ) * n := by
      simpa using mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg n)
    have hb : -(b.natAbs : ℤ) ≤ b := by omega
    exact Finset.mem_range.mpr (by dsimp [H]; omega)
  have hsmall : Tendsto (fun j => (H : ℝ) / (N j : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (H : ℝ)).comp hN.2
  filter_upwards [hsmall.eventually_lt_const (ENNReal.toReal_pos hη.ne' htop)] with j hj
  refine (measure_mono hsub).trans ?_
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp
  change (ProbabilityTheory.uniformOn (Set.Icc 1 (N j)) (F : Set ℕ)).toReal ≤ η.toReal
  rw [← Finset.coe_Icc, ProbabilityTheory.uniformOn_apply_finset, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, ENNReal.toReal_div, ENNReal.toReal_natCast]
  exact (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (by simpa [F] using Finset.card_le_card (Finset.inter_subset_right :
      Finset.Icc 1 (N j) ∩ F ⊆ F))) (Nat.cast_nonneg _)).trans hj.le

private theorem event_le_of_eq_off {m : Measure ℕ} {E : Set ℕ}
    {P Q : ℕ → Prop} (h : ∀ n ∉ E, P n → Q n) :
    m {n | P n} ≤ m {n | Q n} + m E := by
  refine (measure_mono (t := {n | Q n} ∪ E) ?_).trans (measure_union_le _ _)
  intro n hn
  by_cases he : n ∈ E
  · exact Or.inr he
  · exact Or.inl (h n he hn)

open private probabilityMap_map from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailLimits

theorem extendAffineConvolutionLimits :
    TruncationPrescriptionSpec.extendAffineConvolutionLimitsStatement := by
  intro M S I _ _ _ _ _ _ _ N hN f mark a b defaults site c d outputDefault J μ hk ρ B Y hfin
  let flatten (x : M × (S → (ℕ+ × ℕ+) → ℂ)) : M × ((S × (ℕ+ × ℕ+)) → ℂ) :=
    (x.1, fun p => x.2 p.1 p.2)
  let group (x : M × ((S × (ℕ+ × ℕ+)) → ℂ)) : M × (S → (ℕ+ × ℕ+) → ℂ) :=
    (x.1, fun s p => x.2 (s, p))
  have hflat : Measurable flatten := by
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro p
    have hs : Measurable (fun x : M × (S → (ℕ+ × ℕ+) → ℂ) => x.2 p.1) :=
      (measurable_pi_apply p.1).comp measurable_snd
    exact (measurable_pi_apply p.2).comp hs
  have hgroup : Measurable group := measurable_fst.prodMk
    (Measurable.of_eval fun s => Measurable.of_eval fun p =>
      (measurable_pi_apply (s, p)).comp measurable_snd)
  have hB (j : ℕ) : Measurable (B j) := Measurable.of_discrete
  have hweak : Tendsto (fun j => (ρ j).map (B j)) atTop (𝓝 μ) := by
    have hproj := TailLimits.tendsto_of_finiteLiftProjections
      (fun j => (ρ j).map (flatten ∘ B j)) (μ.map flatten) ?_
    · have hcomp : group ∘ flatten = id := by
        funext x
        cases x
        rfl
      have hmap (ν : ProbabilityMeasure (M × (S → (ℕ+ × ℕ+) → ℂ))) :
          (ν.map flatten).map group = ν := by
        rw [probabilityMap_map _ hflat hgroup, hcomp]
        apply Subtype.ext
        exact Measure.map_id
      change Tendsto (fun j => ((ρ j).map (flatten ∘ B j)).map group) atTop
        (𝓝 ((μ.map flatten).map group)) at hproj
      simpa only [← probabilityMap_map _ (hB _) hflat, hmap] using hproj
    · intro K
      let p (x : M × ((S × (ℕ+ × ℕ+)) → ℂ)) : M × (K → ℂ) :=
        (x.1, fun k => x.2 k.val)
      have hp : Measurable p := measurable_fst.prodMk
        (Measurable.of_eval fun k => (measurable_pi_apply k.val).comp measurable_snd)
      change Tendsto (fun j => ((ρ j).map (flatten ∘ B j)).map p) atTop
        (𝓝 ((μ.map flatten).map p))
      simp_rw [probabilityMap_map _ (hflat.comp (hB _)) hp,
        probabilityMap_map _ hflat hp]
      exact hfin K
  let T (i : I) := liftTruncation (J i) (c i) (d i)
  let A (i : I) (D j : ℕ) := affineReading (a (site i)) (b (site i)) (c i) (d i)
    (outputDefault i) (truncatedConvolution (J i) (f j) D)
  let E (i : I) : Set ℕ := {n | ((a (site i) : ℕ) : ℤ) * n + b (site i) ≤ 0}
  have hA (i : I) (D j n : ℕ) (hn : n ∉ E i) : T i D ((B j n).2 (site i)) = A i D j n := by
    let z : ℤ := ((a (site i) : ℕ) : ℤ) * n + b (site i)
    have hz : 0 < z := lt_of_not_ge hn
    have hz' : 0 < z.toNat := by omega
    change T i D (fun p => ScaleReadingsSpec.signedScaleReading
      (defaults (site i) p) p.1 p.2 (f j) z) =
        ScaleReadingsSpec.signedScaleReading (outputDefault i) (c i) (d i)
          (truncatedConvolution (J i) (f j) D) z
    simpa only [ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension, ite_eq_left hz, T]
      using liftTruncation_eq (J i) (f j) (c i) (d i) D z.toNat hz'
  have hbounds (i : I) :
      TailLimitsSpec.VanishingErrors ρ (Y i) (A i) ∧ TailLimitsSpec.VanishingSubtails ρ (A i) :=
    affineTruncationBounds N f (J i) (a (site i)) (b (site i)) (c i) (d i)
      (outputDefault i) hN (hk i)
  have hedge (i : I) (η : ℝ≥0∞) (hη : 0 < η) :
      ∀ᶠ j in atTop, (ρ j : Measure ℕ) (E i) ≤ η / 2 :=
    prefix_nonpositive_eventually N hN (a (site i)) (b (site i)) (η / 2)
      (ENNReal.half_pos hη.ne')
  apply TailLimits.extendLiftLimits ρ μ B site T Y hB
    (fun i D => (TailLimits.continuous_liftSum (J i) D).comp
      (continuous_pi fun r => continuous_apply (liftLabel (c i) (d i) r)))
    (fun _ _ => Measurable.of_discrete) hweak
  · intro i ε hε η hη
    filter_upwards [(hbounds i).2 ε hε (η / 2) (ENNReal.half_pos hη.ne')] with D hD K hDK
    filter_upwards [hD K hDK, hedge i η hη] with j hj he
    refine (event_le_of_eq_off (E := E i) (Q := fun n => ε < dist (A i K j n) (A i D j n))
      (fun n hn h => ?_)).trans ((add_le_add hj he).trans_eq (ENNReal.add_halves η))
    rwa [hA i K j n hn, hA i D j n hn] at h
  · intro i ε hε η hη
    filter_upwards [(hbounds i).1 ε hε (η / 2) (ENNReal.half_pos hη.ne')] with D hD
    filter_upwards [hD, hedge i η hη] with j hj he
    refine (event_le_of_eq_off (E := E i) (Q := fun n => ε < dist (Y i j n) (A i D j n))
      (fun n hn h => ?_)).trans ((add_le_add hj he).trans_eq (ENNReal.add_halves η))
    rwa [hA i D j n hn] at h

end
end ArithmeticShiftLaws.TruncationPrescription
