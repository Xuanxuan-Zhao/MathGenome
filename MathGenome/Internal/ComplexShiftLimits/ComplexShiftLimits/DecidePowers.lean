import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.DecidePowers
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.DecisionData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimeExtraction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ApproximationAlgebra

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits

open DecidePowersSpec DecisionDataSpec ApproximationSpec

private theorem approximation_reindex {v : Phase} {N M : ℕ → Positive}
    {χ : ResidueSpec.ModelCharacter} {t : ℕ → ℝ} {s : ℕ → ℕ}
    (h : IsFixedCharacterApproximation v N χ t) (hs : Tendsto s atTop atTop)
    (he : N ∘ s =ᶠ[atTop] M) :
    IsFixedCharacterApproximation v M χ (t ∘ s) := by
  obtain ⟨hN, C, hC⟩ := h
  refine ⟨(hN.comp hs).congr' (he.fun_comp fun n : Positive => (n : ℕ)), C, ?_⟩
  filter_upwards [hs.eventually hC, he] with j hj hEq
  change N (s j) = M j at hEq
  rw [← hEq]
  exact hj

private theorem powered_hasApproximation {v : Phase} {N : ℕ → Positive}
    {a : PoweredDecisionData} (h : IsPoweredDecisionData v N a) :
    HasFixedCharacterApproximation v N := by
  cases a with
  | fixed χ t w u η => exact ⟨χ, t, h.1⟩
  | moving χ t w d β η m => exact ⟨χ, t, h.1⟩

private theorem rowConditions_reindex {N M : ℕ → Positive} {g k : ℕ → Phase}
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) (he : N ∘ s =ᶠ[atTop] M)
    (hg : g ∘ s =ᶠ[atTop] k)
    (h : ShiftLimits.Phase.RowConditions (fun j => (N j : ℕ)) g) :
    ShiftLimits.Phase.RowConditions (fun j => (M j : ℕ)) k := by
  obtain ⟨_, hN, hp, C, hC⟩ := h
  refine ⟨fun j => (M j).property, (hN.comp hs).congr' (he.fun_comp
    fun n : Positive => (n : ℕ)), fun p hp' =>
      ((hp p hp').comp hs).congr' (hg.fun_comp fun v : Phase => v p), ?_⟩
  change ∃ D : ℝ, ∀ j, ShiftLimits.Phase.delta (M j) (k j) 1 ≤ D
  -- Enlarge the bound to include the finitely many new initial rows.
  let cost (j : ℕ) := ShiftLimits.Phase.delta (M j) (k j) 1
  have hcost : ∀ᶠ j in atTop, cost j ≤ C := by
    filter_upwards [he, hg] with j hj hj'
    change N (s j) = M j at hj
    change g (s j) = k j at hj'
    simpa only [cost, ← hj, ← hj'] using hC (s j)
  obtain ⟨l, hl⟩ := eventually_atTop.mp hcost
  refine ⟨max C ((Finset.range (l + 1)).sup' (by simp) cost), fun j => ?_⟩
  by_cases hj : l ≤ j
  · exact (hl j hj).trans (le_max_left _ _)
  · exact (Finset.le_sup' cost (Finset.mem_range.mpr (by omega : j < l + 1))).trans
      (le_max_right _ _)

private theorem weakLimit_reindex {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ ν : ℕ → Measure E} {m : Measure E} {s : ℕ → ℕ}
    (h : HasWeakMeasureLimit μ m) (hs : Tendsto s atTop atTop)
    (he : μ ∘ s =ᶠ[atTop] ν) : HasWeakMeasureLimit ν m :=
  fun φ => ((h φ).comp hs).congr' (he.fun_comp fun ξ => ∫ x, φ x ∂ξ)

private theorem residual_reindex {N M : ℕ → Positive} {g k : ℕ → Phase}
    {a : ResidualMarkData} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) (hm : Monotone s)
    (he : N ∘ s =ᶠ[atTop] M) (hg : g ∘ s =ᶠ[atTop] k)
    (h : IsResidualMarkData N g a) :
    IsResidualMarkData M k { a with threshold := DecisionDataSpec.ResidualMarkData.threshold a ∘ s } := by
  obtain ⟨hi, hstrip, hE, hrot, hp, ha, ht, hjump⟩ := h
  have hμ : (fun j => NoiseDataSpec.primeMarkMeasure (N j) (g j)) ∘ s =ᶠ[atTop]
      (fun j => NoiseDataSpec.primeMarkMeasure (M j) (k j)) := by
    filter_upwards [he, hg] with j hj hj'
    exact congrArg₂ NoiseDataSpec.primeMarkMeasure hj hj'
  refine ⟨hi, fun δ hδ => weakLimit_reindex (hstrip δ hδ) hs
    (hμ.fun_comp fun μ => μ.restrict (NoiseDataSpec.markStrip δ)),
    weakLimit_reindex hE hs (hμ.fun_comp markEnergyMeasure),
    (hrot.comp hs).congr' (hμ.fun_comp NoiseDataSpec.noiseRotation),
    fun j => hp (s j), ha.comp_monotone hm, ht.comp hs, ?_⟩
  refine weakLimit_reindex hjump hs ?_
  filter_upwards [hμ] with j hEq
  exact congrArg (fun μ => ((markEnergyMeasure μ).restrict
    {u | (u.1 : ℝ) ≤ DecisionDataSpec.ResidualMarkData.threshold a (s j)}).map Prod.snd) hEq

private theorem decided_reindex {f : Phase} {N M : ℕ → Positive} {b : Positive}
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) (hm : Monotone s)
    (he : N ∘ s =ᶠ[atTop] M) (h : b ∈ decidedPowers f N) :
    b ∈ decidedPowers f M := by
  obtain ⟨a, ha⟩ := h
  cases a with
  | fixed χ t w u η =>
    obtain ⟨happrox, ht, hw, hη⟩ := ha
    exact ⟨.fixed χ (t ∘ s) w u η, approximation_reindex happrox hs he,
      ht.comp hs, hw, (hη.comp hs).congr' (he.fun_comp (PhaseModelSpec.fixedPhaseCentre w u))⟩
  | moving χ t w d β η a =>
    obtain ⟨happrox, ⟨hd, hβ⟩, hratio, hw, hrow, hη, ha⟩ := ha
    have hg : movingResidual (f ^ (b : ℕ)) χ w t ∘ s =
        movingResidual (f ^ (b : ℕ)) χ w (t ∘ s) := rfl
    refine ⟨.moving χ (t ∘ s) w d β η { a with threshold := DecisionDataSpec.ResidualMarkData.threshold a ∘ s },
      approximation_reindex happrox hs he, ⟨?_, ?_⟩,
      fun p hp => (hratio p hp).comp hs, hw,
      rowConditions_reindex hs he (EventuallyEq.of_eq hg) hrow, ?_,
      residual_reindex hs hm he (EventuallyEq.of_eq hg) ha⟩
    · apply (hd.comp hs).congr'
      filter_upwards [he] with j hj
      exact congrArg (fun n : Positive => |t (s j)| / (((n : ℕ) : ℝ) ^ ((d : ℕ) - 1))) hj
    · apply (hβ.comp hs).congr'
      filter_upwards [he] with j hj
      exact congrArg (fun n : Positive => t (s j) / (((n : ℕ) : ℝ) ^ (d : ℕ))) hj
    · exact (hη.comp hs).congr' (he.fun_comp fun n : Positive => ResidueSpec.centreRotation w n)

theorem powerDecisions_subsequence : subsequenceStatement := by
  intro f N s hs b
  exact ⟨decided_reindex hs.tendsto_atTop hs.monotone (EventuallyEq.rfl),
    fun h t ht => h (s ∘ t) (hs.comp ht)⟩

private theorem negative_eventuallyEq {f : Phase} {N M : ℕ → Positive} {b : Positive}
    (he : N =ᶠ[atTop] M) (h : IsNegativePowerDecision f N b) :
    IsNegativePowerDecision f M b := by
  intro s hs hApprox
  obtain ⟨χ, t, ht⟩ := hApprox
  exact h s hs ⟨χ, t, approximation_reindex ht tendsto_id (hs.tendsto_atTop.eventually he.symm)⟩

theorem powerDecisions_eventuallyEq : eventualEqStatement := by
  intro f N M he b
  exact ⟨⟨decided_reindex tendsto_id monotone_id he, decided_reindex tendsto_id monotone_id he.symm⟩,
    ⟨negative_eventuallyEq he, negative_eventuallyEq he.symm⟩⟩


open scoped BoundedContinuousFunction in
private theorem stripWeakLimit {μj : ℕ → Measure NoiseDataSpec.MarkedPart}
    {μ : Measure NoiseDataSpec.MarkedPart} {δ : ℝ} (hδ : 0 < δ)
    (h : ShiftLimits.BinIntensitySpec.WeakLimit
      (fun j => MarkExtractionSpec.ambientStrip (μj j) δ)
      (MarkExtractionSpec.ambientStrip μ δ)) :
    HasWeakMeasureLimit (fun j => (μj j).restrict (NoiseDataSpec.markStrip δ))
      (μ.restrict (NoiseDataSpec.markStrip δ)) := by
  intro φ
  -- Extend a strip test to the ambient space by clamping the size coordinate.
  let clamp (x : ℝ) := max (min δ 1) (min x 1)
  let back : C(ℝ × NoiseDataSpec.Angle, NoiseDataSpec.MarkedPart) :=
    ⟨fun z => (⟨clamp z.1, (lt_min hδ zero_lt_one).trans_le (le_max_left _ _),
      max_le (min_le_right _ _) (min_le_right _ _)⟩, z.2),
      (((continuous_const.max (continuous_fst.min continuous_const))).subtype_mk _).prodMk
        continuous_snd⟩
  let embed : NoiseDataSpec.MarkedPart → ℝ × NoiseDataSpec.Angle :=
    fun z => ((z.1 : ℝ), z.2)
  have hembed : Continuous embed := (continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd
  have hmap (ξ : Measure NoiseDataSpec.MarkedPart) :
      (MarkExtractionSpec.ambientStrip ξ δ).map back = ξ.restrict (NoiseDataSpec.markStrip δ) := by
    change ((ξ.restrict (NoiseDataSpec.markStrip δ)).map embed).map back = _
    rw [Measure.map_map back.continuous.measurable hembed.measurable]
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    filter_upwards [ae_restrict_mem (μ := ξ) (show MeasurableSet (NoiseDataSpec.markStrip δ) from
      measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst))] with z hz
    change δ < (z.1 : ℝ) at hz
    have hle := z.1.property.2
    apply Prod.ext
    · apply Subtype.ext
      change max (min δ 1) (min (z.1 : ℝ) 1) = (z.1 : ℝ)
      rw [min_eq_left hle, max_eq_right ((min_le_left _ _).trans hz.le)]
    · rfl
  have hInt (ξ : Measure NoiseDataSpec.MarkedPart) :
      (∫ x, (φ.compContinuous back) x ∂MarkExtractionSpec.ambientStrip ξ δ) =
        ∫ x, φ x ∂(ξ.restrict (NoiseDataSpec.markStrip δ)) := by
    rw [← hmap ξ, integral_map back.continuous.measurable.aemeasurable
      φ.continuous.measurable.aestronglyMeasurable]
    rfl
  simpa only [hInt] using h (φ.compContinuous back)

private theorem residualData_of_markLimits {N : ℕ → Positive} {g : ℕ → Phase}
    {μ : Measure NoiseDataSpec.MarkedPart} {B : NoiseDataSpec.JumpMeasure} {γ : Circle}
    {δ : ℕ → ℝ}
    (h : MarkExtractionSpec.HasMarkLimits (fun j => NoiseDataSpec.primeMarkMeasure (N j) (g j))
      μ B γ δ) : IsResidualMarkData N g ⟨μ, B, γ, δ⟩ := by
  obtain ⟨hi, hstrip, hE, hrot, hp, ha, ht, hjump⟩ := h
  exact ⟨hi, fun ε hε => stripWeakLimit hε (hstrip ε hε), hE, hrot, hp, ha, ht, hjump⟩

private theorem extractPoweredData {v : Phase} {N : ℕ → Positive}
    (h : HasFixedCharacterApproximation v N) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ a, IsPoweredDecisionData v (N ∘ s) a := by
  obtain ⟨χ, t, ht⟩ := h
  obtain ⟨s, hs, happrox, hfixed | hmoving⟩ := extractPrimeData v N χ t ht
  · obtain ⟨u, w, η, hu, hw, hη⟩ := hfixed
    exact ⟨s, hs, .fixed χ (t ∘ s) w u η, happrox, hu, hw, hη⟩
  · obtain ⟨d, β, w, η, ⟨hd, hβ⟩, hw, hratio, hrow, hη⟩ := hmoving
    let g := movingResidual v χ w (t ∘ s)
    obtain ⟨r, μ, B, γ, δ, hr, hmarks, _⟩ := primeMarkExtraction (N ∘ s) g hrow.2.1
      (fun j m n => ShiftLimits.Phase.map_mul (g j) m.property n.property)
      hrow.2.2.1 hrow.2.2.2
    exact ⟨s ∘ r, hs.comp hr, .moving χ (t ∘ s ∘ r) w d β η ⟨μ, B, γ, δ⟩,
      approximation_reindex (N := N ∘ s) (s := r) (t := t ∘ s)
        happrox hr.tendsto_atTop EventuallyEq.rfl,
      ⟨hd.comp hr.tendsto_atTop, hβ.comp hr.tendsto_atTop⟩,
      fun p hp => (hratio ⟨p, hp⟩).comp hr.tendsto_atTop, hw,
      rowConditions_reindex hr.tendsto_atTop EventuallyEq.rfl EventuallyEq.rfl hrow,
      hη.comp hr.tendsto_atTop, residualData_of_markLimits hmarks⟩


/-- A negative decision on a tail tests each further subsequence after it enters that tail. -/
private theorem decision_of_tail (f : Phase) (M : ℕ → Positive) (b : Positive) (k : ℕ)
    (h : b ∈ decidedPowers f (M ∘ fun j => j + k) ∨
      IsNegativePowerDecision f (M ∘ fun j => j + k) b) :
    b ∈ decidedPowers f M ∨ IsNegativePowerDecision f M b := by
  rcases h with hp | hn
  · apply Or.inl
    refine decided_reindex (s := fun j => j - k) (tendsto_sub_atTop_nat k)
      (fun _ _ hab => Nat.sub_le_sub_right hab k) ?_ hp
    filter_upwards [eventually_ge_atTop k] with j hj
    exact congrArg M (Nat.sub_add_cancel hj)
  · apply Or.inr
    intro s hs hApprox
    let r (j : ℕ) := s (j + k) - k
    have hle (j : ℕ) : k ≤ s (j + k) := (Nat.le_add_left k j).trans hs.le_apply
    have hr : StrictMono r := fun a _ hab =>
      Nat.sub_lt_sub_right (hle a) (hs (Nat.add_lt_add_right hab k))
    have hshift : StrictMono (fun j : ℕ => j + k) := fun _ _ hab =>
      Nat.add_lt_add_right hab k
    obtain ⟨χ, t, ht⟩ := hApprox
    refine hn r hr ⟨χ, _, approximation_reindex ht hshift.tendsto_atTop ?_⟩
    exact Eventually.of_forall fun j => congrArg M (Nat.sub_add_cancel (hle j)).symm

/-- The diagonal of the nested index sequences eventually lies in each stage. -/
private theorem diagonal_subsequence (next : ℕ → (ℕ → ℕ) → ℕ → ℕ)
    (hnext : ∀ n s, StrictMono (next n s)) :
    let stage : ℕ → ℕ → ℕ := Nat.rec id (fun n s => s ∘ next n s)
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ k : ℕ, ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ j, s (j + k) = stage k (r j) := by
  intro stage
  have step (n : ℕ) : stage (n + 1) = stage n ∘ next n (stage n) := rfl
  have hstage (n : ℕ) : StrictMono (stage n) := by
    induction n with
    | zero => exact strictMono_id
    | succ n ih => rw [step]; exact ih.comp (hnext n (stage n))
  let s (j : ℕ) := stage j j
  have hs : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro j
    change stage j j < stage (j + 1) (j + 1)
    rw [step]
    exact (hstage j (Nat.lt_succ_self j)).trans_le
      ((hstage j).monotone (hnext j (stage j)).le_apply)
  have hrange : Antitone (fun n => Set.range (stage n)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [step]
    exact Set.range_comp_subset_range _ _
  refine ⟨s, hs, fun k => ?_⟩
  have hex (j : ℕ) : ∃ r, stage k r = s (j + k) :=
    hrange (Nat.le_add_left k j) (Set.mem_range_self (j + k))
  choose r hr using hex
  refine ⟨r, fun a b hab => (hstage k).lt_iff_lt.mp ?_, fun j => (hr j).symm⟩
  rw [hr, hr]
  exact hs (Nat.add_lt_add_right hab k)

theorem extractSimultaneousPowerDecisions : extractionStatement := by
  intro f N hN
  let power (n : ℕ) : Positive := ⟨n + 1, Nat.succ_pos n⟩
  have oneStep (n : ℕ) (s : ℕ → ℕ) :
      ∃ r : ℕ → ℕ, StrictMono r ∧
        (power n ∈ decidedPowers f ((N ∘ s) ∘ r) ∨
          IsNegativePowerDecision f ((N ∘ s) ∘ r) (power n)) := by
    by_cases h : IsNegativePowerDecision f (N ∘ s) (power n)
    · exact ⟨id, strictMono_id, Or.inr h⟩
    · classical
      simp only [IsNegativePowerDecision, DecisionDataSpec.IsNegativePowerDecision,
        not_forall, not_not] at h
      obtain ⟨r, hr, hApprox⟩ := h
      obtain ⟨u, hu, hData⟩ := extractPoweredData hApprox
      exact ⟨r ∘ u, hr.comp hu, Or.inl hData⟩
  choose next hnext hdecision using oneStep
  obtain ⟨s, hs, htail⟩ := diagonal_subsequence next hnext
  refine ⟨s, hs, hN.comp hs.tendsto_atTop, fun b => ?_⟩
  let n := (b : ℕ) - 1
  have hb : power n = b := by
    apply Subtype.ext
    exact Nat.sub_add_cancel b.property
  rw [← hb]
  apply decision_of_tail f (N ∘ s) (power n) (n + 1)
  obtain ⟨r, hr, he⟩ := htail (n + 1)
  let stage : ℕ → ℕ → ℕ := Nat.rec id (fun n s => s ∘ next n s)
  have heq : (N ∘ s) ∘ (fun j => j + (n + 1)) =
      ((N ∘ stage (n + 1)) ∘ r) :=
    funext fun j => congrArg N (he j)
  rw [heq]
  have h := hdecision n (stage n)
  change power n ∈ decidedPowers f (N ∘ stage (n + 1)) ∨
    IsNegativePowerDecision f (N ∘ stage (n + 1)) (power n) at h
  rcases powerDecisions_subsequence f (N ∘ stage (n + 1)) r hr (power n) with ⟨hp, hn⟩
  exact h.imp hp hn

/-- On simultaneously decided cutoffs, an approximation on those cutoffs
already forces a positive decision. -/
theorem decidedPower_iff_hasFixedCharacterApproximation {f : Phase} {N : ℕ → Positive}
    (h : IsSimultaneousPowerDecision f N) (b : Positive) :
    b ∈ decidedPowers f N ↔ HasFixedCharacterApproximation (f ^ (b : ℕ)) N := by
  constructor
  · rintro ⟨a, ha⟩
    exact powered_hasApproximation ha
  · intro hApprox
    rcases h.2 b with hp | hn
    · exact hp
    · exact (hn id strictMono_id hApprox).elim

theorem signedDecidedPowers_subgroup : subgroupStatement := by
  intro f N h
  obtain ⟨H, hH⟩ := ApproximationAlgebra.fixedCharacterPowersSubgroup f N h.1
  have hpos (b : Positive) : ((b : ℕ) : ℤ) ∈ H ↔ b ∈ decidedPowers f N := by
    rw [hH, zpow_natCast]
    exact (decidedPower_iff_hasFixedCharacterApproximation h b).symm
  refine ⟨H, Set.ext fun a => ?_⟩
  change a ∈ H ↔ a = 0 ∨ ∃ b ∈ decidedPowers f N, a = (b : ℕ) ∨ a = -((b : ℕ) : ℤ)
  constructor
  · intro ha
    by_cases h : a = 0
    · exact Or.inl h
    · let b : Positive := ⟨a.natAbs, Int.natAbs_pos.mpr h⟩
      rcases Int.natAbs_eq a with hsign | hsign
      · exact Or.inr ⟨b, (hpos b).mp (hsign ▸ ha), Or.inl hsign⟩
      · have hsign' : a = -((b : ℕ) : ℤ) := hsign
        have hneg : -a = ((b : ℕ) : ℤ) := (congrArg Neg.neg hsign').trans (neg_neg _)
        exact Or.inr ⟨b, (hpos b).mp (hneg ▸ H.neg_mem ha), Or.inr hsign'⟩
  · rintro (rfl | ⟨b, hb, rfl | rfl⟩)
    · exact H.zero_mem
    · exact (hpos b).mpr hb
    · exact H.neg_mem ((hpos b).mpr hb)

end ComplexShiftLimits
