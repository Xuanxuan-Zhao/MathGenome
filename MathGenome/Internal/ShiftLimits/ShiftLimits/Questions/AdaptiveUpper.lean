import MathGenome.Internal.ShiftLimits.ShiftLimits.Questions.QuotientWord
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.AdaptiveUpper
import Mathlib.Order.Interval.Set.Nat

open MeasureTheory
open scoped ENNReal

namespace ShiftLimits

open AdaptiveUpperSpec GrowingTestsSpec QuotientWordSpec
open private fibreEntropyBound from MathGenome.Internal.ShiftLimits.ShiftLimits.Questions.QuotientWord

noncomputable section

private theorem adaptiveEntropyFiniteBound {G : Type*} [CommGroup G] [Finite G]
    (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G) (N : ℕ+) (m : ℕ)
    {B : Type*} [Fintype B] {J : B → Type*} [∀ s, CommGroup (J s)] [∀ s, Finite (J s)]
    (S : ℕ → B) (φ : ∀ s, (Fin m → G) →* J s) :
    adaptiveEntropy q P N S φ ≤ adaptiveCapacity q P N S φ +
      GrowingTestsSpec.blockEntropy (QuotientWordSpec.quotientLetter q P) N m := by
  classical
  let μ : Measure ℕ := ProcessSpec.uniformPrefix N
  let A := Fin m → QuotientAlphabet q P
  let : Fintype A := Fintype.ofFinite A
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let : MeasurableSpace B := ⊤
  let : MeasurableSingletonClass B := ⟨fun _ => trivial⟩
  let : MeasurableSpace (Sigma J) := ⊤
  let : MeasurableSingletonClass (Sigma J) := ⟨fun _ => trivial⟩
  let Q : ℕ → A := arithmeticWord (QuotientWordSpec.quotientLetter q P) m
  let Y : ℕ → Sigma J := adaptiveObservation q P S φ
  let V : ℕ → B × A := fun n => (S n, Q n)
  let K : Subgroup (Fin m → G) := Subgroup.pi Set.univ (fun _ => multiplicativityDefect q P)
  let I : Set ℕ := Set.Icc 1 (N : ℕ)
  let k (s : B) := min (N : ℕ) (Nat.card (K.map (φ s)))
  have hQ : Measurable Q := measurable_of_countable _
  have hS : Measurable S := measurable_of_countable _
  have hY : Measurable Y := measurable_of_countable _
  have hV : Measurable V := hS.prodMk hQ
  have hfibre (b : B × A) :
      {y | μ (V ⁻¹' {b} ∩ Y ⁻¹' {y}) ≠ 0}.ncard ≤ k b.1 := by
    let C := {y | μ (V ⁻¹' {b} ∩ Y ⁻¹' {y}) ≠ 0}
    have hstart {y : Sigma J} (hy : y ∈ C) :
        ∃ n ∈ I, V n = b ∧ Y n = y := by
      by_contra! hn
      apply hy
      change ProbabilityTheory.uniformOn I (V ⁻¹' {b} ∩ Y ⁻¹' {y}) = 0
      rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
      have he : I ∩ (V ⁻¹' {b} ∩ Y ⁻¹' {y}) = ∅ := by
        ext n
        exact ⟨fun h => hn n h.1 h.2.1 h.2.2, False.elim⟩
      rw [he, measure_empty, mul_zero]
    apply le_min
    · have hsub : C ⊆ Y '' I := fun y hy => by
        obtain ⟨n, hn, _, rfl⟩ := hstart hy
        exact ⟨n, hn, rfl⟩
      calc
        C.ncard ≤ (Y '' I).ncard := Set.ncard_le_ncard hsub
        _ ≤ I.ncard := Set.ncard_image_le (hs := Set.finite_Icc _ _)
        _ = (N : ℕ) := by simp [I]
    · by_cases hC : C.Nonempty
      · -- With a fixed representative, all images in the fibre lie in a single translate.
        obtain ⟨y₀, hy₀⟩ := hC
        obtain ⟨n₀, _, hn₀, _⟩ := hstart hy₀
        let translate (z : K.map (φ b.1)) : Sigma J :=
          ⟨b.1, (z : J b.1) * φ b.1 (residueWord q P m n₀)⟩
        have hsub : C ⊆ Set.range translate := by
          intro y hy
          obtain ⟨n, _, hn, rfl⟩ := hstart hy
          have hs : S n = b.1 := congrArg Prod.fst hn
          have hsame : Q n = Q n₀ := (congrArg Prod.snd hn).trans (congrArg Prod.snd hn₀).symm
          let d := residueWord q P m n / residueWord q P m n₀
          have hd : d ∈ K := by
            apply (Subgroup.mem_pi Set.univ).2
            intro i _
            exact QuotientGroup.eq_iff_div_mem.mp (congrFun hsame i)
          refine ⟨⟨φ b.1 d, Subgroup.mem_map.mpr ⟨d, hd, rfl⟩⟩, ?_⟩
          have htranslate :
              φ b.1 d * φ b.1 (residueWord q P m n₀) = φ b.1 (residueWord q P m n) := by
            rw [← map_mul]
            dsimp only [d]
            rw [div_mul_cancel]
          rw [show translate ⟨φ b.1 d, Subgroup.mem_map.mpr ⟨d, hd, rfl⟩⟩ =
              (⟨b.1, φ b.1 (residueWord q P m n)⟩ : Sigma J) from
            congrArg (Sigma.mk b.1) htranslate]
          exact (congrArg (fun s => (⟨s, φ s (residueWord q P m n)⟩ : Sigma J)) hs).symm
        calc
          C.ncard ≤ (Set.range translate).ncard := Set.ncard_le_ncard hsub
          _ ≤ Nat.card (K.map (φ b.1)) := by
            rw [← Set.image_univ, ← Set.ncard_univ]
            exact Set.ncard_image_le
      · change C.ncard ≤ _
        simp [Set.not_nonempty_iff_eq_empty.mp hC]
  let cost (s : B) := min (logSampleSize N) (Real.logb 2 (Nat.card (K.map (φ s)) : ℝ))
  have hcost (s : B) : Real.logb 2 (k s : ℝ) = cost s := by
    have hN : 0 < (N : ℝ) := by exact_mod_cast N.pos
    have hc : 0 < (Nat.card (K.map (φ s)) : ℝ) := by
      exact_mod_cast (Nat.card_pos (α := K.map (φ s)))
    by_cases h : (N : ℕ) ≤ Nat.card (K.map (φ s))
    · simp only [k, min_eq_left h, cost]
      exact (min_eq_left (show logSampleSize N ≤ _ from
        Real.logb_le_logb_of_le (b := 2) (by norm_num) hN (by exact_mod_cast h))).symm
    · have h' := le_of_not_ge h
      simp only [k, min_eq_right h', cost]
      exact (min_eq_right (show _ ≤ logSampleSize N from
        Real.logb_le_logb_of_le (b := 2) (by norm_num) hc (by exact_mod_cast h'))).symm
  have hmass (s : B) :
      ∑ a : A, (μ (V ⁻¹' {(s, a)})).toReal = (μ (S ⁻¹' {s})).toReal := by
    have h := sum_measureReal_preimage_singleton (μ := μ.restrict (S ⁻¹' {s}))
      (f := Q) (Finset.univ : Finset A) (fun _ _ => MeasurableSet.of_discrete)
    simp only [Finset.coe_univ, Set.preimage_univ, measureReal_restrict_apply MeasurableSet.of_discrete] at h
    have he (a : A) : Q ⁻¹' {a} ∩ S ⁻¹' {s} = V ⁻¹' {(s, a)} := by
      ext n
      simp [V, and_comm]
    simpa only [he, measureReal_def, Set.univ_inter] using h
  have hwithin : EntropySpec.conditionalEntropyGivenBits μ Y V ≤
      adaptiveCapacity q P N S φ := by
    rw [conditionalEntropyGivenFibres μ hY hV]
    calc
      _ ≤ ∑ b : B × A, (μ (V ⁻¹' {b})).toReal * cost b.1 := by
        apply Finset.sum_le_sum
        intro b _
        rw [← hcost]
        exact fibreEntropyBound μ Y (V ⁻¹' {b}) (k b.1) (hfibre b)
      _ = adaptiveCapacity q P N S φ := by
        unfold adaptiveCapacity
        rw [Fintype.sum_prod_type]
        simp only [← Finset.sum_mul, hmass]
        rfl
  -- Reveal the quotient word under the label, then drop the label when bounding its cost.
  let M : MeasurableSpace ℕ := (⊤ : MeasurableSpace B).comap S
  have hM : M ≤ Nat.instMeasurableSpace := hS.comap_le
  have hchain := conditionalEntropyChainRule (m := Nat.instMeasurableSpace) μ (G := M) hM hQ hY
  have hdet := conditionalEntropyDetermined (m := Nat.instMeasurableSpace) μ
    (G := M) hM (hQ.prodMk hY)
    ((measurable_snd.comp (comap_measurable _)).mono le_sup_right le_rfl)
  have hword := conditionalEntropyDecreases (m := Nat.instMeasurableSpace) μ
    (F := ⊥) (G := M) bot_le hM hQ
  rw [conditionalEntropyBot (m := Nat.instMeasurableSpace) μ hQ] at hword
  have hQV : M ⊔ (⊤ : MeasurableSpace A).comap Q =
      (inferInstance : MeasurableSpace (B × A)).comap V :=
    (MeasurableSpace.comap_prodMk S Q).symm
  change EntropySpec.conditionalEntropyBits (m := Nat.instMeasurableSpace) μ M (fun n => (Q n, Y n)) =
    EntropySpec.conditionalEntropyBits (m := Nat.instMeasurableSpace) μ M Q +
      EntropySpec.conditionalEntropyBits (m := Nat.instMeasurableSpace) μ (M ⊔ (⊤ : MeasurableSpace A).comap Q) Y at hchain
  rw [hQV] at hchain
  change _ = _ + @EntropySpec.conditionalEntropyGivenBits ℕ _ _ Nat.instMeasurableSpace _ _ _ _ μ Y V at hchain
  change adaptiveEntropy q P N S φ ≤ _ at hdet
  change _ ≤ GrowingTestsSpec.blockEntropy (QuotientWordSpec.quotientLetter q P) N m at hword
  linarith

theorem adaptiveUpper : adaptiveUpperStatement := by
  intro G _ _ q P D hD ε hε
  obtain ⟨N₀, hN₀⟩ := quotientWordEntropyUniform q P D hD ε hε
  refine ⟨N₀, fun N hN m _ hm B _ J _ _ S φ => ?_⟩
  exact (adaptiveEntropyFiniteBound q P N m S φ).trans
    (add_le_add_right ((le_abs_self _).trans (hN₀ N hN m hm)) _)

end

end ShiftLimits
