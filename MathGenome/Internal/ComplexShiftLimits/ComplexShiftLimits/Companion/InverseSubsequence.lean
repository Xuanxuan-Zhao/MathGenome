import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.InverseSubsequence
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Sequences

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits.Companion.InverseSubsequence

open ArrayDataSpec
open ShiftLimits (Phase)

noncomputable section

private theorem prefixMean_norm_le (N : ℕ) (hN : 0 < N) (a : ℕ → ℂ) (B : ℝ)
    (ha : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ B) :
    ‖(∑ n ∈ Finset.Icc 1 N, a n) / (N : ℂ)‖ ≤ B := by
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hpos]
  calc
    ‖∑ n ∈ Finset.Icc 1 N, a n‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.Icc 1 N, B := Finset.sum_le_sum ha
    _ = B * (N : ℝ) := by simp [Nat.card_Icc, mul_comm]

private theorem phaseProduct_norm_le {k : ℕ} (h : Fin k → ℤ) (f : Fin k → Phase)
    (n : ℤ) : ‖∏ j, (f j).zeroExtend (n + h j)‖ ≤ 1 := by
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  simp only [Phase.zeroExtend, OrdinaryV89.zeroExtend, LocalUniformity.zeroExtend]
  split <;> simp [Phase.toArithmeticSequence]

private theorem correlation_norm_le {k : ℕ} {d : ℕ+} (N : ℕ) (hN : 0 < N)
    (w : PeriodicWeight d) (h : Fin k → ℤ) (f : Fin k → Phase) :
    ‖weightedCorrelation N w h (fun j => (f j).toArithmeticSequence)‖ ≤ 1 := by
  apply prefixMean_norm_le N hN
  intro n _
  rw [norm_mul]
  have hw : ‖weightAt w (n : ℤ)‖ ≤ 1 := by
    unfold weightAt
    exact (w _).property
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
  rw [one_mul]
  exact phaseProduct_norm_le h f n

private theorem correlation_sub_norm_le {k : ℕ} {d : ℕ+} (N : ℕ) (hN : 0 < N)
    (w ψ : PeriodicWeight d) (h : Fin k → ℤ) (f : Fin k → Phase) (B : ℝ)
    (hB : ∀ r, ‖(w r : ℂ) - (ψ r : ℂ)‖ ≤ B) :
    ‖weightedCorrelation N w h (fun j => (f j).toArithmeticSequence) -
      weightedCorrelation N ψ h (fun j => (f j).toArithmeticSequence)‖ ≤ B := by
  unfold weightedCorrelation
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  apply prefixMean_norm_le N hN
  intro n _
  rw [norm_mul]
  calc
    _ ≤ ‖weightAt w (n : ℤ) - weightAt ψ (n : ℤ)‖ * 1 :=
      mul_le_mul_of_nonneg_left (phaseProduct_norm_le h f n) (norm_nonneg _)
    _ ≤ B := by
      rw [mul_one]
      unfold weightAt
      exact hB _

private theorem dilationError_le (N : ℕ) (hN : 0 < N) (f α : Phase) (c : ℕ+) (A : ℝ)
    (hA : 0 < A) :
    dilationError N f.toArithmeticSequence α c A ≤
      A * ‖(f (c : ℕ) : ℂ) - (α (c : ℕ) : ℂ)‖ := by
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold dilationError
  rw [div_le_iff₀ hpos]
  calc
    _ = (OrdinaryV89.prefixIndices (A * (N : ℝ))).card *
          ‖(f (c : ℕ) : ℂ) - (α (c : ℕ) : ℂ)‖ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : 0 < n := by
        have := (Finset.mem_Icc.mp hn).1
        omega
      change ‖(f ((c : ℕ) * n) : ℂ) - (α (c : ℕ) : ℂ) * (f n : ℂ)‖ = _
      calc
        _ = ‖((f (c : ℕ) * f n : Circle) : ℂ) - (α (c : ℕ) : ℂ) * (f n : ℂ)‖ :=
          congrArg (fun z : Circle => ‖(z : ℂ) - (α (c : ℕ) : ℂ) * (f n : ℂ)‖)
            (f.map_mul c.property hn')
        _ = _ := by rw [Circle.coe_mul, ← sub_mul, norm_mul, Circle.norm_coe, mul_one]
    _ ≤ (A * (N : ℝ)) * ‖(f (c : ℕ) : ℂ) - (α (c : ℕ) : ℂ)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa [OrdinaryV89.prefixIndices, LocalUniformity.initialSegment, Nat.card_Icc]
        using Nat.floor_le (show 0 ≤ A * (N : ℝ) by positivity)
    _ = _ := by ring

private theorem arrayHypothesis_of_phase_limit {k : ℕ} (N : ℕ → ℕ)
    (hN : ∀ l, 0 < N l) (hNtop : Tendsto N atTop atTop)
    (f : ℕ → Fin k → Phase) (α : Fin k → Phase)
    (hα : ∀ j n, Tendsto (fun l => f l j n) atTop (𝓝 (α j n))) :
    ArrayHypothesis N (fun l j => (f l j).toArithmeticSequence) α := by
  refine ⟨hN, hNtop, ?_, ?_⟩
  · intro l j n _
    exact (Circle.norm_coe (f l j n)).le
  · intro j c A hA
    have ht : Tendsto (fun l => A * ‖(f l j (c : ℕ) : ℂ) - (α j (c : ℕ) : ℂ)‖)
        atTop (𝓝 0) := by
      have hcoe : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
      have hc := (hcoe.tendsto _).comp (hα j (c : ℕ))
      simpa [Function.comp_def] using
        tendsto_const_nhds (x := A) |>.mul
          ((hc.sub (tendsto_const_nhds (x := (α j (c : ℕ) : ℂ)))).norm)
    refine squeeze_zero (fun l => ?_) (fun l => dilationError_le (N l) (hN l)
      (f l j) (α j) c A hA) ht
    unfold dilationError
    positivity

private theorem correlation_eq_of_padding {k s : ℕ} {d : ℕ+} (N : ℕ)
    (w : PeriodicWeight d) (e : Fin k ↪ Fin s) (h : Fin k → ℤ) (H : Fin s → ℤ)
    (f : Fin k → Phase) (g : Fin s → Phase)
    (hh : ∀ j, H (e j) = h j) (hf : ∀ j, g (e j) = f j)
    (hnew : ∀ j, j ∉ Set.range e → 0 ≤ H j ∧ g j = 1) :
    weightedCorrelation N w H (fun j => (g j).toArithmeticSequence) =
      weightedCorrelation N w h (fun j => (f j).toArithmeticSequence) := by
  unfold weightedCorrelation
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  congr 1
  have hn' : 0 < (n : ℤ) := by
    exact_mod_cast (show 0 < n from (Finset.mem_Icc.mp hn).1)
  let a := fun j => (g j).zeroExtend ((n : ℤ) + H j)
  change ∏ j, a j = _
  rw [← Finset.prod_subset (Finset.univ.map e).subset_univ, Finset.prod_map]
  · apply Finset.prod_congr rfl
    intro j _
    simp only [a, hh, hf, Phase.zeroExtend]
  · intro j _ hj
    obtain ⟨hH, hg⟩ := hnew j (by simpa [Set.mem_range] using hj)
    have hpos : 0 < (n : ℤ) + H j := by omega
    simp only [a, hg, Phase.zeroExtend, OrdinaryV89.zeroExtend,
      LocalUniformity.zeroExtend, ite_eq_left hpos]
    rfl

private theorem exists_padding {k : ℕ} (h : Fin k → ℤ) (hh : Function.Injective h)
    (f : ℕ → Fin k → Phase) (marked : Fin k) :
    ∃ (e : Fin k ↪ Fin (max 2 k)) (H : Fin (max 2 k) → ℤ)
      (g : ℕ → Fin (max 2 k) → Phase),
      (e marked).val = 0 ∧ (∀ j, H (e j) = h j) ∧
      (∀ l j, g l (e j) = f l j) ∧
      (∀ j, j ∉ Set.range e → 0 ≤ H j ∧ ∀ l, g l j = 1) ∧ Function.Injective H := by
  classical
  let : Nonempty (Fin k) := ⟨marked⟩
  let zero : Fin (max 2 k) := ⟨0, by omega⟩
  let incl : Fin k ↪ Fin (max 2 k) := Fin.castLEEmb (le_max_right 2 k)
  let swap : Equiv.Perm (Fin (max 2 k)) := Equiv.swap (incl marked) zero
  let e := incl.trans swap.toEmbedding
  have he : ∀ j, Function.invFun e (e j) = j := Function.leftInverse_invFun e.injective
  let B : ℤ := 1 + ∑ j, |h j|
  have hB : ∀ j, h j < B := by
    intro j
    have hsum := Finset.single_le_sum (f := fun j => |h j|)
      (fun i (_ : i ∈ Finset.univ) => abs_nonneg (h i)) (Finset.mem_univ j)
    have := le_abs_self (h j)
    dsimp [B]
    omega
  have hB₀ : 0 ≤ B := by
    dsimp [B]
    positivity
  let H (j : Fin (max 2 k)) : ℤ :=
    if j ∈ Set.range e then h (Function.invFun e j) else B + (j.val : ℤ)
  let g (l : ℕ) (j : Fin (max 2 k)) : Phase :=
    if j ∈ Set.range e then f l (Function.invFun e j) else 1
  have hH (j : Fin k) : H (e j) = h j :=
    (ite_eq_left (Set.mem_range_self j)).trans (congrArg h (he j))
  have hg (l : ℕ) (j : Fin k) : g l (e j) = f l j :=
    (ite_eq_left (Set.mem_range_self j)).trans (congrArg (f l) (he j))
  have hHnew (j) (hj : j ∉ Set.range e) : H j = B + (j.val : ℤ) := ite_eq_right hj
  have hval (j : Fin (max 2 k)) : 0 ≤ (j.val : ℤ) := Int.natCast_nonneg _
  refine ⟨e, H, g, ?_, hH, hg, ?_, ?_⟩
  · change (swap (incl marked)).val = 0
    rw [show swap (incl marked) = zero from Equiv.swap_apply_left _ _]
  · intro j hj
    rw [hHnew j hj]
    exact ⟨add_nonneg hB₀ (hval j), fun _ => ite_eq_right hj⟩
  · intro i j hij
    by_cases hi : i ∈ Set.range e <;> by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨j, rfl⟩ := hj
      rw [hH, hH] at hij
      rw [hh hij]
    · obtain ⟨i, rfl⟩ := hi
      rw [hH, hHnew j hj] at hij
      have := hB i
      have := hval j
      omega
    · obtain ⟨j, rfl⟩ := hj
      rw [hHnew i hi, hH] at hij
      have := hB j
      have := hval i
      omega
    · rw [hHnew i hi, hHnew j hj] at hij
      apply Fin.ext
      omega

private def phaseOfLimit (f : ℕ → Phase) (a : ℕ → Circle)
    (ha : ∀ n, Tendsto (fun l => f l n) atTop (𝓝 (a n))) : Phase :=
  Phase.ofFun a
    (tendsto_nhds_unique (ha 0) (by simpa only [Phase.zero_apply] using tendsto_const_nhds))
    (tendsto_nhds_unique (ha 1) (by simpa only [Phase.one_apply] using tendsto_const_nhds))
    (fun m n hm hn => tendsto_nhds_unique (ha (m * n)) (by
      simpa only [Phase.map_mul _ hm hn] using (ha m).mul (ha n)))

private theorem compactDisk : CompactSpace OrdinaryV89.K := by
  have h : OrdinaryV89.K = Metric.closedBall 0 1 := by
    ext z
    simp [OrdinaryV89.K, dist_zero_right]
  rw [h]
  exact isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

/-- Fix the marked site and periodic weight on a subsequence and produce a
transfer array, retaining the positive correlation in the limit. -/
theorem extract : InverseSubsequenceSpec.extractStatement := by
  classical
  intro k d N h ψ f mark δ hN hNtop hh hδ hcorr
  obtain ⟨marked, hmarked⟩ := Finite.exists_infinite_fiber mark
  have hinf : (Set.ofPred (fun l => mark l = marked)).Infinite := Set.infinite_coe_iff.mp hmarked
  let ρ := Nat.nth (fun l => mark l = marked)
  have hρ : StrictMono ρ := Nat.nth_strictMono hinf
  have hmark (l : ℕ) : mark (ρ l) = marked := Nat.nth_mem_of_infinite hinf l
  obtain ⟨e, H, F, he, hH, hF, hnew, hHinj⟩ := exists_padding h hh f marked
  let c (l : ℕ) := weightedCorrelation (N l) (ψ l) h (fun j => (f l j).toArithmeticSequence)
  let : CompactSpace OrdinaryV89.K := compactDisk
  let x (l : ℕ) :
      ((Set.Icc (1 : ℕ) (d : ℕ)) → OrdinaryV89.K) ×
        (Fin (max 2 k) → ℕ → Circle) × OrdinaryV89.K :=
    (ψ (ρ l), fun j n => F (ρ l) j n,
      ⟨c (ρ l), correlation_norm_le _ (hN _) _ h _⟩)
  obtain ⟨⟨w, a, z⟩, τ, hτ, hx⟩ := CompactSpace.tendsto_subseq x
  let σ := ρ ∘ τ
  have hσ : StrictMono σ := hρ.comp hτ
  let g := F ∘ σ
  have hw : Tendsto (fun l r => ψ (σ l) r) atTop (𝓝 w) :=
    (continuous_fst.tendsto _).comp hx
  have ha : ∀ j n, Tendsto (fun l => g l j n) atTop (𝓝 (a j n)) := by
    have H : Tendsto (fun l j n => g l j n) atTop (𝓝 a) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp hx
    exact fun j n => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp H j) n
  have hz : Tendsto (fun l => c (σ l)) atTop (𝓝 (z : ℂ)) :=
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hx
  let α (j : Fin (max 2 k)) := phaseOfLimit (fun l => g l j) (a j) (ha j)
  have hα : ∀ j n, Tendsto (fun l => g l j n) atTop (𝓝 (α j n)) := ha
  have huniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ r,
      ‖(ψ (σ l) r : ℂ) - (w r : ℂ)‖ < ε := by
    intro ε hε
    apply Filter.eventually_all.mpr
    intro r
    have hr : Tendsto (fun l => (ψ (σ l) r : ℂ)) atTop (𝓝 (w r : ℂ)) :=
      (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp hw r)
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hr ε hε
  let c' (l : ℕ) := weightedCorrelation (N (σ l)) w H (fun j => (g l j).toArithmeticSequence)
  have hdiff : Tendsto (fun l => c' l - c (σ l)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [huniform (ε / 2) (by positivity)] with l hl
    rw [dist_zero_right]
    have hpad := correlation_eq_of_padding (N (σ l)) (ψ (σ l)) e h H
      (f (σ l)) (g l) hH (hF (σ l)) (fun j hj =>
        ⟨(hnew j hj).1, (hnew j hj).2 (σ l)⟩)
    have hb := correlation_sub_norm_le (N (σ l)) (hN _) w (ψ (σ l)) H (g l) (ε / 2)
      (fun r => by rw [norm_sub_rev]; exact (hl r).le)
    have heq : c' l - c (σ l) =
        c' l - weightedCorrelation (N (σ l)) (ψ (σ l)) H
          (fun j => (g l j).toArithmeticSequence) := by rw [hpad]
    rw [heq]
    exact hb.trans_lt (by linarith)
  refine ⟨σ, marked, e, H, g, w, α, z, hσ, fun l => hmark (τ l), he, hH,
    fun l j => hF (σ l) j, fun j hj => ⟨(hnew j hj).1, fun l => (hnew j hj).2 (σ l)⟩,
    huniform, hα, ⟨le_max_left _ _, hHinj, ?_⟩, hdiff, ?_, ?_⟩
  · exact arrayHypothesis_of_phase_limit _ (fun l => hN (σ l))
      (hNtop.comp hσ.tendsto_atTop) g α hα
  · exact ge_of_tendsto hz.norm (Eventually.of_forall fun l => hcorr (σ l))
  · simpa only [sub_add_cancel, zero_add] using hdiff.add hz

end
end ComplexShiftLimits.Companion.InverseSubsequence
