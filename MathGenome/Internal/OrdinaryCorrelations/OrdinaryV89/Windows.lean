import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Windows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BalancedFromE
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BalancedLog
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ClassicalOrbits
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductDefs

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrdinaryCycle
open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.Windows

open WindowsSpec

private theorem log_of_prefix {a : ArithmeticSequence} (ha : OneBounded a)
    (h : Tendsto (fun N : ℕ => prefixAverage (N : ℝ) a) atTop (𝓝 0)) :
    UniformLogConvergence a 0 := by
  rw [uniformLogConvergence_iff]
  intro ε hε
  have ht := Metric.tendsto_nhds.mp h
  have hh : ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      ∀ _ : Unit, ‖prefixAverage (N : ℝ) a - 0‖ < η := by
    intro η hη
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht η hη)
    exact ⟨N₀, fun N hN _ => by simpa [dist_eq_norm] using hN₀ N hN⟩
  obtain ⟨W₀, hW₀, hW⟩ :=
    uniform_log_limit_of_prefix (fun _ : Unit => a) 0 1 (by norm_num)
      (fun _ => ha) hh ε hε
  exact ⟨W₀, hW₀, fun X W h₁ h₂ => (hW X W h₁ h₂ ()).1⟩

open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (cornerProduct position conjugateAt)

private theorem cube_oneBounded {b : ArithmeticSequence} (hb : OneBounded b)
    {s : ℕ} (h : Fin s → ℤ) : OneBounded (cubeCorrelation b h) := by
  intro n _
  unfold cubeCorrelation cornerProduct
  apply (Finset.norm_prod_le _ _).trans
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro w _
  have hz := zeroExtend_mem_K b hb (position (n : ℤ) h w)
  change ‖zeroExtend b (position (n : ℤ) h w)‖ ≤ 1 at hz
  simpa [conjugateAt, LocalUniformity.conjugate, apply_ite] using hz

universe u

theorem windowsAndWords_conditional
    (cycle : OrdinaryCycleSpec.ordinaryCycleStatement.{0}) : windowsAndWordsStatement := by
  intro b hb hmul
  obtain ⟨_, _, _, hC, _, hN, hWord⟩ := cycle b hb hmul
  have hbal : E b ↔ BalancedLogCancellation b := by
    constructor
    · intro he s hs h hh
      exact log_of_prefix (cube_oneBounded hb h) (B_of_E b hb hmul he s hs h hh)
    · intro h
      exact hC.mpr (balancedLog_implies_C b hb h)
  refine ⟨⟨?_, ?_⟩, hbal, hN, hWord⟩
  · intro he k hk F
    exact log_of_prefix (fun n _ => affineProduct_oneBounded F n)
      ((prefixAverage_tendsto_iff_nat _).mp (he k hk F))
  · intro hw
    -- Use (E)-type products with the individual cube vertices as shifts.
    apply hbal.mpr
    intro s hs h hh
    have hk : 2 ≤ Fintype.card (CubeVertex s) := by
      rw [show Fintype.card (CubeVertex s) = 2 ^ s by
        simp [LocalUniformity.CubeVertex]]
      exact le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hs)
    let v : Fin (Fintype.card (CubeVertex s)) := ⟨0, by omega⟩
    let e₀ := (Fintype.equivFin (CubeVertex s)).symm
    let e := e₀.trans (Equiv.swap (e₀ v) ∅)
    let factors : CubeVertex s → ArithmeticSequence := fun w n => conjugateAt w (b n)
    have hfac (w : CubeVertex s) : OneBounded (factors w) ∧ Multiplicative (factors w) := by
      by_cases hw : Even w.card
      · simpa [factors, conjugateAt, LocalUniformity.conjugate, hw] using And.intro hb hmul
      · have hm : Multiplicative (fun n => star (b n)) :=
          ⟨by simp [hmul.1], fun a d ha hd had => by simp [hmul.2 a d ha hd had]⟩
        have hb' : OneBounded (fun n => star (b n)) := fun n hn => by simpa using hb n hn
        simpa [factors, conjugateAt, LocalUniformity.conjugate, hw] using And.intro hb' hm
    let F : MixedAffineFamily b (Fintype.card (CubeVertex s)) :=
      { arity_pos := by omega
        forms := fun i => ⟨1, position (0 : ℤ) h (e i), by decide⟩
        factors := fun i => factors (e i)
        first_factor := by
          have hz : e v = ∅ := Equiv.swap_apply_left _ _
          change factors (e v) = b
          simp [factors, hz, conjugateAt, LocalUniformity.conjugate]
        oneBounded := fun i => (hfac (e i)).1
        multiplicative := fun i => (hfac (e i)).2
        distinct_ratios := by
          intro i j hij
          apply e.injective
          apply hh
          change ((position (0 : ℤ) h (e i) : ℤ) : ℚ) / 1 =
            ((position (0 : ℤ) h (e j) : ℤ) : ℚ) / 1 at hij
          exact_mod_cast (by simpa only [div_one] using hij :
            ((position (0 : ℤ) h (e i) : ℤ) : ℚ) =
              ((position (0 : ℤ) h (e j) : ℤ) : ℚ)) }
    have hprod (n : ℕ) :
        affineProduct F.forms F.factors (n : ℤ) = cubeCorrelation b h n := by
      unfold affineProduct cubeCorrelation cornerProduct
      apply Fintype.prod_equiv e
      intro i
      let t := position (n : ℤ) h (e i)
      change zeroExtend (factors (e i)) ((1 : ℤ) * n + position 0 h (e i)) =
        conjugateAt (e i) (zeroExtend b t)
      rw [show (1 : ℤ) * n + position 0 h (e i) = t by simp [t, position]]
      by_cases ht : 0 < t
      · rw [zeroExtend_positive _ _ ht, zeroExtend_positive _ _ ht]
      · rw [zeroExtend_nonpositive _ _ (le_of_not_gt ht),
          zeroExtend_nonpositive _ _ (le_of_not_gt ht)]
        simp [conjugateAt, LocalUniformity.conjugate]
    simpa only [hprod] using hw _ hk F

private theorem chowla_oneBounded {b : ArithmeticSequence} (hb : OneBounded b)
    {k : ℕ} (h : Fin k → ℤ) (e : Fin k → ℕ) : OneBounded (chowlaProduct b h e) := by
  intro n _
  unfold chowlaProduct
  apply (Finset.norm_prod_le _ _).trans
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (zeroExtend_mem_K b hb _)

private theorem chowla_of_E {b : ArithmeticSequence} (hb : OneBounded b)
    (hmul : Multiplicative b) (he : E b) : Chowla b := by
  classical
  intro k h e hhinj he12 he1
  obtain ⟨j, hj⟩ := he1
  let D : ℤ := (↑(∑ i, (h i).natAbs) : ℤ) + 1
  have hD : ∀ i, h i < D := by
    intro i
    have hs : (h i).natAbs ≤ ∑ l, (h l).natAbs :=
      Finset.single_le_sum (fun l _ => Nat.zero_le (h l).natAbs) (Finset.mem_univ i)
    have hc : ((h i).natAbs : ℤ) ≤ (↑(∑ l, (h l).natAbs) : ℤ) := by exact_mod_cast hs
    dsimp [D]
    omega
  let H : Fin (k + 1) → ℤ := Fin.snoc h D
  have hH : Function.Injective H :=
    Fin.snoc_injective_of_injective hhinj (by rintro ⟨i, hi⟩; exact (hD i).ne hi)
  let seq : Fin (k + 1) → ArithmeticSequence :=
    Fin.snoc (fun i n => b n ^ e i) (fun _ => 1)
  let p : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap 0 j.castSucc
  have hseq (i : Fin (k + 1)) : OneBounded (seq i) ∧ Multiplicative (seq i) := by
    induction i using Fin.lastCases with
    | last =>
      simp only [seq, Fin.snoc_last]
      exact ⟨fun n hn => by simp, by
        constructor <;> simp [LocalUniformity.CoprimeMultiplicative]⟩
    | cast i =>
      simp only [seq, Fin.snoc_castSucc]
      exact ⟨fun n hn => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb n hn),
        ⟨by simp [hmul.1], fun a d ha hd had => by
          change b (a * d) ^ e i = b a ^ e i * b d ^ e i
          rw [hmul.2 a d ha hd had, mul_pow]⟩⟩
  let F : MixedAffineFamily b (k + 1) :=
    { arity_pos := Nat.succ_pos _
      forms := fun i => ⟨1, H (p i), by decide⟩
      factors := fun i => seq (p i)
      first_factor := by simp [p, seq, hj]
      oneBounded := fun i => (hseq (p i)).1
      multiplicative := fun i => (hseq (p i)).2
      distinct_ratios := by
        intro i l hil
        apply p.injective
        apply hH
        change ((H (p i) : ℤ) : ℚ) / 1 = ((H (p l) : ℤ) : ℚ) / 1 at hil
        exact_mod_cast (by simpa only [div_one] using hil :
          ((H (p i) : ℤ) : ℚ) = ((H (p l) : ℤ) : ℚ)) }
  have hprod (n : ℕ) : affineProduct F.forms F.factors (n : ℤ) = chowlaProduct b h e n := by
    unfold affineProduct
    calc
      _ = ∏ i, zeroExtend (seq i) ((n : ℤ) + H i) := by
        apply Fintype.prod_equiv p
        intro i
        simp [F, AffineForm.eval]
      _ = _ := by
        rw [Fin.prod_univ_castSucc]
        have hpos : 0 < (n : ℤ) + H (Fin.last k) := by
          simp only [H, Fin.snoc_last, D]
          positivity
        rw [zeroExtend_positive _ _ hpos]
        simp only [seq, H, Fin.snoc_last, Fin.snoc_castSucc, mul_one, chowlaProduct]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : 0 < (n : ℤ) + h i
        · rw [zeroExtend_positive _ _ hi, zeroExtend_positive _ _ hi]
        · rw [zeroExtend_nonpositive _ _ (le_of_not_gt hi),
            zeroExtend_nonpositive _ _ (le_of_not_gt hi), zero_pow]
          rcases he12 i with h₁ | h₂ <;> simp [*]
  have hk : 2 ≤ k + 1 := by have := j.isLt; omega
  simpa only [hprod] using (prefixAverage_tendsto_iff_nat _).mp (he (k + 1) hk F)

private theorem balancedLog_of_windowChowla {b : ArithmeticSequence}
    (hreal : ∀ n, 0 < n → (b n).im = 0) (hc : WindowChowla b) :
    BalancedLogCancellation b := by
  intro s _ h hh
  let v := (Fintype.equivFin (CubeVertex s)).symm
  let H := position (0 : ℤ) h ∘ v
  have hprod (n : ℕ) : chowlaProduct b H (fun _ => 1) n = cubeCorrelation b h n := by
    unfold chowlaProduct cubeCorrelation cornerProduct
    apply Fintype.prod_equiv v
    intro i
    let t := position (n : ℤ) h (v i)
    have ht : (n : ℤ) + H i = t := by simp [H, t, position]
    rw [pow_one, ht]
    have hstar : star (zeroExtend b t) = zeroExtend b t := by
      by_cases hpos : 0 < t
      · rw [zeroExtend_positive _ _ hpos]
        exact Complex.conj_eq_iff_im.mpr (hreal _ (by omega))
      · rw [zeroExtend_nonpositive _ _ (le_of_not_gt hpos), star_zero]
    change zeroExtend b t = conjugateAt (v i) (zeroExtend b t)
    rw [conjugateAt, LocalUniformity.conjugate]
    split <;> simp only [hstar]
  have hv : Nonempty (Fin (Fintype.card (CubeVertex s))) := ⟨v.symm ∅⟩
  rw [← funext hprod]
  exact hc _ H (fun _ => 1) (hh.comp v.injective)
    (fun _ => Or.inl rfl) ⟨Classical.choice hv, rfl⟩

private theorem classical_chowla_tests
    (cycle : OrdinaryCycleSpec.ordinaryCycleStatement.{u})
    {b : ArithmeticSequence} (hb : OneBounded b) (hmul : Multiplicative b)
    (hreal : ∀ n, 0 < n → (b n).im = 0) :
    (E b ↔ Chowla b) ∧ (Chowla b ↔ WindowChowla b) := by
  have h₁ : E b → Chowla b := chowla_of_E hb hmul
  have h₂ : Chowla b → WindowChowla b := fun hc k h e hh he h₀ =>
    log_of_prefix (chowla_oneBounded hb h e) (hc k h e hh he h₀)
  have h₃ : WindowChowla b → E b := fun hw =>
    (cycle b hb hmul).2.2.2.1.mpr
      (balancedLog_implies_C b hb (balancedLog_of_windowChowla hreal hw))
  exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₂, h₁ ∘ h₃⟩⟩

theorem classicalEquivalences_conditional
    (cycle : OrdinaryCycleSpec.ordinaryCycleStatement.{u}) :
    classicalEquivalencesStatement.{u} := by
  have hlb : OneBounded liouville := LocalUniformity.Arith.liouville_one_bounded
  have hmb : OneBounded moebius := LocalUniformity.Arith.moebius_one_bounded
  have hlm : Multiplicative liouville :=
    ⟨liouville_completelyMultiplicative.1, fun a b ha hb _ =>
      liouville_completelyMultiplicative.2 a b ha hb⟩
  have hmm : Multiplicative moebius := moebius_multiplicative
  obtain ⟨hlCh, hlWin⟩ := classical_chowla_tests cycle hlb hlm
    (fun n _ => by simp [liouville, LocalUniformity.liouville])
  obtain ⟨hmCh, hmWin⟩ := classical_chowla_tests cycle hmb hmm
    (fun n _ => by simp [moebius, LocalUniformity.moebius])
  have hmo := (cycle moebius hmb hmm).1
  have hlo := (cycle liouville hlb hlm).1
  have hlu := (cycle liouville hlb hlm).2.2.1
  have horb := ClassicalOrbits.pointwiseOrthogonality.{u}
  exact ⟨horb, hlo.symm.trans hlu, hlu.symm.trans hlCh,
    hlCh.symm.trans (hlo.trans (horb.symm.trans (hmo.symm.trans hmCh))),
    hlWin, hmWin⟩

end OrdinaryV89.Windows

universe v8_closure_892324409b6a7f68_u0
theorem _root_.«OrdinaryV89».«Windows».«classicalEquivalences» : _root_.«OrdinaryV89».«WindowsSpec».«classicalEquivalencesStatement».{v8_closure_892324409b6a7f68_u0} :=
  @_root_.«OrdinaryV89».«Windows».«classicalEquivalences_conditional».{v8_closure_892324409b6a7f68_u0} (@_root_.«OrdinaryV89».«OrdinaryCycle».«ordinaryCycle».{v8_closure_892324409b6a7f68_u0})
theorem _root_.«OrdinaryV89».«Windows».«windowsAndWords» : _root_.«OrdinaryV89».«WindowsSpec».«windowsAndWordsStatement» :=
  @_root_.«OrdinaryV89».«Windows».«windowsAndWords_conditional» (@_root_.«OrdinaryV89».«OrdinaryCycle».«ordinaryCycle».{0})
