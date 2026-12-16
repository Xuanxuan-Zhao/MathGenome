import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Windows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Windows

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.Classical.Windows

open OrdinaryV89

private theorem logCancellation_of_zero {b : ArithmeticSequence}
    (hb : ZeroOnPositive b) : UniformLogConvergence b 0 := by
  have hzero (X W : ℝ) : logAverage X W b = 0 := by
    unfold logAverage
    rw [Finset.sum_eq_zero, zero_div]
    intro n hn
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
    simp [hb n hn_pos]
  simpa only [UniformLogConvergence, hzero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ × ℝ => (0 : ℂ)) logWindows (𝓝 0))

private theorem wordCancellation_of_zero {b : ArithmeticSequence}
    (hb : ZeroOnPositive b) : WordCancellation b := by
  intro W hW _ _
  have hcor {m : ℕ} (n : ℕ) (hn : 0 < n) (w : BlockIndex m → ℂ) :
      wordCorrelation b n w = 0 := by
    unfold wordCorrelation
    rw [Finset.sum_eq_zero, zero_div]
    intro t _
    simp [hb (n + t.val) (hn.trans_le (Nat.le_add_right n t.val))]
  have hprefix (m P : ℕ) : wordPrefixAverage b (W m) P = 0 := by
    have : Nonempty (W m) := (hW m).to_subtype
    unfold wordPrefixAverage
    rw [Finset.sum_eq_zero, zero_div]
    intro n hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    simp [hcor n hn_pos, ciSup_const]
  have hlim (m : ℕ) : limsup (wordPrefixAverage b (W m)) atTop = 0 := by
    rw [show wordPrefixAverage b (W m) = fun _ => 0 from funext (hprefix m), limsup_const]
  simpa only [hlim] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

theorem zeroAffineTests : WindowsSpec.zeroAffineTestsStatement := by
  intro b hb k L f i hi
  have hprod (n : ℕ) : affineProduct L f (n : ℤ) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hi, zeroExtend_of_zeroOnPositive b hb]
  exact ⟨by simp [prefixAverage, hprod],
    logCancellation_of_zero (fun n _ => hprod n),
    wordCancellation_of_zero (fun n _ => hprod n)⟩

private theorem balancedLogCancellation_of_zero {b : ArithmeticSequence}
    (hb : ZeroOnPositive b) : BalancedLogCancellation b := by
  intro s _ h _
  apply logCancellation_of_zero
  intro n _
  unfold cubeCorrelation LocalUniformity.CubeSpec.cornerProduct
  apply Finset.prod_eq_zero (Finset.mem_univ (∅ : LocalUniformity.CubeVertex s))
  simp [zeroExtend_of_zeroOnPositive b hb, LocalUniformity.CubeSpec.conjugateAt]

theorem windowsAndWords : WindowsSpec.windowsAndWordsStatement := by
  intro b hb h
  rcases h with hm | hz
  · exact OrdinaryV89.Windows.windowsAndWords b hb hm
  · have htests (k : ℕ) (F : MixedAffineFamily b k) :=
      zeroAffineTests b hz k F.forms F.factors ⟨0, F.arity_pos⟩ F.first_factor
    have hE : E b := fun k _ F => (htests k F).1
    have hwindow : OrdinaryV89.WindowsSpec.MixedWindowCancellation b :=
      fun k _ F => (htests k F).2.1
    have hN : N b := fun k F => (htests k F).2.2
    exact ⟨⟨fun _ => hwindow, fun _ => hE⟩,
      ⟨fun _ => balancedLogCancellation_of_zero hz, fun _ => hE⟩,
      ⟨fun _ => hN, fun _ => hE⟩,
      ⟨fun _ => wordCancellation_of_zero hz, fun _ => hE⟩⟩

theorem logarithmicCubeBound : WindowsSpec.logarithmicCubeBoundStatement :=
  OrdinaryV89.balancedLog_limsup_bound

universe u

theorem classicalEquivalences : WindowsSpec.classicalEquivalencesStatement.{u} :=
  OrdinaryV89.Windows.classicalEquivalences.{u}

theorem liouvilleSquareDivisors : WindowsSpec.liouvilleSquareDivisorsStatement :=
  OrdinaryV89.ClassicalOrbits.liouvilleSquareDivisors

theorem moebiusSquareDivisors : WindowsSpec.moebiusSquareDivisorsStatement :=
  OrdinaryV89.ClassicalOrbits.moebiusSquareDivisors

end ShiftLimits.Classical.Windows
