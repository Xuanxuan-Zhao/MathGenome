import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ColumnSupport
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ColumnKernels
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

namespace ComplexShiftLimits.Companion.ColumnSupport

open LocalUniformity.Eisenstein
open ColumnSupportSpec Set
open SeparationSpec (Joint join)
open scoped BigOperators

noncomputable section

private theorem box_closed (l u : ℝ) : IsClosed (box l u) :=
  (isClosed_Icc.prod isClosed_Icc).preimage (WithLp.prod_continuous_ofLp ..)

private theorem first_test_nonzero (f : SchwartzMap ℂ ℂ) (W : ℝ → ℂ)
    (A : ℝ) (z : Joint ℝ ℝ) (h : ColumnKernelsSpec.firstKernelValue f W A z ≠ 0) :
    W z.fst ≠ 0 ∧ W z.snd ≠ 0 := by
  unfold ColumnKernelsSpec.firstKernelValue at h
  split at h
  · constructor
    · intro hz
      simp [hz] at h
    · intro hz
      simp [hz] at h
  · exact (h rfl).elim

private theorem second_test_nonzero (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ)
    (A scale : ℝ) (z : Joint ℝ ℝ) (h : ColumnKernelsSpec.secondKernelValue f U A scale z ≠ 0) :
    U (scale * z.fst) ≠ 0 ∧ U (scale * z.snd) ≠ 0 := by
  unfold ColumnKernelsSpec.secondKernelValue at h
  split at h
  · constructor
    · intro hz
      simp [SecondPoissonSpec.normalizedTest, hz] at h
    · intro hz
      simp [SecondPoissonSpec.normalizedTest, hz] at h
  · exact (h rfl).elim

theorem first_support : firstSupportStatement := by
  intro I f W A hW
  constructor
  · apply closure_minimal _ (box_closed ..)
    intro z hz
    obtain ⟨h₁, h₂⟩ := first_test_nonzero f W A z hz
    exact ⟨hW h₁, hW h₂⟩
  · intro z hz
    exact ⟨(ColumnKernelsSpec.firstWindowValue I).core_subset hz.1,
      (ColumnKernelsSpec.firstWindowValue I).core_subset hz.2⟩

private theorem scaled_mem_core (I : CompactRatios) {scale w : ℝ}
    (h₁ : 1 ≤ scale) (h₄ : scale < 4)
    (hw : scale * w ∈ Icc (I.lower / 2) (2 * I.upper)) :
    w ∈ Icc (I.lower / 8) (2 * I.upper) := by
  have hwpos : 0 < w := by
    refine pos_of_mul_pos_left ?_ (by linarith)
    linarith [hw.1, I.lower_pos]
  have hlo := mul_le_mul_of_nonneg_right h₄.le hwpos.le
  have hhi := mul_le_mul_of_nonneg_right h₁ hwpos.le
  exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

theorem second_support : secondSupportStatement := by
  intro I f U A scale hU h₁ h₄
  constructor
  · apply closure_minimal _ (box_closed ..)
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := second_test_nonzero f U A scale z hz
    exact ⟨scaled_mem_core I h₁ h₄ (hU hz₁), scaled_mem_core I h₁ h₄ (hU hz₂)⟩
  · intro z hz
    exact ⟨(ColumnKernelsSpec.secondWindowValue I).core_subset hz.1,
      (ColumnKernelsSpec.secondWindowValue I).core_subset hz.2⟩

private theorem double_sum_extend {α : Type*} {s t : Set α} (hst : s ⊆ t)
    (K : α → α → ℂ)
    (hK : ∀ x ∈ t, ∀ y ∈ t, K x y ≠ 0 → x ∈ s ∧ y ∈ s) :
    (∑ᶠ x : s, ∑ᶠ y : s, K x.val y.val) = ∑ᶠ x : t, ∑ᶠ y : t, K x.val y.val := by
  classical
  calc
    _ = ∑ᶠ x : s, ∑ᶠ y : t, K x.val y.val := by
      apply finsum_congr
      intro x
      rw [finsum_set_coe_eq_finsum_mem, finsum_set_coe_eq_finsum_mem]
      exact finsum_mem_inter_support_eq' _ s t fun y hy =>
        ⟨fun hys => hst hys, fun hyt => (hK x.val (hst x.property) y hyt hy).2⟩
    _ = _ := by
      let inner (x : α) := ∑ᶠ y : t, K x y.val
      change (∑ᶠ x : s, inner x.val) = ∑ᶠ x : t, inner x.val
      rw [finsum_set_coe_eq_finsum_mem (f := inner) s,
        finsum_set_coe_eq_finsum_mem (f := inner) t]
      apply finsum_mem_inter_support_eq' inner s t
      intro x hx
      refine ⟨fun hxs => hst hxs, fun hxt => ?_⟩
      by_contra hxs
      apply hx
      unfold inner
      rw [finsum_set_coe_eq_finsum_mem]
      exact finsum_mem_eq_zero_of_forall_eq_zero fun y hyt =>
        by_contra fun hy => hxs (hK x hxt y hyt hy).1

open FirstPoissonGroupedSpec in
theorem first_sum : firstSumStatement := by
  intro I S M hm ξ W g H L C t d f h hW hL
  let point := columnPoint L (C,t)
  let A := rowParameter H L C d h
  let p := columnFactorValue ξ C t d (dualImage (f,h))
  let old := supportedColumns S I L (C,t)
  let cols := windowColumns S point (I.lower / 2) (2 * I.upper)
  let K (x y : NonzeroIdeal) :=
    p x * star (p y) * ColumnKernelsSpec.firstKernelValue g W A (join (point x) (point y))
  have hcore := (ColumnKernelsSpec.firstWindowValue I).core_subset
  have hsub : old ⊆ cols := fun x hx => ⟨hx.1, (hcore hx.2).1.le, (hcore hx.2).2.le⟩
  calc
    independentColumnSum S I ξ W g H L C t d f h = ∑ᶠ x : old, ∑ᶠ y : old, K x.val y.val := by
      unfold independentColumnSum
      apply finsum_congr
      intro x
      apply finsum_congr
      intro y
      have hkernel := ColumnKernels.firstKernel_atColumns g W H L C t d x.val y.val h hL
      change ColumnKernelsSpec.firstKernelValue g W A (join (point x.val) (point y.val)) =
        W (point x.val) * star (W (point y.val)) *
          poissonKernel g A (join (point x.val) (point y.val)) at hkernel
      dsimp only [K]
      rw [hkernel, star_mul]
      ring
    _ = _ := double_sum_extend hsub K fun x hx y hy hxy => by
      have hn : ColumnKernelsSpec.firstKernelValue g W A (join (point x) (point y)) ≠ 0 :=
        fun hz => hxy (by simp [K, hz])
      obtain ⟨h₁, h₂⟩ := first_test_nonzero g W A _ hn
      exact ⟨⟨hx.1, hW h₁⟩, ⟨hy.1, hW h₂⟩⟩

open SecondPoissonSpec (q qElement multiplier kernel)

theorem second_upper : secondUpperStatement := by
  intro I f U A X X₀ n₁ n₂ hU hX hX₀ hn
  obtain ⟨hn₁, hn₂⟩ := second_test_nonzero f U A (X / X₀) _ hn
  have upper (n : NonzeroIdeal) (hn : U ((X / X₀) * (q n / X)) ≠ 0) :
      q n ≤ 2 * I.upper * X₀ := by
    have hs : (X / X₀) * (q n / X) = q n / X₀ := by
      field_simp [hX.ne', hX₀.ne']
    rw [hs] at hn
    exact (div_le_iff₀ hX₀).mp (hU hn).2
  exact ⟨upper n₁ hn₁, upper n₂ hn₂⟩

theorem second_sum : secondSumStatement := by
  intro I S M hm ξ f U cI totalScale F H L X r f' k hU hL hX
  let X₀ := L / (q r * q f')
  change 1 ≤ X / X₀ → X / X₀ < 4 → _
  intro h₁ h₄
  let old := RowsSpec.columnIndices S (2 * I.upper * X₀) (fun _ => True)
  let point (n : NonzeroIdeal) := q n / X
  let cols := windowColumns S point (I.lower / 16) (4 * I.upper)
  let good : Set NonzeroIdeal := {n | RowsSpec.GoodSquarefree S n}
  let p := multiplier ξ r f' k
  let A := cI * totalScale * F * qElement k * q r ^ 2 / (H * L)
  let K₀ (x y : NonzeroIdeal) :=
    ColumnKernelsSpec.secondKernelValue f U A (X / X₀) (join (point x) (point y))
  let K (x y : NonzeroIdeal) := p x * star (p y) * K₀ x y
  have q_pos (n : NonzeroIdeal) : 0 < q n := by exact_mod_cast ZCount.ideal_norm_pos n
  have hX₀ : 0 < X₀ := div_pos hL (mul_pos (q_pos _) (q_pos _))
  have hnonzero (x y : NonzeroIdeal) (hxy : K x y ≠ 0) : K₀ x y ≠ 0 :=
    fun hz => hxy (by simp [K, hz])
  have hold : (∑ᶠ x : old, ∑ᶠ y : old, K x.val y.val) =
      ∑ᶠ x : good, ∑ᶠ y : good, K x.val y.val :=
    double_sum_extend (fun _ hx => hx.1) K fun x hx y hy hxy => by
      obtain ⟨hx', hy'⟩ := second_upper I f U A X X₀ x y hU hX hX₀ (hnonzero x y hxy)
      exact ⟨⟨hx, hx', trivial⟩, ⟨hy, hy', trivial⟩⟩
  have hcols : (∑ᶠ x : cols, ∑ᶠ y : cols, K x.val y.val) =
      ∑ᶠ x : good, ∑ᶠ y : good, K x.val y.val :=
    double_sum_extend (fun _ hx => hx.1) K fun x hx y hy hxy => by
      have hs := (second_support I f U A (X / X₀) hU h₁ h₄).1
        (subset_closure (hnonzero x y hxy))
      have hcore := (ColumnKernelsSpec.secondWindowValue I).core_subset
      exact ⟨⟨hx, (hcore hs.1).1.le, (hcore hs.1).2.le⟩,
        ⟨hy, (hcore hs.2).1.le, (hcore hs.2).2.le⟩⟩
  calc
    _ = ∑ᶠ x : old, ∑ᶠ y : old, K x.val y.val := by
      apply finsum_congr
      intro x
      apply finsum_congr
      intro y
      exact congrArg (fun z => p x.val * star (p y.val) * z)
        (ColumnKernels.secondKernel_atColumns f U cI totalScale F H L X X₀ r x.val y.val k hX hX₀).symm
    _ = _ := hold.trans hcols.symm

theorem finite_characters : finiteCharactersStatement := by
  intro moduli S M hm hvalid hM
  let : Finite (FixedSpec.PrimaryResidues M hm) :=
    (ZFixed.representatives moduli S M hm hvalid hM).1
  exact (AddChar.linearIndependent (Additive (FixedSpec.PrimaryResidues M hm)) ℂ).finite

theorem fixed_character_family : fixedCharacterFamilyStatement := by
  intro moduli S hvalid
  obtain ⟨M, hM, hm⟩ := ZFixed.modulus moduli S hvalid
  exact ⟨M, hm, hM, finite_characters moduli S M hm hvalid hM⟩

end
end ComplexShiftLimits.Companion.ColumnSupport
