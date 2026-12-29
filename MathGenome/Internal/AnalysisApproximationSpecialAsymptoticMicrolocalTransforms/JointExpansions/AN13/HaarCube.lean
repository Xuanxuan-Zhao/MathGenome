import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.HaarCube
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GridFacts
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.FinCases

noncomputable section
open MeasureTheory
namespace JointExpansions.AN13
abbrev haarFactor := Grid.haarFactor
abbrev haar := @Grid.haar

namespace Grid
open private scaled from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GridFacts
variable {d : ℕ}

private def entry (e b : Fin 2) : ℝ := if e = 0 ∨ b = 0 then 1 else -1
private def signs (e b : Bits d) := ∏ i, entry (e i) (b i)
private def scale (q : Cube d) := Real.sqrt (2 ^ (q.level * d))

private theorem symm_signs (e b : Bits d) : signs e b = signs b e := by
  simp only [signs, entry, or_comm]

private theorem signs_zero (b : Bits d) : signs 0 b = 1 := by
  simp [signs, entry]

private theorem orth (e f : Bits d) :
    ∑ b, signs e b * signs f b = if e = f then (2 : ℝ)^d else 0 := by
  have h (a c : Fin 2) : ∑ b, entry a b * entry c b =
      if a = c then (2 : ℝ) else 0 := by
    fin_cases a <;> fin_cases c <;> norm_num [Fin.sum_univ_two, entry]
  unfold signs
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => entry (e i) b * entry (f i) b)]
  simp only [h]
  split
  · subst f; simp
  · rename_i hn
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem outside (q : Cube d) (e : Bits d) (x : Point d) (hx : x ∉ box q) :
    haar q e x = 0 := by
  rw [scaled] at hx
  obtain ⟨i, hi⟩ := not_forall.mp hx
  let t := 2 ^ q.level * x i - (q.index i).val
  have ht : t < 0 ∨ 1 ≤ t := by
    dsimp [t]
    by_contra! h
    exact hi ⟨by linarith, by linarith⟩
  have hz : haarFactor (e i) t = 0 := by
    have h₀ : t ∉ Set.Ico (0 : ℝ) 1 := by simp only [Set.mem_Ico]; rcases ht with h|h <;> rintro ⟨_,_⟩ <;> linarith
    have h₁ : t ∉ Set.Ico (0 : ℝ) (1/2) := by simp only [Set.mem_Ico]; rcases ht with h|h <;> rintro ⟨_,_⟩ <;> linarith
    have h₂ : t ∉ Set.Ico (1/2 : ℝ) 1 := by simp only [Set.mem_Ico]; rcases ht with h|h <;> rintro ⟨_,_⟩ <;> linarith
    simp only [haarFactor, Set.indicator_of_notMem h₀, Set.indicator_of_notMem h₁, Set.indicator_of_notMem h₂, sub_self, ite_self]
  unfold haar
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

private theorem onChild (q : Cube d) (e b : Bits d) (x : Point d)
    (hx : x ∈ box (child q b)) : haar q e x = scale q * signs e b := by
  unfold haar scale signs
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hi := (scaled _ _).mp hx i
  simp only [child, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ] at hi
  generalize hb : b i = a at *
  fin_cases a <;> norm_num at hi <;>
    simp [haarFactor, Set.indicator, Set.mem_Ico, entry] <;>
    split_ifs <;> first | norm_num; done | exfalso; grind

private theorem step_eq (q : Cube d) (g : Point d → ℝ) (v : Bits d → ℝ)
    (ho : ∀ x, x ∉ box q → g x = 0)
    (hc : ∀ b, ∀ x ∈ box (child q b), g x = v b) :
    g = fun x => ∑ b, (box (child q b)).indicator (fun _ => v b) x := by
  funext x
  by_cases hx : x ∈ box q
  · obtain ⟨b,hb⟩ := ((childrenPartition q).2.1 x).mp hx
    rw [Finset.sum_eq_single b, Set.indicator_of_mem hb, hc b x hb]
    · intro c _ hcb
      exact Set.indicator_of_notMem (fun h =>
        Set.disjoint_left.mp ((childrenPartition q).2.2 hcb) h hb) _
    · simp
  · rw [ho x hx]
    exact (Finset.sum_eq_zero fun b _ => Set.indicator_of_notMem
      (fun h => hx (((childrenPartition q).2.1 x).mpr ⟨b,h⟩)) _).symm

private theorem step_integral (q : Cube d) (g : Point d → ℝ) (v : Bits d → ℝ)
    (ho : ∀ x, x ∉ box q → g x = 0)
    (hc : ∀ b, ∀ x ∈ box (child q b), g x = v b) :
    (∫ x, g x) = (1 / (2 : ℝ)^((q.level+1)*d)) * ∑ b, v b := by
  rw [step_eq q g v ho hc, integral_finsetSum, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro b _
    rw [integral_indicator_const _ (boxGeometry _).1, Measure.real,
      (boxGeometry _).2.1, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    rfl
  · intro b _
    rw [integrable_indicator_iff (boxGeometry _).1]
    exact integrableOn_const (by rw [(boxGeometry _).2.1]; exact ENNReal.ofReal_ne_top)

theorem haarParent (q : Cube d) :
    haar q 0 = (box q).indicator (fun _ => Real.sqrt (2 ^ (q.level * d))) := by
  funext x
  by_cases hx : x ∈ box q
  · obtain ⟨b,hb⟩ := ((childrenPartition q).2.1 x).mp hx
    rw [Set.indicator_of_mem hx, onChild q 0 b x hb, signs_zero, mul_one]
    rfl
  · rw [Set.indicator_of_notMem hx, outside q 0 x hx]

theorem haarLocal (q : Cube d) (e : Bits d) :
    (∀ x, x ∉ box q → haar q e x = 0) ∧
    (∀ b, ∃ c, ∀ x ∈ box (child q b), haar q e x = c) ∧
    MemLp (haar q e) 2 volume ∧
    (e ≠ 0 → (∫ x, haar q e x) = 0) := by
  refine ⟨outside q e, fun b => ⟨_, onChild q e b⟩, ?_, ?_⟩
  · rw [step_eq q _ (fun b => scale q * signs e b) (outside q e) (onChild q e)]
    apply memLp_finsetSum
    intro b _
    exact memLp_indicator_const _ (boxGeometry _).1.nullMeasurableSet _
      (.inr (by rw [(boxGeometry _).2.1]; exact ENNReal.ofReal_ne_top))
  · intro he
    have h := orth e 0
    simp only [signs_zero, mul_one, ite_eq_right he] at h
    rw [step_integral q _ (fun b => scale q * signs e b) (outside q e) (onChild q e),
      ← Finset.mul_sum, h, mul_zero, mul_zero]

theorem haarGram (q : Cube d) (e f : Bits d) :
    (∫ x, haar q e x * haar q f x) = if e = f then 1 else 0 := by
  rw [step_integral q _ (fun b => scale q ^ 2 * (signs e b * signs f b))
    (fun x hx => by rw [outside q e x hx, zero_mul])
    (fun b x hx => by rw [onChild q e b x hx, onChild q f b x hx]; ring),
    ← Finset.mul_sum, orth, scale, Real.sq_sqrt (by positivity)]
  split
  · rw [Nat.add_mul, one_mul, pow_add, one_div, inv_mul_cancel₀ (by positivity)]
  · simp

theorem haarExpansion (q : Cube d) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Point d → E) (ho : ∀ x, x ∉ box q → g x = 0)
    (hc : ∀ b, ∃ c, ∀ x ∈ box (child q b), g x = c) :
    ∃ a : Bits d → E, ∀ x, g x = ∑ e, haar q e x • a e := by
  choose v hv using hc
  let D := scale q * (2 : ℝ)^d
  have hd : D ≠ 0 := by unfold D scale; positivity
  refine ⟨fun e => ∑ c, signs c e • (D⁻¹ • v c), fun x => ?_⟩
  by_cases hx : x ∈ box q
  · obtain ⟨b,hb⟩ := ((childrenPartition q).2.1 x).mp hx
    rw [hv b x hb]
    have h (e : Bits d) : haar q e x = scale q * signs b e := by
      rw [onChild q e b x hb, symm_signs]
    simp only [h, Finset.smul_sum, ← mul_smul, mul_assoc]
    rw [Finset.sum_comm]
    have hsum (c : Bits d) :
        (∑ e, scale q * (signs b e * (signs c e * D⁻¹))) =
          if b = c then 1 else 0 := by
      simp only [← mul_assoc, ← Finset.sum_mul]
      simp_rw [mul_assoc (scale q)]
      rw [← Finset.mul_sum, orth]
      split
      · exact mul_inv_cancel₀ hd
      · simp
    simp_rw [← Finset.sum_smul, hsum]
    simp [ite_smul]
  · simp [ho x hx, fun e => outside q e x hx]

end Grid
end JointExpansions.AN13
