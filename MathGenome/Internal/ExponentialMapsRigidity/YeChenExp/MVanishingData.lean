import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Scales
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthDef

open Filter Function Set
open scoped Topology

namespace YeChenExp

/-- The scale and orbit hypotheses for relative-coordinate histories near zero. -/
def RelativeOrbitHistory (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ) : Prop :=
  MRegime c μ ∧ PuzzleBoundary c Γ ∧ IsScale U r ∧ ζ ≠ 0 ∧
  (∀ᶠ n in freeFilter U, 1 ≤ q n) ∧
  Tendsto (fun n => lagPoint c (x n) (q n) 0 / (r n : ℂ)) (freeFilter U) (𝓝 ζ) ∧
  (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in freeFilter U,
    ∀ i : ℕ, 1 ≤ i → i < q n → c₁ * r n ≤ ‖lagPoint c (x n) (q n) i‖) ∧
  q ∈ effectiveTimes c U r

/-- A history satisfying (15.1) at fixed depth `m`, with arbitrary source `x n`. -/
def VanishingWidthHistory (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ) : Prop :=
  RelativeOrbitHistory c μ Γ U r x q ζ ∧
    Tendsto (fun n => relativeWidth c Γ (x n) (q n) m (q n)) (freeFilter U) (𝓝 0)

/-- Terminal convergence places the terminal mark in the fixed central piece.
Since each boundary is a pullback, every mark then has its prescribed piece. -/
theorem eventually_central_admissible (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ)
    (U : FreeUltrafilter) (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ)
    (h : RelativeOrbitHistory c μ Γ U r x q ζ) :
    ∀ᶠ n in freeFilter U,
      lagPoint c (x n) (q n) 0 ∈ centralPiece c Γ m ∧
      PuzzleAdmissible c Γ (x n) (q n) m := by
  obtain ⟨hregime, hΓ, hr, _, _, hterminal, _, _⟩ := h
  have havoid := centralOrbitAvoids_of_recurs c Γ hΓ hregime.2
  have hzero : (0 : ℂ) ∈ (puzzleBoundaryAt c Γ m)ᶜ := havoid m
  have hf : Continuous (f c) := continuous_const.mul Complex.continuous_exp
  have hopen : IsOpen (puzzleBoundaryAt c Γ m)ᶜ :=
    (hΓ.2.2.1.preimage (hf.iterate m)).isOpen_compl
  have hcentral : centralPiece c Γ m ∈ 𝓝 (0 : ℂ) :=
    hopen.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzero)
  have hscale : Tendsto (fun n => (r n : ℂ)) (freeFilter U) (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hr.2
  have hterminal_zero :
      Tendsto (fun n => lagPoint c (x n) (q n) 0) (freeFilter U) (𝓝 0) := by
    have hprod := hterminal.mul hscale
    rw [mul_zero] at hprod
    refine hprod.congr fun n => ?_
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr.1 n).ne')
  filter_upwards [hterminal_zero.eventually_mem hcentral] with n hn
  refine ⟨hn, ?_⟩
  have hterminal_out : (f c)^[m] (lagPoint c (x n) (q n) 0) ∉ Γ :=
    connectedComponentIn_subset _ _ hn
  intro i hi
  change (f c)^[m + i] ((f c)^[q n - i] (x n)) ∉ Γ
  change (f c)^[m] ((f c)^[q n] (x n)) ∉ Γ at hterminal_out
  simpa only [← Function.iterate_add_apply, Nat.add_assoc, Nat.add_sub_of_le hi]
    using hterminal_out

end YeChenExp
