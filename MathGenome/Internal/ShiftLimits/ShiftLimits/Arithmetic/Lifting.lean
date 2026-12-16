import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Moments
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.Lifting
import Mathlib.RingTheory.RootsOfUnity.Complex
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory

namespace ShiftLimits

noncomputable section

abbrev rootSection := LiftingSpec.rootSection
abbrev rootOfUnity := LiftingSpec.rootOfUnity
abbrev uniformRoots := LiftingSpec.uniformRoots
abbrev rootKernel := LiftingSpec.rootKernel
abbrev liftLaw := LiftingSpec.liftLaw
abbrev rootProcessKernel := LiftingSpec.rootProcessKernel

theorem measurable_rootSection (r : ℕ+) : Measurable (rootSection r) :=
  LiftingSpec.measurable_rootSection r

@[simp]
theorem rootSection_pow (r : ℕ+) (z : Circle) : rootSection r z ^ (r : ℕ) = z := by
  have hr : ((r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast r.ne_zero
  unfold rootSection LiftingSpec.rootSection
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hr, Circle.exp_arg]

private theorem circlePrimitiveRoot (r : ℕ+) :
    IsPrimitiveRoot (↑(Circle.exp (2 * Real.pi / (r : ℕ))) : ℂ) (r : ℕ) := by
  rw [Circle.coe_exp]
  push_cast
  rw [div_mul_eq_mul_div]
  exact Complex.isPrimitiveRoot_exp (r : ℕ) r.ne_zero

theorem rootOfUnity_injective (r : ℕ+) : Function.Injective (rootOfUnity r) := by
  intro i j hij
  apply Fin.ext
  exact (circlePrimitiveRoot r).pow_inj i.isLt j.isLt
    (congrArg ((↑) : Circle → ℂ) hij)

theorem range_rootOfUnity (r : ℕ+) :
    Set.range (rootOfUnity r) = {w : Circle | w ^ (r : ℕ) = 1} := by
  ext w
  constructor
  · rintro ⟨j, rfl⟩
    change (Circle.exp (2 * Real.pi / (r : ℕ)) ^ (j : ℕ)) ^ (r : ℕ) = 1
    apply Subtype.ext
    simp only [Circle.coe_pow, Circle.coe_one]
    rw [← pow_mul, Nat.mul_comm (j : ℕ) (r : ℕ), pow_mul, (circlePrimitiveRoot r).pow_eq_one, one_pow]
  · intro hw
    have hw' : (w : ℂ) ^ (r : ℕ) = 1 := congrArg ((↑) : Circle → ℂ) hw
    let : NeZero (r : ℕ) := ⟨r.ne_zero⟩
    obtain ⟨j, hj, hjw⟩ := (circlePrimitiveRoot r).eq_pow_of_pow_eq_one hw'
    exact ⟨⟨j, hj⟩, Subtype.ext hjw⟩

open private withNoise from MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.Lifting

private theorem withNoise_apply {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (ν : ProbabilityMeasure β) {f : α × β → γ} (hf : Measurable f) (x : α) :
    withNoise ν f x = (ν : Measure β).map (fun y => f (x, y)) := by
  unfold withNoise
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

theorem rootKernel_apply (r : ℕ+) (z : Circle) :
    rootKernel r z = (rotateLaw (rootSection r z) (uniformRoots r) : Measure Circle) :=
  withNoise_apply _ (((measurable_rootSection r).comp measurable_fst).mul measurable_snd) z

theorem rootProcessKernel_apply (r : ℕ+) (z : Path Circle) :
    rootProcessKernel r z =
      (iid (uniformRoots r) : Measure (Path Circle)).map
        (fun ε h => rootSection r (z h) * ε h) :=
  withNoise_apply _ (Measurable.of_eval fun h =>
    ((measurable_rootSection r).comp ((measurable_pi_apply h).comp measurable_fst)).mul
      ((measurable_pi_apply h).comp measurable_snd)) z

/-- At a fixed input path, the output is the product of its one-site root laws. -/
theorem rootProcessKernel_eq_infinitePi (r : ℕ+) (z : Path Circle) :
    rootProcessKernel r z = Measure.infinitePi (fun h : ℤ => rootKernel r (z h)) := by
  simp only [rootProcessKernel_apply, rootKernel_apply, rotateLaw, ProcessSpec.rotateLaw,
    ProbabilityMeasure.toMeasure_map]
  change (Measure.infinitePi (fun _ : ℤ => (uniformRoots r : Measure Circle))).map
      (fun ε h => rootSection r (z h) * ε h) = _
  exact Measure.infinitePi_map_pi _ (fun h => measurable_const.mul measurable_id)

end

end ShiftLimits
