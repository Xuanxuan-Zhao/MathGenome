import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTHopfLax

namespace A056

noncomputable abbrev OTHopfLax.hopfLax {n : ℕ} := @A056.hopfLax n

variable {n : ℕ} {r : ℝ}

@[simp] theorem hopfLax_zero (f : E n → ℝ) : hopfLax 0 f = f := by
  funext x
  exact ite_eq_right (lt_irrefl (0 : ℝ))

theorem hopfLax_of_pos (hr : 0 < r) (f : E n → ℝ) (x : E n) :
    hopfLax r f x = ⨅ z : E n, f z + ‖x - z‖ ^ 2 / (2 * r) :=
  ite_eq_left hr

/-- A lower bound for the initial datum also bounds every penalized value. -/
theorem isGLB_hopfLax (hr : 0 < r) {f : E n → ℝ} (hf : BddBelow (Set.range f))
    (x : E n) :
    IsGLB (Set.range fun z : E n => f z + ‖x - z‖ ^ 2 / (2 * r)) (hopfLax r f x) := by
  rw [hopfLax_of_pos hr]
  refine isGLB_csInf (Set.range_nonempty _) ?_
  obtain ⟨b, hb⟩ := hf
  refine ⟨b, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact (hb (Set.mem_range_self z)).trans
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_pos two_pos hr).le))

end A056
