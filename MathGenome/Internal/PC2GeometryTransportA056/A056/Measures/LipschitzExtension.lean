import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.LipschitzExtension

open scoped NNReal
open Set
namespace A056.LipschitzExtension

-- The lower bound and cone comparison follow Mathlib's LipschitzOnWith.extend_real.
theorem extendScalar {m : ℕ} {s : Set (E m)} {L : ℝ≥0} {f : E m → ℝ}
    (hf : LipschitzOnWith L f s) :
    ∃ g : E m → ℝ, LipschitzWith L g ∧ Set.EqOn g f s ∧
      (s = ∅ → g = 0) ∧
      (s.Nonempty → ∀ x : E m, BddBelow (Set.range fun a : s => f a + L * dist x a) ∧
        g x = ⨅ a : s, f a + L * dist x a) := by
  rcases eq_empty_or_nonempty s with rfl | hs
  · exact ⟨fun _ => 0, (LipschitzWith.const _).weaken zero_le, eqOn_empty _ _,
      fun _ => rfl, fun h => (h.ne_empty rfl).elim⟩
  have : Nonempty s := hs.to_subtype
  let g := fun x : E m => ⨅ a : s, f a + L * dist x a
  have bound (x : E m) : BddBelow (range fun a : s => f a + L * dist x a) := by
    obtain ⟨z, hz⟩ := hs
    refine ⟨f z - L * dist x z, ?_⟩
    rintro _ ⟨a, rfl⟩
    dsimp
    rw [sub_le_iff_le_add, add_assoc, ← mul_add, add_comm (dist x a)]
    exact (hf.le_add_mul hz a.property).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (dist_triangle_left _ _ _) L.prop) _)
  refine ⟨g, LipschitzWith.of_le_add_mul L ?_, ?_, fun h => (hs.ne_empty h).elim,
    fun _ x => ⟨bound x, rfl⟩⟩
  · intro x y
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun a => ?_
    rw [sub_le_iff_le_add, add_assoc, ← mul_add, add_comm (dist y a)]
    exact (ciInf_le (bound x) a).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) L.prop) _)
  · intro x hx
    refine le_antisymm ?_ (le_ciInf fun a => hf.le_add_mul hx a.property)
    simpa using ciInf_le (bound x) ⟨x, hx⟩

theorem extendVector {m n : ℕ} {s : Set (E m)} {L : ℝ≥0} {f : E m → E n}
    (hf : LipschitzOnWith L f s) :
    ∃ g : E m → E n, LipschitzWith (NNReal.sqrt n * L) g ∧ Set.EqOn g f s ∧
      (s = ∅ → g = 0) ∧
      ∀ i : Fin n, LipschitzWith L (fun x => g x i) ∧
        (s.Nonempty → ∀ x : E m, g x i = ⨅ a : s, f a i + L * dist x a) := by
  have coord (i : Fin n) : LipschitzOnWith L (fun x => f x i) s :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (PiLp.dist_apply_le (f x) (f y) i).trans (hf.dist_le_mul x hx y hy)
  choose u hu using fun i => extendScalar (coord i)
  let v := fun x i => u i x
  have hv : LipschitzWith L v := LipschitzWith.of_dist_le_mul fun x y =>
    (dist_pi_le_iff (mul_nonneg L.prop dist_nonneg)).2 fun i => (hu i).1.dist_le_mul x y
  refine ⟨fun x => WithLp.toLp 2 (v x), ?_, ?_, ?_, fun i =>
    ⟨(hu i).1, fun hs x => ((hu i).2.2.2 hs x).2⟩⟩
  · have ht : LipschitzWith (NNReal.sqrt n) (@WithLp.toLp 2 (Fin n → ℝ)) := by
      simpa [NNReal.sqrt_eq_rpow, ENNReal.toReal_div] using
        PiLp.lipschitzWith_toLp 2 (fun _ : Fin n => ℝ)
    exact ht.comp hv
  · intro x hx
    ext i
    exact (hu i).2.1 hx
  · intro hs
    funext x
    ext i
    exact congrFun ((hu i).2.2.1 hs) x

end A056.LipschitzExtension

