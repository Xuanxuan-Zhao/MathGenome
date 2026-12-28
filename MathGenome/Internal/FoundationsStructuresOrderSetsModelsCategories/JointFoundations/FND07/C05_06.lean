import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C05_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C05_05

namespace JointFoundations.FND07.C05_06

universe u

theorem unique_embedding {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : ∀ a : K, 0 < a → ∃ n : ℤ, 0 < n ∧ a < (n : K)) :
    ∃! f : K →+* ℝ, Function.Injective f ∧ Monotone f := by
  have arch : ∀ x y : K, 0 < x → 0 < y → ∃ n : ℤ, 1 ≤ n ∧ y ≤ n • x := by
    intro x y hx hy
    obtain ⟨n, hn, hlt⟩ := h (y / x) (div_pos hy hx)
    refine ⟨n, hn, ?_⟩
    rw [zsmul_eq_mul]
    exact ((div_lt_iff₀ hx).mp hlt).le
  obtain ⟨r, hi, hle, hu, _, uniq⟩ := C05_05.holder arch 1 one_pos
  have hr : StrictMono r := fun x y hxy =>
    lt_of_not_ge fun hyx => hxy.not_ge ((hle y x).mp hyx)
  have pos_mul (a : K) (ha : 0 < a) (x : K) : r (a * x) = r a * r x := by
    have hp : 0 < r a := by simpa using hr ha
    have hs : StrictMono (fun t : K => r (a * t) / r a) :=
      fun _ _ hlt => div_lt_div_of_pos_right (hr (mul_lt_mul_of_pos_left hlt ha)) hp
    let s : K →+o ℝ :=
      { toFun := fun t => r (a * t) / r a
        map_zero' := by simp
        map_add' := by intros; simp [mul_add, add_div]
        monotone' := hs.monotone }
    have eq := uniq s hs.injective (fun _ _ => hs.le_iff_le) (by
      change r (a * 1) / r a = 1
      rw [mul_one, div_self hp.ne'])
    have hx : r (a * x) / r a = r x := DFunLike.congr_fun eq x
    exact ((div_eq_iff hp.ne').mp hx).trans (mul_comm _ _)
  have mult (a x : K) : r (a * x) = r a * r x := by
    rcases lt_trichotomy a 0 with ha | ha | ha
    · simpa only [neg_mul, map_neg, neg_inj] using pos_mul (-a) (neg_pos.mpr ha) x
    · simp [ha]
    · exact pos_mul a ha x
  let f : K →+* ℝ :=
    { r.toAddMonoidHom with map_one' := hu, map_mul' := mult }
  refine ⟨f, ⟨hi, hr.monotone⟩, ?_⟩
  rintro g ⟨gi, gm⟩
  let t : K →+o ℝ := { g.toAddMonoidHom with monotone' := gm }
  have ht := uniq t gi (fun _ _ => (gm.strictMono_of_injective gi).le_iff_le) (map_one g)
  exact DFunLike.ext g f fun x => DFunLike.congr_fun ht x

end JointFoundations.FND07.C05_06
