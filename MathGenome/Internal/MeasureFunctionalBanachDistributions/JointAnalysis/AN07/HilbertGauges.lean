import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.HilbertGauges
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Links

noncomputable section
namespace JointAnalysis.AN07.HilbertGauges
open JointAnalysis.AN07.NullQuotient UniformSpace

def Hilbertian : Spec.HilbertianType := Spec.HilbertianValue

theorem root : Spec.Root := by
  intro 𝕜 E _ _ _ b
  let := @InnerProductSpace.Core.toSeminormedAddCommGroup 𝕜 E _ _ _ b
  let := InnerProductSpace.ofCore b
  refine ⟨normSeminorm 𝕜 E, fun _ => rfl, fun x y => InnerProductSpace.Core.norm_inner_le_norm (c := b) x y, ?_⟩
  intro t hp
  exact ⟨hp, b, fun x => Real.sq_sqrt (b.re_inner_nonneg x)⟩

theorem scale : Spec.Scale := by
  rintro 𝕜 E _ _ _ _ p ⟨hp, b, hb⟩ c hc
  let a : PreInnerProductSpace.Core 𝕜 E :=
    { inner := fun x y => ((c ^ 2 : ℝ) : 𝕜) * b.inner x y
      conj_inner_symm := by
        intro x y
        rw [map_mul, RCLike.conj_ofReal, b.conj_inner_symm]
      re_inner_nonneg := by
        intro x
        rw [RCLike.re_ofReal_mul]
        exact mul_nonneg (sq_nonneg _) (b.re_inner_nonneg x)
      add_left := by
        intro x y z
        rw [b.add_left, mul_add]
      smul_left := by
        intro x y r
        rw [b.smul_left, mul_left_comm] }
  obtain ⟨q, hq, _, h⟩ := root a
  have e : ∀ x, q x = c * p x := by
    intro x
    rw [hq]
    change Real.sqrt (RCLike.re (((c ^ 2 : ℝ) : 𝕜) * b.inner x x)) = _
    rw [RCLike.re_ofReal_mul, ← hb, ← mul_pow,
      Real.sqrt_sq (mul_nonneg hc.le (apply_nonneg p x))]
  refine ⟨q, h ?_, e⟩
  rw [show ⇑q = fun x => c * p x from funext e]
  exact continuous_const.mul hp

theorem sumSquares : Spec.SumSquares := by
  rintro 𝕜 E _ _ _ _ p q ⟨hp, b, hb⟩ ⟨hq, d, hd⟩
  let a : PreInnerProductSpace.Core 𝕜 E :=
    { inner := fun x y => b.inner x y + d.inner x y
      conj_inner_symm := by
        intro x y
        rw [map_add, b.conj_inner_symm, d.conj_inner_symm]
      re_inner_nonneg := by
        intro x
        rw [map_add]
        exact add_nonneg (b.re_inner_nonneg x) (d.re_inner_nonneg x)
      add_left := by
        intro x y z
        rw [b.add_left, d.add_left, add_add_add_comm]
      smul_left := by
        intro x y r
        rw [b.smul_left, d.smul_left, mul_add] }
  obtain ⟨r, hr, _, h⟩ := root a
  have e : ∀ x, r x = Real.sqrt (p x ^ 2 + q x ^ 2) := by
    intro x
    rw [hr, hb, hd, ← map_add]
    rfl
  refine ⟨r, h ?_, ?_, ?_, e⟩
  · rw [show ⇑r = _ from funext e]
    exact ((hp.pow 2).add (hq.pow 2)).sqrt
  · intro x
    rw [e, Real.le_sqrt (apply_nonneg p x) (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro x
    rw [e, Real.le_sqrt (apply_nonneg q x) (by positivity)]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem descent : Spec.Descent := by
  intro 𝕜 E _ _ _ p b hb H
  obtain ⟨s, hs⟩ := (proj p).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (proj_surjective p))
  have section_eq (z : V p) : proj p (s z) = z := DFunLike.congr_fun hs z
  obtain ⟨q, hq, cs, _⟩ := root b
  have eq (x : E) : q x = p x := by
    rw [hq, ← hb, Real.sqrt_sq (apply_nonneg p x)]
  have left (x y : E) : b.inner (s (proj p x)) y = b.inner x y := by
    have hz : q (s (proj p x) - x) = 0 := by
      rw [eq, ← norm_proj, map_sub, section_eq, sub_self, norm_zero]
    have h := cs (s (proj p x) - x) y
    rw [hz, zero_mul, norm_le_zero_iff] at h
    apply sub_eq_zero.mp
    exact (InnerProductSpace.Core.inner_sub_left (c := b) _ _ _).symm.trans h
  let d : InnerProductSpace 𝕜 (V p) :=
    { (inferInstance : NormedSpace 𝕜 (V p)) with
      inner := fun z w => b.inner (s z) (s w)
      norm_sq_eq_re_inner := by
        intro z
        rw [← hb, ← norm_proj, section_eq]
      conj_inner_symm := fun z w => b.conj_inner_symm _ _
      add_left := by
        intro z w u
        rw [map_add, b.add_left]
      smul_left := by
        intro z w r
        rw [map_smul, b.smul_left] }
  refine ⟨d, rfl, ?_, Completion.innerProductSpace, rfl, ?_⟩
  · intro x y
    change b.inner (s (proj p x)) (s (proj p y)) = _
    rw [left, ← b.conj_inner_symm, left, b.conj_inner_symm]
  · exact fun z w => Completion.inner_coe (𝕜 := 𝕜) z w

end JointAnalysis.AN07.HilbertGauges
