import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.PureNorming
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.NormingState
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Convex.KreinMilman

namespace IndexGeometry.AN10.PureNorming
open scoped ComplexOrder
open C03.States.Spec
universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]

private def face (a : A) : Set (A → ℂ) :=
  (fun f : WeakDual ℂ A => (f : A → ℂ)) ''
    ((WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ A) 1) ∩
      ({f | ∀ x : A, 0 ≤ f (star x * x)} ∩ {f | (f (star a * a)).re = ‖a‖ ^ 2}))

private theorem compact_face (a : A) : IsCompact (face a) := by
  have pos : IsClosed {f : WeakDual ℂ A | ∀ x : A, 0 ≤ f (star x * x)} := by
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro x
    have hc := WeakDual.eval_continuous (𝕜 := ℂ) (star x * x)
    simp only [Complex.nonneg_iff, Set.setOf_and]
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hc)).inter
      (isClosed_eq continuous_const (Complex.continuous_im.comp hc))
  exact ((WeakDual.isCompact_closedBall (0 : StrongDual ℂ A) 1).inter_right
    (pos.inter (isClosed_eq (Complex.continuous_re.comp (WeakDual.eval_continuous _))
      continuous_const))).image WeakDual.coeFn_continuous

private theorem mem_face {a : A} {f : A →L[ℂ] ℂ} (hf : IsState A f)
    (he : (f (star a * a)).re = ‖a‖ ^ 2) : (f : A → ℂ) ∈ face a := by
  refine ⟨StrongDual.toWeakDual f, ⟨?_, hf.1, he⟩, rfl⟩
  change f ∈ Metric.closedBall (0 : A →L[ℂ] ℂ) 1
  rw [Metric.mem_closedBall, dist_zero_right, hf.2]

private theorem upper (a : A) {f : A →L[ℂ] ℂ} (hf : IsState A f) :
    (f (star a * a)).re ≤ ‖a‖ ^ 2 := by
  apply (Complex.re_le_norm _).trans
  simpa only [hf.2, one_mul, CStarRing.norm_star_mul_self, sq] using
    f.le_opNorm (star a * a)

private theorem both_max {x y c s t : ℝ} (hx : x ≤ c) (hy : y ≤ c)
    (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) (he : s*x + t*y = c) :
    x = c ∧ y = c := by
  have h : s*x + t*y = s*c + t*c := by rw [he, ← add_mul, hst, one_mul]
  constructor
  · apply le_antisymm hx
    apply le_of_mul_le_mul_left _ hs
    linarith only [h, mul_le_mul_of_nonneg_left hy ht.le]
  · apply le_antisymm hy
    apply le_of_mul_le_mul_left _ ht
    linarith only [h, mul_le_mul_of_nonneg_left hx hs.le]

/-- Work with positive contractions so that compactness holds even without a unit.
Attaining the maximum at a nonzero square then forces normalization. -/
theorem exists_pure_norming_state : Spec.exists_pure_norming_state.{u} := by
  intro A _ a ha
  obtain ⟨g, hg, hga⟩ := NormingState.exists_norming_state A a ha
  have hn : (face a).Nonempty := by
    refine ⟨g, mem_face hg ?_⟩
    rw [hga, ← Complex.ofReal_pow, Complex.ofReal_re]
  obtain ⟨_, ⟨f, ⟨hb, hp, he⟩, rfl⟩, hex⟩ :=
    (compact_face a).extremePoints_nonempty hn
  let φ : A →L[ℂ] ℂ := f.toStrongDual
  change (φ (star a * a)).re = ‖a‖ ^ 2 at he
  change IsPositiveFunctional A φ at hp
  have heq : φ (star a * a) = (‖a‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow]
    exact Complex.ext he (Complex.nonneg_iff.mp (hp a)).2.symm
  have hnorm : ‖φ‖ = 1 := by
    change φ ∈ Metric.closedBall (0 : A →L[ℂ] ℂ) 1 at hb
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    refine le_antisymm hb ?_
    have h := (Complex.re_le_norm _).trans (φ.le_opNorm (star a * a))
    rw [he, CStarRing.norm_star_mul_self, ← sq] at h
    exact le_of_mul_le_mul_right (by rwa [one_mul]) (pow_pos (norm_pos_iff.mpr ha) 2)
  refine ⟨φ, ⟨⟨hp, hnorm⟩, ?_⟩, heq⟩
  rintro x hx y hy ⟨s, t, hs, ht, hst, hxy⟩
  have hv := congrArg (fun z : A →L[ℂ] ℂ => (z (star a * a)).re) hxy
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    Complex.add_re, Complex.smul_re, smul_eq_mul, he] at hv
  obtain ⟨ex, ey⟩ := both_max (upper a hx) (upper a hy) hs ht hst hv
  have eq := hex (mem_face hx ex) (mem_face hy ey) ⟨s, t, hs, ht, hst,
    congrArg (fun z : A →L[ℂ] ℂ => (z : A → ℂ)) hxy⟩
  exact ContinuousLinearMap.ext (congrFun eq)

end IndexGeometry.AN10.PureNorming
