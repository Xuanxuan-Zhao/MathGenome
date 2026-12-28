import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Symmetric
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.SelfAdjointRangeCriterion

open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : Operator ℂ H H)

theorem symmetric_closure (h : symmetric S) : S.IsClosable ∧ symmetric S.closure := by
  have hc : S.IsClosable := IsSymmetric.isClosable h
  refine ⟨hc, h.1.mono S.le_closure.1, ?_⟩
  change S.closure ≤ S.closure.adjoint
  rw [adjoint_closure_eq S h.1 hc]
  apply LinearPMap.le_of_le_graph
  rw [← hc.graph_closure_eq_closure_graph]
  exact closure_minimal (LinearPMap.le_graph_of_le h.2) (adjoint_closed S h.1)

theorem shift_norm_sq (h : symmetric S) (z : ℂ) (x : S.domain) :
    ‖S x - z • (x : H)‖ ^ 2 =
      ‖S x - (z.re : ℂ) • (x : H)‖ ^ 2 + |z.im| ^ 2 * ‖(x : H)‖ ^ 2 :=
  IsSymmetric.norm_sub_sq h z x

theorem shift_orthogonal (h : symmetric S) (z : ℂ) :
    (S.toFun - z • S.domain.subtype).range.orthogonal =
      (shift (starRingEnd ℂ z) S.adjoint).ker := by
  rw [← range_shift_eq_range_sub]
  exact orthogonal_shift_range S h.1 z

theorem shift_range_closed (h : symmetric S) (hc : S.IsClosed) (z : ℂ) (hz : z.im ≠ 0) :
    _root_.IsClosed ((S.toFun - z • S.domain.subtype).range : Set H) := by
  rw [← range_shift_eq_range_sub]
  exact closed_symmetric_shift_range_isClosed S hc h z hz

private theorem closed_of_self (h : selfAdjoint S) : S.IsClosed := by
  have he : S = S.adjoint := h.2
  rw [he]
  exact adjoint_closed S h.1

theorem selfAdjoint_iff_ranges (h : symmetric S) :
    selfAdjoint S ↔ (S.toFun - (-Complex.I) • S.domain.subtype).range = ⊤ ∧
      (S.toFun - Complex.I • S.domain.subtype).range = ⊤ := by
  rw [← range_shift_eq_range_sub, ← range_shift_eq_range_sub]
  constructor
  · intro hs
    exact (closed_symmetric_selfAdjoint_iff_ranges S (closed_of_self S hs) h).mp hs
  · rintro ⟨hp, hm⟩
    apply isSelfAdjoint_of_conjugate_shift_ranges S h Complex.I hm
    rwa [Complex.conj_I]

theorem essential_iff_deficiencies (h : symmetric S) :
    essentiallySelfAdjoint S ↔ deficiencyPlus S = ⊥ ∧ deficiencyMinus S = ⊥ := by
  obtain ⟨hc, hs⟩ := symmetric_closure S h
  have he : essentiallySelfAdjoint S ↔ selfAdjoint S.closure :=
    ⟨fun ha => ha.2.2, fun ha => ⟨h.1, hc, ha⟩⟩
  refine he.trans ((closed_symmetric_selfAdjoint_iff_deficiencies S.closure
    hc.closure_isClosed hs).trans ?_)
  change ((shift Complex.I S.closure.adjoint).ker = ⊥ ∧
    (shift (-Complex.I) S.closure.adjoint).ker = ⊥) ↔ _
  rw [adjoint_closure_eq S h.1 hc]
  rfl

theorem essential_iff_dense_ranges (h : symmetric S) :
    essentiallySelfAdjoint S ↔ Dense ((S.toFun - (-Complex.I) • S.domain.subtype).range : Set H) ∧
      Dense ((S.toFun - Complex.I • S.domain.subtype).range : Set H) := by
  rw [essential_iff_deficiencies S h, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.topologicalClosure_eq_top_iff, shift_orthogonal S h, shift_orthogonal S h,
    map_neg, Complex.conj_I, neg_neg]
  rfl

theorem closed_essential_iff_selfAdjoint (h : symmetric S) (hc : S.IsClosed) :
    essentiallySelfAdjoint S ↔ selfAdjoint S :=
  (essential_iff_deficiencies S h).trans
    (closed_symmetric_selfAdjoint_iff_deficiencies S hc h).symm

theorem nonreal_inverse (h : selfAdjoint S) (z : ℂ) (hz : z.im ≠ 0) :
    ∃ R : H →L[ℂ] H, (∀ x : S.domain, R (S x - z • (x : H)) = (x : H)) ∧
      (∀ y : H, ∃ x : S.domain, (x : H) = R y ∧ S x - z • (x : H) = y) ∧
      ‖R‖ ≤ |z.im|⁻¹ := by
  have hs : IsSymmetric S := ⟨h.1, h.2.le⟩
  let T := S.toFun - z • S.domain.subtype
  have hp : 0 < |z.im| := abs_pos.mpr hz
  have lower (x : S.domain) : ‖(x : H)‖ ≤ |z.im|⁻¹ * ‖T x‖ :=
    (le_inv_mul_iff₀ hp).mpr (hs.nonreal_lower_bound z x)
  have hi : Function.Injective T := by
    apply (LinearMap.ker_eq_bot).mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hl := lower x
    rw [LinearMap.mem_ker.mp hx, norm_zero, mul_zero] at hl
    exact Subtype.ext (norm_le_zero_iff.mp hl)
  have ho : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    change (S.toFun - z • S.domain.subtype).range = ⊤
    rw [← range_shift_eq_range_sub,
      closed_symmetric_shift_range S (closed_of_self S h) hs z hz,
      ExpandedFA.Unbounded.IsSelfAdjoint.deficiencySpace_eq_bot h _ (by simpa using hz),
      Submodule.bot_orthogonal_eq_top]
  let e := LinearEquiv.ofBijective T ⟨hi, ho⟩
  let L := S.domain.subtype.comp e.symm.toLinearMap
  have bound (y : H) : ‖L y‖ ≤ |z.im|⁻¹ * ‖y‖ := by
    have hl := lower (e.symm y)
    rw [show T (e.symm y) = y from e.apply_symm_apply y] at hl
    exact hl
  refine ⟨L.mkContinuous _ bound, fun x => ?_, fun y => ⟨e.symm y, rfl,
    e.apply_symm_apply y⟩, L.mkContinuous_norm_le (inv_nonneg.mpr hp.le) bound⟩
  exact congrArg Subtype.val (e.symm_apply_apply x)

/-- Convert the paper's inverse to the shared zI - S convention. -/
theorem nonreal_mem_resolvent (h : selfAdjoint S) (z : ℂ) (hz : z.im ≠ 0) :
    z ∈ FourVolumeAnalysis.AN09.resolventSet S := by
  obtain ⟨R, hl, hr, _⟩ := nonreal_inverse S h z hz
  choose x hx he using hr
  have hd (y : H) : (-R) y ∈ S.domain := by
    change -R y ∈ S.domain
    rw [← hx]
    exact S.domain.neg_mem (x y).property
  refine ⟨⟨-R, hd, fun y => ?_, fun u => ?_⟩⟩
  · have eq : (⟨(-R) y, hd y⟩ : S.domain) = -x y :=
      Subtype.ext (congrArg Neg.neg (hx y).symm)
    rw [eq, S.map_neg, neg_apply, ← hx, smul_neg, neg_sub_neg]
    exact he y
  · rw [neg_apply, ← map_neg, neg_sub, hl]

end FourVolumeAnalysis.AN09
