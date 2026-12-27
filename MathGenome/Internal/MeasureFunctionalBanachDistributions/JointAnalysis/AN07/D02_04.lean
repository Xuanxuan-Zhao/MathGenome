import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D02_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_04
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

namespace JointAnalysis.AN07.D02_04
open D02_04Spec

open scoped ComplexOrder

private theorem polynormable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    (h : ExpandedFA.P1.LCS 𝕜 E) : PolynormableSpace 𝕜 E := by
  let := h.1.1
  let := h.1.2
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  let : LocallyConvexSpace 𝕜 E := by
    apply (locallyConvexSpace_iff_exists_convex_subset_zero 𝕜 E).mpr
    intro U hU
    obtain ⟨S, hS, hc, hs⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset_zero ℝ E).mp h.2 U hU
    exact ⟨S, hS, convex_of_nonneg_surjective_algebraMap _
      (fun _ => RCLike.nonneg_iff_exists_ofReal.mp) hc, hs⟩
  exact with_gaugeSeminormFamily.toPolynormableSpace

theorem extension : Extension := by
  intro 𝕜 E _ _ _ _ _ _ h M p hp
  let := h.1.1
  let := polynormable h
  obtain ⟨q, hq, hle⟩ := Seminorm.exists_le_comp_of_isInducing hp (f := M.subtype) ⟨rfl⟩
  let g : M →ₗ[𝕜] M × E := LinearMap.id.prod (-M.subtype)
  let N := LinearMap.range g
  let r : Seminorm 𝕜 (M × E) :=
    p.comp (LinearMap.fst 𝕜 M E) + q.comp (LinearMap.snd 𝕜 M E)
  let f := LinearMap.inr 𝕜 M E
  let t := (QuotientSeminorm.quotient N r).comp (N.mkQ.comp f)
  have formula (x : E) : t x = sInf ((fun y => r (f x + y)) '' (N : Set (M × E))) :=
    QuotientSeminorm.representative N r (f x)
  have upper (x : E) (m : M) : t x ≤ p m + q (x - m.val) := by
    rw [formula]
    apply csInf_le
    · exact ⟨0, by rintro _ ⟨y, _, rfl⟩; exact apply_nonneg r _⟩
    · refine ⟨g m, ⟨m, rfl⟩, ?_⟩
      change p (0 + m) + q (x + -m.val) = _
      rw [zero_add, sub_eq_add_neg]
  have bound : t ≤ q := by
    intro x
    simpa using upper x 0
  refine ⟨t, Seminorm.continuous_of_le hq bound, fun m => le_antisymm ?_ ?_⟩
  · simpa using upper m.val m
  · rw [formula]
    apply le_csInf
    · exact ⟨_, 0, N.zero_mem, rfl⟩
    · rintro _ ⟨y, ⟨n, rfl⟩, rfl⟩
      change p m ≤ p (0 + n) + q (m.val + -n.val)
      rw [zero_add, ← sub_eq_add_neg]
      exact calc
        p m = p (n + (m - n)) := by rw [add_sub_cancel]
        _ ≤ p n + p (m - n) := map_add_le_add _ _ _
        _ ≤ _ := add_le_add_right (hle (m - n)) _

theorem separation : Separation := by
  intro 𝕜 E _ _ _ _ _ _ h M hM x hx
  let := h.1.1
  let := polynormable h
  let := (C02_04.hausdorff M).mpr hM
  have hw := C02_04.quotientFamily M _ (PolynormableSpace.withSeminorms 𝕜 E)
  have hn : M.mkQ x ≠ 0 := mt (Submodule.Quotient.mk_eq_zero M).mp hx
  obtain ⟨s, hs⟩ := hw.separating_of_T1 _ hn
  let q := QuotientSeminorm.quotient M
    (s.sup fun p : {p : Seminorm 𝕜 E // Continuous p} => p.val)
  refine ⟨q.comp M.mkQ, (hw.continuous_seminorm s).comp M.continuous_mkQ, ?_,
    lt_of_le_of_ne (apply_nonneg q _) (Ne.symm hs)⟩
  intro m
  change q (M.mkQ m.val) = 0
  have hz : M.mkQ m.val = 0 := (Submodule.Quotient.mk_eq_zero M).mpr m.property
  rw [hz, map_zero]

end JointAnalysis.AN07.D02_04
