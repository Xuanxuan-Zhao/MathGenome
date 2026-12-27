import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C03_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Schwartz
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Tests
import MathGenome.Internal.FourierSobolev.P102.U4.SchwartzRestriction
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Batteries.Tactic.OpenPrivate

open P102.U3 P102.U4
open scoped NNReal
open private seminorm_iSup_le from MathGenome.Internal.FourierSobolev.P102.U3.SchwartzFourier

namespace JointAnalysis.AN11

theorem manuscriptFamily_mono (d : ℕ) : Monotone (manuscriptFamily d) := by
  rintro ⟨N,k⟩ ⟨M,l⟩ h
  have hN : N ≤ M := h.1
  have hk : k ≤ l := h.2
  change manuscriptSeminorm N k ≤ manuscriptSeminorm (d := d) M l
  unfold manuscriptSeminorm
  apply seminorm_iSup_le
  intro n
  apply seminorm_iSup_le
  intro β
  apply seminorm_iSup_le
  intro x
  refine le_trans ?_ (radialPoint_le_manuscript M l
    ⟨n.val, lt_of_lt_of_le n.isLt (Nat.succ_le_succ hk)⟩ β x)
  intro f
  rw [radialPoint_apply, radialPoint_apply]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) hN) (norm_nonneg _)

private theorem bound_tempered {d : ℕ} (u : Tempered d) :
    ∃ (m N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f : Test d, ‖u f‖ ≤ C * Schwartz.p m N f := by
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (manuscript_withSeminorms d)
    u.toSeminorm u.continuous.norm
  let a := s.sup id
  have hs : s.sup (manuscriptFamily d) ≤ manuscriptFamily d a :=
    Finset.sup_le fun i hi => manuscriptFamily_mono d (Finset.le_sup (f := id) hi)
  refine ⟨a.2, a.1, C, C.property, fun f => (h f).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hs f) C.property

private theorem extend_along_injection {E F : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [PolynormableSpace ℂ F]
    (i : E →ₗ[ℂ] F) (hi : Function.Injective i) (T : E →ₗ[ℂ] ℂ)
    (q : Seminorm ℂ F) (hq : Continuous q) (h : ∀ x, ‖T x‖ ≤ q (i x)) :
    ∃ u : F →L[ℂ] ℂ, ∀ x, u (i x) = T x := by
  let e := LinearEquiv.ofInjective i hi
  let L := T.comp e.symm.toLinearMap
  have hL : ∀ y : LinearMap.range i, ‖L y‖ ≤ q y := by
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    change ‖T (e.symm (e x))‖ ≤ q (i x)
    rw [e.symm_apply_apply]
    exact h x
  obtain ⟨u, hu, -⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm
    (LinearMap.range i) L hq hL
  refine ⟨u, fun x => (hu (e x)).trans ?_⟩
  exact congrArg T (e.symm_apply_apply x)

theorem comparingTests : Specs.JointAnalysis.AN11.comparingTests := by
  intro d
  obtain ⟨hc, hi, hd⟩ := schwartzInclusion d ℂ
  obtain ⟨r, hr, hinj⟩ := (dualRestriction d ℂ).1
  refine ⟨hc, hi, hd, r, hr, hinj, fun T => ?_⟩
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨m, N, C, hC, h⟩ := bound_tempered u
    refine ⟨m, N, C, hC, fun φ => ?_⟩
    rw [hr]
    exact h _
  · rintro ⟨m, N, C, hC, h⟩
    let := (manuscript_withSeminorms d).toPolynormableSpace
    let c : ℝ≥0 := ⟨C, hC⟩
    let q : Seminorm ℂ (Test d) := c • manuscriptFamily d (N, m)
    have hq : Continuous q :=
      ((manuscript_withSeminorms d).continuous_seminorm (N, m)).const_smul c
    obtain ⟨u, hu⟩ := extend_along_injection (testToSchwartz d ℂ) hi T.toLinearMap q hq h
    refine ⟨u, ?_⟩
    apply ContinuousLinearMap.ext
    intro φ
    exact (hr u φ).trans (hu φ)

end JointAnalysis.AN11
