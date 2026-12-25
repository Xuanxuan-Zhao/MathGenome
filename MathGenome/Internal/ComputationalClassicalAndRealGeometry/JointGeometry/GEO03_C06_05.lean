import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Mobius
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C06_05
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.Mobius

open GEO03
open MobiusSpec (Plane representative coordinateDet)

open private conjugation_involutive some_mem_completedLine_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Mobius

theorem fractionalLinear_invariants : MobiusSpec.FractionalLinearInvariants := by
  intro a b c d h
  exact ⟨fractionalLinear_bijective a b c d h, fractionalLinear_circle a b c d h,
    fractionalLinear_crossRatio a b c d h⟩

theorem conjugatedFractionalLinear_invariants :
    MobiusSpec.ConjugatedFractionalLinearInvariants := by
  intro a b c d h f hf
  have hbij := fractionalLinear_bijective a b c d h
  have hc := conjugation_involutive.bijective
  rcases hf with rfl | rfl
  · refine ⟨hc.comp hbij, ?_, ?_⟩
    · intro C hC
      change IsGeneralizedCircle ((extendedConjugation ∘ fractionalLinear a b c d) '' C)
      rw [Set.image_comp]
      exact extendedConjugation_circle _ (fractionalLinear_circle a b c d h C hC)
    · intro q hq
      calc
        _ = extendedConjugation (complexCrossRatio (fractionalLinear a b c d ∘ q)) :=
          extendedConjugation_crossRatio _ (hbij.injective.comp hq)
        _ = _ := congrArg extendedConjugation (fractionalLinear_crossRatio a b c d h q hq)
  · refine ⟨hbij.comp hc, ?_, ?_⟩
    · intro C hC
      change IsGeneralizedCircle ((fractionalLinear a b c d ∘ extendedConjugation) '' C)
      rw [Set.image_comp]
      exact fractionalLinear_circle a b c d h _ (extendedConjugation_circle C hC)
    · intro q hq
      calc
        _ = complexCrossRatio (extendedConjugation ∘ q) :=
          fractionalLinear_crossRatio a b c d h _ (hc.injective.comp hq)
        _ = _ := extendedConjugation_crossRatio q hq

private def extendedRealAxis : Set Plane :=
  completedLine (0 : ℂ) (1 : ℂ) one_ne_zero

private theorem some_mem_extendedRealAxis (z : ℂ) :
    some z ∈ extendedRealAxis ↔ ∃ r : ℝ, (r : ℂ) = z := by
  rw [extendedRealAxis, some_mem_completedLine_iff]
  simp

private theorem extendedRealAxis_isGeneralizedCircle :
    IsGeneralizedCircle extendedRealAxis :=
  Or.inr ⟨0, 1, one_ne_zero, rfl⟩

/-- The only generalized circle through infinity, zero and one is the completed
real axis. Infinity rules out a finite circle. -/
private theorem eq_extendedRealAxis {C : Set Plane} (hC : IsGeneralizedCircle C)
    (hinfty : none ∈ C) (h₀ : some 0 ∈ C) (h₁ : some 1 ∈ C) :
    C = extendedRealAxis := by
  rcases hC with ⟨p, r, hr, rfl⟩ | ⟨p, u, hu, rfl⟩
  · exact (none_notMem_finiteCircle p hr hinfty).elim
  obtain ⟨s, hs⟩ := (some_mem_completedLine_iff hu).mp h₀
  obtain ⟨t, ht⟩ := (some_mem_completedLine_iff hu).mp h₁
  have hdir : (t - s) • u = (1 : ℂ) := by
    rw [sub_smul, ← add_sub_add_right_eq_sub (t • u) (s • u) p, ht, hs, sub_zero]
  have hts : t - s ≠ 0 := by
    intro h
    simp [h] at hdir
  have hu' : u = (t - s)⁻¹ • (1 : ℂ) := by
    rw [← hdir, smul_smul, inv_mul_cancel₀ hts, one_smul]
  have hp : p = -(s • u) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, hs]
  ext z
  cases z with
  | none => simp [extendedRealAxis]
  | some z =>
    rw [some_mem_completedLine_iff, some_mem_extendedRealAxis]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨(r - s) * (t - s)⁻¹, ?_⟩
      rw [hp, ← sub_eq_add_neg, ← sub_smul, hu', smul_smul]
      simp
    · rintro ⟨r, rfl⟩
      refine ⟨r * (t - s) + s, ?_⟩
      rw [hp, ← sub_eq_add_neg, ← sub_smul, add_sub_cancel_right, mul_smul, hdir]
      simp

private theorem crossRatio_normalized (q : Fin 4 → Plane) (hq : Function.Injective q)
    (hinfty : q 0 = none) (h₀ : q 1 = some 0) (h₁ : q 2 = some 1) :
    complexCrossRatio q = q 3 := by
  have hne : q 3 ≠ none := by
    rw [← hinfty]
    exact fun h => (by decide : (3 : Fin 4) ≠ 0) (hq h)
  cases hz : q 3 with
  | none => exact (hne hz).elim
  | some z =>
    change MobiusSpec.complexCrossRatio q = some z
    rw [(complexCrossRatio_determinant q hq).2.2]
    simp [Function.comp_apply, hinfty, h₀, h₁, hz, coordinateDet, representative]

private theorem commonCircle_image_iff {f : Plane → Plane} (hf : Function.Bijective f)
    (hcircle : ∀ C : Set Plane, IsGeneralizedCircle (f '' C) ↔ IsGeneralizedCircle C)
    (q : Fin 4 → Plane) :
    (∃ C : Set Plane, IsGeneralizedCircle C ∧ ∀ i, (f ∘ q) i ∈ C) ↔
      ∃ C : Set Plane, IsGeneralizedCircle C ∧ ∀ i, q i ∈ C := by
  constructor
  · rintro ⟨C, hC, hq⟩
    refine ⟨f ⁻¹' C, (hcircle _).mp ?_, hq⟩
    simpa only [Set.image_preimage_eq C hf.surjective] using hC
  · rintro ⟨C, hC, hq⟩
    exact ⟨f '' C, (hcircle C).mpr hC, fun i => Set.mem_image_of_mem f (hq i)⟩

theorem commonGeneralizedCircle_iff_realCrossRatio :
    MobiusSpec.CommonGeneralizedCircleIffRealCrossRatio := by
  intro q hq
  change (∃ C : Set Plane, IsGeneralizedCircle C ∧ ∀ i, q i ∈ C) ↔
    ∃ r : ℝ, complexCrossRatio q = some (r : ℂ)
  obtain ⟨a, b, c, d, hd, hnorm⟩ :=
    exists_fractionalLinear_normalizes (q ∘ Fin.castSucc) (hq.comp (Fin.castSucc_injective 3))
  let f := fractionalLinear a b c d
  let p := f ∘ q
  have hp : Function.Injective p := (fractionalLinear_bijective a b c d hd).injective.comp hq
  have hinfty : p 0 = none := hnorm 0
  have h₀ : p 1 = some 0 := hnorm 1
  have h₁ : p 2 = some 1 := hnorm 2
  have hratio : complexCrossRatio q = p 3 :=
    (fractionalLinear_crossRatio a b c d hd q hq).symm.trans
      (crossRatio_normalized p hp hinfty h₀ h₁)
  rw [← commonCircle_image_iff (fractionalLinear_bijective a b c d hd)
    (fractionalLinear_circle_iff a b c d hd) q, hratio]
  change (∃ C : Set Plane, IsGeneralizedCircle C ∧ ∀ i, p i ∈ C) ↔ _
  constructor
  · rintro ⟨C, hC, hmem⟩
    have heq := eq_extendedRealAxis hC (hinfty ▸ hmem 0) (h₀ ▸ hmem 1) (h₁ ▸ hmem 2)
    have hmem₃ := hmem 3
    rw [heq] at hmem₃
    have hne : p 3 ≠ none := by
      rw [← hinfty]
      exact fun h => (by decide : (3 : Fin 4) ≠ 0) (hp h)
    cases hz : p 3 with
    | none => exact (hne hz).elim
    | some z =>
      rw [hz] at hmem₃
      obtain ⟨r, hr⟩ := (some_mem_extendedRealAxis z).mp hmem₃
      exact ⟨r, congrArg some hr.symm⟩
  · rintro ⟨r, hr⟩
    refine ⟨extendedRealAxis, extendedRealAxis_isGeneralizedCircle, ?_⟩
    intro i
    fin_cases i
    · change p 0 ∈ _
      simp [hinfty, extendedRealAxis]
    · change p 1 ∈ _
      rw [h₀]
      exact (some_mem_extendedRealAxis 0).mpr ⟨0, Complex.ofReal_zero⟩
    · change p 2 ∈ _
      rw [h₁]
      exact (some_mem_extendedRealAxis 1).mpr ⟨1, Complex.ofReal_one⟩
    · change p 3 ∈ _
      rw [hr]
      exact (some_mem_extendedRealAxis (r : ℂ)).mpr ⟨r, rfl⟩

end JointGeometry.Mobius
