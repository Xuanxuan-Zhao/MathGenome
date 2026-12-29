import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_03

open D13Unified
open scoped Matrix Matrix.Norms.Operator
namespace FourVolumes.EQ02.C04_03

theorem abelLiouville : Specs.FourVolumes.EQ02.C04_03.abelLiouville := by
  intro 𝕂 _ n I A X ha hc hd s hs t ht
  exact Ch07.Liouville.det_eq_exp_trace_integral I A X ha hc hd hs ht

theorem transitionPositive : Specs.FourVolumes.EQ02.C04_03.transitionPositive := by
  intro n I A hI ha s hs t ht
  obtain ⟨_, init, _, laws⟩ := C04_02.transport I A hI ha s hs
  have hd := fun u hu => (laws u hu).2.2.2.2.1
  have eq := abelLiouville I A (fun u => evolution I A u s) ha
    (fun u hu => (hd u hu).continuousWithinAt) hd s hs t ht
  rw [eq, init, Matrix.det_one, one_mul, ← Real.exp_eq_exp_ℝ]
  exact Real.exp_pos _

theorem dependence : Specs.FourVolumes.EQ02.C04_03.dependence := by
  intro 𝕂 _ n I A X hI ha hx s hs
  let v : Fin n → homogeneousSpace I A := fun j =>
    ⟨fun t i => X t i j, _, hx j, fun _ => rfl⟩
  let ev := solutionEvaluation I A ⟨s, hs⟩
  obtain ⟨e, he⟩ := C04_01.evaluationEquiv I A ⟨s, hs⟩ hI ha
  have inj : Function.Injective ev := by
    unfold ev
    rw [← he]
    exact e.injective
  have h : LinearIndependent 𝕂 (X s).col ↔
      LinearIndependent 𝕂 (fun j (t : I.carrier) i => X t i j) := by
    change LinearIndependent 𝕂 (ev ∘ v) ↔
      LinearIndependent 𝕂 ((homogeneousSpace I A).subtype ∘ v)
    rw [ev.linearIndependent_iff (LinearMap.ker_eq_bot.mpr inj),
      (homogeneousSpace I A).subtype.linearIndependent_iff
        (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))]
  rw [← h, Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_ne_iff]

theorem counterexample : Specs.FourVolumes.EQ02.C04_03.counterexample := by
  intro 𝕂 _ I hI X
  obtain ⟨x, hx, y, hy, hxy⟩ := hI
  have ne : (x : 𝕂) ≠ (y : 𝕂) := fun h => hxy (RCLike.ofReal_injective h)
  constructor
  · intro t
    simp [X, Matrix.det_fin_two, pow_two]
  rw [linearIndependent_fin2]
  constructor
  · intro h
    have hz (t : I.carrier) : (t.val : 𝕂) = 0 := congrFun (congrFun h t) 0
    exact ne ((hz ⟨x, hx⟩).trans (hz ⟨y, hy⟩).symm)
  · intro a h
    have he (t : I.carrier) : a * (t.val : 𝕂) = 1 := congrFun (congrFun h t) 0
    have ax := he ⟨x, hx⟩
    have ay := he ⟨y, hy⟩
    have ha : a ≠ 0 := by
      intro h0
      simp [h0] at ax
    exact ne (mul_left_cancel₀ ha (ax.trans ay.symm))

end FourVolumes.EQ02.C04_03
