import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_12
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PeriodicFrame
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_04
import Mathlib.Analysis.Calculus.Deriv.Shift

open D13Unified.Ch08.Monodromy
open scoped Matrix Matrix.Norms.Operator
namespace FourVolumes.EQ02.C04_12

theorem frames : Specs.FourVolumes.EQ02.C04_12.frames :=
  ⟨PeriodicFrame.transport, PeriodicFrame.complexFrame, PeriodicFrame.realFrame⟩

theorem forcing : Specs.FourVolumes.EQ02.C04_12.forcing := by
  intro 𝕂 _ n A b T s hA hb _hT pA pb M d L admissible
  have mem (t : ℝ) : t ∈ wholeTime.carrier := Set.mem_univ _
  have data : LinearSystemData wholeTime A b :=
    ⟨Set.nontrivial_univ, hA.continuousOn, hb.continuousOn⟩
  have unique {x y ξ} (hx : LinearIVP wholeTime A b x s ξ)
      (hy : LinearIVP wholeTime A b y s ξ) : x = y := by
    have h := (C04_04.variation wholeTime A b s ξ data (mem s)).2
    funext t
    exact ((h x hx).1 (mem t)).trans ((h y hy).1 (mem t)).symm
  have criterion (x ξ) (hx : LinearIVP wholeTime A b x s ξ) :
      Function.Periodic x T ↔ (1 - M) *ᵥ ξ = d := by
    have endpoint : x (s + T) = M *ᵥ ξ + d :=
      ((C04_04.variation wholeTime A b s ξ data (mem s)).2 x hx).1 (mem _)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add', ← endpoint]
    constructor
    · intro hp
      exact hx.2.2.symm.trans (hp s).symm
    intro he
    have shift : LinearIVP wholeTime A b (fun t => x (t + T)) s ξ := by
      refine ⟨⟨?_, fun t _ => ?_⟩, mem s, he.symm⟩
      · have hc : ContDiff ℝ 1 x := contDiffOn_univ.mp hx.1.1
        exact (hc.comp (contDiff_id.add contDiff_const)).contDiffOn
      · have hd := (hx.1.2 (t + T) (mem _)).hasDerivAt (by simp [wholeTime])
        rw [pA t, pb t] at hd
        exact (hd.comp_add_const t T).hasDerivWithinAt
    exact fun t => congrFun (unique shift hx) t
  have compat (ξ) : admissible ξ ↔ L ξ = d := by
    constructor
    · rintro ⟨x, hx, hp⟩
      exact (criterion x ξ hx).mp hp
    · intro h
      have hx := (C04_04.variation wholeTime A b s ξ data (mem s)).1
      exact ⟨_, hx, (criterion _ ξ hx).mpr h⟩
  refine ⟨criterion, ?_, ?_, ?_⟩
  · intro hn
    have hk : LinearMap.ker L = Module.End.eigenspace (Matrix.toLin' M) 1 := by
      ext v
      rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff, one_smul]
      change (1 - M) *ᵥ v = 0 ↔ M *ᵥ v = v
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
    have inj : Function.Injective L := LinearMap.ker_eq_bot.mp
      (hk.trans (not_ne_iff.mp (mt Module.End.hasEigenvalue_iff.mpr hn)))
    obtain ⟨ξ, hξ⟩ := (LinearMap.injective_iff_surjective.mp inj) d
    obtain ⟨x, hx, hp⟩ := (compat ξ).mpr hξ
    refine ⟨x, ⟨hx.1, hp⟩, ?_⟩
    rintro y ⟨hy, py⟩
    have hy' : L (y s) = d := (compat _).mp ⟨y, ⟨hy, mem s, rfl⟩, py⟩
    exact unique ⟨hy, mem s, inj (hy'.trans hξ.symm)⟩ hx
  · constructor
    · rintro ⟨x, hx, hp⟩
      exact ⟨x s, (compat _).mp ⟨x, ⟨hx, mem s, rfl⟩, hp⟩⟩
    · rintro ⟨ξ, hξ⟩
      obtain ⟨x, hx, hp⟩ := (compat ξ).mpr hξ
      exact ⟨x, hx.1, hp⟩
  · intro ξ hξ η
    rw [compat η, LinearMap.mem_ker, map_sub, sub_eq_zero, (compat ξ).mp hξ]

end FourVolumes.EQ02.C04_12
