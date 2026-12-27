import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.QuotientSeminorm

namespace JointAnalysis.AN07.QuotientSeminorm

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (M : Submodule 𝕜 E) (p : Seminorm 𝕜 E)

/-- The quotient seminorm for any linear subspace, even when it is not closed. -/
noncomputable abbrev quotient : Seminorm 𝕜 (E ⧸ M) :=
  QuotientSeminormSpec.quotientValue M p

theorem representative (x : E) :
    quotient M p (M.mkQ x) = sInf ((fun m => p (x + m)) '' (M : Set E)) := by
  let := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  exact quotient_norm_mk_eq M.toAddSubgroup x

theorem independent {x y : E} (h : M.mkQ x = M.mkQ y) :
    sInf ((fun m => p (x + m)) '' (M : Set E)) =
    sInf ((fun m => p (y + m)) '' (M : Set E)) := by
  rw [← representative, ← representative, h]

theorem homogeneous (a : 𝕜) (z : E ⧸ M) :
    quotient M p (a • z) = ‖a‖ * quotient M p z :=
  map_smul_eq_mul _ _ _

theorem triangle (z w : E ⧸ M) :
    quotient M p (z + w) ≤ quotient M p z + quotient M p w :=
  map_add_le_add _ _ _

theorem imageBall (r : ℝ) :
    M.mkQ '' {x | p x < r} = {z | quotient M p z < r} := by
  let := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.norm_mk_le M x).trans_lt hx
  · intro hz
    change ‖z‖ < r at hz
    obtain ⟨x, hx, h⟩ := Submodule.Quotient.norm_mk_lt z (sub_pos.mpr hz)
    rw [add_sub_cancel] at h
    exact ⟨x, h, hx⟩

end JointAnalysis.AN07.QuotientSeminorm
