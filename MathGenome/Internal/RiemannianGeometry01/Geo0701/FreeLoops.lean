import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FreeLoops

/-! The parametrized loop interface for D03.14. -/

namespace Geo0701.FreeLoops

open unitInterval

universe u

abbrev Loop : Specs.LoopType.{u} := Specs.Loop

abbrev constant : Specs.constantType.{u} := Specs.constant

abbrev freelyHomotopic : Specs.freelyHomotopicType.{u} := Specs.freelyHomotopic

abbrev nontrivial : Specs.nontrivialType.{u} := Specs.nontrivial

noncomputable abbrev length : Specs.lengthType.{u} := Specs.length

noncomputable abbrev normalize : Specs.normalizeType.{u} := Specs.normalize

theorem affineParameter : Specs.affineParameterType := by
  intro a b hab s t hst
  change ((iccHomeoI a b hab).symm s : ℝ) < ((iccHomeoI a b hab).symm t : ℝ)
  simp only [iccHomeoI_symm_apply_coe]
  have hst' : (s : ℝ) < (t : ℝ) := hst
  exact add_lt_add_left (mul_lt_mul_of_pos_left hst' (sub_pos.mpr hab)) a

theorem length_eq_eVariationOn : Specs.length_eq_eVariationOnType.{u} := by
  intro n M _ _ S g α d hd
  unfold Specs.length eVariationOn
  let partitionEquiv :
      (ℕ × {t : ℕ → I // Monotone t}) ≃
        (ℕ × {t : ℕ → I // Monotone t ∧ ∀ i, t i ∈ (Set.univ : Set I)}) :=
    Equiv.prodCongr (Equiv.refl ℕ)
      { toFun := fun t => ⟨t.1, t.2, fun i => Set.mem_univ (t.1 i)⟩
        invFun := fun t => ⟨t.1, t.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  refine partitionEquiv.iSup_congr (fun p => Finset.sum_congr rfl fun i _ => ?_)
  rw [@edist_dist M d.toPseudoMetricSpace, hd]
  rfl

end Geo0701.FreeLoops
