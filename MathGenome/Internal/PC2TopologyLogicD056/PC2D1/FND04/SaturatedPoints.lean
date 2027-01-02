import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SaturatedPoints

namespace PC2D1.FND04.SaturatedPoints
open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03 ModalFO
universe u v

theorem extension : Expected.extension.{u} := by
  intro S X I ne
  exact saturatedExtension (lang S) X (ℵ_ 1 : Cardinal.{0}) (aleph0_le_aleph _)

theorem realizeAtPoint : Expected.realizeAtPoint.{u,v} := by
  intro S X I ne sat x ι φ fin
  let A : Set X := {x}
  let r : Bool → A ⊕ Fin 1 := fun b => if b then .inr 0 else .inl ⟨x,rfl⟩
  let ψ : ι → (lang S)[[A]].Formula (Fin 1) :=
    fun i => BoundedFormula.constantsVarsEquiv.symm ((φ i).relabel r)
  have translate (i : ι) (a : Fin 1 → X) :
      (ψ i).Realize a ↔ (φ i).Realize (fun b => if b then a 0 else x) := by
    change BoundedFormula.Realize _ a default ↔ _
    rw [← BoundedFormula.realize_constantsVarsEquiv]
    simp only [ψ, Equiv.apply_symm_apply]
    change Formula.Realize _ _ ↔ _
    rw [Formula.realize_relabel]
    apply iff_of_eq
    apply congrArg (fun f : Bool → X => (φ i).Realize f)
    funext b
    cases b <;> rfl
  -- Each finite witness gives a full type in the corresponding finite intersection.
  let T := namedTheory (lang S) A
  let C := fun i => T.typesWith (Formula.equivSentence (ψ i))
  have all : (⋂ i, C i).Nonempty := by
    apply CompactSpace.iInter_nonempty (fun i => CompleteType.isClosed_typesWith _)
    intro d
    obtain ⟨y, hy⟩ := fin d
    refine ⟨T.typeOf (fun _ : Fin 1 => y), Set.mem_iInter₂.mpr fun i hi => ?_⟩
    exact Theory.CompleteType.formula_mem_typeOf.mpr
      ((translate i (fun _ => y)).mpr (hy i hi))
  obtain ⟨p,hp⟩ := all
  have small : Cardinal.lift.{0} (#A) < Cardinal.lift.{u} (ℵ_ 1 : Cardinal.{0}) := by
    have : Countable A := Set.countable_singleton x
    simp
  obtain ⟨a,rfl⟩ := sat.2 A small p
  refine ⟨a 0, fun i => (translate i a).mp ?_⟩
  exact Theory.CompleteType.formula_mem_typeOf.mp (Set.mem_iInter.mp hp i)

end PC2D1.FND04.SaturatedPoints
