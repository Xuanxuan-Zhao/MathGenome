import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U344.Quotient

/-! R057-D05-344. Compatibility of the exterior quotient with generators and grading. -/
open Specs.D05.M15.WedgeSign.KernelRank
open D05.M15.WedgeSign.KernelRank

namespace NotesR057.D05.U344

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem quotientEquiv_projection (U : Submodule K V) (a : ExteriorAlgebra K V) :
    quotientEquiv U (quotientProjection U a) = ExteriorAlgebra.map U.mkQ a :=
  quotientForward_projection U a

theorem quotientEquiv_generator (U : Submodule K V) (x : V) :
    quotientEquiv U (quotientProjection U (ExteriorAlgebra.ι K x)) =
      ExteriorAlgebra.ι K (U.mkQ x) := by
  rw [quotientEquiv_projection, ExteriorAlgebra.map_apply_ι]

theorem quotientEquiv_degree (U : Submodule K V) (p : ℕ) :
    ((⋀[K]^p V).map (quotientProjection U).toLinearMap).map
      (quotientEquiv U).toLinearMap = ⋀[K]^p (V ⧸ U) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact D05.M15.WedgeSign.degree_preserved U.mkQ p a ha
  · intro b hb
    obtain ⟨a, ha⟩ := exteriorPower.map_surjective (n := p) U.mkQ_surjective ⟨b, hb⟩
    refine ⟨quotientProjection U a.val, ⟨a.val, a.property, rfl⟩, ?_⟩
    exact (quotientEquiv_projection U a.val).trans
      ((exteriorPower.coe_map U.mkQ a).symm.trans (congrArg Subtype.val ha))

end NotesR057.D05.U344
