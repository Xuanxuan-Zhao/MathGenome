import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.InjectiveDifferential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SurjectiveImmersion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.AutomaticSmoothness
import Mathlib.Algebra.Group.Graph

open scoped ContDiff Manifold

namespace GeoEleven

/-- A continuous homomorphism of finite-dimensional real Lie groups is smooth. -/
theorem continuousHomomorphism_smooth :
    Specs.GeoEleven.AutomaticSmoothness.continuousHomomorphism_smoothType := by
  intro E G _ _ _ _ _ _ _ _ _ _ F K _ _ _ _ _ _ _ _ _ _ f hf
  let Γ := f.graph
  have hclosed : IsClosed (Γ : Set (G × K)) :=
    isClosed_eq (hf.comp continuous_fst) continuous_snd
  let : ChartedSpace (E × F) (G × K) := prodChartedSpace E G F K
  let : IsManifold 𝓘(ℝ, E × F) ∞ (G × K) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) G K
  let : LieGroup 𝓘(ℝ, E × F) ∞ (G × K) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F))
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E × F) (G := G × K)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E × F) (G := G × K)
  obtain ⟨L, _, c, hm, hg, hinc, _, _, _⟩ := closedSubgroup.{_, _, 0, 0, 0} (E := E × F) Γ hclosed
  let A : Submodule ℝ (E × F) := L.toSubmodule
  let J := 𝓘(ℝ, A)
  let : ChartedSpace A Γ := c
  let : IsManifold J ∞ Γ := hm
  let : LieGroup J ∞ Γ := hg
  let : SecondCountableTopology Γ := by
    change SecondCountableTopology (↥(Γ : Set (G × K)))
    infer_instance
  have hi : ContMDiff J 𝓘(ℝ, E × F) ∞ (Γ.subtype : Γ → G × K) := hinc.1.1
  let p : Γ →* G := (MonoidHom.fst G K).comp Γ.subtype
  have hp : ContMDiff J 𝓘(ℝ, E) ∞ p := by
    rw [modelWithCornersSelf_prod] at hi
    exact hi.fst
  have hpbij : Function.Bijective p := by
    constructor
    · intro x y hxy
      have hx := MonoidHom.mem_graph.mp x.property
      have hy := MonoidHom.mem_graph.mp y.property
      have hfst : x.val.1 = y.val.1 := hxy
      exact Subtype.ext (Prod.ext hfst (hx.symm.trans ((congrArg f hfst).trans hy)))
    · intro x
      exact ⟨⟨(x, f x), MonoidHom.mem_graph.mpr rfl⟩, rfl⟩
  have himm : SmoothImmersion J 𝓘(ℝ, E) p :=
    ⟨hp, InjectiveDifferential.injective_mfderiv_of_injective p hp hpbij.injective⟩
  obtain ⟨d, hd⟩ := bijectiveImmersion himm hpbij
  have hsnd : ContMDiff J 𝓘(ℝ, F) ∞ (fun y : Γ => y.val.2) := by
    rw [modelWithCornersSelf_prod] at hi
    exact hi.snd
  have hcomp : (fun y : Γ => y.val.2) ∘ d.symm = (f : G → K) := by
    funext x
    have hfirst : (d.symm x).val.1 = x := (hd (d.symm x)).symm.trans (d.apply_symm_apply x)
    exact (MonoidHom.mem_graph.mp (d.symm x).property).symm.trans (congrArg f hfirst)
  rw [← hcomp]
  exact hsnd.comp d.symm.contMDiff

end GeoEleven
