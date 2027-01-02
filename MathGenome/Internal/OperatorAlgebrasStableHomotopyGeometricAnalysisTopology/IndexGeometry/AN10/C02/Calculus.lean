import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C02.Calculus

namespace IndexGeometry.AN10.C02.Calculus
open IndexGeometry.AN10.Star.Spec
open ExpandedFA.CStar.ContinuousNormalCalculus
open Unitization

private theorem image_elemental {B D : Type*} [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra D] (ψ : B →⋆ₙₐ[ℂ] D) (hψ : Isometry ψ) (b : B) :
    ψ '' (NonUnitalStarAlgebra.elemental ℂ b : Set B) =
      (NonUnitalStarAlgebra.elemental ℂ (ψ b) : Set D) := by
  change ((NonUnitalStarAlgebra.elemental ℂ b).map ψ : Set D) = _
  rw [NonUnitalStarAlgebra.elemental, ← NonUnitalStarSubalgebra.topologicalClosure_map _
    hψ.isClosedEmbedding.isClosedMap hψ.continuous, NonUnitalStarAlgHom.map_adjoin,
    Set.image_singleton]
  rfl

theorem normalCalculus_conditional.{v} : Spec.NormalCalculus.{v} := by
  refine ⟨normal_calculus, normal_calculus_unique, ?_⟩
  intro A _ a ha Φ hΦ hid
  have h₀ : (0 : ℂ) ∈ spectrum ℂ (inclusion A a) := zero_mem_spectrum_inr ℂ ℂ a
  let s := spectrum ℂ (inclusion A a)
  let z : s := ⟨0, h₀⟩
  let π : Unitization ℂ A →⋆ₐ[ℂ] ℂ :=
    { fstHom ℂ A with map_star' := fun x => fst_star x }
  have heval : π.comp Φ = ContinuousMap.evalStarAlgHom ℂ ℂ z := by
    apply ContinuousMap.UniqueHom.eq_of_continuous_of_map_id s
    · exact (Unitization.continuous_fst (𝕜 := ℂ)).comp hΦ
    · exact continuous_eval_const z
    · rw [StarAlgHom.comp_apply, hid]
      rfl
  refine ⟨h₀, ?_, ?_⟩
  · intro f
    have hf : (Φ f).fst = f z := DFunLike.congr_fun heval f
    change Φ f ∈ Set.range (inclusion A) ↔ f z = 0
    rw [← hf]
    constructor
    · rintro ⟨b, hb⟩
      rw [← hb]
      rfl
    · intro h
      exact ⟨(Φ f).snd, Unitization.ext h.symm rfl⟩
  · have hn : IsStarNormal (inclusion A a) := isStarNormal_inr.mpr ha
    have hi : Isometry Φ := by
      obtain ⟨Ψ, hΨ, hΨid, _⟩ := normal_calculus _ _ hn
      rw [normal_calculus_unique _ _ hn Φ Ψ hΦ hΨ.continuous hid hΨid]
      exact hΨ
    let x := (ContinuousMap.id ℂ).restrict s
    have hk : {f : C(s, ℂ) | f z = 0} =
        (NonUnitalStarAlgebra.elemental ℂ x : Set C(s, ℂ)) :=
      ContinuousMap.ker_evalStarAlgHom_eq_closure_adjoin_id s h₀
    rw [hk, image_elemental (inclusion A) isometry_inr]
    exact (image_elemental Φ.toNonUnitalStarAlgHom hi x).trans
      (congrArg (fun b => (NonUnitalStarAlgebra.elemental ℂ b : Set (Unitization ℂ A))) hid)

end IndexGeometry.AN10.C02.Calculus

universe v8_closure_9a3c1b8d9b1b3ee9_u0
theorem _root_.«IndexGeometry».«AN10».«C02».«Calculus».«normalCalculus» : _root_.«IndexGeometry».«AN10».«C02».«Calculus».«Spec».«NormalCalculus».{v8_closure_9a3c1b8d9b1b3ee9_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«Calculus».«normalCalculus_conditional».{v8_closure_9a3c1b8d9b1b3ee9_u0}
