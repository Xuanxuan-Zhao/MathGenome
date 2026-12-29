import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U080.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.P102.U080.TestInclusion

open P102.U4
namespace NotesR057.P102.U080

/-- R057-P1-02-080. Precomposition with the continuous test inclusion
works even when the dual functional has no given integral representation. -/
theorem endpointRestriction : EndpointRestrictionStatement := by
  intro d 𝕜 _ Ω p _ hp
  let J := testCLM (𝕜 := 𝕜) Ω p hp
  let R : NegativeSobolev 𝕜 Ω p →ₗ[𝕜] DistributionSpace 𝕜 Ω :=
    { toFun := fun f => f.comp J
      map_add' := fun _ _ => by ext φ; rfl
      map_smul' := fun _ _ => by ext φ; rfl }
  have eval (f : NegativeSobolev 𝕜 Ω p) (φ : TestSpace 𝕜 Ω) :
      R f φ = f (testSobolevZero Ω p φ) := rfl
  refine ⟨R, ⟨?_, ?_⟩, eval, ?_⟩
  · intro f g h
    apply negative_ext_tests Ω p
    intro φ
    rw [← eval, ← eval, h]
  · intro f φ u hu
    rw [testSobolevZero_unique Ω p φ u hu, eval]
  · intro a f ha
    ext φ
    rw [eval, divergenceDistribution_test, ha]

end NotesR057.P102.U080
