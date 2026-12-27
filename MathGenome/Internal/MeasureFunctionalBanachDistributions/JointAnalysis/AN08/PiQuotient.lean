import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PiQuotient
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.PiQuotientNorm
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_04

open UniformSpace
namespace JointAnalysis.AN08.PiQuotient
open AN07 AN07.TensorTopologySpec

theorem completedQuotient {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (q : E →ₗ[𝕜] F) (S : Submodule 𝕜 E) (hs : Function.Surjective q)
    (hk : LinearMap.ker q = S)
    (hn : ∀ y, ‖y‖ = sInf (norm '' {x | q x = y})) :
    let i : E →ₗᵢ[𝕜] Completion E := Completion.toComplₗᵢ
    let L := (S.map i.toLinearMap).topologicalClosure
    ∃ U : (Completion E ⧸ L) ≃ₗᵢ[𝕜] Completion F,
      ∀ x, U (L.mkQ (i x)) = (q x : Completion F) := by
  intro i L
  have he (x : E) : ‖q x‖ = ‖S.mkQ x‖ := by
    rw [hn]
    refine Eq.trans ?_ (quotient_norm_mk_eq S.toAddSubgroup x).symm
    apply congrArg sInf
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      change q z = q x at hz
      refine ⟨z - x, ?_, by simp only [add_sub_cancel]⟩
      change z - x ∈ S
      rw [← hk, LinearMap.mem_ker, map_sub, hz, sub_self]
    · rintro ⟨m, hm, rfl⟩
      change m ∈ S at hm
      rw [← hk, LinearMap.mem_ker] at hm
      exact ⟨x + m, show q (x + m) = q x by rw [map_add, hm, add_zero], rfl⟩
  have hq : Continuous q := (q.mkContinuous 1 fun x => by
    rw [he, one_mul]
    exact Submodule.Quotient.norm_mk_le S x).continuous
  have hS : IsClosed (S : Set E) := by
    rw [← hk]
    exact isClosed_eq hq continuous_const
  let f := S.liftQ q hk.ge
  have hf (z : E ⧸ S) : ‖f z‖ = ‖z‖ := by
    obtain ⟨x, rfl⟩ := S.mkQ_surjective z
    exact he x
  let g : (E ⧸ S) →ₗᵢ[𝕜] F := ⟨f, hf⟩
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨S.mkQ x, rfl⟩
  let j : F →ₗᵢ[𝕜] Completion F := Completion.toComplₗᵢ
  have hj : DenseRange j := Completion.denseRange_coe
  have hd : DenseRange (j.comp g) := hj.comp hg.denseRange j.continuous
  obtain ⟨A, hA, _⟩ := C01_04.completing_quotient 𝕜 E S
  obtain ⟨B, hB, _⟩ := C01_02.completion_uniqueness 𝕜 (E ⧸ S)
    (Completion (E ⧸ S)) (Completion F) Completion.toComplₗᵢ (j.comp g)
    Completion.denseRange_coe hd
  refine ⟨A.symm.trans B, fun x => ?_⟩
  change B (A.symm (L.mkQ (i x))) = _
  rw [← hA x, A.symm_apply_apply]
  exact hB (S.mkQ x)

theorem isometricQuotient : PiQuotientSpec.statement := by
  intro 𝕜 X Y _ _ _ _ _ M N hM hN
  refine ⟨D03_02.tensorCore true 𝕜 X Y, D03_02.tensorTopology_eq true 𝕜 X Y,
    D03_02.tensorCore true 𝕜 (X ⧸ M) (Y ⧸ N),
    D03_02.tensorTopology_eq true 𝕜 (X ⧸ M) (Y ⧸ N), ?_⟩
  obtain ⟨hs, hk⟩ := tensorQuotient_surjective_ker M N
  exact completedQuotient (𝕜 := 𝕜) (E := Space true 𝕜 X Y)
    (F := Space true 𝕜 (X ⧸ M) (Y ⧸ N)) (TensorProduct.map M.mkQ N.mkQ)
    _ hs hk (PiQuotientNorm.normFormula M N)

end JointAnalysis.AN08.PiQuotient
