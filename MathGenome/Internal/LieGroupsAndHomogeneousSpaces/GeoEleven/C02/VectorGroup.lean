import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.VectorGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.Exponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TangentLie

open scoped ContDiff Manifold

namespace GeoEleven.VectorGroup

open _root_.Specs.GeoEleven.VectorGroup
open _root_.Specs.GeoEleven.OneParameter (HasInitialVelocity)

noncomputable abbrev basisNorm (E : Type*) [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup E :=
  basisNormValue E

noncomputable abbrev basisNormedSpace (E : Type*) [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] : letI := basisNorm E; NormedSpace ℝ E :=
  basisNormedSpaceValue E

scoped instance chartedSpace (E : Type*) [TopologicalSpace E] :
    ChartedSpace E (Multiplicative E) :=
  chartedSpaceValue E

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

scoped instance isManifold : IsManifold 𝓘(ℝ, E) ∞ (Multiplicative E) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, E) ∞ E)

scoped instance lieGroup : LieGroup 𝓘(ℝ, E) ∞ (Multiplicative E) where
  contMDiff_mul := by
    change ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : E × E => p.1 + p.2)
    exact contMDiff_fst.add contMDiff_snd
  contMDiff_inv := by
    change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : E => -x)
    exact contMDiff_neg 𝓘(ℝ, E) ∞

theorem topology [FiniteDimensional ℝ E] :
    T2Space (Multiplicative E) ∧ SecondCountableTopology (Multiplicative E) :=
  ⟨inferInstanceAs (T2Space E), inferInstanceAs (SecondCountableTopology E)⟩

theorem simplyConnected :
    ContractibleSpace (Multiplicative E) ∧ SimplyConnectedSpace (Multiplicative E) :=
  ⟨inferInstanceAs (ContractibleSpace E), inferInstanceAs (SimplyConnectedSpace E)⟩

noncomputable abbrev tangentCoordinates (x : Multiplicative E) :
    TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
  tangentCoordinatesValue x

private theorem invariantField_eq_const (v : GroupLieAlgebra 𝓘(ℝ, E) (Multiplicative E)) :
    mulInvariantVectorField v = fun _ => v := by
  funext g
  let d : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  have h : HasFDerivAt (fun y : E => g.toAdd + y) d (0 : E) :=
    (hasFDerivAt_id (0 : E)).const_add g.toAdd
  let u : TangentSpace 𝓘(ℝ, E) (0 : E) := v
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : E => g.toAdd + y) (0 : E) u : E) = v
  rw [h.hasMFDerivAt.mfderiv]
  rfl

theorem bracket_eq_zero (v w : GroupLieAlgebra 𝓘(ℝ, E) (Multiplicative E)) :
    ⁅v, w⁆ = 0 := by
  rw [GroupLieAlgebra.bracket_def, invariantField_eq_const, invariantField_eq_const]
  let V (x : E) : TangentSpace 𝓘(ℝ, E) x := v
  let W (x : E) : TangentSpace 𝓘(ℝ, E) x := w
  change VectorField.mlieBracketWithin 𝓘(ℝ, E) V W Set.univ (0 : E) = 0
  rw [VectorField.mlieBracketWithin_eq_lieBracketWithin]
  let u : E := v
  let z : E := w
  change VectorField.lieBracketWithin ℝ (fun _ : E => u) (fun _ : E => z) Set.univ 0 =
    (0 : E)
  simp [VectorField.lieBracketWithin]

theorem exp_eq [FiniteDimensional ℝ E]
    (v : GroupLieAlgebra 𝓘(ℝ, E) (Multiplicative E)) :
    Exponential.exp v = Multiplicative.ofAdd (tangentCoordinates 1 v) := by
  let : T2Space (Multiplicative E) := (topology (E := E)).1
  let : SecondCountableTopology (Multiplicative E) := (topology (E := E)).2
  let u : E := v
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let γ : ℝ → Multiplicative E := fun t => Multiplicative.ofAdd (t • u)
  have hγ : HasInitialVelocity v γ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact L.contDiff.contMDiff
    · change (0 : ℝ) • u = 0
      exact zero_smul ℝ _
    · intro s t
      change (s + t) • u = s • u + t • u
      exact add_smul s t _
    · change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (L : ℝ → E) 0 (1 : ℝ) : E) = u
      rw [L.hasFDerivAt.hasMFDerivAt.mfderiv]
      exact one_smul ℝ u
  change Exponential.gamma v 1 = _
  rw [← Exponential.gamma_unique v γ hγ]
  exact one_smul ℝ u

theorem linearMap : linearMapType := by
  intro E F _ _ _ _ _ f
  let L : E →L[ℝ] F := ⟨f, f.continuous_of_finiteDimensional⟩
  refine ⟨L.contDiff.contMDiff, ?_⟩
  intro x v
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (L : E → F) x.toAdd v : F) = f v
  rw [mfderiv_eq_fderiv, L.fderiv]
  rfl

end
end GeoEleven.VectorGroup
