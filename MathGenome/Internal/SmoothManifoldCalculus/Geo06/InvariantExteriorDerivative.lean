import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.InvariantExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.InvariantExteriorFormula

/-! Invariant evaluation of the exterior derivative (GEO-06 C04.04). -/

set_option autoImplicit false
noncomputable section

namespace Geo06.InvariantExteriorDerivative

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.PartitionData SmoothManifolds.TangentData
  SmoothManifolds.CovectorData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.VectorFieldData
  SmoothManifolds.LieBracketData SmoothManifolds.InvariantExteriorFormulaResults
open Specs.Geo06.InvariantExteriorDerivative

universe u

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {C : CotangentBundle S}

private theorem invariantSum_eq (B : FormBundle C k) (ω : Field S k) (η : Field S (k+1))
    (hω : IsForm B ω) (hη : HasExteriorDerivative C ω η)
    (b : SmoothField C.tangent → SmoothField C.tangent → SmoothField C.tangent)
    (hb : BracketOperation b) (X : Fin (k+1) → SmoothField C.tangent)
    (hf : ∀ i, ScalarSmooth S.smoothStructure.val (omittedEvaluation ω X i)) (p : M) :
    invariantSum b ω X hf p =
      evaluate (TangentSpace S p) (k+1) (η p) (fun i => (X i).val p) := by
  cases k with
  | zero =>
    obtain ⟨f, _, he, hp⟩ := invariant_zero_of_local_extensions C B ω η hω hη (X 0)
    have hf_eq : f = omittedEvaluation ω X 0 := by
      funext q
      rw [he q]
      unfold omittedEvaluation
      exact congrArg (evaluate (TangentSpace S q) 0 (ω q)) (Subsingleton.elim _ _)
    subst f
    have hX : (fun _ : Fin 1 => (X 0).val p) = fun i => (X i).val p := by
      funext i
      rw [Subsingleton.elim i 0]
    have hp' := hp p
    rw [hX] at hp'
    let summand (i : Fin 1) := (-1 : ℝ)^i.val *
      ((X i).val p).val (functionGerm S (omittedEvaluation ω X i) (hf i) p)
    calc
      invariantSum b ω X hf p = (∑ i : Fin 1, summand i) := by
        change (∑ i : Fin 1, summand i) + 0 = _
        exact add_zero _
      _ = summand 0 := Fin.sum_univ_one summand
      _ = _ := by simpa only [summand, Fin.val_zero, pow_zero, one_mul] using hp'.symm
  | succ k =>
    obtain ⟨f, _, he, hp⟩ := invariant_positive_of_local_extensions C k B ω η hω hη b hb X
    have hf_eq : f = omittedEvaluation ω X := funext fun i => funext (he i)
    subst f
    simpa only [invariantSum, bracketSum] using (hp p).symm

private theorem hasInvariantEvaluation (B : FormBundle C k) (ω : Field S k)
    (η : Field S (k+1)) (hω : IsForm B ω) (hη : HasExteriorDerivative C ω η) :
    HasInvariantEvaluation (C := C) ω η := by
  intro b hb
  have hf (X : Fin (k+1) → SmoothField C.tangent) (i : Fin (k+1)) :
      ScalarSmooth S.smoothStructure.val (omittedEvaluation ω X i) :=
    evaluation_smooth C B ω hω (i.removeNth X)
  have hEval := fun X => invariantSum_eq B ω η hω hη b hb X (hf X)
  have hUpdate (X : Fin (k+1) → SmoothField C.tangent) (i : Fin (k+1))
      (V : SmoothField C.tangent) (p : M) :
      (fun j => (Function.update X i V j).val p) =
        Function.update (fun j => (X j).val p) i (V.val p) :=
    Function.comp_update (fun W : SmoothField C.tangent => W.val p) X i V
  refine ⟨hf, hEval, ?_, ?_⟩
  · intro X i Y Z W hW p
    simp only [hEval, hUpdate]
    rw [hW p, AlternatingMap.map_update_add]
  · intro X i h Y W hW p
    simp only [hEval, hUpdate]
    rw [hW p, AlternatingMap.map_update_smul, smul_eq_mul]

theorem invariant_evaluation : invariant_evaluationType.{u} := by
  intro n a M _ S C k B ω hω
  exact hasInvariantEvaluation B ω _ hω
    (ExteriorDerivative.chart_formula C k ω
      (SmoothManifolds.ExteriorDerivativeResults.smooth_regular C k B ω 1 hω))

theorem invariant_evaluation_on_open : invariant_evaluation_on_openType.{u} := by
  intro n a M _ S C s hs
  obtain ⟨T, hi, _, hAtlas, _⟩ := ExteriorDerivative.open_restriction C s hs
  refine ⟨T, hi, hAtlas, fun A k B ω hω => ?_⟩
  obtain ⟨D, _⟩ := Geo06.DifferentialForms.exists_formBundle A k
  obtain ⟨hRes, hDerivative⟩ :=
    ExteriorDerivative.smooth_naturality A C Subtype.val hi k ω D B hω
  dsimp only
  rw [hDerivative]
  exact invariant_evaluation A k D _ hRes

end Geo06.InvariantExteriorDerivative
