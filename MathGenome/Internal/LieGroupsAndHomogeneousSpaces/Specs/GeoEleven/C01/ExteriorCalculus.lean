import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.ExteriorDerivative
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.FieldBracket

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.ExteriorCalculus

open Specs.GeoEleven.Forms Specs.GeoEleven.Fields

variable {E H M V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

noncomputable section

/-- The bracket contribution is empty in degree zero. In positive degree
`(i.castSucc, j.succ)` enumerates the increasing pairs when `i ≤ j`.
Deleting those slots in order puts the bracket first and preserves the remaining order. -/
def bracketTerms (s : Set M) :
    (q : ℕ) → FormValue (M := M) I q V →
    (Fin (q + 1) → (y : M) → TangentSpace I y) → M → V
  | 0, _, _, _ => 0
  | q + 1, η, X, x =>
    -∑ i : Fin (q + 1), ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + j.val) •
      η x (Matrix.vecCons (fieldBracketWithinValue I (X i.castSucc) (X j.succ) s x)
        (j.removeNth (i.castSucc.removeNth (fun l => X l x))))

/-- The pointwise invariant expression. The leading minus in the bracket part
accounts for the shift by one in the second index of the original pair. -/
def invariantEvaluation {q : ℕ} (s : Set M) (η : FormValue (M := M) I q V)
    (X : Fin (q + 1) → (y : M) → TangentSpace I y) (x : M) : V :=
  (∑ i : Fin (q + 1), (-1 : ℤ) ^ i.val •
    mvfderiv I (fun y => η y (i.removeNth (fun j => X j y))) x (X i x)) +
    bracketTerms s q η X x

def exteriorDerivative_apply_fieldsType : Prop :=
  ∀ {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {q : ℕ} {s : Set M} {η : FormValue (M := M) I q V}
    {X : Fin (q + 1) → (y : M) → TangentSpace I y},
    IsOpen s → IsSmoothValue I η → (∀ i, SmoothFieldOnValue I (X i) s) →
    ∀ x ∈ s, exteriorDerivativeValue I η x (fun i => X i x) =
      invariantEvaluation s η X x

def smooth_evaluate_fieldsType : Prop :=
  ∀ {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {q : ℕ} {s : Set M} {η : FormValue (M := M) I q V}
    {X : Fin q → (y : M) → TangentSpace I y},
    IsOpen s → IsSmoothValue I η → (∀ i, SmoothFieldOnValue I (X i) s) →
    ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => η x (fun i => X i x)) s

/-- Pointwise linearity implies linearity under multiplication by smooth functions.
The coefficients and the relation between the replacement fields are needed only at `x`. -/
def invariantEvaluation_update_linearType : Prop :=
  ∀ {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {q : ℕ} {s : Set M} {η : FormValue (M := M) I q V}
    {X : Fin (q + 1) → (y : M) → TangentSpace I y}
    {Y Z W : (y : M) → TangentSpace I y},
    IsOpen s → IsSmoothValue I η → (∀ i, SmoothFieldOnValue I (X i) s) →
    SmoothFieldOnValue I Y s → SmoothFieldOnValue I Z s → SmoothFieldOnValue I W s →
    ∀ (x : M), x ∈ s → ∀ (i : Fin (q + 1)) (a b : ℝ),
    W x = a • Y x + b • Z x →
    invariantEvaluation s η (Function.update X i W) x =
      a • invariantEvaluation s η (Function.update X i Y) x +
      b • invariantEvaluation s η (Function.update X i Z) x

end

end Specs.GeoEleven.ExteriorCalculus
