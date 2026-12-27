import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Schwartz

noncomputable section
open TopologicalSpace Filter Bornology
open scoped Topology
namespace JointAnalysis.AN11.VectorTestsSpec
universe u

/- The constructions extend to more general targets. In particular no norm,
completeness or choice of a defining family on E is needed. -/

abbrev DistributionType :=
  {d : ℕ} → Opens (P102.U4.Space d) → (E : Type u) → [AddCommGroup E] → [Module ℂ E] → [TopologicalSpace E] → Type u

abbrev DistributionValue : DistributionType :=
  fun {_} U E _ _ _ => P102.U4.TestSpace ℂ U →L[ℂ] E

abbrev TemperedType :=
  ℕ → (E : Type u) → [AddCommGroup E] → [Module ℂ E] → [TopologicalSpace E] → Type u

abbrev TemperedValue : TemperedType :=
  fun d E _ _ _ => P102.Specs.U3.Test d →L[ℂ] E

abbrev boundedTopologyType :=
  {A : Type} → [AddCommGroup A] → [Module ℂ A] → [TopologicalSpace A] → {E : Type u} → [AddCommGroup E] → [Module ℂ E] → [TopologicalSpace E] → [IsTopologicalAddGroup E] → TopologicalSpace (A →L[ℂ] E)

abbrev boundedTopologyValue : boundedTopologyType :=
  fun {_} _ _ _ {_} _ _ _ _ => ContinuousLinearMap.topologicalSpace

abbrev PType :=
  {A : Type} → [AddCommGroup A] → [Module ℂ A] → [TopologicalSpace A] → {E : Type u} → [AddCommGroup E] → [Module ℂ E] → [TopologicalSpace E] → [IsTopologicalAddGroup E] → [ContinuousSMul ℂ E] →
  (H : Set A) → IsVonNBounded ℂ H → (q : Seminorm ℂ E) → Continuous q → 
  Seminorm ℂ (A →L[ℂ] E)

abbrev PValue : PType :=
  fun {A} _ _ _ {E} _ _ _ _ _ H _ q _ =>
    ⨆ x : H, q.comp ({
      toFun := fun T => T x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } : (A →L[ℂ] E) →ₗ[ℂ] E)

abbrev SmoothOnType :=
  {d : ℕ} → Opens (P102.U4.Space d) → {E : Type u} → [AddCommGroup E] → [Module ℂ E] → [TopologicalSpace E] → (P102.U4.Space d → E) → Prop

abbrev SmoothOnValue : SmoothOnType :=
  fun {d} U {E} _ _ _ f =>
    ∃ D : List (Fin d) → P102.U4.Space d → E,
      D [] = f ∧ (∀ w, ContinuousOn (D w) U) ∧
      ∀ w i x, x ∈ U →
        Tendsto (fun t : ℝ =>
          (↑t : ℂ)⁻¹ • (D w (x + t • EuclideanSpace.single i 1) - D w x))
          (𝓝[≠] 0) (𝓝 (D (i :: w) x))

def P_applyType : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (H : Set A) (hH : IsVonNBounded ℂ H) (q : Seminorm ℂ E) (hq : Continuous q)
    (T : A →L[ℂ] E), PValue H hH q hq T = ⨆ x : H, q (T x.val)

end JointAnalysis.AN11.VectorTestsSpec
