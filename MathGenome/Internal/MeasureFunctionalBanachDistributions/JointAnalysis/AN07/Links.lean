import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Links
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NullQuotient
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_02
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
namespace JointAnalysis.AN07.Links
open JointAnalysis.AN07.NullQuotient UniformSpace ExpandedFA.P1.SeminormNullQuotient

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

abbrev B (p : Seminorm 𝕜 E) := Completion (V p)

def i (p : Seminorm 𝕜 E) : V p →ₗᵢ[𝕜] B p := Completion.toComplₗᵢ

def j (p : Seminorm 𝕜 E) : E →ₗ[𝕜] B p := (i p).toLinearMap.comp (proj p)

@[simp] theorem norm_j (p : Seminorm 𝕜 E) (x : E) : ‖j p x‖ = p x :=
  ((i p).norm_map (proj p x)).trans (norm_proj p x)

theorem dense_i (p : Seminorm 𝕜 E) : DenseRange (i p) :=
  (C01_02.completion_embedding 𝕜 (V p)).2.1

theorem dense_j (p : Seminorm 𝕜 E) : DenseRange (j p) :=
  (dense_i p).comp (proj_surjective p).denseRange (i p).continuous

theorem continuous_j (p : Seminorm 𝕜 E) [TopologicalSpace E] [IsTopologicalAddGroup E]
    (hp : Continuous p) : Continuous (j p) :=
  (i p).continuous.comp (continuous_proj p hp)

variable {p q r : Seminorm 𝕜 E}

theorem exists_link (h : p ≤ q) :
    ∃ T : B q →L[𝕜] B p, (∀ x, T (j q x) = j p x) ∧ ‖T‖ ≤ 1 := by
  have hk : nullSubspace q ≤ LinearMap.ker (j p) := by
    intro x hx
    change q x = 0 at hx
    rw [LinearMap.mem_ker, ← norm_eq_zero, norm_j]
    exact le_antisymm ((h x).trans_eq hx) (apply_nonneg p x)
  let f : V q →ₗ[𝕜] B p := (nullSubspace q).liftQ (j p) hk
  have hf : ∀ z, ‖f z‖ ≤ 1 * ‖z‖ := by
    intro z
    obtain ⟨x, rfl⟩ := proj_surjective q z
    change ‖j p x‖ ≤ 1 * ‖proj q x‖
    rw [norm_j, norm_proj, one_mul]
    exact h x
  obtain ⟨T, he, hn, _⟩ := C01_02.extension 𝕜 (V q) (B q) (B p)
    (i q) (dense_i q) (f.mkContinuous 1 hf)
  refine ⟨T, ?_, hn.trans_le (f.mkContinuous_norm_le zero_le_one hf)⟩
  intro x
  exact DFunLike.congr_fun he (proj q x)

def J (h : p ≤ q) : B q →L[𝕜] B p := (exists_link h).choose

@[simp] theorem J_j (h : p ≤ q) (x : E) : J h (j q x) = j p x :=
  (exists_link h).choose_spec.1 x

theorem norm_J_le (h : p ≤ q) : ‖J h‖ ≤ 1 := (exists_link h).choose_spec.2

theorem J_unique (h : p ≤ q) (T : B q →L[𝕜] B p) (ht : ∀ x, T (j q x) = j p x) :
    T = J h :=
  DFunLike.coe_injective ((dense_j q).equalizer T.continuous (J h).continuous
    (funext fun x => (ht x).trans (J_j h x).symm))

@[simp] theorem J_id (p : Seminorm 𝕜 E) : J (le_refl p) = ContinuousLinearMap.id 𝕜 _ :=
  (J_unique _ _ (fun _ => rfl)).symm

theorem J_comp (h : p ≤ q) (k : q ≤ r) : (J h).comp (J k) = J (h.trans k) := by
  apply J_unique
  intro x
  rw [ContinuousLinearMap.comp_apply, J_j, J_j]

theorem system : Spec.System := by
  intro 𝕜 E _ _ _
  refine ⟨fun p => existsNormedCopy p, ?_, @J 𝕜 E _ _ _, ?_, J_id, @J_comp 𝕜 E _ _ _⟩
  · intro p
    exact ⟨inferInstance, dense_j p, norm_j p, fun hp => continuous_j p hp⟩
  · intro p q h
    exact ⟨J_j h, norm_J_le h, J_unique h⟩

end JointAnalysis.AN07.Links
