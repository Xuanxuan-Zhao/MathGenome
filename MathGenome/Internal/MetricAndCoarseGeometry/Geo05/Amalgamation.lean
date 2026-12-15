import Mathlib.Topology.MetricSpace.Gluing

universe u

namespace Geo05

open Metric

private structure GluingStage (X : Type u) [MetricSpace X] where
  carrier : Type u
  [metric : MetricSpace carrier]
  seam : X → carrier
  seam_isometry : Isometry seam

attribute [local instance] GluingStage.metric

variable {X : Type u} [MetricSpace X] [Nonempty X]
  {Z : ℕ → Type u} [∀ n, MetricSpace (Z n)]
  {e : ∀ n, X → Z n}

private noncomputable def gluingStage (he : ∀ n, Isometry (e n)) : ℕ → GluingStage X
  | 0 =>
    { carrier := X
      seam := id
      seam_isometry := isometry_id }
  | n + 1 =>
    let s := gluingStage he n
    { carrier := GlueSpace s.seam_isometry (he n)
      seam := toGlueL s.seam_isometry (he n) ∘ s.seam
      seam_isometry := (toGlueL_isometry _ _).comp s.seam_isometry }

/-- Countably many metric spaces with a common nonempty isometrically embedded
space admit isometric embeddings into one metric space agreeing on that copy. -/
theorem amalgamate (e : ∀ n, X → Z n) (he : ∀ n, Isometry (e n)) :
    ∃ (W : Type u) (mW : MetricSpace W),
      letI := mW
      ∃ (i : X → W) (j : ∀ n, Z n → W),
        Isometry i ∧ (∀ n, Isometry (j n)) ∧ ∀ n, j n ∘ e n = i := by
  let S := gluingStage he
  let f (n : ℕ) : (S n).carrier → (S (n + 1)).carrier :=
    toGlueL (S n).seam_isometry (he n)
  let g (n : ℕ) : Z n → (S (n + 1)).carrier :=
    toGlueR (S n).seam_isometry (he n)
  have hf (n : ℕ) : Isometry (f n) :=
    toGlueL_isometry (S n).seam_isometry (he n)
  have hg (n : ℕ) : Isometry (g n) :=
    toGlueR_isometry (S n).seam_isometry (he n)
  let W := InductiveLimit hf
  let k (n : ℕ) : (S n).carrier → W := toInductiveLimit hf n
  let i : X → W := k 0 ∘ (S 0).seam
  have hk (n : ℕ) : k (n + 1) ∘ f n = k n := toInductiveLimit_commute hf n
  have hseam (n : ℕ) : k n ∘ (S n).seam = i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change k (n + 1) ∘ (f n ∘ (S n).seam) = i
      rw [← Function.comp_assoc, hk, ih]
  refine ⟨W, inferInstance, i, fun n => k (n + 1) ∘ g n,
    (toInductiveLimit_isometry hf 0).comp (S 0).seam_isometry,
    fun n => (toInductiveLimit_isometry hf (n + 1)).comp (hg n), ?_⟩
  intro n
  have hglue : f n ∘ (S n).seam = g n ∘ e n :=
    toGlue_commute (S n).seam_isometry (he n)
  rw [Function.comp_assoc, ← hglue]
  exact hseam (n + 1)

end Geo05
