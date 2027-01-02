import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
namespace PC2D1.TOP01.CubeSpec

abbrev AmbientType := ℕ → Type

abbrev Ambient : AmbientType :=
  fun n => EuclideanSpace ℝ (Fin n)

abbrev CubeType := ℕ → Type

abbrev Cube : CubeType :=
  fun n => {x : Ambient n // ∀ j, 0 ≤ x j ∧ x j ≤ 1}

abbrev SupCubeType := ℕ → Type

abbrev SupCube : SupCubeType :=
  fun n => {x : Fin n → ℝ // ∀ j, 0 ≤ x j ∧ x j ≤ 1}

abbrev lowerFaceType := ∀ {n : ℕ}, Fin n → Set (Cube n)

abbrev lowerFace : lowerFaceType :=
  fun j => {x | x.val j = 0}

abbrev upperFaceType := ∀ {n : ℕ}, Fin n → Set (Cube n)

abbrev upperFace : upperFaceType :=
  fun j => {x | x.val j = 1}

abbrev coordinateEquivType := ∀ n : ℕ, Ambient n ≃L[ℝ] (Fin n → ℝ)

abbrev coordinateEquiv : coordinateEquivType :=
  fun n => EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)

abbrev ambientHomeomorphType := ∀ n : ℕ, Ambient n ≃ₜ (Fin n → ℝ)

abbrev ambientHomeomorph : ambientHomeomorphType :=
  fun n => (coordinateEquiv n).toHomeomorph

abbrev cubeHomeomorphType := ∀ n : ℕ, Cube n ≃ₜ SupCube n

abbrev cubeHomeomorph : cubeHomeomorphType :=
  fun n => (ambientHomeomorph n).subtype (fun _ => Iff.rfl)

abbrev subsetHomeomorphType := ∀ {n : ℕ} (K : Set (Ambient n)), K ≃ₜ (ambientHomeomorph n '' K)

abbrev subsetHomeomorph : subsetHomeomorphType :=
  fun {n} K => (ambientHomeomorph n).image K

def compact_coordinate_imageType : Prop :=
  ∀ {n : ℕ} {K : Set (Ambient n)}, IsCompact K → IsCompact (ambientHomeomorph n '' K)

def cube_zero_singletonType : Prop :=
  ∃ x : Cube 0, ∀ y : Cube 0, y = x

end PC2D1.TOP01.CubeSpec
