import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Cube

noncomputable section
namespace PC2D1.TOP01

abbrev Ambient (n : ℕ) := CubeSpec.Ambient n
abbrev Cube (n : ℕ) := CubeSpec.Cube n
abbrev SupCube (n : ℕ) := CubeSpec.SupCube n

abbrev lowerFace {n : ℕ} (j : Fin n) : Set (Cube n) := CubeSpec.lowerFace j
abbrev upperFace {n : ℕ} (j : Fin n) : Set (Cube n) := CubeSpec.upperFace j

/-- Pass from Euclidean norm to the finite product's sup norm. -/
abbrev coordinateEquiv (n : ℕ) : Ambient n ≃L[ℝ] (Fin n → ℝ) :=
  CubeSpec.coordinateEquiv n

abbrev ambientHomeomorph (n : ℕ) : Ambient n ≃ₜ (Fin n → ℝ) :=
  CubeSpec.ambientHomeomorph n

abbrev cubeHomeomorph (n : ℕ) : Cube n ≃ₜ SupCube n :=
  CubeSpec.cubeHomeomorph n

abbrev subsetHomeomorph {n : ℕ} (K : Set (Ambient n)) :
    K ≃ₜ (ambientHomeomorph n '' K) :=
  CubeSpec.subsetHomeomorph K

@[simp] theorem cubeHomeomorph_apply_coord {n : ℕ} (x : Cube n) (j : Fin n) :
    (cubeHomeomorph n x).val j = x.val j := rfl

@[simp] theorem cubeHomeomorph_symm_apply_coord {n : ℕ} (x : SupCube n) (j : Fin n) :
    ((cubeHomeomorph n).symm x).val j = x.val j := rfl

theorem compact_coordinate_image {n : ℕ} {K : Set (Ambient n)} (hK : IsCompact K) :
    IsCompact (ambientHomeomorph n '' K) :=
  hK.image (ambientHomeomorph n).continuous

theorem cube_zero_singleton : ∃ x : Cube 0, ∀ y : Cube 0, y = x := by
  refine ⟨⟨0, fun j => Fin.elim0 j⟩, fun y => Subtype.ext ?_⟩
  ext j
  exact Fin.elim0 j

end PC2D1.TOP01
