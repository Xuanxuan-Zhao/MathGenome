import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U215.Main
import MathGenome.Internal.D05.M11.Radicals

/-! R057-D05-215. Left and right radicals of rectangular pairings. -/
namespace NotesR057.D05.U215
open Module Matrix

theorem membership : Specs.NotesR057.D05.U215.membership := by
  intro K V W _ _ _ _ _ B
  constructor
  · intro x
    change B x = 0 ↔ ∀ y, B x y = 0
    exact LinearMap.ext_iff
  · intro y
    change B.flip y = 0 ↔ ∀ x, B.flip y x = 0
    exact LinearMap.ext_iff

/-- R057-D05-215. Test a column against each row of the pairing. -/
private theorem rightCoordinates {K V W I J : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype J] (e : Basis I K V) (f : Basis J K W) (B : V →ₗ[K] W →ₗ[K] K) :
    (LinearMap.ker B.flip).map f.equivFun.toLinearMap =
      LinearMap.ker (show Matrix I J K from fun i j => B (e i) (f j)).mulVecLin := by
  let A : Matrix I J K := fun i j => B (e i) (f j)
  ext z
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
  change B.flip (f.equivFun.symm z) = 0 ↔ A *ᵥ z = 0
  have row (i : I) : B.flip (f.equivFun.symm z) (e i) = (A *ᵥ z) i := by
    change B (e i) (f.equivFun.symm z) = ∑ j, B (e i) (f j) * z j
    rw [Basis.equivFun_symm_apply, map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  constructor
  · intro h
    funext i
    rw [← row, h]
    rfl
  · intro h
    apply e.ext
    intro i
    rw [row, h]
    rfl

theorem coordinates : Specs.NotesR057.D05.U215.coordinates := by
  intro K V W I J _ _ _ _ _ _ _ e f B
  exact ⟨rightCoordinates f e B.flip, rightCoordinates e f B⟩

theorem sameBasis : Specs.NotesR057.D05.U215.sameBasis := by
  constructor
  · intro K V _ _ _ n b B
    change (D05.M11.Radicals.leftRadical B).map b.equivFun.toLinearMap = _
    exact (coordinates b b B).1
  · intro K V _ _ _ n b B
    change (D05.M11.Radicals.rightRadical B).map b.equivFun.toLinearMap = _
    exact (coordinates b b B).2

theorem rectangularExample : Specs.NotesR057.D05.U215.rectangularExample := by
  intro K _
  let B : K →ₗ[K] (K × K) →ₗ[K] K :=
    LinearMap.mk₂ K (fun x y => x * y.1)
      (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
      (by intros; simp [mul_add]) (by intros; simp [mul_left_comm])
  refine ⟨B, fun _ _ => rfl, ?_, ?_⟩
  · ext x
    rw [(membership B).1, Submodule.mem_bot]
    change (∀ y : K × K, x * y.1 = 0) ↔ x = 0
    exact ⟨fun h => by simpa using h (1, 0), fun h y => by rw [h, zero_mul]⟩
  · ext y
    rw [(membership B).2, Submodule.mem_span_singleton]
    change (∀ x : K, x * y.1 = 0) ↔ ∃ a : K, a • ((0, 1) : K × K) = y
    constructor
    · intro h
      have hy : y.1 = 0 := by simpa using h 1
      exact ⟨y.2, Prod.ext (by simp [hy]) (by simp)⟩
    · rintro ⟨a, rfl⟩ x
      simp

end NotesR057.D05.U215
