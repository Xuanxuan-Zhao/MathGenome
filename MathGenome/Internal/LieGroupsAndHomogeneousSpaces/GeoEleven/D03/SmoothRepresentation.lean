import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.AutomaticSmoothness
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.ComplexActions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.SmoothRepresentation

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace GeoEleven.D03

open Specs.GeoEleven.D03.SmoothRepresentation

noncomputable abbrev matrixRepresentation : matrixRepresentationType :=
  @matrixRepresentationValue

theorem matrixRepresentation_continuous : matrixRepresentation_continuousType := by
  intro G V _ _ _ _ _ _ _ _ _ n b ρ
  apply (Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) ℂ)).isEmbedding.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  change Continuous fun g => LinearMap.toMatrixAlgEquiv b (ρ.toRepresentation g) i j
  simp only [LinearMap.toMatrixAlgEquiv_apply]
  have h : Continuous (fun v : V => b.repr v i) :=
    (b.coord i).continuous_of_finiteDimensional
  exact h.comp (ρ.continuous_orbit (b j))

set_option backward.isDefEq.respectTransparency false in
theorem matrixRepresentation_smooth : matrixRepresentation_smoothType := by
  intro E G V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n b ρ
  let : _ := Specs.GeoEleven.MatrixGL.matrixGLChartedSpace n ℂ
  change ContMDiff _ _ ∞ (matrixRepresentation b ρ.toRepresentation)
  cases n with
  | zero =>
    have h : (matrixRepresentation b ρ.toRepresentation : G → MatrixModels.«GL» 0 ℂ) =
        fun _ => 1 := by
      funext g
      apply Units.ext
      exact Subsingleton.elim _ _
    rw [h]
    exact contMDiff_const
  | succ n =>
    obtain ⟨_, _, ⟨hlie⟩, hfin, hHausdorff, hcountable⟩ := MatrixGL.matrixGLGeometry (n + 1) ℂ
    let : _ := hlie
    let : _ := hfin
    let : _ := hHausdorff
    let : _ := hcountable
    exact continuousHomomorphism_smooth (matrixRepresentation b ρ.toRepresentation)
      (matrixRepresentation_continuous b ρ)

open Matrix in
private theorem smoothMulVec (n : ℕ) :
    ContDiff ℝ ∞ (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) => p.1 *ᵥ p.2) := by
  apply contDiff_pi.mpr
  intro i
  simp only [mulVec, dotProduct]
  apply ContDiff.sum
  intro j _
  have hEntry : ContDiff ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff
  exact (hEntry.comp contDiff_fst).mul ((contDiff_apply ℝ _ j).comp contDiff_snd)

open Matrix in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
theorem representationAction_smooth : representationAction_smoothType := by
  intro E G V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n b ρ
  let e := b.equivFun.toContinuousLinearEquiv.toHomeomorph
  let : _ := e.isOpenEmbedding.singletonChartedSpace
  apply ContMDiff.of_comp_isOpenEmbedding e.isOpenEmbedding
  cases n with
  | zero =>
    have h : e ∘ (fun p : G × V => ρ.toRepresentation p.1 p.2) =
        fun _ => (0 : Fin 0 → ℂ) := by
      funext p
      exact Subsingleton.elim _ _
    rw [h]
    exact contMDiff_const
  | succ n =>
    let A (g : G) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      (matrixRepresentation b ρ.toRepresentation g).val
    have hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ∞ A :=
      Units.contMDiff_val.comp (matrixRepresentation_smooth b ρ)
    have he : ContMDiff 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ e :=
      contMDiff_isOpenEmbedding e.isOpenEmbedding
    have hCoords : e ∘ (fun p : G × V => ρ.toRepresentation p.1 p.2) =
        fun p : G × V => A p.1 *ᵥ e p.2 := by
      funext p
      change b.equivFun (ρ.toRepresentation p.1 p.2) =
        LinearMap.toMatrix b b (ρ.toRepresentation p.1) *ᵥ b.equivFun p.2
      exact (LinearMap.toMatrix_mulVec_repr b b (ρ.toRepresentation p.1) p.2).symm
    have hPair : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Fin (n + 1) → ℂ))
        𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ × (Fin (n + 1) → ℂ)) ∞
        (fun p : G × V => (A p.1, e p.2)) := by
      apply ContMDiff.prodMk_space
      · exact hA.comp contMDiff_fst
      · exact he.comp contMDiff_snd
    have hMul : ContMDiff
        𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ × (Fin (n + 1) → ℂ))
        𝓘(ℝ, Fin (n + 1) → ℂ) ∞
        (fun p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ × (Fin (n + 1) → ℂ) => p.1 *ᵥ p.2) :=
      (smoothMulVec (n + 1)).contMDiff
    rw [hCoords]
    exact hMul.comp (f := fun p : G × V => (A p.1, e p.2)) hPair

end GeoEleven.D03
