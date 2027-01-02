import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC01_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace IndexGeometry.GEO12
open Operators SymbolRules Matrix
open scoped InnerProductSpace Matrix

private theorem hodge {U V W : Type} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ U] [InnerProductSpace ℂ V]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (a : U →ₗ[ℂ] V) (b : V →ₗ[ℂ] W) (hz : b.comp a = 0) :
    symbolSplitting (inner ℂ) (inner ℂ) (inner ℂ) a b (a.range = b.ker) := by
  have hab : a.range ≤ b.ker := LinearMap.range_le_ker_iff.mpr hz
  refine ⟨hz, a.adjoint, b.adjoint, a.adjoint_inner_right, b.adjoint_inner_right, ?_⟩
  dsimp only
  rw [← a.orthogonal_range, ← b.orthogonal_ker]
  have hs : a.range ⊔ (b.ker ⊓ a.rangeᗮ) = b.ker := by
    rw [inf_comm, Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hab]
  refine ⟨by rw [hs, Submodule.sup_orthogonal_of_hasOrthogonalProjection],
    fun _ hu _ hw => Submodule.inner_right_of_mem_orthogonal hu hw.2,
    fun _ hu _ hw => Submodule.inner_right_of_mem_orthogonal (hab hu) hw,
    fun _ hu _ hw => Submodule.inner_right_of_mem_orthogonal hu.1 hw, ?_⟩
  constructor
  · intro he
    rw [he, Submodule.inf_orthogonal_eq_bot]
  · intro he
    rwa [he, sup_bot_eq] at hs

private theorem hodgeCore {U V W : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [Module ℂ U] [Module ℂ V] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (f : InnerProductSpace.Core ℂ U) (g : InnerProductSpace.Core ℂ V)
    (h : InnerProductSpace.Core ℂ W)
    (a : U →ₗ[ℂ] V) (b : V →ₗ[ℂ] W) (hz : b.comp a = 0) :
    symbolSplitting f.inner g.inner h.inner a b (a.range = b.ker) := by
  let := f.toNormedAddCommGroup
  let := g.toNormedAddCommGroup
  let := h.toNormedAddCommGroup
  let : InnerProductSpace ℂ U := InnerProductSpace.ofCore f.toCore
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore g.toCore
  let : InnerProductSpace ℂ W := InnerProductSpace.ofCore h.toCore
  exact hodge a b hz

variable {M : Manifold} {K : Type} [RCLike K] {E F : SmoothBundle M K}

private def zeroOp (E F : SmoothBundle M K) (m : ℕ) : DifferentialOperator E F m where
  act := 0
  coeff := fun _ _ _ _ => 0
  smooth := by intros; exact contMDiffOn_const
  formula := by intros; simp

theorem FirstOrderComplex.symbolSquare (hM : Closed M) {n : ℕ} (C : FirstOrderComplex M K n)
    (x : M) (ξ : Cotangent M x) (j : Fin n) :
    (C.symbolBlock x ξ j (nextDeg j)).comp (C.symbolBlock x ξ (prev j) j) = 0 := by
  have hs := C.square j
  unfold block at hs
  unfold symbolBlock
  split <;> rename_i hb
  · split <;> rename_i ha
    · rw [dite_eq_left hb, dite_eq_left ha] at hs
      obtain ⟨R, hr, hm⟩ := SymbolRules.composition hM (C.d _ _ ha) (C.d _ _ hb)
      have he := SymbolRules.independent hM R (zeroOp _ _ (1+1)) (hr.trans hs)
      rw [← Matrix.toLin'_mul, ← hm, he]
      rw [map_eq_zero_iff _ Matrix.toLin'.injective]
      ext i j : 1
      simp [DifferentialOperator.symbolMatrix, zeroOp]
    · simp
  · simp

private theorem columnPair (h : E.Metric) (x : M) (u v : E.fiber x) :
    symbolInner h x (column E x x u) (column E x x v) = complexify K (h.h x v u) := by
  rw [metricColumn, symbolInner, dotProduct_comm]

private theorem columnPositive (h : E.Metric) (x : M) (u : E.fiber x)
    (hu : column E x x u ≠ 0) :
    0 < (symbolInner h x (column E x x u) (column E x x u)).re := by
  have hn : u ≠ 0 := by
    rintro rfl
    exact hu (by ext; simp [column])
  rw [columnPair]
  change 0 < (RCLike.map K ℂ (h.h x u u)).re
  simpa [RCLike.map_apply] using h.positive x u hn

private theorem expandPair (h : E.Metric) (x : M) (u v : Fin E.rank → ℂ) :
    symbolInner h x (u + Complex.I • v) (u + Complex.I • v) =
    symbolInner h x u u + Complex.I * symbolInner h x u v +
      star Complex.I * symbolInner h x v u + symbolInner h x v v := by
  simp only [symbolInner, mulVec_add, mulVec_smul, star_add, star_smul,
    dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  simp only [Complex.star_def, Complex.conj_I]
  linear_combination -(((gram h x x).mulVec v) ⬝ᵥ star v) * Complex.I_sq

theorem symbolInner_positive (h : E.Metric) (x : M) (z : Fin E.rank → ℂ)
    (hz : z ≠ 0) : 0 < (symbolInner h x z z).re := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with hK | hK
  · let u := (E.coord x x).symm (fun i => (z i).re)
    let v := (E.coord x x).symm (fun i => (z i).im)
    have he : z = column E x x u + Complex.I • column E x x v := by
      ext i
      simp [column, u, v, complexify_real, mul_comm Complex.I]
    have hs : (symbolInner h x z z).re =
        (symbolInner h x (column E x x u) (column E x x u)).re +
        (symbolInner h x (column E x x v) (column E x x v)).re := by
      rw [he, expandPair]
      have hr (s t : E.fiber x) : (symbolInner h x (column E x x s) (column E x x t)).im = 0 := by
        rw [columnPair]
        change (RCLike.map K ℂ _).im = 0
        simp [RCLike.map_apply, RCLike.im_eq_zero hK]
      simp [hr]
    rw [hs]
    by_cases hu : column E x x u = 0
    · have hv : column E x x v ≠ 0 := by
        intro hv
        exact hz (by rw [he, hu, hv, smul_zero, add_zero])
      simpa [hu, symbolInner] using columnPositive h x v hv
    by_cases hv : column E x x v = 0
    · simpa [hv, symbolInner] using columnPositive h x u hu
    exact add_pos (columnPositive h x u hu) (columnPositive h x v hv)
  · let u := (E.coord x x).symm (fun i => ((z i).re : K) + (z i).im * RCLike.I)
    have he : z = column E x x u := by
      funext i
      simp only [column, u, LinearEquiv.apply_symm_apply]
      change z i = RCLike.map K ℂ _
      simp [RCLike.map_apply, hK]
    rw [he] at hz ⊢
    exact columnPositive h x u hz

theorem gramHermitian (h : E.Metric) (x : M) : (gram h x x)ᴴ = gram h x x := by
  ext i j : 1
  rw [conjTranspose_apply]
  unfold gram
  rw [h.hermitian x ((E.coord x x).symm (Pi.single i 1)) ((E.coord x x).symm (Pi.single j 1))]
  exact (complexify_star _).symm

@[instance_reducible] def symbolInnerCore (h : E.Metric) (x : M) :
    InnerProductSpace.Core ℂ (Fin E.rank → ℂ) where
  inner := symbolInner h x
  conj_inner_symm u v := by
    unfold symbolInner
    rw [dotProduct_comm, star_dotProduct, starRingEnd_apply, star_star,
      star_mulVec, dotProduct_comm ((gram h x x) *ᵥ v), dotProduct_mulVec, gramHermitian]
  re_inner_nonneg u := by
    by_cases hu : u = 0
    · simp [hu, symbolInner]
    exact (symbolInner_positive h x u hu).le
  add_left := by simp only [symbolInner, star_add, dotProduct_add, forall_const]
  smul_left _ _ _ := by
    unfold symbolInner
    rw [← smul_eq_mul, ← dotProduct_smul, starRingEnd_apply, ← star_smul]
  definite u he := by
    by_contra hu
    have hp := symbolInner_positive h x u hu
    rw [he, Complex.zero_re] at hp
    exact lt_irrefl _ hp

theorem resultC01_01 : Specs.IndexGeometry.GEO12.resultC01_01 := by
  intro M hM K inst n C ρ h x ξ j
  exact hodgeCore (symbolInnerCore (h (prev j)) x) (symbolInnerCore (h j) x)
    (symbolInnerCore (h (nextDeg j)) x) _ _ (C.symbolSquare hM x ξ j)

end IndexGeometry.GEO12
