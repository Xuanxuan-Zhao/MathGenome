import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.MetricFrames
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Spin.MetricFrames

open Specs.Geo0702.Spin.MetricFrames
open Specs.Geo0702.Core.OrthogonalGroup (Mat)
open Matrix Set Filter
open scoped Matrix MatrixOrder ContDiff Topology

section FunctionalCalculus

open scoped Matrix.Norms.L2Operator

private theorem root_posDef {r : ℕ} {A : Mat r} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  have hs : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  apply hs.posDef_iff_isUnit.mpr
  apply (isUnit_pow_iff (n := 2) (by decide)).mp
  rw [CFC.sq_sqrt A hA.posSemidef.nonneg]
  exact hA.isUnit

private theorem root_sq {r : ℕ} {A : Mat r} (hA : A.PosDef) :
    CFC.sqrt A * CFC.sqrt A = A := by
  simpa only [pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg

private theorem root_continuousWithinAt {r : ℕ} {A : Mat r} (hA : A.PosDef) :
    ContinuousWithinAt CFC.sqrt {X : Mat r | X.PosDef} A := by
  let s := {X : Mat r | X.PosDef}
  have hh : ∀ᶠ X in 𝓝[s] A, X.PosDef := self_mem_nhdsWithin
  have hnorm : ∀ᶠ X : Mat r in 𝓝[s] A, ‖X‖ < ‖A‖ + 1 :=
    ((continuous_norm : Continuous fun X : Mat r => ‖X‖).continuousAt.eventually
      (gt_mem_nhds (lt_add_one ‖A‖))).filter_mono nhdsWithin_le_nhds
  let R := (‖A‖ + 1) * ‖(1 : Mat r)‖
  have hspec : ∀ᶠ X : Mat r in 𝓝[s] A, spectrum ℝ X ⊆ Icc (-R) R := by
    filter_upwards [hnorm] with X hX t ht
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (spectrum.norm_le_norm_mul_of_mem ht).trans
      (mul_le_mul_of_nonneg_right hX.le (norm_nonneg _))
  have hself : ∀ᶠ X : Mat r in 𝓝[s] A, IsSelfAdjoint X :=
    hh.mono fun _ hX => hX.isHermitian
  have hc : ContinuousWithinAt (cfc Real.sqrt) s A :=
    continuousWithinAt_id.cfc (p := IsSelfAdjoint) isCompact_Icc Real.sqrt hA hspec hself
      Real.continuous_sqrt.continuousOn
  have heq (X : Mat r) (hX : X.PosDef) : CFC.sqrt X = cfc Real.sqrt X := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ hX.posSemidef.nonneg]
    apply cfc_congr
    intro t ht
    change (↑(NNReal.sqrt t.toNNReal) : ℝ) = Real.sqrt t
    rw [Real.coe_sqrt, Real.coe_toNNReal _ (spectrum_nonneg_of_nonneg hX.posSemidef.nonneg ht)]
  exact hc.congr (fun X hX => heq X hX) (heq A hA)

end FunctionalCalculus

open scoped Matrix.Norms.Elementwise

/-- In eigenbases for two positive definite matrices, the Sylvester operator
multiplies each matrix entry by a positive sum of eigenvalues. -/
private theorem sylvester_eq_zero {r : ℕ} {S T X : Mat r} (hS : S.PosDef) (hT : T.PosDef)
    (hX : S * X + X * T = 0) : X = 0 := by
  let U : Mat r := hS.isHermitian.eigenvectorUnitary
  let V : Mat r := hT.isHermitian.eigenvectorUnitary
  let D := diagonal hS.isHermitian.eigenvalues
  let E := diagonal hT.isHermitian.eigenvalues
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hS.isHermitian.eigenvectorUnitary
  have hV : V * star V = 1 := Unitary.coe_mul_star_self hT.isHermitian.eigenvectorUnitary
  have hU' : star U * U = 1 := Unitary.coe_star_mul_self hS.isHermitian.eigenvectorUnitary
  have hV' : star V * V = 1 := Unitary.coe_star_mul_self hT.isHermitian.eigenvectorUnitary
  have hSD : S = U * D * star U := by
    simpa only [D, U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq, Unitary.coe_star, Matrix.mul_assoc] using hS.isHermitian.spectral_theorem
  have hTE : T = V * E * star V := by
    simpa only [E, V, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq, Unitary.coe_star, Matrix.mul_assoc] using hT.isHermitian.spectral_theorem
  have hleft : star U * S = D * star U := by
    rw [hSD, ← mul_assoc, ← mul_assoc, hU', one_mul]
  have hright : T * V = V * E := by
    rw [hTE, mul_assoc (V * E), hV', mul_one]
  let Y := star U * X * V
  have hY : D * Y + Y * E = 0 := calc
    _ = star U * (S * X + X * T) * V := by
      simp only [Y, add_mul, mul_add, ← mul_assoc]
      rw [hleft]
      simp only [mul_assoc, hright]
    _ = 0 := by rw [hX, mul_zero, zero_mul]
  have hzero : Y = 0 := by
    ext i j
    have h := congrArg (fun Z : Mat r => Z i j) hY
    simp only [Matrix.add_apply, D, E, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.zero_apply] at h
    have hp := add_pos (hS.eigenvalues_pos i) (hT.eigenvalues_pos j)
    have h' : (hS.isHermitian.eigenvalues i + hT.isHermitian.eigenvalues j) * Y i j = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h').resolve_left hp.ne'
  have hx : U * Y * star V = X := by
    simp only [Y, ← mul_assoc, hU, one_mul]
    rw [mul_assoc X, hV, mul_one]
  rw [← hx, hzero, mul_zero, zero_mul]

private theorem positive_root_unique {r : ℕ} {S T : Mat r} (hS : S.PosDef) (hT : T.PosDef)
    (he : S * S = T * T) : S = T := by
  apply sub_eq_zero.mp
  apply sylvester_eq_zero hS hT
  calc
    _ = S * S - T * T := by noncomm_ring
    _ = 0 := sub_eq_zero.mpr he

private def squareDerivative {r : ℕ} (S : Mat r) : Mat r →ₗ[ℝ] Mat r :=
  LinearMap.mulLeft ℝ S + LinearMap.mulRight ℝ S

private theorem squareDerivative_injective {r : ℕ} {S : Mat r} (hS : S.PosDef) :
    Function.Injective (squareDerivative S) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro X hX
  exact sylvester_eq_zero hS hS hX

private def squareDerivativeEquiv {r : ℕ} {S : Mat r} (hS : S.PosDef) :
    Mat r ≃L[ℝ] Mat r :=
  (LinearEquiv.ofBijective (squareDerivative S)
    ⟨squareDerivative_injective hS,
      LinearMap.injective_iff_surjective.mp (squareDerivative_injective hS)⟩).toContinuousLinearEquiv

private theorem hasFDerivAt_square {r : ℕ} {S : Mat r} (hS : S.PosDef) :
    HasFDerivAt (fun X : Mat r => X * X) (squareDerivativeEquiv hS).toContinuousLinearMap S := by
  let entry (i j : Fin r) : Mat r →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℝ) i)
  apply hasFDerivAt_pi''
  intro i
  apply hasFDerivAt_pi''
  intro j
  simp only [Matrix.mul_apply]
  convert (HasFDerivAt.sum (u := Finset.univ) (fun k _ =>
      (entry i k).hasFDerivAt.mul (entry k j).hasFDerivAt)) using 1
  · funext X
    rw [Finset.sum_apply]
    rfl
  · apply ContinuousLinearMap.ext
    intro X
    rw [_root_.sum_apply]
    change (S * X + X * S) i j = _
    simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    change S i k * X k j + X i k * S k j = S i k * X k j + S k j * X i k
    ring

private theorem root_local_extension {r : ℕ} {A : Mat r} (hA : A.PosDef) :
    ∃ f : Mat r → Mat r, ContDiffAt ℝ ω f A ∧
      f =ᶠ[𝓝[{X : Mat r | X.PosDef}] A] CFC.sqrt := by
  let S := CFC.sqrt A
  have hs : S.PosDef := root_posDef hA
  let square (X : Mat r) := X * X
  have hd : HasFDerivAt square (squareDerivativeEquiv hs).toContinuousLinearMap S :=
    hasFDerivAt_square hs
  have hc : ContDiffAt ℝ ω square S := by
    refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    simp only [square, Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp contDiffAt_id i) k).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp contDiffAt_id k) j)
  have hSA : square S = A := root_sq hA
  let f := hc.localInverse hd (by simp)
  refine ⟨f, hSA ▸ hc.to_localInverse hd (by simp), ?_⟩
  have hinv := (hc.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse
  have hevent := (root_continuousWithinAt hA).tendsto.eventually hinv
  filter_upwards [hevent, (self_mem_nhdsWithin : ∀ᶠ X : Mat r in 𝓝[{X | X.PosDef}] A, X.PosDef)]
    with X hf hX
  change f (square (CFC.sqrt X)) = CFC.sqrt X at hf
  rwa [show square (CFC.sqrt X) = X from root_sq hX] at hf

theorem positiveSquareRoot : positiveSquareRootType := by
  intro r
  refine ⟨CFC.sqrt, fun A hA => ⟨root_posDef hA, root_sq hA, ?_⟩⟩
  obtain ⟨f, hf, he⟩ := root_local_extension hA
  exact ⟨f, hf.of_le le_top, he⟩

section Fibers

open Geo0702.FrameData SmoothManifolds.ModelData

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}
  {g h : LinearMap.BilinForm ℝ V}

private theorem frameBasis_equiv {e : Euclidean r ≃ₗ[ℝ] V} :
    (frameBasis e).equivFun.symm = e := by
  apply LinearEquiv.ext
  intro z
  simp only [Module.Basis.equivFun_symm_apply, frameBasis, Module.Basis.map_apply, ← map_smul,
    ← map_sum, Pi.basisFun_apply]
  congr 1
  ext j
  simp [Pi.single_apply]

private def pairingMatrix (b : Module.Basis (Fin r) ℝ V) (h : LinearMap.BilinForm ℝ V) :
    Mat r :=
  h.toMatrix b

private theorem pairingMatrix_posDef (b : Module.Basis (Fin r) ℝ V)
    (hh : ∀ x y, h x y = h y x) (hp : ∀ x ≠ 0, 0 < h x x) :
    (pairingMatrix b h).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simpa [pairingMatrix, Matrix.conjTranspose_apply] using hh (b j) (b i)
  · intro z hz
    rw [star_trivial, pairingMatrix, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    exact hp _ (fun he => hz (b.equivFun.symm.injective (he.trans (map_zero _).symm)))

private theorem symmetric_dotProduct {P : Mat r} (hp : P.IsHermitian) (x y : Euclidean r) :
    (P *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (P *ᵥ y) := by
  have hs : P.IsSymm := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hp
  rw [dotProduct_comm (P *ᵥ x), hs.dotProduct_mulVec_comm]

private theorem coord_toLin (b : Module.Basis (Fin r) ℝ V) (P : Mat r) (x : Euclidean r) :
    P.toLin b b (b.equivFun.symm x) = b.equivFun.symm (P *ᵥ x) := by
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  have he := Matrix.repr_toLin b b P (b.equivFun.symm x)
  change b.equivFun (P.toLin b b (b.equivFun.symm x)) = P *ᵥ (b.equivFun (b.equivFun.symm x)) at he
  rwa [LinearEquiv.apply_symm_apply] at he

private structure FiberRoot (g h : LinearMap.BilinForm ℝ V) where
  root : V ≃ₗ[ℝ] V
  selfAdjoint : ∀ x y, g (root x) y = g x (root y)
  positive : ∀ x ≠ 0, 0 < g (root x) x
  relates : ∀ x y, h x y = g (root x) (root y)

private def fiberRoot (e : MetricFrame (r := r) g)
    (hh : ∀ x y, h x y = h y x) (hp : ∀ x ≠ 0, 0 < h x x) : FiberRoot g h := by
  let b := frameBasis e.val
  let A := pairingMatrix b h
  have hA : A.PosDef := pairingMatrix_posDef b hh hp
  let P := CFC.sqrt A
  have hP : P.PosDef := root_posDef hA
  let R := LinearEquiv.ofIsUnitDet (v := b) (v' := b) (f := P.toLin b b)
    (by simpa using (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)
  have hRe (x : Euclidean r) : R (e.val x) = e.val (P *ᵥ x) := by
    change P.toLin b b (e.val x) = e.val (P *ᵥ x)
    simpa only [b, frameBasis_equiv] using coord_toLin b P x
  refine ⟨R, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨x, rfl⟩ := e.val.surjective x
    obtain ⟨y, rfl⟩ := e.val.surjective y
    rw [hRe, hRe, e.property, e.property]
    exact symmetric_dotProduct hP.isHermitian x y
  · intro x hx
    obtain ⟨x, rfl⟩ := e.val.surjective x
    rw [hRe, e.property, dotProduct_comm]
    simpa only [star_trivial] using hP.dotProduct_mulVec_pos
      (show x ≠ 0 from fun he => hx (by rw [he, map_zero]))
  · intro x y
    obtain ⟨x, rfl⟩ := e.val.surjective x
    obtain ⟨y, rfl⟩ := e.val.surjective y
    rw [hRe, hRe, e.property, symmetric_dotProduct hP.isHermitian, Matrix.mulVec_mulVec]
    change h (e.val x) (e.val y) = x ⬝ᵥ (P * P) *ᵥ y
    rw [root_sq hA]
    simpa only [A, pairingMatrix, b, frameBasis_equiv] using
      (LinearMap.BilinForm.dotProduct_toMatrix_mulVec b h x y).symm

private theorem matrix_of_fiberRoot (D : FiberRoot g h) (e : MetricFrame (r := r) g)
    (hh : ∀ x y, h x y = h y x) (hp : ∀ x ≠ 0, 0 < h x x) :
    LinearMap.toMatrix (frameBasis e.val) (frameBasis e.val) D.root.toLinearMap =
      CFC.sqrt (pairingMatrix (frameBasis e.val) h) := by
  let b := frameBasis e.val
  let P := LinearMap.toMatrix b b D.root.toLinearMap
  have hPe (x : Euclidean r) : D.root (e.val x) = e.val (P *ᵥ x) := by
    simpa only [P, Matrix.toLin_toMatrix, LinearEquiv.coe_coe, b, frameBasis_equiv] using
      coord_toLin b P x
  have hP : P.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      have h := D.selfAdjoint (e.val (Pi.single j 1)) (e.val (Pi.single i 1))
      rw [hPe, hPe, e.property, e.property, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
      simpa [Matrix.conjTranspose_apply, Matrix.col, dotProduct_single, single_dotProduct] using h.symm
    · intro x hx
      have h := D.positive (e.val x) (fun he => hx (e.val.injective (he.trans (map_zero _).symm)))
      rwa [hPe, e.property, dotProduct_comm, ← star_trivial x] at h
  have hPP : P * P = pairingMatrix b h := by
    ext i j
    have he := D.relates (e.val (Pi.single i 1)) (e.val (Pi.single j 1))
    rw [hPe, hPe, e.property, symmetric_dotProduct hP.isHermitian, Matrix.mulVec_mulVec] at he
    rw [single_dotProduct, one_mul, Matrix.mulVec_single_one, Matrix.col_apply] at he
    simpa only [pairingMatrix, LinearMap.BilinForm.toMatrix_apply, b, frameBasis,
      Module.Basis.map_apply, Pi.basisFun_apply] using he.symm
  have hA := pairingMatrix_posDef b hh hp
  exact positive_root_unique hP (root_posDef hA) (hPP.trans (root_sq hA).symm)

end Fibers


section Bundles

open Bundle Geo0702.FrameData
open Geo0702.Core.Frames (metricFrameExists localOrthonormalFrame)
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
  SmoothManifolds.FrameData SmoothManifolds.MapData SmoothManifolds.ModelData

open private frameOfBasis frameOfBasis_basis smoothMetric_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open private smooth_matrix_mul smooth_matrix_inv smooth_matrix_det from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.OrthogonalGroup

universe u v

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}

private def bundleRoot (g h : SmoothFiberMetric B) (p : M) : FiberRoot (g.form p) (h.form p) := by
  let i := (B.covers p).choose
  have hi := (B.covers p).choose_spec
  let b := frameBasis (B.fiberCoordinates i p hi).symm
  let e := (metricFrameExists (r := r) (g.form p) b (g.symmetric p) (g.positive p)).some
  exact fiberRoot e (h.symmetric p) (h.positive p)

private theorem metric_on_local_frames (g : SmoothFiberMetric B) (b c : LocalFrame B U hU)
    (i j : Fin r) : VectorSmooth (openSubsetAtlas S.smoothStructure.val U hU)
      (fun x => g.form x.val (b.basis x i) (c.basis x j)) := by
  intro x
  obtain ⟨k, hk⟩ := B.covers x.val
  have hb := SmoothManifolds.Frames.sectionCoordinates_smoothAt B U hU k _ x hk (b.smooth i x)
  have hc := SmoothManifolds.Frames.sectionCoordinates_smoothAt B U hU k _ x hk (c.smooth j x)
  simpa only [b.basis_eq, c.basis_eq] using smoothMetric_apply (g := g) hk hb hc

private theorem vectorSmoothAt_comp {X : Type*} [TopologicalSpace X]
    {A : Set (ModelChart n a X)} {f : X → Mat r} {x : X} {k : Mat r → Mat r}
    (hf : VectorSmoothAt A f x) (hk : ContDiffAt ℝ ω k (f x)) :
    VectorSmoothAt A (fun y => k (f y)) x := by
  obtain ⟨W, hW, hsm⟩ :=
    (contDiffWithinAt_iff_contDiffOn_nhds (s := Set.univ) (n := ω) (by simp)).mp hk.contDiffWithinAt
  rw [insert_eq_of_mem (mem_univ _), nhdsWithin_univ] at hW
  obtain ⟨O, hOW, ho, hxo⟩ := mem_nhds_iff.mp hW
  exact hf.postcompOn ho hxo ((hsm.mono hOW).of_le le_top)

private theorem localRoot_smooth (g h : SmoothFiberMetric B) (b : LocalFrame B U hU)
    (hb : ∀ x i j, g.form x.val (b.basis x i) (b.basis x j) = if i = j then 1 else 0)
    (D : ∀ p, FiberRoot (g.form p) (h.form p)) :
    VectorSmooth (openSubsetAtlas S.smoothStructure.val U hU)
      (fun x => LinearMap.toMatrix (b.basis x) (b.basis x) (D x.val).root.toLinearMap) := by
  let A (x : U) := pairingMatrix (b.basis x) (h.form x.val)
  have hA (x : U) : (A x).PosDef := pairingMatrix_posDef _ (h.symmetric _) (h.positive _)
  suffices hs : VectorSmooth (openSubsetAtlas S.smoothStructure.val U hU)
      (fun x => CFC.sqrt (A x)) by
    intro x
    apply (hs x).congr
    apply Eventually.of_forall
    intro y
    let e := frameOfBasis (g.form y.val) (b.basis y) (g.symmetric _) (g.positive _) (hb y)
    have he : frameBasis e.val = b.basis y :=
      frameOfBasis_basis _ _ _ _ (hb y)
    simpa only [he, A] using (matrix_of_fiberRoot (D y.val) e (h.symmetric _) (h.positive _)).symm
  have hAs : VectorSmooth (openSubsetAtlas S.smoothStructure.val U hU) A := by
    intro x
    refine VectorSmoothAt.pi fun i => VectorSmoothAt.pi fun j => ?_
    simpa only [A, pairingMatrix, LinearMap.BilinForm.toMatrix_apply] using
      metric_on_local_frames h b b i j x
  intro x
  -- The inverse function theorem furnishes an ambient extension near each matrix.
  obtain ⟨f, hf, hfe⟩ := root_local_extension (hA x)
  apply (vectorSmoothAt_comp (hAs x) hf).congr
  have ht : Tendsto A (𝓝 x) (𝓝[{X : Mat r | X.PosDef}] (A x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hAs x).1.tendsto, Eventually.of_forall hA⟩
  exact hfe.comp_tendsto ht

private theorem basis_change_smooth (g : SmoothFiberMetric B) (b c : LocalFrame B U hU)
    (hc : ∀ x i j, g.form x.val (c.basis x i) (c.basis x j) = if i = j then 1 else 0) :
    VectorSmooth (openSubsetAtlas S.smoothStructure.val U hU)
      (fun x => LinearMap.toMatrix (b.basis x) (c.basis x) LinearMap.id) := by
  intro x
  refine VectorSmoothAt.pi fun i => VectorSmoothAt.pi fun j => ?_
  apply (metric_on_local_frames g c b i j x).congr
  apply Eventually.of_forall
  intro y
  let e := frameOfBasis (g.form y.val) (c.basis y) (g.symmetric _) (g.positive _) (hc y)
  have he (z : E y.val) : g.form y.val (c.basis y i) z = (c.basis y).repr z i := by
    obtain ⟨v, rfl⟩ := (c.basis y).equivFun.symm.surjective z
    have hb : (c.basis y).equivFun.symm (Pi.single i 1) = (c.basis y) i := by
      rw [← Pi.basisFun_apply, Module.Basis.equivFun_symm_apply]
      simp
    rw [← hb]
    change g.form y.val (e.val (Pi.single i 1)) (e.val v) =
      (c.basis y).equivFun ((c.basis y).equivFun.symm v) i
    rw [e.property, LinearEquiv.apply_symm_apply, single_dotProduct, one_mul]
  change g.form y.val (c.basis y i) (b.basis y j) =
    LinearMap.toMatrix (b.basis y) (c.basis y) LinearMap.id i j
  rw [he, LinearMap.toMatrix_apply, LinearMap.id_apply]

private theorem vectorSmoothAt_mul {X : Type*} [TopologicalSpace X]
    {A : Set (ModelChart n a X)} {f k : X → Mat r} {x : X}
    (hf : VectorSmoothAt A f x) (hk : VectorSmoothAt A k x) :
    VectorSmoothAt A (fun y => f y * k y) x :=
  (hf.prod hk).postcomp
    (contDiff_iff_contDiffAt.mpr fun _ => smooth_matrix_mul contDiffAt_fst contDiffAt_snd)

private theorem vectorSmoothAt_inv {X : Type*} [TopologicalSpace X]
    {A : Set (ModelChart n a X)} {f : X → Mat r} {x : X}
    (hf : VectorSmoothAt A f x) (h : (f x).det ≠ 0) :
    VectorSmoothAt A (fun y => (f y)⁻¹) x := by
  have hd : Continuous (fun X : Mat r => X.det) :=
    continuous_iff_continuousAt.mpr fun _ => (smooth_matrix_det contDiffAt_id).continuousAt
  exact hf.postcompOn (isOpen_ne_fun hd continuous_const) h
    (fun _ hY => (smooth_matrix_inv contDiffAt_id hY).contDiffWithinAt)

private theorem matrixSmoothAt_of_entries {X : Type*} [TopologicalSpace X]
    {A : Set (ModelChart n a X)} {f : X → Mat r} {x : X}
    (hf : VectorSmoothAt A (fun y i j => f y i j) x) : VectorSmoothAt A f x := by
  exact hf.postcomp (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.contDiff

private theorem entriesSmoothAt_of_matrix {X : Type*} [TopologicalSpace X]
    {A : Set (ModelChart n a X)} {f : X → Mat r} {x : X}
    (hf : VectorSmoothAt A f x) : VectorSmoothAt A (fun y i j => f y i j) x := by
  exact hf.postcomp (Matrix.ofLinearEquiv ℝ).symm.toContinuousLinearEquiv.contDiff

private theorem toMatrix_symm {V : Type*} [AddCommGroup V] [Module ℝ V] (b c : Module.Basis (Fin r) ℝ V)
    (F : V ≃ₗ[ℝ] V) :
    LinearMap.toMatrix c b F.symm.toLinearMap = (LinearMap.toMatrix b c F.toLinearMap)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← LinearMap.toMatrix_comp]
  convert LinearMap.toMatrix_id b using 2
  ext x
  exact F.symm_apply_apply x

private theorem root_smooth (g h : SmoothFiberMetric B) (D : ∀ p, FiberRoot (g.form p) (h.form p)) :
    SmoothEndomorphism B (fun p => (D p).root.toLinearMap) := by
  intro U hU b
  obtain ⟨c, hc⟩ := localOrthonormalFrame g b
  have hc' x := (hc x).1
  let P (x : U) := LinearMap.toMatrix (b.basis x) (c.basis x) LinearMap.id
  let Q (x : U) := LinearMap.toMatrix (c.basis x) (c.basis x) (D x.val).root.toLinearMap
  have hp := basis_change_smooth g b c hc'
  have hq := localRoot_smooth g h c hc' D
  intro x
  have hi : (P x).det ≠ 0 :=
    isUnit_iff_ne_zero.mp (LinearEquiv.isUnit_det (LinearEquiv.refl ℝ (E x.val)) _ _)
  refine (vectorSmoothAt_mul (vectorSmoothAt_mul (vectorSmoothAt_inv (hp x) hi) (hq x)) (hp x)).congr ?_
  apply Eventually.of_forall
  intro y
  change (P y)⁻¹ * Q y * P y = Matrix.of _
  rw [show Matrix.of _ = LinearMap.toMatrix (b.basis y) (b.basis y) (D y.val).root.toLinearMap from
    Matrix.ext fun i j => (LinearMap.toMatrix_apply _ _ _ _ _).symm]
  have hPinv : (P y)⁻¹ = LinearMap.toMatrix (c.basis y) (b.basis y) LinearMap.id :=
    (toMatrix_symm (b.basis y) (c.basis y) (LinearEquiv.refl ℝ (E y.val))).symm
  rw [hPinv]
  dsimp only [Q, P]
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  simp

end Bundles


section FrameMaps

open Bundle Geo0702.FrameData
open SmoothManifolds (ModelKind differential_product exists_openSubset_smoothManifold
  openSubsetAtlas_isContDiffAtlas)
open SmoothManifolds.AtlasData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
  SmoothManifolds.FrameData SmoothManifolds.MapData SmoothManifolds.ModelData SmoothManifolds.LieBracketData
open Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (SO dim CayleyGroupAtlas)

open private frame_ext sameBaseFrame sectionFrame sectionFrame_eval restrictLocalFrame localFrameCoordinates
  transitionMatrix transitionMatrix_eval transitionMatrix_mem_special cayleyMap_smooth
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open private smooth_of_restrictions smooth_open_inclusion smooth_restrict smooth_comp
  smooth_pair from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

private def FiberRoot.reverse {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g h : LinearMap.BilinForm ℝ V} (D : FiberRoot g h) : FiberRoot h g where
  root := D.root.symm
  selfAdjoint x y := by
    simp only [D.relates, LinearEquiv.apply_symm_apply]
    exact (D.selfAdjoint x y).symm
  positive x hx := by
    rw [D.relates, LinearEquiv.apply_symm_apply, ← D.selfAdjoint]
    exact D.positive x hx
  relates x y := by simp only [D.relates, LinearEquiv.apply_symm_apply]

private def changedFrame {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g h : LinearMap.BilinForm ℝ V} (D : FiberRoot g h) (e : MetricFrame (r := r) g) :
    MetricFrame (r := r) h :=
  ⟨e.val.trans D.root.symm, fun x y => by
    simpa only [LinearEquiv.trans_apply, D.relates, LinearEquiv.apply_symm_apply] using
      e.property x y⟩

private theorem changedFrame_orientation {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g h : LinearMap.BilinForm ℝ V} (D : FiberRoot g h) (e : MetricFrame (r := r) g)
    (hh : ∀ x y, h x y = h y x) (hp : ∀ x ≠ 0, 0 < h x x) :
    (frameBasis (changedFrame D e).val).orientation = (frameBasis e.val).orientation := by
  let b := frameBasis e.val
  have hd : 0 < LinearMap.det D.root.toLinearMap := by
    rw [← LinearMap.det_toMatrix b, matrix_of_fiberRoot D e hh hp]
    exact (root_posDef (pairingMatrix_posDef b hh hp)).det_pos
  change (b.map D.root.symm).orientation = b.orientation
  apply (Module.Basis.orientation_comp_linearEquiv_eq_iff_det_pos b _).mpr
  rw [LinearEquiv.det_coe_symm]
  exact inv_pos.mpr hd

universe u v

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {g h : SmoothFiberMetric B}

private def changeOrientedFrame (o : BundleOrientation B)
    (D : ∀ p, FiberRoot (g.form p) (h.form p))
    (p : {p : FrameTotal g // IsPositiveFrame o p}) :
    {p : FrameTotal h // IsPositiveFrame o p} :=
  ⟨⟨p.val.1, changedFrame (D p.val.1) p.val.2⟩,
    (changedFrame_orientation (D p.val.1) p.val.2 (h.symmetric _) (h.positive _)).trans p.property⟩

private theorem changeOrientedFrame_inverse (o : BundleOrientation B)
    (D : ∀ p, FiberRoot (g.form p) (h.form p))
    (p : {p : FrameTotal g // IsPositiveFrame o p}) :
    changeOrientedFrame o (fun x => (D x).reverse) (changeOrientedFrame o D p) = p := by
  apply Subtype.ext
  refine frame_ext (p := (changeOrientedFrame o (fun x => (D x).reverse)
    (changeOrientedFrame o D p)).val) (q := p.val) rfl ?_
  intro z
  exact heq_of_eq ((D p.val.1).root.apply_symm_apply (p.val.2.val z))

private theorem fiber_apply_heq {M : Type*} {E : M → Type*} {D : ∀ p : M, E p → E p} {x y : M} (hxy : x = y)
    {v : E x} {w : E y} (hvw : HEq v w) : HEq (D x v) (D y w) := by
  subst y
  cases hvw
  rfl

set_option maxHeartbeats 1800000 in
private theorem changeOrientedFrame_smooth (o : BundleOrientation B)
    (D : ∀ p, FiberRoot (g.form p) (h.form p))
    (SC : CayleyGroupAtlas r (Matrix.specialOrthogonalGroup (Fin r) ℝ))
    {L : SmoothManifold (dim r) .euclidean (ULift.{u} (SO r))} {H : LieGroupStructure L}
    (hup : IsSmoothMap SC.manifold L ULift.up)
    (F : FramePrincipal (fun q : ULift.{u} (SO r) => (q.down : Mat r)) g (IsPositiveFrame o) L H)
    (G : FramePrincipal (fun q : ULift.{u} (SO r) => (q.down : Mat r)) h (IsPositiveFrame o) L H) :
    letI := F.topology
    letI := G.topology
    IsSmoothMap F.bundle.totalManifold G.bundle.totalManifold (changeOrientedFrame o D) := by
  letI := F.topology
  letI := G.topology
  let CF := F.bundle
  let CG := G.bundle
  let X := {p : FrameTotal g // IsPositiveFrame o p}
  let I := {c // c ∈ CG.charts} × {b // b ∈ CF.charts}
  let V (i : I) : Set X := CF.proj ⁻¹' (i.1.val.baseSet ∩ i.2.val.baseSet)
  have hV (i : I) : IsOpen (V i) :=
    (i.1.val.isOpen_baseSet.inter i.2.val.isOpen_baseSet).preimage CF.continuous_proj
  have hcov (p : X) : ∃ i, p ∈ V i := by
    obtain ⟨c, hc, hp⟩ := CG.covers (CF.proj p)
    obtain ⟨b, hb, hpb⟩ := CF.covers (CF.proj p)
    exact ⟨(⟨c, hc⟩, ⟨b, hb⟩), hp, hpb⟩
  apply smooth_of_restrictions V hV hcov (changeOrientedFrame o D)
  rintro ⟨⟨c, hc⟩, ⟨b, hb⟩⟩
  let i : I := (⟨c, hc⟩, ⟨b, hb⟩)
  let W := c.baseSet ∩ b.baseSet
  let hW := c.isOpen_baseSet.inter b.isOpen_baseSet
  let Dom := openManifold CF.totalManifold (V i) (hV i)
  let WB := openManifold S W hW
  let fstW (x : W) : c.baseSet := ⟨x.val, x.property.1⟩
  let sndW (x : W) : b.baseSet := ⟨x.val, x.property.2⟩
  let e (x : W) := sectionFrame G c (fstW x)
  let f (x : W) := sectionFrame F b (sndW x)
  have hor (x : W) : (frameBasis (e x).val).orientation =
      (frameBasis (changedFrame (D x.val) (f x)).val).orientation := by
    have aux {k : SmoothFiberMetric B} (P : FrameTotal k) (y : M) (hy : P.1 = y)
        (hp : IsPositiveFrame o P) :
        (frameBasis (sameBaseFrame P y hy).val).orientation = o.fiber y := by
      cases hy
      exact hp
    rw [changedFrame_orientation _ _ (h.symmetric _) (h.positive _)]
    exact (aux _ _ _ (c.section (fstW x)).property).trans
      (aux _ _ _ (b.section (sndW x)).property).symm
  let δ (x : W) : SO r :=
    ⟨transitionMatrix (e x) (changedFrame (D x.val) (f x)), transitionMatrix_mem_special _ _ (hor x)⟩
  have hδ : IsSmoothMap WB L (fun x => ULift.up (δ x)) := by
    obtain ⟨c₀, hc₀⟩ := G.local_frames c hc
    obtain ⟨b₀, hb₀⟩ := F.local_frames b hb
    let c₁ := restrictLocalFrame c₀ (hV := hW) inter_subset_left
    let b₁ := restrictLocalFrame b₀ (hV := hW) inter_subset_right
    have hbasis {y : M} (d : Module.Basis (Fin r) ℝ (E y))
        (j : Fin r) : d.equivFun.symm (Pi.single j 1) = d j := by
      rw [← Pi.basisFun_apply, Module.Basis.equivFun_symm_apply]
      simp
    have hc₁ (x : W) (j k : Fin r) :
        h.form x.val (c₁.basis x j) (c₁.basis x k) = if j = k then 1 else 0 := by
      have he := (e x).property (Pi.single j 1) (Pi.single k 1)
      change h.form x.val ((e x).val _) ((e x).val _) = _ at he
      simp only [e, sectionFrame_eval G c c₀ hc₀, hbasis] at he
      change h.form x.val (c₁.basis x j) (c₁.basis x k) = _ at he
      simpa only [single_dotProduct, one_mul, Pi.single_apply, eq_comm] using he
    have hT := root_smooth h g (fun p => (D p).reverse) W hW b₁
    have hchange := basis_change_smooth h b₁ c₁ hc₁
    have hδvec : VectorSmooth (openSubsetAtlas S.smoothStructure.val W hW)
        (fun x => (δ x : Mat r)) := by
      intro x
      have htmat : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val W hW)
          (fun y => LinearMap.toMatrix (b₁.basis y) (b₁.basis y)
            (D y.val).root.symm.toLinearMap) x :=
        matrixSmoothAt_of_entries (by simpa only [LinearMap.toMatrix_apply, FiberRoot.reverse] using hT x)
      have hmul := vectorSmoothAt_mul (hchange x) htmat
      apply hmul.congr
      apply Eventually.of_forall
      intro y
      change LinearMap.toMatrix (b₁.basis y) (c₁.basis y) LinearMap.id *
        LinearMap.toMatrix (b₁.basis y) (b₁.basis y) (D y.val).root.symm.toLinearMap = _
      rw [← LinearMap.toMatrix_comp, LinearMap.id_comp]
      ext j k
      rw [LinearMap.toMatrix_apply]
      change _ = LinearMap.toMatrix' ((changedFrame (D y.val) (f y)).val.trans (e y).val.symm).toLinearMap j k
      rw [LinearMap.toMatrix'_apply]
      have heval : (e y).val = (c₁.basis y).equivFun.symm :=
        LinearEquiv.ext (sectionFrame_eval G c c₀ hc₀ (fstW y))
      have hfval : (f y).val (Pi.single k 1) = (b₁.basis y) k :=
        (sectionFrame_eval F b b₀ hb₀ (sndW y) _).trans (hbasis _ _)
      simp only [changedFrame, LinearEquiv.coe_coe, LinearEquiv.trans_apply, heval,
        LinearEquiv.symm_symm, hfval, Module.Basis.equivFun_apply]
    have hh := cayleyMap_smooth _ (openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 W hW)
      SC δ hδvec
    have hsδ : IsSmoothMap WB SC.manifold δ := by
      change ManifoldContDiff (⊤ : ℕ∞) WB.smoothStructure.val SC.manifold.smoothStructure.val δ
      have hmax := (exists_openSubset_smoothManifold S W hW).choose_spec.2.1
      change WB.smoothStructure.val = _ at hmax
      rw [hmax]
      exact hh
    exact SmoothManifolds.manifoldContDiff_comp _ _ _ _
      SC.manifold.smoothStructure.property.1.1 δ ULift.up hsδ hup
  obtain ⟨Z₀, hZ₀, _⟩ := CF.smooth_charts b hb
  obtain ⟨Z, _, hZ⟩ := CG.smooth_charts c hc
  let u (p : V i) : W := ⟨CF.proj p.val, p.property⟩
  have hu : IsSmoothMap Dom WB u :=
    smooth_restrict (hV i) hW CF.proj CF.smooth_proj (fun _ hp => hp)
  let liftDom (p : V i) : CF.proj ⁻¹' b.baseSet := ⟨p.val, p.property.2⟩
  have hDom : IsSmoothMap Dom
      (openManifold CF.totalManifold (CF.proj ⁻¹' b.baseSet)
        (b.isOpen_baseSet.preimage CF.continuous_proj)) liftDom :=
    smooth_open_inclusion (hV i) (b.isOpen_baseSet.preimage CF.continuous_proj) (fun _ hp => hp.2)
  let k (p : V i) := (b.trivialization (liftDom p)).2
  have hsnd : IsSmoothMap Z₀.manifold L Prod.snd :=
    (differential_product (openManifold S b.baseSet b.isOpen_baseSet) L
      Z₀.coordinates Z₀.manifold Z₀.atlas_eq).2.1
  have hk : IsSmoothMap Dom L k :=
    smooth_comp (f := liftDom) (g := fun q => (b.trivialization q).2) hDom
      (smooth_comp (f := b.trivialization) (g := Prod.snd) hZ₀ hsnd)
  let GG : PrincipalProduct (c := .euclidean) L L :=
    ⟨H.productCoordinates, H.productManifold, H.productAtlas⟩
  let z (p : V i) : c.baseSet × ULift.{u} (SO r) :=
    (fstW (u p), ULift.up (δ (u p)) * k p)
  have hz : IsSmoothMap Dom Z.manifold z := by
    have hf : IsSmoothMap Dom (openManifold S c.baseSet c.isOpen_baseSet)
        (fun q => fstW (u q)) := smooth_comp hu (smooth_open_inclusion hW c.isOpen_baseSet inter_subset_left)
    have hg : IsSmoothMap Dom GG.manifold (fun p => (ULift.up (δ (u p)), k p)) :=
      smooth_pair GG _ _ (smooth_comp hu hδ) hk
    exact smooth_pair Z _ _ hf (smooth_comp (f := fun p => (ULift.up (δ (u p)), k p))
      (g := fun q => q.1 * q.2) hg H.multiplication_smooth)
  have hBack : IsSmoothMap Z.manifold CG.totalManifold (fun w => (c.trivialization.symm w).val) :=
    smooth_comp (f := c.trivialization.symm) (g := Subtype.val) hZ
      ((exists_openSubset_smoothManifold CG.totalManifold _ _).choose_spec.2.2)
  have hloc := smooth_comp (f := z) (g := fun w => (c.trivialization.symm w).val) hz hBack
  have hpoint (p : V i) : changeOrientedFrame o D p.val = (c.trivialization.symm (z p)).val := by
    let q := c.trivialization.symm (z p)
    have hq : c.trivialization q = z p := c.trivialization.apply_symm_apply (z p)
    have hx : (b.trivialization (liftDom p)).1 = sndW (u p) :=
      Subtype.ext (b.over_base (liftDom p))
    change changeOrientedFrame o D p.val = q.val
    apply Subtype.ext
    have hbase : p.val.val.1 = q.val.val.1 := by
      have ht := c.over_base q
      rw [hq] at ht
      exact (F.projection p.val).symm.trans (ht.trans (G.projection q.val))
    apply frame_ext hbase
    intro v
    have he := localFrameCoordinates G c q v
    rw [hq] at he
    have hf := localFrameCoordinates F b (liftDom p) v
    rw [hx] at hf
    have ht := fiber_apply_heq (D := fun x s => (D x).root.symm s) (F.projection p.val).symm hf
    refine ht.trans (HEq.trans ?_ he.symm)
    change HEq ((changedFrame (D (u p).val) (f (u p))).val ((k p).down.val *ᵥ v))
      ((e (u p)).val (((δ (u p) : Mat r) * (k p).down.val) *ᵥ v))
    rw [← Matrix.mulVec_mulVec, transitionMatrix_eval]
  exact (funext hpoint).symm ▸ hloc



private theorem isMetricChange (D : ∀ p, FiberRoot (g.form p) (h.form p)) :
    IsMetricChange g h (fun p => (D p).root.toLinearMap.comp (D p).root.toLinearMap)
      (fun p => (D p).root.symm) := by
  refine ⟨?_, root_smooth h g (fun p => (D p).reverse), ?_⟩
  · intro U hU b x
    have hr := root_smooth g h D U hU b x
    have hm : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
        (fun y : U => LinearMap.toMatrix (b.basis y) (b.basis y) (D y.val).root.toLinearMap) x := by
      exact matrixSmoothAt_of_entries (by simpa only [LinearMap.toMatrix_apply] using hr)
    apply (entriesSmoothAt_of_matrix (vectorSmoothAt_mul hm hm)).congr
    apply Eventually.of_forall
    intro y
    funext i j
    change (LinearMap.toMatrix (b.basis y) (b.basis y) _ *
      LinearMap.toMatrix (b.basis y) (b.basis y) _) i j = _
    rw [← LinearMap.toMatrix_comp, LinearMap.toMatrix_apply]
  · intro p
    let R := D p
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
    · intro x y
      exact (R.relates x y).trans (R.selfAdjoint (R.root x) y).symm
    · intro x y
      exact (R.selfAdjoint (R.root x) y).trans (R.selfAdjoint x (R.root y))
    · intro x hx
      exact R.selfAdjoint (R.root x) x ▸ g.positive p _ (by
        intro hz
        exact hx (R.root.injective (hz.trans (map_zero _).symm)))
    · intro x y
      have he := R.selfAdjoint (R.root.symm x) (R.root.symm y)
      simpa only [LinearEquiv.apply_symm_apply] using he.symm
    · intro x hx
      have he := R.positive (R.root.symm x) (by
        intro hz
        exact hx (R.root.symm.injective (hz.trans (map_zero _).symm)))
      rw [LinearEquiv.apply_symm_apply, g.symmetric p] at he
      exact he

private theorem frame_action_eval
    (o : BundleOrientation B) {L : SmoothManifold (dim r) .euclidean (ULift.{u} (SO r))}
    {H : LieGroupStructure L}
    (F : FramePrincipal (fun q : ULift.{u} (SO r) => (q.down : Mat r)) g (IsPositiveFrame o) L H)
    (p : {p : FrameTotal g // IsPositiveFrame o p}) (k : ULift.{u} (SO r)) (z : Euclidean r) :
    letI := F.topology
    HEq ((F.bundle.action.act p k).val.2.val z) (p.val.2.val (k.down.val *ᵥ z)) :=
  (cast_heq _ _).symm.trans (heq_of_eq (F.action p k z))

set_option maxHeartbeats 1400000 in
theorem metricFrameIso : metricFrameIsoType := by
  intro n r a M _ S ι E _ _ _ B g h o SC L H hup F G
  letI := F.topology
  letI := G.topology
  let D := bundleRoot g h
  let d := changeOrientedFrame o D
  let e : {p : FrameTotal g // IsPositiveFrame o p} ≃ {p : FrameTotal h // IsPositiveFrame o p} :=
    ⟨d, changeOrientedFrame o (fun p => (D p).reverse),
      changeOrientedFrame_inverse o D, changeOrientedFrame_inverse o (fun p => (D p).reverse)⟩
  have he : IsSmoothMap F.bundle.totalManifold G.bundle.totalManifold e :=
    changeOrientedFrame_smooth o D SC hup F G
  have hei : IsSmoothMap G.bundle.totalManifold F.bundle.totalManifold e.symm :=
    changeOrientedFrame_smooth o (fun p => (D p).reverse) SC hup G F
  let homeo : {p : FrameTotal g // IsPositiveFrame o p} ≃ₜ
      {p : FrameTotal h // IsPositiveFrame o p} :=
    ⟨e, continuous_iff_continuousAt.mpr fun p => (he p).1,
      continuous_iff_continuousAt.mpr fun p => (hei p).1⟩
  have over (p : {p : FrameTotal g // IsPositiveFrame o p}) :
      G.bundle.proj (homeo p) = F.bundle.proj p :=
    (G.projection (homeo p)).trans (F.projection p).symm
  refine ⟨_, _, ⟨⟨homeo, over, ?_⟩, he, hei⟩, isMetricChange D, fun _ _ => HEq.rfl⟩
  intro p k
  apply Subtype.ext
  have hF : (F.bundle.action.act p k).val.1 = p.val.1 :=
    (F.projection _).symm.trans ((F.bundle.proj_act p k).trans (F.projection p))
  have hG : (G.bundle.action.act (homeo p) k).val.1 = p.val.1 :=
    (G.projection _).symm.trans ((G.bundle.proj_act (homeo p) k).trans
      ((over p).trans (F.projection p)))
  refine frame_ext (p := (homeo (F.bundle.action.act p k)).val)
    (q := (G.bundle.action.act (homeo p) k).val) (hF.trans hG.symm) ?_
  intro z
  exact (fiber_apply_heq (D := fun x v => (D x).root.symm v) hF
    (frame_action_eval o F p k z)).trans (frame_action_eval o G (homeo p) k z).symm

open private specialOrthogonalFramePrincipal liftCayleyGroup from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames

theorem tangentMetricFrameIso : tangentMetricFrameIsoType := by
  intro n M _ S g h o C
  let L := liftCayleyGroup C (fun _ _ => rfl)
  let F := (specialOrthogonalFramePrincipal g C o).2
  let G := (specialOrthogonalFramePrincipal h C o).2
  exact ⟨L.1, L.2.val, F, G, L.2.property.2, L.2.property.1,
    metricFrameIso g h o C L.2.property.2 F G⟩

end FrameMaps

end Geo0702.Spin.MetricFrames
