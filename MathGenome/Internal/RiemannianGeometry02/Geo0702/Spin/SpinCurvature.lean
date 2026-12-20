import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinConnection
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameCurvature
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

noncomputable section

namespace Geo0702.Spin.SpinCurvature

open Set Filter Matrix
open SmoothManifolds (ModelKind differential)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.FrameData
  SmoothManifolds.LieBracketData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.TorsionMetricData
open P202.Geometry.ScalarCalculus
open Geo0702.FrameData Geo0702.CliffordSpec Geo0702.SpinStructureData
open Geo0702.Spin.SpinorBundleSpec Geo0702.Spin.InfinitesimalSpec
open Geo0702.Spin.UnitaryActionSpec Geo0702.SpinCoverSpec
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open Specs.Geo0702.Core.BundleCurvature
open Specs.Geo0702.Holonomy.Induced
open Specs.Geo0702.Spin.SpinConnection Specs.Geo0702.Spin.SpinCurvature
open scoped Topology InnerProductSpace

open private bivector_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Infinitesimal
open private exists_marked_frame from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinConnection
open private markedFrame_isometry from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Spinors
open private modelBasis modelMatrix modelMatrix_entry
  openTangentEquiv openTangentEquiv_differential exists_representative_equiv
  cast_fiber_equiv cast_fiber_equiv_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced
open private connectionEvaluation_smooth from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameCurvature

universe u v w

private abbrev MatR (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

/-- An operator on the complex model acts real-linearly on its lifted model. -/
private def liftOperator (m : ℕ) : Operator m →ₐ[ℝ] Module.End ℝ (SpinFiberModel.{u} m) where
  toFun K :=
    { toFun := fun ψ => ⟨K ψ.down⟩
      map_add' := fun x y => ULift.ext (K.map_add x.down y.down)
      map_smul' := fun r ψ => ULift.ext
        ((K.restrictScalars ℝ).map_smul r ψ.down) }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def entryDerivative {n r : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n a M) (f : M → MatR r)
    (p : M) (v : TangentSpace S p) : MatR r :=
  fun i j => scalarDerivative S (fun x => f x i j) p v

private theorem derivative_const_mul {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} {p : M} {f : M → ℝ}
    (hf : VectorSmoothAt S.smoothStructure.val f p) (c : ℝ) (v : TangentSpace S p) :
    scalarDerivative S (fun x => c * f x) p v = c * scalarDerivative S f p v := by
  have hc := VectorSmoothAt.const S.smoothStructure.val c p
  rw [scalarDerivative_mul hc hf]
  have hz : scalarGerm S (fun _ => c) p = algebraMap ℝ _ c := by
    apply Subtype.ext
    rw [scalarGerm_val hc]
    rfl
  change c * _ + f p * v.val (scalarGerm S (fun _ => c) p) = _
  rw [hz, SmoothManifolds.derivation_kills_constants, mul_zero, add_zero]

/-- Entrywise differentiation commutes with a constant linear map on matrices. -/
private theorem entryDerivative_map {n r s : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M}
    (L : MatR r →ₗ[ℝ] MatR s) (f : M → MatR r) (p : M)
    (hf : ∀ i j, VectorSmoothAt S.smoothStructure.val (fun q => f q i j) p)
    (v : TangentSpace S p) :
    entryDerivative S (fun q => L (f q)) p v = L (entryDerivative S f p v) := by
  have expand (A : MatR r) (i j : Fin s) :
      L A i j = ∑ k : Fin r × Fin r, L (Matrix.single k.1 k.2 1) i j * A k.1 k.2 := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single A, ← Finset.sum_product']
    simp only [map_sum, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    have hs : A k.1 k.2 • Matrix.single k.1 k.2 (1 : ℝ) =
        Matrix.single k.1 k.2 (A k.1 k.2) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [← hs, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  ext i j
  change scalarDerivative S (fun q => L (f q) i j) p v = L (entryDerivative S f p v) i j
  rw [show (fun q => L (f q) i j) =
      (fun q => ∑ k : Fin r × Fin r, L (Matrix.single k.1 k.2 1) i j * f q k.1 k.2) from
      funext fun q => expand (f q) i j, expand (entryDerivative S f p v)]
  rw [scalarDerivative_sum]
  · apply Finset.sum_congr rfl
    intro k _
    exact derivative_const_mul (hf k.1 k.2) _ v
  · intro k
    exact vectorSmooth_mul (VectorSmoothAt.const _ _ _) (hf k.1 k.2)



/-- Transposing the evaluated connection matrices reverses the wedge term. -/
theorem transpose_curvature_matrix {r : ℕ} (dA AX AY : Matrix (Fin r) (Fin r) ℝ) :
    (dA + (AX * AY - AY * AX))ᵀ =
      dAᵀ - (AXᵀ * AYᵀ - AYᵀ * AXᵀ) := by
  rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
  abel

section Frames

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    {U : Set M} {hU : IsOpen U}

private def tensorMatrix (K : Tensor B) (b : LocalFrame B U hU)
    (p : U) (x y : TangentSpace S p.val) : MatR r :=
  fun i j => (b.basis p).equivFun (K.val p.val x y (b.basis p j)) i

private def evaluatedConnection (C : Connection B) (b : LocalFrame B U hU)
    (Z : Field S) : M → MatR r :=
  fun q i j => totalize (fun t : U => connectionMatrix C b t (Z.val t.val) i j) q

private theorem tensorMatrix_eq (C : Connection B) (K : Tensor B)
    (hK : Specs.Geo0702.Core.BundleCurvature.Represents C K) (b : LocalFrame B U hU)
    (X Y : Field S) (p : U) :
    tensorMatrix K b p (X.val p.val) (Y.val p.val) =
      entryDerivative S (evaluatedConnection C b Y) p.val (X.val p.val) -
      entryDerivative S (evaluatedConnection C b X) p.val (Y.val p.val) -
      connectionMatrix C b p ((bracket X Y).val p.val) +
      (connectionMatrix C b p (X.val p.val) * connectionMatrix C b p (Y.val p.val) -
       connectionMatrix C b p (Y.val p.val) * connectionMatrix C b p (X.val p.val)) := by
  ext i j
  simpa only [tensorMatrix, entryDerivative, evaluatedConnection, Matrix.add_apply,
    Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib, connectionMatrix]
    using Geo0702.BundleCurvature.frame_formula C K hK b X Y p i j


end Frames


set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem spinCurvature : SpinCurvatureType.{u} := by
  intro n m M Q _ _ S C D g o F P
  letI := F.frames.topology
  intro R e A
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  intro hdim nabla hnabla ω ρ hρ nablaS hnablaS hCoeff K Kspin hK hKspin
  intro U hU σ hσ hπ p x y ψ
  dsimp only
  let hι := (SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
  obtain ⟨b, hb⟩ := exists_marked_frame F P U hU σ hσ hπ
  obtain ⟨bs, hbs⟩ := Geo0702.Holonomy.Induced.exists_adapted_frame A ρ hρ U hU σ hσ hπ
  have hbOrtho (q : U) (i j : Fin n) :
      g.form q.val (b.basis q i) (b.basis q j) = if i = j then 1 else 0 := by
    rw [hb, hb, markedFrame_isometry F P]
    simp [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]
  let L := (modelMatrix e).toLinearEquiv.toLinearMap.comp
    ((liftOperator m).toLinearMap.comp (bivector n m))
  have hL (X Y : MatR n) (hX : Xᵀ = -X) (hY : Yᵀ = -Y) :
      L (X * Y - Y * X) = L X * L Y - L Y * L X := by
    change modelMatrix e (liftOperator m (bivector n m (X * Y - Y * X))) = _
    rw [Geo0702.Spin.Infinitesimal.bracket C.rank hdim X Y hX hY]
    simp only [map_sub, map_mul]
    rfl
  have hconn (q : U) (v : TangentSpace S q.val) :
      connectionMatrix nablaS bs q v = L (connectionMatrix nabla b q v) := by
    have htan : connectionMatrix nabla b q v = tangentCoefficient F P nabla σ hπ q v := by
      ext i j
      rw [Geo0702.Holonomy.FrameConnectionForm.connectionMatrixPairing g nabla b hbOrtho q v i j]
      have hj : b.section_ j = fun z : U => markedFrame F P (σ z) (hπ z) (axis n j) :=
        funext (fun z => (b.basis_eq z j).symm.trans (hb z j))
      simp only [tangentCoefficient, hj, hb]
    let w := (openTangentEquiv U hU hι q).symm v
    have hw : differential (openManifold S U hU) S Subtype.val hι q w = v := by
      rw [openTangentEquiv_differential U hU hι q]
      exact (openTangentEquiv U hU hι q).apply_symm_apply v
    have hOp : coefficient ω ρ σ hσ q w =
        liftOperator m (bivector n m (tangentCoefficient F P nabla σ hπ q v)) := by
      ext ζ : 1
      apply ULift.ext
      have heq := hCoeff U hU σ hσ hπ q w ζ
      change (coefficient ω ρ σ hσ q w ζ).down =
        bivector n m (tangentCoefficient F P nabla σ hπ q
          (differential (openManifold S U hU) S Subtype.val hι q w)) ζ.down at heq
      rw [hw] at heq
      exact heq
    ext i j
    have heq := congrFun (hnablaS U hU σ hσ hπ hι bs hbs q w
      ((Pi.basisFun ℝ (Fin (2 ^ m + 2 ^ m))) j)) i
    rw [← modelMatrix_entry, hw, hOp, ← htan] at heq
    simp only [Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply] at heq
    exact heq
  obtain ⟨X, hX⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle S) p.val x
  obtain ⟨Y, hY⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle S) p.val y
  have hfun (Z : Field S) :
      evaluatedConnection nablaS bs Z = fun q => L (evaluatedConnection nabla b Z q) := by
    classical
    funext q
    by_cases hq : q ∈ U
    · ext i j
      have hB : evaluatedConnection nabla b Z q =
          connectionMatrix nabla b ⟨q, hq⟩ (Z.val q) := by
        ext k l
        exact totalize_of_mem _ q hq
      rw [hB]
      exact (totalize_of_mem _ q hq).trans
        (congrArg (fun B' : MatR (2 ^ m + 2 ^ m) => B' i j) (hconn ⟨q, hq⟩ (Z.val q)))
    · have hzero (s : ℕ) (f : Fin s → Fin s → U → ℝ) :
          (fun i j => totalize (f i j) q : MatR s) = 0 := by
        ext i j
        simp [totalize, hq]
      change (fun i j => totalize _ q : MatR (2 ^ m + 2 ^ m)) = L (fun i j => totalize _ q)
      rw [hzero, hzero]
      exact (L.map_zero).symm
  have hd (Z : Field S) (v : TangentSpace S p.val) :
      entryDerivative S (evaluatedConnection nablaS bs Z) p.val v =
      L (entryDerivative S (evaluatedConnection nabla b Z) p.val v) := by
    rw [hfun]
    exact entryDerivative_map L _ p.val
      (fun i j => connectionEvaluation_smooth b Z p i j) v
  have hskew (v : TangentSpace S p.val) :
      (connectionMatrix nabla b p v)ᵀ = -connectionMatrix nabla b p v :=
    Geo0702.Holonomy.FrameConnectionForm.connectionMatrix_skew g nabla hnabla.2 b hbOrtho p v
  have hcurv : tensorMatrix Kspin bs p x y = L (tensorMatrix K b p x y) := by
    rw [← hX, ← hY, tensorMatrix_eq _ _ hKspin, tensorMatrix_eq _ _ hK, hd, hd]
    rw [map_add, map_sub, map_sub, hL _ _ (hskew _) (hskew _)]
    simp only [hconn]
  have hpair (z : TangentSpace S p.val) (i : Fin n) :
      (b.basis p).equivFun z i = g.form p.val z (b.basis p i) := by
    let l : TangentSpace S p.val →ₗ[ℝ] ℝ :=
      (LinearMap.proj i).comp (b.basis p).equivFun.toLinearMap
    have heq : l = (g.form p.val).flip (b.basis p i) := by
      apply (b.basis p).ext
      intro j
      change (b.basis p).equivFun (b.basis p j) i = g.form p.val (b.basis p j) (b.basis p i)
      rw [Module.Basis.equivFun_self, hbOrtho]
    exact LinearMap.congr_fun heq z
  let frame := markedFrame F P (σ p) (hπ p)
  let Fxy : MatR n := fun i j => g.form p.val
    (K.val p.val x y (frame (axis n j))) (frame (axis n i))
  have hFxy : tensorMatrix K b p x y = Fxy := by
    ext i j
    change (b.basis p).equivFun (K.val p.val x y (b.basis p j)) i = _
    rw [hpair, hb, hb]
  rw [hFxy] at hcurv
  obtain ⟨f, hf⟩ := exists_representative_equiv A ρ hρ (σ p)
  let φ := f.trans (cast_fiber_equiv (hπ p))
  have hφ (ζ : SpinFiberModel.{u} m) : φ ζ = (hπ p ▸ representative A (σ p) ζ) := by
    change cast_fiber_equiv (hπ p) (f ζ) = _
    rw [cast_fiber_equiv_apply, hf]
  have hbsBasis : (modelBasis e).map φ = bs.basis p := by
    apply Module.Basis.eq_of_apply_eq
    intro j
    rw [Module.Basis.map_apply, hφ, bs.basis_eq, hbs]
    rfl
  let T : Module.End ℝ (SpinFiberModel.{u} m) :=
    φ.symm.toLinearMap.comp ((Kspin.val p.val x y).comp φ.toLinearMap)
  have hT : T = liftOperator m (bivector n m Fxy) := by
    apply (modelMatrix e).injective
    have hmat : modelMatrix e T =
        LinearMap.toMatrix (bs.basis p) (bs.basis p) (Kspin.val p.val x y) := by
      change LinearMap.toMatrix (modelBasis e) (modelBasis e) T = _
      rw [← hbsBasis, LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
    rw [hmat]
    ext i j
    rw [LinearMap.toMatrix_apply, ← Module.Basis.equivFun_apply]
    exact congrArg (fun B' : MatR (2 ^ m + 2 ^ m) => B' i j) hcurv
  have hAction := congrArg (fun (J : Module.End ℝ (SpinFiberModel.{u} m)) => φ (J ψ)) hT
  change φ (φ.symm (Kspin.val p.val x y (φ ψ))) = φ ⟨bivector n m Fxy ψ.down⟩ at hAction
  rw [φ.apply_symm_apply, hφ, hφ] at hAction
  have hBivector : bivector n m Fxy ψ.down = (1 / 4 : ℝ) • ∑ a : Fin n, ∑ b : Fin n,
      Fxy b a • cOp n m (axis n a) (cOp n m (axis n b) ψ.down) := by
    change Geo0702.Spin.Infinitesimal.bivector n m Fxy ψ.down = _
    have h := bivector_apply (n := n) (m := m) (fun i j => Fxy i j)
    have h' : Geo0702.Spin.Infinitesimal.bivector n m Fxy =
        (1 / 4 : ℝ) • ∑ a : Fin n, ∑ b : Fin n,
          Fxy b a • (cOp n m (axis n a) * cOp n m (axis n b)) := h
    rw [h']
    simp only [_root_.smul_apply, _root_.sum_apply]
    rfl
  rw [hBivector] at hAction
  exact hAction

set_option backward.isDefEq.respectTransparency false in
theorem spinCurvature_exists : ExistsSpinCurvatureType.{u} := by
  intro n m M Q _ _ S C D g o F P
  letI := F.frames.topology
  intro hdim nabla hnabla
  obtain ⟨π, hπ, R, hR, e, A, ρ, hρ, α, ω, hω, J, H, rep, cl, nablaS,
    hquot, hI, hH, hcl, hlocal, hmove, hHerm, hframe, hcompat⟩ :=
    Geo0702.Spin.SpinConnection.metricSpinConnection F P hdim nabla hnabla
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  obtain ⟨K, hK, _⟩ := Geo0702.BundleCurvature.tensor_exists_unique nabla
  obtain ⟨Kspin, hKspin, _⟩ := Geo0702.BundleCurvature.tensor_exists_unique nablaS
  refine ⟨π, hπ, R, hR, e, A, ρ, hρ, α, ω, hω, nablaS, hlocal, K, Kspin, hK, hKspin, ?_⟩
  exact spinCurvature F P A hdim nabla hnabla ω ρ hρ nablaS hlocal
    (fun U hU σ hσ hπ => (hframe U hU σ hσ hπ).2.1) K Kspin hK hKspin

end Geo0702.Spin.SpinCurvature
