import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.CurvatureDistribution
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalHorizontalLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.CurvatureSpan
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameConnectionForm
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Accessible
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.VerticalAlgebra
import Mathlib.Data.Matrix.Basis
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DistributionInvolutivity
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.GlobalLeaves

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo0702.Holonomy.CurvatureDistribution

open Bundle
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.LieBracketData
open P202.ConnectionData
open _root_.Geo0702.FrameData
open Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Core.BundleCurvature (Tensor)
open Specs.Geo0702.Holonomy.Horizontal Specs.Geo0702.Holonomy.Accessible
  Specs.Geo0702.Holonomy.ImmersedGroup Specs.Geo0702.Holonomy.LeafBundle
  Specs.Geo0702.Holonomy.VerticalAlgebra Specs.Geo0702.Holonomy.CurvatureDistribution
open Geo0702.Holonomy.PrincipalHorizontalLift

open scoped Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe u v

private theorem horizontal_inf_fundamental_eq_bot
    {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [TopologicalSpace P] [Group G] {S : SmoothManifold n .euclidean M}
    {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    (D : SmoothPrincipalBundle S L H P) (conn : PrincipalConnection D)
    (J : Submodule ℝ (PrincipalLieAlgebra L)) (q : P) :
    horizontalSpace D conn q ⊓ J.map (principalFundamental D q) = ⊥ := by
  apply le_antisymm _ bot_le
  intro w hw
  obtain ⟨a, _, rfl⟩ := Submodule.mem_map.mp hw.2
  have hz : principalOneForm D conn.form q (principalFundamental D q a) = 0 :=
    hw.1
  rw [Geo0702.principalOneForm_apply] at hz
  have ha := conn.reproduces q a
  have : a = 0 := ha.symm.trans hz
  rw [this, map_zero]
  exact Submodule.zero_mem _

private theorem oneForm_fundamental_leftInverse
    {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [TopologicalSpace P] [Group G] {S : SmoothManifold n .euclidean M}
    {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    (D : SmoothPrincipalBundle S L H P) (conn : PrincipalConnection D) (q : P) :
    Function.LeftInverse (principalOneForm D conn.form q) (principalFundamental D q) := by
  intro a
  rw [Geo0702.principalOneForm_apply]
  exact conn.reproduces q a

private theorem fundamental_injective
    {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [TopologicalSpace P] [Group G] {S : SmoothManifold n .euclidean M}
    {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    (D : SmoothPrincipalBundle S L H P) (conn : PrincipalConnection D) (q : P) :
    Function.Injective (principalFundamental D q) :=
  (oneForm_fundamental_leftInverse D conn q).injective

section ArbitraryTopology

variable {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B}
  [TopologicalSpace (ULift.{u} (O r))]
  {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L}
  {F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
    g (fun _ => True) L H}
  {frameConn : FrameConnection F C}
  {hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form}
  {X : CoordinateLiftFamily F frameConn} {u₀ : {_p : FrameTotal g // True}}
  {D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ {_p : FrameTotal g // True} F.topology _ _ X.field u₀}

/-- Conjugation by an element of the actual loop-transport group preserves
the transported curvature span in its initial matrix coordinates. -/
theorem curvatureSpan_conjugate (K : FiberGroup hC X u₀ D) (R : Tensor B)
    (k : K.subgroup) {b : Mat r} (hb : b ∈ curvatureSpanInFrame C R u₀) :
    (k.val.down : Mat r) * b * ((k⁻¹).val.down : Mat r) ∈ curvatureSpanInFrame C R u₀ := by
  have hl : k.val ∈ matrixHolonomy hC u₀ := K.carrier_eq ▸ k.property
  obtain ⟨T, hT, hmatrix⟩ := hl
  let e := u₀.val.2.val
  let P := e.trans ((T : E u₀.val.1 ≃ₗ[ℝ] E u₀.val.1).trans e.symm)
  let U := (Specs.Geo0702.Holonomy.CurvatureSpan.spanValue C R u₀.val.1).map
    (e.symm.arrowCongr e.symm).toLinearMap
  let β := Pi.basisFun ℝ (Fin r)
  change b ∈ U.map (LinearMap.toMatrix β β).toLinearMap at hb
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hb
  have he : ∀ z w, g.form u₀.val.1 (e z) (e w) = dotProduct z w :=
    u₀.val.2.property
  have hU : U.map (P.arrowCongr P).toLinearMap = U :=
    Geo0702.Holonomy.CurvatureSpan.orthonormal_frame_invariant C R g hC
      u₀.val.1 e he T hT
  have hw : (P.arrowCongr P) v ∈ U := by
    rw [← hU]
    exact Submodule.mem_map_of_mem hv
  have hP : ∀ z, P z = (k.val.down : Mat r) *ᵥ z := fun z =>
    e.injective (by simpa [P, e] using hmatrix z)
  have hP_inv (z : Euclidean r) : P.symm z = ((k⁻¹).val.down : Mat r) *ᵥ z := by
    apply P.injective
    rw [LinearEquiv.apply_symm_apply, hP, Matrix.mulVec_mulVec]
    have hmul : (k.val.down : Mat r) * ((k⁻¹).val.down : Mat r) = 1 :=
      congrArg (fun a : K.subgroup => (a.val.down : Mat r)) (mul_inv_cancel k)
    rw [hmul, Matrix.one_mulVec]
  have hmat (A : Mat r) (J : Euclidean r →ₗ[ℝ] Euclidean r)
      (hA : ∀ z, J z = A *ᵥ z) : LinearMap.toMatrix β β J = A := by
    ext i j
    simp [β, hA]
  have heq : LinearMap.toMatrix β β ((P.arrowCongr P) v) =
      (k.val.down : Mat r) * LinearMap.toMatrix β β v * ((k⁻¹).val.down : Mat r) := by
    change LinearMap.toMatrix β β (P.toLinearMap.comp (v.comp P.symm.toLinearMap)) = _
    rw [LinearMap.toMatrix_comp β β β, LinearMap.toMatrix_comp β β β,
      hmat _ _ hP, hmat _ _ hP_inv, mul_assoc]
  change (k.val.down : Mat r) * LinearMap.toMatrix β β v * ((k⁻¹).val.down : Mat r) ∈
    U.map (LinearMap.toMatrix β β).toLinearMap
  rw [← heq]
  exact Submodule.mem_map_of_mem hw

theorem curvatureParameters_finrank (K : FiberGroup hC X u₀ D) (R : Tensor B)
    (hle : curvatureSpanInFrame C R u₀ ≤ holonomyLieAlgebra K) :
    letI := K.topology
    Module.finrank ℝ (curvatureParameters K R) =
      Module.finrank ℝ (curvatureSpanInFrame C R u₀) := by
  letI := K.topology
  let J := (LieAlgebra.Orthogonal.so (Fin r) ℝ).toSubmodule.subtype.comp
    (frameConn.lieMatrix.toLinearMap.comp (groupInclusionDifferential K))
  have hJ : Function.Injective J := by
    refine Subtype.val_injective.comp (frameConn.lieMatrix.injective.comp ?_)
    exact SmoothManifolds.GlobalLeaves.differential_injective K.manifold L Subtype.val
      K.immersion.1 K.immersion.2 1 _ (SmoothManifolds.differential_spec _ _ _ _ _)
  have hmap : (curvatureParameters K R).map J = curvatureSpanInFrame C R u₀ := by
    change (Submodule.comap J (curvatureSpanInFrame C R u₀)).map J = _
    rw [Submodule.map_comap_eq]
    exact inf_eq_right.mpr hle
  rw [← hmap]
  exact (Submodule.equivMapOfInjective J hJ (curvatureParameters K R)).finrank_eq

private theorem finrank_sup_of_inf_eq_bot
    {T : Type u} [AddCommGroup T] [Module ℝ T] (hT : FiniteDimensional ℝ T)
    (V W : Submodule ℝ T) (h : V ⊓ W = ⊥) :
    Module.finrank ℝ ((V ⊔ W) : Submodule ℝ T) = Module.finrank ℝ V + Module.finrank ℝ W := by
  letI := hT
  have hz : Module.finrank ℝ (↑(V ⊓ W) : Type u) = 0 := by
    rw [h]
    exact finrank_bot _ _
  have hd := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [hz, add_zero] at hd
  exact hd

/-- Pointwise rank of the sum of the horizontal directions and the
fundamentals whose inserted matrix belongs to the curvature span. -/
theorem horizontal_curvature_finrank {K : FiberGroup hC X u₀ D}
    (Q : LeafPrincipal hC X u₀ D K) (R : Tensor B)
    (hle : curvatureSpanInFrame C R u₀ ≤ holonomyLieAlgebra K) :
    letI := F.topology
    letI := D.topology
    letI := K.topology
    ∀ (conn : PrincipalConnection Q.bundle) q,
      Module.finrank ℝ ((horizontalSpace Q.bundle conn q ⊔
        (curvatureParameters K R).map (principalFundamental Q.bundle q)) :
        Submodule ℝ (TangentSpace Q.bundle.totalManifold q)) =
        n + Module.finrank ℝ (curvatureSpanInFrame C R u₀) := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  intro conn q
  let V := (curvatureParameters K R).map (principalFundamental Q.bundle q)
  let W := horizontalSpace Q.bundle conn q
  have hW : Module.finrank ℝ W = n :=
    (principalHorizontalEquiv Q.bundle conn q).finrank_eq.trans
      (SmoothManifolds.tangent_dimension S (Q.bundle.proj q)).2
  have hV : Module.finrank ℝ V = Module.finrank ℝ (curvatureSpanInFrame C R u₀) :=
    (Submodule.equivMapOfInjective _ (fundamental_injective Q.bundle conn q)
      (curvatureParameters K R)).finrank_eq.symm.trans (curvatureParameters_finrank K R hle)
  change Module.finrank ℝ ((W ⊔ V) : Submodule ℝ (TangentSpace Q.bundle.totalManifold q)) = _
  exact (finrank_sup_of_inf_eq_bot (SmoothManifolds.tangent_dimension Q.bundle.totalManifold q).1
    W V (horizontal_inf_fundamental_eq_bot Q.bundle conn _ q)).trans (congrArg₂ Nat.add hW hV)

section MatrixDerivative

open _root_.SmoothManifolds.FrameData (VectorSmoothAt)
open P202.Geometry.ScalarCalculus (scalarDerivative_mul scalarDerivative_sum vectorSmooth_mul)
open Geo0702.Holonomy.FrameConnectionForm (scalarDerivative_matrix_mul)
open private scalarDerivative_eq_zero_of_eventually_const from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameConnectionForm

private theorem scalarDerivative_linear_matrix
    {d s : ℕ} {N : Type u} [TopologicalSpace N] {T : SmoothManifold d .euclidean N}
    (A : N → Mat s) (p : N) (v : TangentSpace T p)
    (hA : ∀ i j, VectorSmoothAt T.smoothStructure.val (fun x => A x i j) p)
    (l : Mat s →ₗ[ℝ] ℝ) :
    scalarDerivative T (fun x => l (A x)) p v =
      l (Matrix.of fun i j => scalarDerivative T (fun x => A x i j) p v) := by
  classical
  have hexpand (a : Mat s) : l a = ∑ i, ∑ j, a i j * l (Matrix.single i j 1) := by
    calc
      l a = l (∑ i, ∑ j, a i j • Matrix.single i j 1) := by
        congr 1
        conv_lhs => rw [Matrix.matrix_eq_sum_single a]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  rw [show (fun x => l (A x)) = (fun x => ∑ i, ∑ j, A x i j * l (Matrix.single i j 1)) from
    funext (fun x => hexpand (A x)), hexpand (Matrix.of _)]
  rw [scalarDerivative_sum _ (fun i => VectorSmoothAt.sum fun j =>
    vectorSmooth_mul (hA i j) (VectorSmoothAt.const _ _ _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [scalarDerivative_sum _ (fun j =>
    vectorSmooth_mul (hA i j) (VectorSmoothAt.const _ _ _))]
  apply Finset.sum_congr rfl
  intro j _
  rw [scalarDerivative_mul (hA i j) (VectorSmoothAt.const _ _ _),
    scalarDerivative_eq_zero_of_eventually_const _ _ _ Filter.EventuallyEq.rfl,
    mul_zero, zero_add, mul_comm]
  rfl

private theorem matrixDerivative_mem_submodule
    {d s : ℕ} {N : Type u} [TopologicalSpace N] {T : SmoothManifold d .euclidean N}
    (A : N → Mat s) (p : N) (v : TangentSpace T p)
    (hA : ∀ i j, VectorSmoothAt T.smoothStructure.val (fun x => A x i j) p)
    (J : Submodule ℝ (Mat s)) (hJ : ∀ x, A x ∈ J) :
    Matrix.of (fun i j => scalarDerivative T (fun x => A x i j) p v) ∈ J := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff J _).mp
  intro l hl
  rw [← scalarDerivative_linear_matrix A p v hA l]
  have he : (fun x => l (A x)) = fun _ => 0 :=
    funext fun x => (Submodule.mem_dualAnnihilator l).mp hl _ (hJ x)
  rw [he]
  exact scalarDerivative_eq_zero_of_eventually_const _ _ _ Filter.EventuallyEq.rfl v

/-- Differentiate the preserved span using the actual inclusion of the
immersed group, when the ambient matrix entries are smooth at its identity. -/
private theorem curvatureIdeal_of_smooth_matrix (K : FiberGroup hC X u₀ D) (R : Tensor B)
    (hs : ∀ i j, VectorSmoothAt L.smoothStructure.val
      (fun k : ULift.{u} (O r) => (k.down : Mat r) i j) 1) :
    CurvatureIdeal K R := by
  letI := K.topology
  let A (k : K.subgroup) : Mat r := k.val.down
  have hA : ∀ i j, VectorSmoothAt K.manifold.smoothStructure.val (fun k => A k i j) 1 :=
    fun i j => VectorSmoothAt.comp (g := Subtype.val) L.smoothStructure.property.1.1
      (hs i j) (K.immersion.1 1)
  have hAone : A 1 = 1 := rfl
  intro a ha b hb
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp ha
  have hv' : Matrix.of (fun i j => scalarDerivative K.manifold
      (fun k => A k i j) 1 v) = a := by
    ext i j
    have hc := P202.Geometry.PullbackConnections.scalar_chain_local Subtype.val K.immersion.1
      (fun k : ULift.{u} (O r) => (k.down : Mat r) i j) 1
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (hs i j)) v
    exact hc.trans ((frameConn.lieMatrix_apply _ i j).symm.trans
      (congrArg (fun m : Mat r => m i j) hv))
  have hskew : aᵀ = -a := by
    rw [← hv]
    exact (LieAlgebra.Orthogonal.mem_so (Fin r) ℝ _).mp (frameConn.lieMatrix (groupInclusionDifferential K v)).property
  let f (k : K.subgroup) := A k * b * (A k)ᵀ
  have hfmem (k : K.subgroup) : f k ∈ curvatureSpanInFrame C R u₀ := by
    have hinv : A k⁻¹ = (A k)ᵀ := by
      change star (A k) = _
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    change A k * b * (A k)ᵀ ∈ _
    rw [← hinv]
    exact curvatureSpan_conjugate K R k hb
  have hab : ∀ i j, VectorSmoothAt K.manifold.smoothStructure.val
      (fun k => (A k * b) i j) 1 := fun i j =>
    VectorSmoothAt.sum (fun l => vectorSmooth_mul (hA i l) (VectorSmoothAt.const _ _ _))
  have hf : ∀ i j, VectorSmoothAt K.manifold.smoothStructure.val
      (fun k => f k i j) 1 := fun i j =>
    VectorSmoothAt.sum (fun l => vectorSmooth_mul (hab i l) (hA j l))
  have hzero : Matrix.of (fun i j : Fin r => scalarDerivative K.manifold
      (fun _ => b i j) 1 v) = 0 := by
    ext i j
    exact scalarDerivative_eq_zero_of_eventually_const _ _ _ Filter.EventuallyEq.rfl v
  have hdAB : Matrix.of (fun i j => scalarDerivative K.manifold
      (fun k => (A k * b) i j) 1 v) = a * b := by
    ext i j
    exact (scalarDerivative_matrix_mul A (fun _ => b) hA
      (fun _ _ => VectorSmoothAt.const _ _ _) v i j).trans
      (congrArg (fun m : Mat r => m i j) (by rw [hzero, hv', mul_zero, zero_add]))
  have hdAt : Matrix.of (fun i j => scalarDerivative K.manifold
      (fun k => (A k)ᵀ i j) 1 v) = aᵀ :=
    congrArg Matrix.transpose hv'
  have hd : Matrix.of (fun i j => scalarDerivative K.manifold
      (fun k => f k i j) 1 v) = a * b - b * a := by
    ext i j
    exact (scalarDerivative_matrix_mul (fun k => A k * b) (fun k => (A k)ᵀ) hab
      (fun i j => hA j i) v i j).trans (congrArg (fun m : Mat r => m i j) (by
      rw [hdAB, hdAt, hAone, Matrix.transpose_one, one_mul, mul_one, hskew, mul_neg]
      abel))
  rw [← hd]
  exact matrixDerivative_mem_submodule f 1 v hf _ hfmem


open Set
open scoped Topology ContDiff
open private smooth_rightTranslation from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

private theorem eventually_vectorSmoothAt {d : ℕ} {N : Type u} [TopologicalSpace N]
    (T : SmoothManifold d .euclidean N) {f : N → ℝ} {p : N}
    (hf : VectorSmoothAt T.smoothStructure.val f p) :
    ∀ᶠ q in 𝓝 p, VectorSmoothAt T.smoothStructure.val f q := by
  obtain ⟨c, hc, hp⟩ := T.smoothStructure.property.1.1 p
  obtain ⟨U, hU, hpU, G, hG, he⟩ := hf.2 c hc hp
  have hcoord := continuous_subtype_val.continuousAt.comp (c.continuousAt hp)
  filter_upwards [he.eventuallyEq_nhds, c.open_source.mem_nhds hp,
    hcoord.preimage_mem_nhds (hU.mem_nhds hpU)] with q hq hqc hqU
  exact SmoothManifolds.BundleOperations.vectorSmoothAt_of_chart T f q c hc hqc
    U hU hqU G hG hq

omit [ConnectedSpace M] in
include frameConn in
private theorem offDiagonal_derivative (i j : Fin r) (hij : i ≠ j) :
    ∃ v : PrincipalLieAlgebra L,
      scalarDerivative L (fun k : ULift.{u} (O r) => (k.down : Mat r) i j) 1 v = 1 := by
  classical
  let m : Mat r := Matrix.single i j 1 - Matrix.single j i 1
  have hm : m ∈ LieAlgebra.Orthogonal.so (Fin r) ℝ := by
    apply (LieAlgebra.Orthogonal.mem_so (Fin r) ℝ _).mpr
    simp [m, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]
  let v := frameConn.lieMatrix.symm ⟨m, hm⟩
  refine ⟨v, ?_⟩
  rw [← frameConn.lieMatrix_apply]
  dsimp only [v]
  rw [LinearEquiv.apply_symm_apply]
  simp [m, Matrix.single, hij, Ne.symm hij]
omit [ConnectedSpace M] in
include frameConn in
private theorem smooth_offDiagonal_matrix (i j : Fin r) (hij : i ≠ j) :
    VectorSmoothAt L.smoothStructure.val (fun k : ULift.{u} (O r) => (k.down : Mat r) i j) 1 := by
  obtain ⟨v, hval⟩ := offDiagonal_derivative (frameConn := frameConn) i j hij
  by_contra hh
  have hn : ¬ SmoothManifolds.PartitionData.ScalarContDiffAt (⊤ : ℕ∞)
      L.smoothStructure.val (fun k : ULift.{u} (O r) => (k.down : Mat r) i j) 1 :=
    fun h => hh ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp h)
  have hz : scalarDerivative L (fun k : ULift.{u} (O r) => (k.down : Mat r) i j) 1 v = 0 := by
    unfold scalarDerivative scalarGerm
    rw [dite_eq_right hn]
    change v.val 0 = 0
    exact map_zero _
  exact zero_ne_one (hz.symm.trans hval)

omit [ConnectedSpace M] in
include frameConn in
/-- When the matrix rank is at least two, smoothness of the off-diagonal entries
at the identity follows from the nonzero skew coordinate derivatives.
Multiplication by a fixed nearby group element then recovers a diagonal entry
from an off-diagonal entry. -/
private theorem smooth_matrix_at_identity (hr : 1 < r) :
    ∀ i j, VectorSmoothAt L.smoothStructure.val (fun k : ULift.{u} (O r) =>
      (k.down : Mat r) i j) 1 := by
  classical
  let A (k : ULift.{u} (O r)) : Mat r := k.down
  intro i j
  by_cases hij : i = j
  · subst j
    letI : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
    obtain ⟨j, hj⟩ := exists_ne i
    let f (k : ULift.{u} (O r)) := A k i j
    have hs := smooth_offDiagonal_matrix (frameConn := frameConn) i j hj.symm
    have hp : ∀ᶠ k in 𝓝 (1 : ULift.{u} (O r)), VectorSmoothAt L.smoothStructure.val f k :=
      eventually_vectorSmoothAt L hs
    have hne : ¬ ((fun _ => (0 : ℝ)) =ᶠ[𝓝 (1 : ULift.{u} (O r))] f) := by
      intro hz
      obtain ⟨v, hval⟩ := offDiagonal_derivative (frameConn := frameConn) i j hj.symm
      have hzero := scalarDerivative_eq_zero_of_eventually_const f 1 0 hz v
      exact zero_ne_one (hzero.symm.trans hval)
    obtain ⟨k, hk, hkf⟩ : ∃ k, VectorSmoothAt L.smoothStructure.val f k ∧ f k ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (hp.mono fun k hk => (h k hk).symm)
    have hmul (x : ULift.{u} (O r)) : A (x * k) = A x * A k := rfl
    have hprod : VectorSmoothAt L.smoothStructure.val (fun x => f (x * k)) 1 :=
      VectorSmoothAt.comp (g := fun x => x * k) L.smoothStructure.property.1.1
        (by simpa only [one_mul] using hk) (smooth_rightTranslation H k 1)
    let other (x : ULift.{u} (O r)) := ∑ l ∈ Finset.univ.erase i, A x i l * A k l j
    have hother : VectorSmoothAt L.smoothStructure.val other 1 := by
      unfold other
      have h := VectorSmoothAt.sum (fun l : (Finset.univ.erase i) =>
        vectorSmooth_mul (smooth_offDiagonal_matrix (frameConn := frameConn) i l.val
          (Finset.ne_of_mem_erase l.property).symm)
          (VectorSmoothAt.const _ (A k l.val j) _))
      apply h.congr
      apply Filter.Eventually.of_forall
      intro x
      change (∑ l : (Finset.univ.erase i), A x i l.val * A k l.val j) = _
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach (Finset.univ.erase i) (fun l : Fin r => A x i l * A k l j)
    have hrecover : (fun x => (f (x * k) - other x) * (f k)⁻¹) =
        fun x => A x i i := by
      funext x
      have hspl : f (x * k) = other x + A x i i * f k := by
        change A (x * k) i j = other x + A x i i * A k i j
        rw [hmul, Matrix.mul_apply]
        exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
      rw [hspl, add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ hkf, mul_one]
    change VectorSmoothAt L.smoothStructure.val (fun x => A x i i) 1
    rw [← hrecover]
    exact vectorSmooth_mul ((hprod.prod hother).postcomp (contDiff_fst.sub contDiff_snd))
      (VectorSmoothAt.const _ _ _)
  · exact smooth_offDiagonal_matrix (frameConn := frameConn) i j hij



omit [ConnectedSpace M] in
include frameConn in
private theorem smooth_matrix (hr : 1 < r) :
    ∀ k i j, VectorSmoothAt L.smoothStructure.val (fun l : ULift.{u} (O r) =>
      (l.down : Mat r) i j) k := by
  let A (k : ULift.{u} (O r)) : Mat r := k.down
  intro k i j
  let f (x : ULift.{u} (O r)) := k⁻¹ * x
  have hf : IsSmoothMap L L f := SmoothManifolds.LieBrackets.left_translation_smooth H k⁻¹
  have ha (l : Fin r) :
      VectorSmoothAt L.smoothStructure.val (fun x => A (f x) l j) k :=
    VectorSmoothAt.comp (g := f) L.smoothStructure.property.1.1
      (by simpa only [f, inv_mul_cancel] using smooth_matrix_at_identity (frameConn := frameConn) hr l j)
      (hf k)
  have h := VectorSmoothAt.sum (fun l =>
      vectorSmooth_mul (VectorSmoothAt.const _ (A k i l) _) (ha l))
  apply h.congr
  apply Filter.Eventually.of_forall
  intro x
  change (A k * A (f x)) i j = A x i j
  change A (k * (k⁻¹ * x)) i j = A x i j
  rw [mul_inv_cancel_left]

omit [TopologicalSpace (ULift.{u} (O r))] in
private theorem skew_eq_zero_of_small (hr : r ≤ 1) {a : Mat r} (ha : aᵀ = -a) : a = 0 := by
  have hsub : Subsingleton (Fin r) := not_nontrivial_iff_subsingleton.mp
    (fun h => (by omega : ¬ 2 ≤ r) (Fin.nontrivial_iff_two_le.mp h))
  ext i j
  have hij := hsub.elim i j
  subst j
  have hi := congrArg (fun m : Mat r => m i i) ha
  change a i i = -(a i i) at hi
  change a i i = 0
  linarith

/-- The transported curvature span is an ideal of the immersed holonomy
algebra, including the rank-zero and rank-one orthogonal groups. -/
theorem curvatureIdeal (K : FiberGroup hC X u₀ D) (R : Tensor B) :
    CurvatureIdeal K R := by
  by_cases hr : 1 < r
  · exact curvatureIdeal_of_smooth_matrix K R (smooth_matrix_at_identity (frameConn := frameConn) hr)
  · intro a ha b _
    letI := K.topology
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp ha
    have hskew : aᵀ = -a := by
      rw [← hv]
      exact (LieAlgebra.Orthogonal.mem_so (Fin r) ℝ _).mp
        (frameConn.lieMatrix (groupInclusionDifferential K v)).property
    rw [skew_eq_zero_of_small (le_of_not_gt hr) hskew, zero_mul, mul_zero, sub_self]
    exact Submodule.zero_mem _

theorem curvatureSpan_commutator_mem (K : FiberGroup hC X u₀ D) (R : Tensor B)
    (hle : curvatureSpanInFrame C R u₀ ≤ holonomyLieAlgebra K)
    {a b : Mat r} (ha : a ∈ curvatureSpanInFrame C R u₀)
    (hb : b ∈ curvatureSpanInFrame C R u₀) :
    a * b - b * a ∈ curvatureSpanInFrame C R u₀ :=
  curvatureIdeal K R a (hle ha) b hb

end MatrixDerivative








section SmoothDistribution

open Set
open _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.DistributionData
open _root_.SmoothManifolds.FrameData (VectorSmoothAt)
open _root_.SmoothManifolds.VectorFieldData (SmoothField)
open _root_.SmoothManifolds.ConstantRankBundles
open _root_.Specs.Geo0702.Euler.ExteriorCalculus (cotangentValue formBundleValue)
open scoped ContDiff Topology

private theorem principalOneForm_smooth_evaluation
    {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [TopologicalSpace P] [Group G] {S : SmoothManifold n .euclidean M}
    {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    (D : SmoothPrincipalBundle S L H P) (conn : PrincipalConnection D)
    (Y : SmoothField (cotangentValue D.totalManifold).tangent) (p : P) :
    VectorSmoothAt D.totalManifold.smoothStructure.val (fun q =>
      principalLieCoordinates L (principalOneForm D conn.form q (Y.val q))) p := by
  apply VectorSmoothAt.pi
  intro j
  let frameConnj := conn.form j
  have he := SmoothManifolds.InvariantExteriorFormulaResults.evaluation_smooth
    (cotangentValue D.totalManifold) (formBundleValue D.totalManifold 1)
    frameConnj.val frameConnj.property (fun _ => Y)
  have hs := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (he p)
  apply VectorSmoothAt.congr hs
  apply Filter.Eventually.of_forall
  intro q
  have heval : principalOneForm D conn.form q (Y.val q) =
      Specs.Geo0702.Core.Principal.principalFormEval D conn.form q (fun _ => Y.val q) :=
    Geo0702.principalOneForm_apply D conn.form q (Y.val q)
  exact ((congrArg (fun v => principalLieCoordinates L v j) heval).trans
    (congrFun ((principalLieCoordinates L).apply_symm_apply _) j)).symm

private theorem ker_sup_map_eq_comap
    {V W : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (A : V →ₗ[ℝ] W) (B : W →ₗ[ℝ] V) (hleft : Function.LeftInverse A B)
    (J : Submodule ℝ W) : A.ker ⊔ J.map B = J.comap A := by
  ext w
  change w ∈ A.ker ⊔ J.map B ↔ A w ∈ J
  constructor
  · rintro hw
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
    rw [map_add, hleft, LinearMap.mem_ker.mp hx, zero_add]
    exact hv
  · intro hw
    refine Submodule.mem_sup.mpr ⟨w - B (A w), ?_, B (A w), Submodule.mem_map_of_mem hw,
      sub_add_cancel _ _⟩
    change A (w - B (A w)) = 0
    rw [map_sub, hleft, sub_self]

private theorem exists_linearMap_ker
    {V : Type u} {W : Type v} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (J : Submodule ℝ V) : ∃ f : V →ₗ[ℝ] W, f.ker = J := by
  obtain ⟨J', hJ'⟩ := Submodule.exists_isCompl J
  refine ⟨e.toLinearMap.comp (J'.projection J hJ'.symm), ?_⟩
  rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr e.injective),
    Submodule.ker_projection]

/-- The rank and local smoothness construction for horizontals plus the
fundamental directions of a fixed subspace of the structure algebra. -/
theorem smooth_horizontal_fundamental
    {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [TopologicalSpace P] [Group G] {S : SmoothManifold n .euclidean M}
    {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    (D : SmoothPrincipalBundle S L H P) (conn : PrincipalConnection D)
    (J : Submodule ℝ (PrincipalLieAlgebra L)) (k : ℕ)
    (hrank : ∀ q, Module.finrank ℝ ((horizontalSpace D conn q ⊔
      J.map (principalFundamental D q)) : Submodule ℝ (TangentSpace D.totalManifold q)) = k) :
    ∃ dist : SmoothDistribution (cotangentValue D.totalManifold) k, ∀ q,
      dist.fiber q = horizontalSpace D conn q ⊔ J.map (principalFundamental D q) := by
  classical
  let T := D.totalManifold
  let cot := cotangentValue T
  letI := cot.realization.space.topology
  let B := cot.realization.space.bundle
  obtain ⟨a, ha⟩ := exists_linearMap_ker (V := PrincipalLieAlgebra L) (W := Euclidean d) (principalLieCoordinates L) J
  let A (q : P) := a.comp (principalOneForm D conn.form q)
  have hker (q : P) : (A q).ker = horizontalSpace D conn q ⊔ J.map (principalFundamental D q) := by
    have hleft := oneForm_fundamental_leftInverse D conn q
    have hJ := ker_sup_map_eq_comap (V := TangentSpace T q) (W := PrincipalLieAlgebra L)
      (principalOneForm D conn.form q) (principalFundamental D q) hleft J
    have hv : (A q).ker = J.comap (principalOneForm D conn.form q) :=
      (LinearMap.ker_comp (principalOneForm D conn.form q) a).trans (congrArg (Submodule.comap (principalOneForm D conn.form q)) ha)
    exact hv.trans hJ.symm
  refine ⟨⟨fun q => (A q).ker, ?_⟩, hker⟩
  intro p
  obtain ⟨i, hi⟩ := B.covers p
  let frame := trivializationFrame B i
  obtain ⟨Y, hY⟩ := P202.Geometry.ConnectionForms.local_frame_representative B frame ⟨p, hi⟩
  let col (j : Fin (n + d)) (q : P) := A q ((Y j).val q)
  have hcol (j : Fin (n + d)) (q : P) : VectorSmoothAt T.smoothStructure.val (col j) q := by
    letI := cot.tangent.topology
    let Y' : SmoothField cot.tangent := ⟨(Y j).val, fun x =>
      SmoothManifolds.manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
        ((Y j).property x) (cot.realization.smooth_to_original ⟨x, (Y j).val x⟩)⟩
    have hs := (principalOneForm_smooth_evaluation D conn Y' q).postcomp
      (a.comp (principalLieCoordinates L).symm.toLinearMap).toContinuousLinearMap.contDiff
    apply hs.congr
    apply Filter.Eventually.of_forall
    intro x
    change a ((principalLieCoordinates L).symm
      (principalLieCoordinates L (principalOneForm D conn.form x ((Y j).val x)))) =
      a (principalOneForm D conn.form x ((Y j).val x))
    rw [LinearEquiv.symm_apply_apply]
  let op (q : P) : Euclidean (n + d) →L[ℝ] Euclidean d := ∑ j,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + d) => ℝ) j).smulRight (col j q)
  have hop (q : P) : VectorSmoothAt T.smoothStructure.val op q :=
    VectorSmoothAt.sum (fun j => (hcol j q).postcomp (contDiff_const.smulRight contDiff_id))
  have hiOpen : IsOpen (B.baseSet i) :=
    B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  have hevent : ∀ᶠ q in 𝓝 p, ∃ hqi : q ∈ B.baseSet i, ∀ j,
      (Y j).val q = (B.fiberCoordinates i q hqi).symm (Pi.single j 1) := by
    filter_upwards [hiOpen.mem_nhds hi, Filter.eventually_all.mpr hY] with q hqi hq
    refine ⟨hqi, fun j => ?_⟩
    rw [hq j, SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hqi, ← frame.basis_eq]
    change (B.fiberCoordinates i q hqi).symm ((Pi.basisFun ℝ (Fin (n + d))) j) = _
    rw [Pi.basisFun_apply]
  obtain ⟨O, hOprop, hO, hpO⟩ := mem_nhds_iff.mp hevent
  have hOp (q : P) (hq : q ∈ O) : (op q).toLinearMap =
      (A q).comp (B.fiberCoordinates i q (hOprop hq).choose).symm.toLinearMap := by
    apply (Pi.basisFun ℝ (Fin (n + d))).ext
    intro j
    simp [op, Pi.basisFun_apply, col, (hOprop hq).choose_spec j]
    rfl
  have hkerDim (q : P) (hq : q ∈ O) :
      Module.finrank ℝ (LinearMap.ker (op q).toLinearMap) = k := by
    rw [hOp q hq, LinearMap.ker_comp]
    let e := (B.fiberCoordinates i q (hOprop hq).choose).symm
    have he : ((A q).ker.comap e.toLinearMap).map e.toLinearMap = (A q).ker :=
      Submodule.map_comap_eq_of_surjective e.surjective _
    exact (e.ofSubmodules _ _ he).finrank_eq.trans (by rw [hker, hrank])
  have hkle : k ≤ n+d := by
    have hf := (op p).toLinearMap.finrank_range_add_finrank_ker
    rw [hkerDim p hpO, Module.finrank_pi, Fintype.card_fin] at hf
    omega
  have hOpRank (q : P) (hq : q ∈ O) :
      Module.finrank ℝ (LinearMap.range (op q).toLinearMap) = n + d - k := by
    have hf := (op q).toLinearMap.finrank_range_add_finrank_ker
    rw [hkerDim q hq, Module.finrank_pi, Fintype.card_fin] at hf
    omega
  obtain ⟨U, hU, hpU, hUO, Lc, _, hLc, _, hK, _⟩ :=
    matrix_local_frames T.smoothStructure.val op O hO (fun q _ => hop q) _ hOpRank p hpO
  obtain ⟨b, hb⟩ := localFrame_of_coordinates B i U hU
    (fun q hq => (hOprop (hUO hq)).choose) Lc hLc
  refine ⟨hkle, U, hU, hpU, b, ?_⟩
  intro q v
  rw [hb q, Module.Basis.map_equivFun]
  let e := B.fiberCoordinates i q.val (hOprop (hUO q.property)).choose
  have hz := hK q (e v)
  rw [show (n+d)-(n+d-k) = k by omega] at hz
  change (A q.val) v = 0 ↔
    ∀ j : Fin (n+d), k ≤ j.val → (Lc q).symm (e v) j = 0
  change (op q.val).toLinearMap (e v) = 0 ↔ _ at hz
  rw [hOp q.val (hUO q.property)] at hz
  change (A q.val) (e.symm (e v)) = 0 ↔
    (∀ j : Fin (n+d), k ≤ j.val → (Lc q).symm (e v) j = 0) at hz
  simpa only [LinearEquiv.symm_apply_apply] using hz


/-- Smoothness of the curvature distribution on any of the accessible
principal bundles carrying the vertical-algebra inclusion. -/
theorem curvatureSubbundle {K : FiberGroup hC X u₀ D}
    (Q : LeafPrincipal hC X u₀ D K) (R : Tensor B)
    (hle : curvatureSpanInFrame C R u₀ ≤ holonomyLieAlgebra K) :
    letI := F.topology
    letI := D.topology
    letI := K.topology
    ∃ (hj : IsSmoothMap Q.bundle.totalManifold F.bundle.totalManifold Subtype.val)
      (conn : PrincipalConnection Q.bundle),
      (∀ q, (horizontalSpace Q.bundle conn q).map
        (differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q) =
          horizontalSpace F.bundle frameConn.connection q.val) ∧
      ∃ dist : SmoothDistribution (cotangentValue Q.bundle.totalManifold)
          (n + Module.finrank ℝ (curvatureSpanInFrame C R u₀)), ∀ q,
        dist.fiber q = horizontalSpace Q.bundle conn q ⊔
          (curvatureParameters K R).map (principalFundamental Q.bundle q) := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  obtain ⟨hj, conn, hconn⟩ := Q.horizontal
  exact ⟨hj, conn, hconn,
    smooth_horizontal_fundamental Q.bundle conn (curvatureParameters K R) _
      (horizontal_curvature_finrank Q R hle conn)⟩


/-- A cover by local frames with closed brackets suffices for the intrinsic
involutivity condition, which tests arbitrary smooth local sections. -/
theorem involutive_of_local_frames
    {m : ℕ} {P : Type u} [TopologicalSpace P] {T : SmoothManifold m .euclidean P}
    {cot : CotangentBundle T} {k : ℕ} (dist : SmoothDistribution cot k)
    (hframes : ∀ p : P, ∃ U : Set P, ∃ hU : IsOpen U, ∃ fr : DistributionFrame dist U hU,
      p ∈ U ∧ FrameBracketClosed fr) :
    IsInvolutive dist := by
  intro U hU X Y Z hX hY hZ hDX hDY p hp
  obtain ⟨V, hV, fr, hpV, hfr⟩ := hframes p
  have hInv := (Geo06.DistributionInvolutivity.frame_test dist V hV fr).mpr hfr
  have hZ' : HasLocalBracket cot.tangent (U ∩ V) X Y Z :=
    ⟨fun e he p hp heP => hZ.1 e he p hp.1 heP,
      fun e he p hp heP => hZ.2 e he p hp.1 heP⟩
  exact hInv (U ∩ V) (hU.inter hV) inter_subset_right X Y Z
    (fun q hq => hX q hq.1) (fun q hq => hY q hq.1) hZ'
    (fun q hq => hDX q hq.1) (fun q hq => hDY q hq.1) p ⟨hp, hpV⟩


private theorem involutive_of_full_fundamental_space
    {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [TopologicalSpace P] [Group G] {S : SmoothManifold n .euclidean M}
    {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    (D : SmoothPrincipalBundle S L H P) (conn : PrincipalConnection D)
    {cot : CotangentBundle D.totalManifold} {k : ℕ}
    (dist : SmoothDistribution cot k) (J : Submodule ℝ (PrincipalLieAlgebra L))
    (hJ : J = ⊤) (hdist : ∀ q, dist.fiber q = horizontalSpace D conn q ⊔
      J.map (principalFundamental D q)) :
    IsInvolutive dist := by
  have htop (q : P) : dist.fiber q = ⊤ := by
    have heq := ker_sup_map_eq_comap (V := TangentSpace D.totalManifold q)
      (W := PrincipalLieAlgebra L) (principalOneForm D conn.form q)
      (principalFundamental D q) (oneForm_fundamental_leftInverse D conn q) J
    refine (hdist q).trans (heq.trans ?_)
    rw [hJ, Submodule.comap_top]
  intro U _ _ _ Z _ _ _ _ _ q _
  change Z q ∈ dist.fiber q
  rw [htop q]
  exact Submodule.mem_top

/-- For a bundle of rank zero or one the curvature distribution includes
the full identity tangent space of the structure group and is involutive. -/
theorem hasCurvatureDistribution_of_small_rank {K : FiberGroup hC X u₀ D}
    (Q : LeafPrincipal hC X u₀ D K) (R : Tensor B)
    (hle : curvatureSpanInFrame C R u₀ ≤ holonomyLieAlgebra K) (hr : r ≤ 1) :
    HasCurvatureDistribution Q R := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  obtain ⟨hj, conn, hconn, dist, hdist⟩ := curvatureSubbundle Q R hle
  have hJ : curvatureParameters K R = ⊤ := by
    apply top_unique
    intro v _
    change (frameConn.lieMatrix (groupInclusionDifferential K v) : Mat r) ∈
      curvatureSpanInFrame C R u₀
    rw [skew_eq_zero_of_small hr ((LieAlgebra.Orthogonal.mem_so (Fin r) ℝ _).mp
      (frameConn.lieMatrix (groupInclusionDifferential K v)).property)]
    exact Submodule.zero_mem _
  refine ⟨hj, conn, hconn, cotangentValue Q.bundle.totalManifold, dist, hdist, ?_⟩
  exact involutive_of_full_fundamental_space Q.bundle conn dist (curvatureParameters K R) hJ hdist

end SmoothDistribution

open private castTangent from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

private theorem castTangent_apply_eq
    {n : ℕ} {A : Type u} [TopologicalSpace A] {S : SmoothManifold n .euclidean A}
    {x y : A} (e : x = y) (v : TangentSpace S x) :
    castTangent (T := S) e v = (e ▸ v : TangentSpace S y) := by
  cases e
  rfl

private theorem differential_comp_of_eq
    {l m n : ℕ} {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {R : SmoothManifold l .euclidean A} {S : SmoothManifold m .euclidean B}
    {T : SmoothManifold n .euclidean C}
    (f : A → B) (g : B → C) (h : A → C)
    (hf : IsSmoothMap R S f) (hg : IsSmoothMap S T g) (hh : IsSmoothMap R T h)
    (he : h = g ∘ f) (p : A) (v : TangentSpace R p) :
    castTangent (T := T) (congrFun he p) (differential R T h hh p v) =
      differential S T g hg (f p) (differential R S f hf p v) := by
  subst h
  exact LinearMap.congr_fun ((SmoothManifolds.differential_exists R T (g ∘ f) hh p).unique
    (SmoothManifolds.differential_spec R T _ hh p)
    (SmoothManifolds.differential_comp R S T f g hf hg p _ _
      (SmoothManifolds.differential_spec R S f hf p)
      (SmoothManifolds.differential_spec S T g hg (f p)))) v

/-- The inclusion of the accessible principal bundle carries the intrinsic
horizontal lift to the ambient one. -/
theorem horizontalLift_inclusion {K : FiberGroup hC X u₀ D}
    (Q : LeafPrincipal hC X u₀ D K) :
    letI := F.topology
    letI := D.topology
    letI := K.topology
    ∀ (hj : IsSmoothMap Q.bundle.totalManifold F.bundle.totalManifold Subtype.val)
      (conn : PrincipalConnection Q.bundle),
      (∀ q, (horizontalSpace Q.bundle conn q).map
        (differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q) =
          horizontalSpace F.bundle frameConn.connection q.val) →
      ∀ (q : OrbitPoints X u₀) (x : TangentSpace S (Q.bundle.proj q)),
        differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q
          ((principalHorizontalEquiv Q.bundle conn q).symm x).val =
        (frameConn.horizontalLift q.val (Q.projection q ▸ x)).val := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  intro hj conn hconn q x
  let v := (principalHorizontalEquiv Q.bundle conn q).symm x
  let w := differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q v.val
  have hw : w ∈ horizontalSpace F.bundle frameConn.connection q.val :=
    (hconn q) ▸ Submodule.mem_map_of_mem v.property
  have hπ : Q.bundle.proj = F.bundle.proj ∘ Subtype.val := funext Q.projection
  have hd := differential_comp_of_eq Subtype.val F.bundle.proj Q.bundle.proj
    hj F.bundle.smooth_proj Q.bundle.smooth_proj hπ q v.val
  have hv : differential Q.bundle.totalManifold S Q.bundle.proj Q.bundle.smooth_proj q v.val = x :=
    (principalHorizontalEquiv Q.bundle conn q).apply_symm_apply x
  rw [hv] at hd
  let e := frameConn.horizontalLift q.val
  have hew : e.symm ⟨w, hw⟩ = projectionDifferential F q.val w := by
    have hp := frameConn.horizontalLift_projects q.val (e.symm ⟨w, hw⟩)
    change projectionDifferential F q.val (e (e.symm ⟨w, hw⟩)).val = _ at hp
    rw [LinearEquiv.apply_symm_apply] at hp
    exact hp.symm
  have htrans : castTangent (T := S) (congrFun hπ q) x =
      (Q.projection q ▸ x : TangentSpace S (F.bundle.proj q.val)) :=
    castTangent_apply_eq (Q.projection q) x
  have h : e.symm ⟨w, hw⟩ = (Q.projection q ▸ x) := hew.trans (hd.symm.trans htrans)
  exact congrArg Subtype.val (e.symm.injective (h.trans (e.symm_apply_apply _).symm))


open private smooth_orbit castTangent from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

private theorem differential_cast_value
    {m n : ℕ} {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {S : SmoothManifold m .euclidean A} {T : SmoothManifold n .euclidean B}
    {f : A → B} (hf : IsSmoothMap S T f)
    {x y : A} (e : x = y) (v : TangentSpace S x) :
    differential S T f hf y (castTangent (T := S) e v) =
      castTangent (T := T) (congrArg f e) (differential S T f hf x v) := by
  cases e
  rfl

private theorem castTangent_comp_apply
    {n : ℕ} {kind : _root_.SmoothManifolds.ModelKind} {A : Type u} [TopologicalSpace A]
    {S : SmoothManifold n kind A}
    {x y z : A} (e : x = y) (f : y = z) (v : TangentSpace S x) :
    castTangent (T := S) f (castTangent (T := S) e v) =
      castTangent (T := S) (e.trans f) v := by
  cases e
  cases f
  rfl

/-- Differentiating compatible right actions sends fundamental vectors on the
accessible bundle to the corresponding ambient fundamental vectors. -/
theorem fundamental_inclusion {K : FiberGroup hC X u₀ D}
    (Q : LeafPrincipal hC X u₀ D K) :
    letI := F.topology
    letI := D.topology
    letI := K.topology
    ∀ (hj : IsSmoothMap Q.bundle.totalManifold F.bundle.totalManifold Subtype.val)
      (q : OrbitPoints X u₀) (a : PrincipalLieAlgebra K.manifold),
      differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q
        (principalFundamental Q.bundle q a) =
      principalFundamental F.bundle q.val (groupInclusionDifferential K a) := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  intro hj q a
  let s := fun g => Q.bundle.action.act q g
  let t := fun g => F.bundle.action.act q.val g
  let j : OrbitPoints X u₀ → {_p : FrameTotal g // True} := Subtype.val
  let i : K.subgroup → ULift.{u} (O r) := Subtype.val
  have hq : j ∘ s = t ∘ i := funext (Q.action q)
  let hs := smooth_orbit Q.bundle q
  let ht := smooth_orbit F.bundle q.val
  let hsmooth := SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞)
    _ _ _ Q.bundle.totalManifold.smoothStructure.property.1.1 s j hs hj
  have hsEq := differential_comp_of_eq s j (j ∘ s) hs hj hsmooth rfl 1 a
  have htEq := differential_comp_of_eq i t (j ∘ s) K.immersion.1 ht hsmooth hq 1 a
  have hcast : j (s 1) = q.val := congrArg j (Q.bundle.action.act_one q)
  let b := differential K.manifold Q.bundle.totalManifold s hs 1 a
  let c := differential K.manifold F.bundle.totalManifold (j ∘ s) hsmooth 1 a
  have hsC : c = differential Q.bundle.totalManifold F.bundle.totalManifold j hj (s 1) b := hsEq
  have htC : castTangent (T := F.bundle.totalManifold) (congrFun hq 1) c =
      differential L F.bundle.totalManifold t ht 1 (groupInclusionDifferential K a) := htEq
  change differential Q.bundle.totalManifold F.bundle.totalManifold j hj q
      (castTangent (T := Q.bundle.totalManifold) (Q.bundle.action.act_one q) b) =
    castTangent (T := F.bundle.totalManifold) (F.bundle.action.act_one q.val)
      (differential L F.bundle.totalManifold t ht 1 (groupInclusionDifferential K a))
  rw [differential_cast_value, ← hsC, ← htC]
  exact (castTangent_comp_apply (S := F.bundle.totalManifold) (congrFun hq 1)
    (F.bundle.action.act_one q.val) c).symm


private theorem linearMap_eq_comp_of_ker
    {A B C : Type u} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] (p : A →ₗ[ℝ] B) (s : B →ₗ[ℝ] A)
    (f : A →ₗ[ℝ] C) (g : B →ₗ[ℝ] C) (hp : Function.LeftInverse p s)
    (hker : p.ker ≤ f.ker) (hs : ∀ v, f (s v) = g v) :
    f = g.comp p := by
  apply LinearMap.ext
  intro v
  have hd : v - s (p v) ∈ p.ker := by
    change p (v - s (p v)) = 0
    rw [map_sub, hp, sub_self]
  have hz : f (v - s (p v)) = 0 := hker hd
  rw [map_sub, hs] at hz
  exact sub_eq_zero.mp hz

/-- The connection form on the leaf agrees with the restriction of the ambient
connection form after inserting the immersed Lie algebra. -/
theorem connectionForm_inclusion {K : FiberGroup hC X u₀ D}
    (Q : LeafPrincipal hC X u₀ D K) :
    letI := F.topology
    letI := D.topology
    letI := K.topology
    ∀ (hj : IsSmoothMap Q.bundle.totalManifold F.bundle.totalManifold Subtype.val)
      (conn : PrincipalConnection Q.bundle),
      (∀ q, (horizontalSpace Q.bundle conn q).map
        (differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q) =
          horizontalSpace F.bundle frameConn.connection q.val) →
      ∀ q, (principalOneForm F.bundle frameConn.connection.form q.val).comp
        (differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q) =
          (groupInclusionDifferential K).comp (principalOneForm Q.bundle conn.form q) := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  intro hj conn hconn q
  let dι := differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q
  let A := principalOneForm F.bundle frameConn.connection.form q.val
  refine linearMap_eq_comp_of_ker
    (A := TangentSpace Q.bundle.totalManifold q)
    (B := PrincipalLieAlgebra K.manifold) (C := PrincipalLieAlgebra L)
    (principalOneForm Q.bundle conn.form q) (principalFundamental Q.bundle q)
    (A.comp dι) (groupInclusionDifferential K) (oneForm_fundamental_leftInverse Q.bundle conn q) ?_ ?_
  · intro v hv
    change dι v ∈ horizontalSpace F.bundle frameConn.connection q.val
    exact (hconn q) ▸ Submodule.mem_map_of_mem hv
  · intro v
    change A (dι (principalFundamental Q.bundle q v)) = _
    rw [show _ = principalFundamental F.bundle q.val (groupInclusionDifferential K v)
      from fundamental_inclusion Q hj q v]
    exact oneForm_fundamental_leftInverse F.bundle frameConn.connection q.val _

end ArbitraryTopology

section HorizontalCurvature

open Set
open _root_.SmoothManifolds.PathIntegrationData
open P202.TorsionMetricData (bracket)
open Specs.Geo0702.Core.BundleCurvature (Represents)
open Specs.Geo0702.Core.TransportData (fiberCastValue basedTransportValue)
open Specs.Geo0702.Holonomy.CurvatureSpan (generatorsValue spanValue)
open Specs.Geo0702.Holonomy.FrameCurvature (curvatureMatrix)
open Geo0702.Holonomy.HorizontalPaths (horizontalFrame_transport_on_own_subdivision)
open private projectionPath_smooth basedTransport_of_frameTrace frame_cast_congr fiberCastValue_eq_cast form_fiberCastValue
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Accessible
open private fiberEquiv fiberEquiv_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B}
  {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L}
  {F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
    g (fun _ => True) L H}
  {frameConn : FrameConnection F C}

/-- At every accessible frame the horizontal curvature takes values in the
original transported curvature span, with the same matrix coordinates. -/
theorem horizontalCurvature_mem_span (R : Tensor B) (hR : Represents C R)
    (X : CoordinateLiftFamily F frameConn) (u₀ : {_p : FrameTotal g // True})
    (hr : 1 < r) :
    letI := F.topology
    ∀ (q : OrbitPoints X u₀) (x y : TangentSpace S (F.bundle.proj q.val)),
      curvatureMatrix frameConn q.val (frameConn.horizontalLift q.val x).val
        (frameConn.horizontalLift q.val y).val ∈ curvatureSpanInFrame C R u₀ := by
  letI := F.topology
  intro q x y
  have hA := smooth_matrix (frameConn := frameConn) hr
  have hqOrbit : q.val ∈ @Specs.Geo0702.Holonomy.OrbitData.orbit _ _ F.topology _ _ X.field u₀ :=
    q.property
  obtain ⟨a, b, hab, d, c, hc, hs, ht⟩ :=
    Geo0702.Holonomy.Accessible.horizontal_reachable_of_mem_orbit
      (F := F) (ω := frameConn) X u₀ q.val hqOrbit
  let p := F.bundle.proj q.val
  let hq : q.val.val.1 = p := (F.projection q.val).symm
  let t₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  let t₁ : Icc a b := ⟨b, right_mem_Icc.mpr hab⟩
  let γ₀ : PiecewiseSmoothPath S a b :=
    ⟨hab, fun t => (c t).val.1, projectionPath_smooth hab d c hc⟩
  let γ : Geo0702.BasedPath S a b u₀.val.1 p :=
    ⟨γ₀, congrArg (fun w => w.val.1) hs, (congrArg (fun w => w.val.1) ht).trans hq⟩
  have hcurve (t : Icc a b) : (c t).val.1 = γ₀ t := rfl
  have hcval := basedTransport_of_frameTrace γ c hcurve
    (horizontalFrame_transport_on_own_subdivision F hA frameConn γ₀ d c hcurve hc t₀ t₁)
  let e := u₀.val.2.val
  let e' := q.val.val.2.val.trans (fiberEquiv hq)
  let P := e.symm.trans e'
  have hP (z : E u₀.val.1) : P z = basedTransportValue C γ z := by
    have hz := (congrArg (basedTransportValue C γ)
      (frame_cast_congr hs ((hcurve t₀).trans γ.property.1) rfl (e.symm z))).symm.trans
      ((hcval (e.symm z)).trans (frame_cast_congr ht ((hcurve t₁).trans γ.property.2) hq (e.symm z)))
    change basedTransportValue C γ (e (e.symm z)) =
      fiberCastValue hq (q.val.val.2.val (e.symm z)) at hz
    rw [LinearEquiv.apply_symm_apply] at hz
    change fiberEquiv hq (q.val.val.2.val (e.symm z)) = _
    exact (fiberEquiv_apply hq _).trans hz.symm
  let V := R.val p x y
  let W := P.symm.arrowCongr P.symm V
  have hW : W ∈ spanValue C R u₀.val.1 :=
    Submodule.subset_span (show W ∈ generatorsValue C R u₀.val.1 from
      ⟨p, a, b, γ, x, y, P, hP, rfl⟩)
  let β := Pi.basisFun ℝ (Fin r)
  let m := LinearMap.toMatrix β β ((e.symm.arrowCongr e.symm) W)
  have hm : m ∈ curvatureSpanInFrame C R u₀ :=
    Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hW)
  have hform (s t : Euclidean r) : g.form p (e' s) (e' t) = dotProduct s t := by
    change g.form p (fiberEquiv hq (q.val.val.2.val s)) (fiberEquiv hq (q.val.val.2.val t)) = _
    rw [fiberEquiv_apply, fiberEquiv_apply]
    exact (form_fiberCastValue g hq _ _).trans (q.val.val.2.property s t)
  have hcol (j : Fin r) : frameColumn F q.val j = e' (Pi.single j 1) := by
    change _ = fiberEquiv hq (q.val.val.2.val (Pi.single j 1))
    exact ((fiberEquiv_apply hq _).trans (fiberCastValue_eq_cast hq _)).symm
  have he' (z : Euclidean r) : P (e z) = e' z := by simp [P]
  have hback (z : E p) : e.symm (P.symm z) = e'.symm z := by
    apply e'.injective
    exact (he' (e.symm (P.symm z))).symm.trans
      ((congrArg P (e.apply_symm_apply (P.symm z))).trans
        ((P.apply_symm_apply z).trans (e'.apply_symm_apply z).symm))
  have hmatrix : curvatureMatrix frameConn q.val (frameConn.horizontalLift q.val x).val
      (frameConn.horizontalLift q.val y).val = m := by
    ext i j
    rw [(Geo0702.Holonomy.FrameCurvature.comparison frameConn R hA hR).1, hcol, hcol]
    have heval : V (e' (Pi.single j 1)) = e' (e'.symm (V (e' (Pi.single j 1)))) :=
      (e'.apply_symm_apply _).symm
    rw [show R.val p x y = V from rfl, heval, hform]
    change _ = (((e.symm.arrowCongr e.symm) W) (Pi.single j 1)) i
    rw [LinearEquiv.arrowCongr_apply, LinearEquiv.arrowCongr_apply,
      LinearEquiv.symm_symm, LinearEquiv.symm_symm, he', hback, dotProduct_single, mul_one]
  rw [hmatrix]
  exact hm


open private curvature_horizontal_bracket liftField from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameCurvature

/-- For horizontal lifts of global base fields, the matrix of the vertical
bracket coefficient at an accessible frame lies in the transported span. -/
theorem horizontalBracket_curvature_mem (R : Tensor B) (hR : Represents C R)
    (X : CoordinateLiftFamily F frameConn) (u₀ : {_p : FrameTotal g // True})
    (hr : 1 < r) :
    letI := F.topology
    ∀ (q : OrbitPoints X u₀) (U V : Field S),
      (frameConn.lieMatrix (principalOneForm F.bundle frameConn.connection.form q.val
        ((bracket (liftField frameConn U) (liftField frameConn V)).val q.val)) : Mat r) ∈
        curvatureSpanInFrame C R u₀ := by
  letI := F.topology
  intro q U V
  let a := principalOneForm F.bundle frameConn.connection.form q.val
    ((bracket (liftField frameConn U) (liftField frameConn V)).val q.val)
  have hcurv := curvature_horizontal_bracket F.bundle frameConn.connection
    (liftField frameConn U) (liftField frameConn V)
    (fun p => (frameConn.horizontalLift p (U.val (F.bundle.proj p))).property)
    (fun p => (frameConn.horizontalLift p (V.val (F.bundle.proj p))).property) q.val
  have hmem := horizontalCurvature_mem_span R hR X u₀ hr q
    (U.val (F.bundle.proj q.val)) (V.val (F.bundle.proj q.val))
  change (frameConn.lieMatrix (principalFormEval F.bundle
    (principalCurvature F.bundle frameConn.connection) q.val
    ![(liftField frameConn U).val q.val, (liftField frameConn V).val q.val]) : Mat r) ∈
      curvatureSpanInFrame C R u₀ at hmem
  change _ = -a at hcurv
  let J := (LieAlgebra.Orthogonal.so (Fin r) ℝ).toSubmodule.subtype.comp
    frameConn.lieMatrix.toLinearMap
  change J _ ∈ curvatureSpanInFrame C R u₀ at hmem
  rw [hcurv] at hmem
  have hneg : J (-a) = -(J a) := J.map_neg a
  exact (curvatureSpanInFrame C R u₀).neg_mem_iff.mp (hneg ▸ hmem)


open _root_.SmoothManifolds.BundleOperationsData
open _root_.SmoothManifolds.VectorFieldData (SmoothField)
open _root_.SmoothManifolds.FrameData (VectorSmoothAt)
open _root_.Specs.Geo0702.Euler.ExteriorCalculus (cotangentValue)
open scoped ContDiff Topology

private def principalHorizontalField
    {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [TopologicalSpace P] [Group G] {S : SmoothManifold n .euclidean M}
    {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    (D : SmoothPrincipalBundle S L H P) (conn : PrincipalConnection D) (U : Field S) :
    Field D.totalManifold := by
  let T := D.totalManifold
  let cot := cotangentValue T
  let BT := P202.MetricData.tangentStructure T
  have he (Y : Field T) (p : P) :
      VectorSmoothAt T.smoothStructure.val
        (fun q => principalLieCoordinates L (principalOneForm D conn.form q (Y.val q))) p := by
    let Y' : SmoothField cot.tangent := ⟨Y.val, fun x =>
      @SmoothManifolds.manifoldContDiffAt_comp _ _ _ _ _ _ P
        (_root_.SmoothManifolds.TangentBundleData.TotalSpace T)
        (_root_.SmoothManifolds.TangentBundleData.TotalSpace T)
        _ BT.topology cot.tangent.topology _ _ _ _
        BT.manifold.smoothStructure.property.1.1 _ _ x
        ((originalField T Y).smooth x)
        (SmoothManifolds.TangentBundle.identity_smooth T BT cot.tangent ⟨x, Y.val x⟩)⟩
    exact principalOneForm_smooth_evaluation D conn Y' p
  let V : Set M := Set.univ
  let hV : IsOpen V := isOpen_univ
  let U' := restrictGlobalSection U V hV
  let v (q : P) := ((principalHorizontalEquiv D conn q).symm (U.val (D.proj q))).val
  refine ⟨v, ?_⟩
  have h := (SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞)
    T.smoothStructure.val (tangentBundle T).totalManifold.smoothStructure.val
    (fun q => (⟨q, v q⟩ : TotalSpace (Euclidean (n + d)) (TangentSpace T)))
    (D.proj ⁻¹' V) (hV.preimage D.continuous_proj)).mpr
    (principalHorizontalLift_smooth D conn he U')
  exact fun q => h q (Set.mem_univ _)

open private formField from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameCurvature
open private principalTangentEquiv from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalHorizontalLift

/-- The fundamental field with a fixed identity tangent is smooth. Locally
its coordinates are obtained by solving the smooth linear system
`dπ(v) = 0, A(v) = a`. -/
private def principalFundamentalField
    {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [TopologicalSpace P] [Group G] {S : SmoothManifold n .euclidean M}
    {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    (D : SmoothPrincipalBundle S L H P) (conn : PrincipalConnection D)
    (a : PrincipalLieAlgebra L) : Field D.totalManifold := by
  classical
  let T := D.totalManifold
  let BT := tangentBundle T
  let BS := tangentBundle S
  let cot := cotangentValue T
  let W := Euclidean n × Euclidean d
  refine ⟨fun p => principalFundamental D p a, ?_⟩
  intro p
  obtain ⟨i, hi⟩ := BT.covers p
  obtain ⟨j, hj⟩ := BS.covers (D.proj p)
  let b := SmoothManifolds.ConstantRankBundles.trivializationFrame BT i
  obtain ⟨Y, hY⟩ := P202.Geometry.ConnectionForms.local_frame_representative BT b ⟨p, hi⟩
  let proj (q : P) := differential T S D.proj D.smooth_proj q
  let form (q : P) := principalOneForm D conn.form q
  let f (k : Fin (n+d)) (q : P) : TotalSpace (Euclidean n) (TangentSpace S) :=
    ⟨D.proj q, proj q ((Y k).val q)⟩
  let col (k : Fin (n+d)) (q : P) : W :=
    (((BS.trivialization j) (f k q)).2, principalLieCoordinates L (form q ((Y k).val q)))
  let A (q : P) : Euclidean (n+d) →L[ℝ] W :=
    ∑ k, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+d) => ℝ) k).smulRight (col k q)
  have hcol (k : Fin (n+d)) : VectorSmoothAt T.smoothStructure.val (col k) p := by
    have hf : ManifoldSmoothAt T.smoothStructure.val BS.totalManifold.smoothStructure.val (f k) p :=
      SmoothManifolds.manifoldContDiffAt_comp
        (P202.MetricData.tangentStructure S).manifold.smoothStructure.property.1.1
        (P202.Geometry.PullbackConnections.differential_field_smooth D.proj D.smooth_proj (Y k) p)
        ((P202.MetricData.tangentRealization S).smooth_from_original ⟨D.proj p, proj p ((Y k).val p)⟩)
    let Y' := formField cot (Y k)
    exact (VectorSmoothAt.comp BS.totalManifold.smoothStructure.property.1.1
      (SmoothManifolds.Frames.trivializationCoordinates_smoothAt BS j (f k p) hj) hf).prod
      (principalOneForm_smooth_evaluation D conn Y' p)
  have hA : VectorSmoothAt T.smoothStructure.val A p :=
    VectorSmoothAt.sum fun k => (hcol k).postcomp (contDiff_const.smulRight contDiff_id)
  let e (q : P) (hqi : q ∈ BT.baseSet i) (hqj : D.proj q ∈ BS.baseSet j) :
      Euclidean (n+d) ≃ₗ[ℝ] W :=
    ((BT.fiberCoordinates i q hqi).symm.trans (principalTangentEquiv D conn q)).trans
      ((BS.fiberCoordinates j (D.proj q) hqj).prodCongr (principalLieCoordinates L))
  have hEq : ∀ᶠ q in 𝓝 p, ∀ (hqi : q ∈ BT.baseSet i) (hqj : D.proj q ∈ BS.baseSet j),
      A q = (e q hqi hqj).toContinuousLinearEquiv.toContinuousLinearMap := by
    filter_upwards [Filter.eventually_all.mpr hY] with q hq hqi hqj
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℝ (Fin (n+d))).ext
    intro k
    have hk := hq k
    rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hqi, ← b.basis_eq] at hk
    change (Y k).val q = (BT.fiberCoordinates i q hqi).symm ((Pi.basisFun ℝ (Fin (n+d))) k) at hk
    rw [Pi.basisFun_apply] at hk
    simp only [Pi.basisFun_apply, A, ContinuousLinearMap.coe_coe, sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, col]
    change (((BS.trivialization j) (f k q)).2, principalLieCoordinates L (form q ((Y k).val q))) =
      e q hqi hqj (Pi.single k 1)
    rw [show ((BS.trivialization j) (f k q)).2 =
      BS.fiberCoordinates j (D.proj q) hqj (proj q ((Y k).val q)) from
        (BS.fiberCoordinates_apply j _ hqj _).symm, hk]
    rfl
  have hInv : (A p).IsInvertible := by
    rw [hEq.self_of_nhds hi hj]
    exact ContinuousLinearMap.isInvertible_equiv
  have hiO : IsOpen (BT.baseSet i) :=
    BT.trivialization_baseSet i ▸ (BT.trivialization i).open_baseSet
  have hjO : IsOpen (BS.baseSet j) :=
    BS.trivialization_baseSet j ▸ (BS.trivialization j).open_baseSet
  apply SmoothManifolds.SectionExtension.smoothAt_of_coordinates BT i hi
  apply ((hA.inverse hInv).clm_apply (VectorSmoothAt.const _
    ((0 : Euclidean n), principalLieCoordinates L a) p)).congr
  filter_upwards [hiO.mem_nhds hi, D.continuous_proj.continuousAt.preimage_mem_nhds (hjO.mem_nhds hj), hEq]
    with q hqi hqj hq
  rw [hq hqi hqj, ContinuousLinearMap.inverse_equiv]
  apply (e q hqi hqj).injective
  change (e q hqi hqj) ((e q hqi hqj).symm (0, principalLieCoordinates L a)) =
    (e q hqi hqj) (((BT.trivialization i) ⟨q, principalFundamental D q a⟩).2)
  rw [LinearEquiv.apply_symm_apply, ← BT.fiberCoordinates_apply i q hqi]
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  change (_, _) = (BS.fiberCoordinates j (D.proj q) hqj (proj q (principalFundamental D q a)),
    principalLieCoordinates L (form q (principalFundamental D q a)))
  rw [principalFundamental_differential_zero D, oneForm_fundamental_leftInverse D conn q a, map_zero]

variable [ConnectedSpace M]

/-- The vertical coefficient of the bracket of two projectable horizontal
fields on the leaf belongs to the transported curvature subspace. -/
theorem leaf_horizontalBracket_mem (R : Tensor B) (hR : Represents C R)
    (hr : 1 < r)
    {hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form}
    {X : CoordinateLiftFamily F frameConn} {u₀ : {_p : FrameTotal g // True}}
    {D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ {_p : FrameTotal g // True}
      F.topology _ _ X.field u₀} {K : FiberGroup hC X u₀ D}
    (Q : LeafPrincipal hC X u₀ D K) :
    letI := F.topology
    letI := D.topology
    letI := K.topology
    ∀ (hj : IsSmoothMap Q.bundle.totalManifold F.bundle.totalManifold Subtype.val)
      (conn : PrincipalConnection Q.bundle),
      (∀ q, (horizontalSpace Q.bundle conn q).map
        (differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q) =
          horizontalSpace F.bundle frameConn.connection q.val) →
      ∀ (U V : Field S) q,
        (bracket (principalHorizontalField Q.bundle conn U)
          (principalHorizontalField Q.bundle conn V)).val q ∈ horizontalSpace Q.bundle conn q ⊔
          (curvatureParameters K R).map (principalFundamental Q.bundle q) := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  intro hj conn hconn U V q
  let dι := differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj
  let Uq := principalHorizontalField Q.bundle conn U
  let Vq := principalHorizontalField Q.bundle conn V
  let Up := liftField frameConn U
  let Vp := liftField frameConn V
  have hlift (Z : Field S) (p : OrbitPoints X u₀) :
      dι p ((principalHorizontalField Q.bundle conn Z).val p) = (liftField frameConn Z).val p.val := by
    have he := horizontalLift_inclusion Q hj conn hconn p (Z.val (Q.bundle.proj p))
    have hz {x y : M} (h : x = y) : (h ▸ Z.val x : TangentSpace S y) = Z.val y := by
      cases h
      rfl
    rw [hz] at he
    exact he
  have hbr := P202.Geometry.LeviCivita.bracket_related_at Subtype.val hj dι
    (fun p => SmoothManifolds.differential_spec _ _ _ hj p) Uq Vq Up Vp q
    (Filter.Eventually.of_forall (hlift U)) (Filter.Eventually.of_forall (hlift V))
  let J := curvatureParameters K R
  have hleft := oneForm_fundamental_leftInverse Q.bundle conn q
  have hJ := ker_sup_map_eq_comap (V := TangentSpace Q.bundle.totalManifold q)
    (W := PrincipalLieAlgebra K.manifold) (principalOneForm Q.bundle conn.form q)
    (principalFundamental Q.bundle q) hleft J
  change (bracket Uq Vq).val q ∈
    (principalOneForm Q.bundle conn.form q).ker ⊔ J.map (principalFundamental Q.bundle q)
  rw [hJ]
  let c := principalOneForm Q.bundle conn.form q ((bracket Uq Vq).val q)
  change (frameConn.lieMatrix (groupInclusionDifferential K c) : Mat r) ∈ curvatureSpanInFrame C R u₀
  have hA := LinearMap.congr_fun (connectionForm_inclusion Q hj conn hconn q) ((bracket Uq Vq).val q)
  change principalOneForm F.bundle frameConn.connection.form q.val (dι q ((bracket Uq Vq).val q)) =
    groupInclusionDifferential K c at hA
  rw [← hA, hbr]
  exact horizontalBracket_curvature_mem R hR X u₀ hr q U V

open private derivative_comp scalarBracket matrixDerivative matrixDerivative_mul
  connectionEvaluation_smooth from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameCurvature
open private chartFrame_orthonormal from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameConnectionForm
open Specs.Geo0702.Holonomy.FrameConnectionForm (exists_chartFrame)
open _root_.SmoothManifolds.FrameData (totalize totalize_of_mem)
open P202.Geometry.ScalarCalculus (scalarGerm_val scalarDerivative_congr vectorSmooth_mul)
open P202.Geometry.LeviCivita (bracket_related_at)

private theorem matrixDerivative_sub
    {m r : ℕ} {P : Type u} [TopologicalSpace P] {T : SmoothManifold m .euclidean P}
    (f g : P → Mat r) (p : P)
    (hf : ∀ i j, VectorSmoothAt T.smoothStructure.val (fun q => f q i j) p)
    (hg : ∀ i j, VectorSmoothAt T.smoothStructure.val (fun q => g q i j) p)
    (v : TangentSpace T p) :
    matrixDerivative (fun q => f q - g q) p v =
      matrixDerivative f p v - matrixDerivative g p v := by
  ext i j
  change v.val (scalarGerm T (fun q => f q i j - g q i j) p) =
    v.val (scalarGerm T (fun q => f q i j) p) - v.val (scalarGerm T (fun q => g q i j) p)
  rw [← map_sub]
  congr 1
  apply Subtype.ext
  change (scalarGerm T (fun q => f q i j - g q i j) p).val =
    (scalarGerm T (fun q => f q i j) p).val - (scalarGerm T (fun q => g q i j) p).val
  rw [scalarGerm_val (((hf i j).prod (hg i j)).postcomp (contDiff_fst.sub contDiff_snd)), scalarGerm_val (hf i j), scalarGerm_val (hg i j)]
  rfl

private theorem matrixDerivative_const
    {m r : ℕ} {P : Type u} [TopologicalSpace P] {T : SmoothManifold m .euclidean P}
    (a : Mat r) (p : P) (v : TangentSpace T p) :
    matrixDerivative (fun _ => a) p v = 0 := by
  ext i j
  change v.val (scalarGerm T (fun _ => a i j) p) = 0
  have h : scalarGerm T (fun _ => a i j) p = algebraMap ℝ (SmoothGerm T p) (a i j) := by
    apply Subtype.ext
    rw [scalarGerm_val (VectorSmoothAt.const _ _ _)]
    rfl
  rw [h, SmoothManifolds.derivation_kills_constants]

private theorem matrixDerivative_mul_sub_mul
    {m r : ℕ} {P : Type u} [TopologicalSpace P] {T : SmoothManifold m .euclidean P}
    (f g h : P → Mat r) (a : Mat r) (p : P)
    (hf : ∀ i j, VectorSmoothAt T.smoothStructure.val (fun q => f q i j) p)
    (hg : ∀ i j, VectorSmoothAt T.smoothStructure.val (fun q => g q i j) p)
    (he : h =ᶠ[𝓝 p] fun q => f q * a - g q * f q) (v : TangentSpace T p) :
    matrixDerivative h p v = matrixDerivative f p v * a -
      (g p * matrixDerivative f p v + matrixDerivative g p v * f p) := by
  have ha (i j : Fin r) : VectorSmoothAt T.smoothStructure.val (fun _ => a i j) p :=
    VectorSmoothAt.const _ _ _
  have hprod {f₁ f₂ : P → Mat r}
      (h₁ : ∀ i j, VectorSmoothAt T.smoothStructure.val (fun q => f₁ q i j) p)
      (h₂ : ∀ i j, VectorSmoothAt T.smoothStructure.val (fun q => f₂ q i j) p)
      (i j : Fin r) :
      VectorSmoothAt T.smoothStructure.val (fun q => (f₁ q * f₂ q) i j) p :=
    VectorSmoothAt.sum fun k => vectorSmooth_mul (h₁ i k) (h₂ k j)
  have hd : matrixDerivative h p v = matrixDerivative (fun q => f q * a - g q * f q) p v := by
    ext i j
    apply Eq.symm
    apply scalarDerivative_congr (((hprod hf ha i j).prod (hprod hg hf i j)).postcomp
      (contDiff_fst.sub contDiff_snd))
    exact he.symm.mono (fun q hq => congrArg (fun m : Mat r => m i j) hq)
  rw [hd, matrixDerivative_sub _ _ _ (hprod hf ha) (hprod hg hf),
    matrixDerivative_mul _ _ _ hf ha, matrixDerivative_const, mul_zero, zero_add,
    matrixDerivative_mul _ _ _ hg hf]

open private castTangent from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
set_option maxHeartbeats 4200000 in
/-- The bracket of lifts with constant vertical coefficients has the same
vertical coefficient as the bracket of the horizontal lifts, with the
matrix commutator of the added coefficients. -/
private theorem leaf_bracket_matrix
    (hr : 1 < r)
    {hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form}
    {X : CoordinateLiftFamily F frameConn} {u₀ : {_p : FrameTotal g // True}}
    {D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ {_p : FrameTotal g // True}
      F.topology _ _ X.field u₀} {K : FiberGroup hC X u₀ D}
    (Q : LeafPrincipal hC X u₀ D K) :
    letI := F.topology
    letI := D.topology
    letI := K.topology
    ∀ (hj : IsSmoothMap Q.bundle.totalManifold F.bundle.totalManifold Subtype.val)
      (conn : PrincipalConnection Q.bundle),
      (∀ q, (horizontalSpace Q.bundle conn q).map
        (differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q) =
          horizontalSpace F.bundle frameConn.connection q.val) →
      ∀ (U V : Field S) (a b : PrincipalLieAlgebra K.manifold) (p : OrbitPoints X u₀),
        let W (Z : Field S) (c : PrincipalLieAlgebra K.manifold) :=
          principalHorizontalField Q.bundle conn Z + principalFundamentalField Q.bundle conn c
        let J := (LieAlgebra.Orthogonal.so (Fin r) ℝ).toSubmodule.subtype.comp
          (frameConn.lieMatrix.toLinearMap.comp (groupInclusionDifferential K))
        let A := J.comp (principalOneForm Q.bundle conn.form p)
        A ((bracket (W U a) (W V b)).val p) =
          A ((bracket (W U 0) (W V 0)).val p) + (J a * J b - J b * J a) := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  intro hj conn hconn U V a b p W J A
  let T := Q.bundle.totalManifold
  let proj := Q.bundle.proj
  let dπ := differential T S proj Q.bundle.smooth_proj
  let dι := differential T F.bundle.totalManifold Subtype.val hj
  obtain ⟨c, hc, hp, e, he⟩ := exists_chartFrame F p.val
  let O := proj ⁻¹' c.baseSet
  have hO : IsOpen O := c.isOpen_baseSet.preimage Q.bundle.continuous_proj
  have hOp : p ∈ O := by
    change proj p ∈ c.baseSet
    change Q.bundle.proj p ∈ c.baseSet
    rwa [Q.projection p]
  let t (q : OrbitPoints X u₀) (hq : q ∈ O) :
      ↥(F.bundle.proj ⁻¹' c.baseSet) := ⟨q.val, by
        change F.bundle.proj q.val ∈ c.baseSet
        rw [← Q.projection q]
        exact hq⟩
  let f₀ (q : {_p : FrameTotal g // True}) : Mat r :=
    fun i j => totalize (fun z : ↥(F.bundle.proj ⁻¹' c.baseSet) => frameCoordinates F e z i j) q
  let f (q : OrbitPoints X u₀) : Mat r := f₀ q.val
  let G (Z : Field S) (x : M) : Mat r :=
    fun i j => totalize (fun y : c.baseSet => connectionMatrix C e y (Z.val y.val) i j) x
  let B (Z : Field S) (q : OrbitPoints X u₀) : Mat r := G Z (proj q)
  have hf₀ (q : OrbitPoints X u₀) (hq : q ∈ O) (i j : Fin r) :
      VectorSmoothAt F.bundle.totalManifold.smoothStructure.val (fun z => f₀ z i j) q.val :=
    FrameConnectionForm.frameCoordinates_smoothAt F (smooth_matrix (frameConn := frameConn) hr) e (t q hq) i j
  have hf (i j : Fin r) : VectorSmoothAt T.smoothStructure.val (fun q => f q i j) p :=
    (hf₀ p hOp i j).comp F.bundle.totalManifold.smoothStructure.property.1.1 (hj p)
  have hG (Z : Field S) (i j : Fin r) :
      VectorSmoothAt S.smoothStructure.val (fun x => G Z x i j) (proj p) :=
    connectionEvaluation_smooth e Z ⟨proj p, hOp⟩ i j
  have hB (Z : Field S) (i j : Fin r) :
      VectorSmoothAt T.smoothStructure.val (fun q => B Z q i j) p :=
    (hG Z i j).comp S.smoothStructure.property.1.1 (Q.bundle.smooth_proj p)
  have hframe (q : OrbitPoints X u₀) (hq : q ∈ O) : f q = frameCoordinates F e (t q hq) := by
    ext i j
    exact totalize_of_mem _ _ (t q hq).property
  have horth (q : OrbitPoints X u₀) (hq : q ∈ O) :
      f q * (f q)ᵀ = 1 ∧ (f q)ᵀ * f q = 1 := by
    rw [hframe q hq]
    have h := FrameConnectionForm.frameCoordinates_orthogonal F e (chartFrame_orthonormal F c e he) (t q hq)
    exact ⟨(Matrix.mem_orthogonalGroup_iff _ _).mp h, (Matrix.mem_orthogonalGroup_iff' _ _).mp h⟩
  have hder (q : OrbitPoints X u₀) (hq : q ∈ O) (v : TangentSpace T q) :
      matrixDerivative f q v = frameCoordinateDerivative F e (t q hq) (dι q v) := by
    ext i j
    exact derivative_comp hj (hf₀ q hq i j) v
  have hproj (Z : Field S) (z : PrincipalLieAlgebra K.manifold) (q : OrbitPoints X u₀) :
      dπ q ((W Z z).val q) = Z.val (proj q) := by
    change dπ q (((principalHorizontalEquiv Q.bundle conn q).symm (Z.val (proj q))).val +
      principalFundamental Q.bundle q z) = _
    rw [map_add, principalFundamental_differential_zero Q.bundle, add_zero]
    exact (principalHorizontalEquiv Q.bundle conn q).apply_symm_apply _
  have hcoeff (Z : Field S) (z : PrincipalLieAlgebra K.manifold) (q : OrbitPoints X u₀) :
      principalOneForm Q.bundle conn.form q ((W Z z).val q) = z := by
    change principalOneForm Q.bundle conn.form q
      (((principalHorizontalEquiv Q.bundle conn q).symm (Z.val (proj q))).val +
      principalFundamental Q.bundle q z) = _
    rw [map_add, oneForm_fundamental_leftInverse Q.bundle conn q z,
      show principalOneForm Q.bundle conn.form q
        ((principalHorizontalEquiv Q.bundle conn q).symm (Z.val (proj q))).val = 0 from
          ((principalHorizontalEquiv Q.bundle conn q).symm (Z.val (proj q))).property, zero_add]
  have hcomp (q : OrbitPoints X u₀) (v : TangentSpace T q) :
      castTangent (T := S) (Q.projection q) (dπ q v) =
        projectionDifferential F q.val (dι q v) :=
    differential_comp_of_eq Subtype.val F.bundle.proj proj hj F.bundle.smooth_proj Q.bundle.smooth_proj
      (funext Q.projection) q v
  have hformula (q : OrbitPoints X u₀) (hq : q ∈ O) (v : TangentSpace T q) :
      J (principalOneForm Q.bundle conn.form q v) =
        (f q)ᵀ * connectionMatrix C e ⟨F.bundle.proj q.val, (t q hq).property⟩
          (projectionDifferential F q.val (dι q v)) * f q +
        (f q)ᵀ * matrixDerivative f q v := by
    have h := frameConn.local_formula e (chartFrame_orthonormal F c e he) (t q hq) (dι q v)
    have heq := LinearMap.congr_fun (connectionForm_inclusion Q hj conn hconn q) v
    change principalOneForm F.bundle frameConn.connection.form q.val (dι q v) =
      groupInclusionDifferential K (principalOneForm Q.bundle conn.form q v) at heq
    rw [heq, ← hframe q hq, ← hder q hq] at h
    exact h
  have hGval (Z : Field S) (q : OrbitPoints X u₀) (hq : q ∈ O) :
      connectionMatrix C e ⟨F.bundle.proj q.val, (t q hq).property⟩
        (projectionDifferential F q.val (dι q ((W Z a).val q))) = B Z q := by
    rw [← hcomp, hproj]
    have hcast {x y : M} (eq : x = y) :
        castTangent (T := S) eq (Z.val x) = Z.val y := by cases eq; rfl
    rw [hcast]
    ext i j
    change connectionMatrix C e ⟨F.bundle.proj q.val, _⟩ (Z.val (F.bundle.proj q.val)) i j =
      totalize (fun y : c.baseSet => connectionMatrix C e y (Z.val y.val) i j) (proj q)
    let hqBase : proj q ∈ c.baseSet := hq
    calc
      _ = connectionMatrix C e ⟨proj q, hqBase⟩ (Z.val (proj q)) i j :=
        congrArg (fun y : c.baseSet => connectionMatrix C e y (Z.val y.val) i j)
          (Subtype.ext (Q.projection q).symm)
      _ = _ := (totalize_of_mem (U := c.baseSet)
        (fun y : c.baseSet => connectionMatrix C e y (Z.val y.val) i j) (proj q) hqBase).symm
  have hfirst (Z : Field S) (z : PrincipalLieAlgebra K.manifold) (q : OrbitPoints X u₀) (hq : q ∈ O) :
      matrixDerivative f q ((W Z z).val q) = f q * J z - B Z q * f q := by
    have h := hformula q hq ((W Z z).val q)
    rw [hcoeff, ← hcomp, hproj] at h
    have heq := hGval Z q hq
    rw [← hcomp, hproj] at heq
    rw [heq] at h
    have hm := congrArg (f q * ·) h
    rw [mul_add, ← mul_assoc, ← mul_assoc (f q) (f q)ᵀ, (horth q hq).1, one_mul,
      ← mul_assoc, (horth q hq).1, one_mul] at hm
    exact eq_sub_of_add_eq' hm.symm
  have hchain (Z W₀ : Field S) (z : PrincipalLieAlgebra K.manifold) :
      matrixDerivative (B Z) p ((W W₀ z).val p) =
        matrixDerivative (G Z) (proj p) (W₀.val (proj p)) := by
    ext i j
    change scalarDerivative T _ p ((W W₀ z).val p) = _
    rw [show (fun q => B Z q i j) = (fun x => G Z x i j) ∘ proj from rfl,
      derivative_comp Q.bundle.smooth_proj (hG Z i j), hproj]
    rfl
  have hsecond (Z W₀ : Field S) (z w : PrincipalLieAlgebra K.manifold) :
      matrixDerivative (fun q => matrixDerivative f q ((W Z z).val q)) p ((W W₀ w).val p) =
        (f p * J w - B W₀ p * f p) * J z -
          (B Z p * (f p * J w - B W₀ p * f p) +
            matrixDerivative (G Z) (proj p) (W₀.val (proj p)) * f p) := by
    have he : (fun q => matrixDerivative f q ((W Z z).val q)) =ᶠ[𝓝 p]
        fun q => f q * J z - B Z q * f q := by
      filter_upwards [hO.mem_nhds hOp] with q hq
      exact hfirst Z z q hq
    rw [matrixDerivative_mul_sub_mul f (B Z) _ (J z) p hf (hB Z) he, hchain, hfirst W₀ w p hOp]
  have hbr (s z : PrincipalLieAlgebra K.manifold) :
      matrixDerivative f p ((bracket (W U s) (W V z)).val p) =
        matrixDerivative (fun q => matrixDerivative f q ((W V z).val q)) p ((W U s).val p) -
        matrixDerivative (fun q => matrixDerivative f q ((W U s).val q)) p ((W V z).val p) := by
    ext i j
    exact scalarBracket _ _ (hf i j) _ _
  have hbrdiff :
      matrixDerivative f p ((bracket (W U a) (W V b)).val p) =
        matrixDerivative f p ((bracket (W U 0) (W V 0)).val p) +
          f p * (J a * J b - J b * J a) := by
    rw [hbr a b, hbr 0 0, hsecond V U b a, hsecond U V a b, hsecond V U 0 0, hsecond U V 0 0, map_zero]
    noncomm_ring
  have hbrproj (s z : PrincipalLieAlgebra K.manifold) :
      dπ p ((bracket (W U s) (W V z)).val p) = (bracket U V).val (proj p) :=
    bracket_related_at proj Q.bundle.smooth_proj dπ
      (SmoothManifolds.differential_spec T S proj Q.bundle.smooth_proj) _ _ U V p
      (Filter.Eventually.of_forall (hproj U s)) (Filter.Eventually.of_forall (hproj V z))
  let x := (bracket (W U a) (W V b)).val p
  let y := (bracket (W U 0) (W V 0)).val p
  have hsame : projectionDifferential F p.val (dι p x) =
      projectionDifferential F p.val (dι p y) := by
    rw [← hcomp p x, ← hcomp p y]
    exact congrArg (castTangent (T := S) (Q.projection p))
      ((hbrproj a b).trans (hbrproj 0 0).symm)
  change J (principalOneForm Q.bundle conn.form p x) =
    J (principalOneForm Q.bundle conn.form p y) + (J a * J b - J b * J a)
  have h := hformula p hOp x
  have hΔ : matrixDerivative f p x = matrixDerivative f p y + f p * (J a * J b - J b * J a) := hbrdiff
  rw [hsame, hΔ, mul_add, ← mul_assoc (f p)ᵀ (f p), (horth p hOp).2,
    one_mul, ← add_assoc, ← hformula p hOp y] at h
  exact h


open private formField_bracket from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameCurvature
open _root_.SmoothManifolds.DistributionData
open _root_.Specs.Geo0702.Euler.ExteriorCalculus (formBundleValue)

private theorem involutive_of_spanning_fields
    {m : ℕ} {P : Type u} [TopologicalSpace P] {T : SmoothManifold m .euclidean P}
    {k : ℕ} (dist : SmoothDistribution (cotangentValue T) k)
    (family : Field T → Prop)
    (hspan : ∀ p v, v ∈ dist.fiber p → ∃ X : Field T, family X ∧ X.val p = v)
    (hmem : ∀ X : Field T, family X → ∀ p, X.val p ∈ dist.fiber p)
    (hbr : ∀ X Y : Field T, family X → family Y → ∀ p, (bracket X Y).val p ∈ dist.fiber p) :
    IsInvolutive dist := by
  open SmoothManifolds.DistributionTests in
  apply (involutiveOn_univ_iff dist).mp
  apply derivative_closed_involutiveOn dist (formBundleValue T 1) Set.univ
  intro θ η hθ hη hθD p _ v hv
  obtain ⟨X, hX, hXp⟩ := hspan p (v 0) (hv 0)
  obtain ⟨Y, hY, hYp⟩ := hspan p (v 1) (hv 1)
  let cot := cotangentValue T
  obtain ⟨b, hb, _⟩ := SmoothManifolds.LieBrackets.bracket_exists T cot.tangent
  have hid := annihilator_bracket_identity dist (formBundleValue T 1) Set.univ isOpen_univ
    θ η hθ hη hθD b hb (formField cot X) (formField cot Y)
    (fun q _ => hmem X hX q) (fun q _ => hmem Y hY q) p (Set.mem_univ p)
  have hz := hθD p (Set.mem_univ p) ![(b (formField cot X) (formField cot Y)).val p] (by
    intro i
    fin_cases i
    change (b (formField cot X) (formField cot Y)).val p ∈ dist.fiber p
    rw [formField_bracket cot b hb X Y p]
    exact hbr X Y hX hY p)
  rw [hz, neg_zero] at hid
  change SmoothManifolds.ExteriorData.evaluate _ _ (η p) ![X.val p, Y.val p] = 0 at hid
  rw [hXp, hYp] at hid
  have he : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  exact he ▸ hid

private theorem curvatureDistribution_on_leaf (R : Tensor B)
    {hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form}
    {X : CoordinateLiftFamily F frameConn} {u₀ : {_p : FrameTotal g // True}}
    {D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ {_p : FrameTotal g // True}
      F.topology _ _ X.field u₀} {K : FiberGroup hC X u₀ D}
    (Q : LeafPrincipal hC X u₀ D K)
    (hle : curvatureSpanInFrame C R u₀ ≤ holonomyLieAlgebra K)
    (hbr :
      letI := F.topology
      letI := D.topology
      letI := K.topology
      ∀ (hj : IsSmoothMap Q.bundle.totalManifold F.bundle.totalManifold Subtype.val)
        (conn : PrincipalConnection Q.bundle),
        (∀ q, (horizontalSpace Q.bundle conn q).map
          (differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q) =
            horizontalSpace F.bundle frameConn.connection q.val) →
        ∀ (U V : Field S) (a b : curvatureParameters K R) q,
          (bracket (principalHorizontalField Q.bundle conn U + principalFundamentalField Q.bundle conn a.val)
            (principalHorizontalField Q.bundle conn V + principalFundamentalField Q.bundle conn b.val)).val q ∈
            horizontalSpace Q.bundle conn q ⊔
              (curvatureParameters K R).map (principalFundamental Q.bundle q)) :
    HasCurvatureDistribution Q R := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  obtain ⟨hj, conn, hconn, dist, hdist⟩ := curvatureSubbundle Q R hle
  refine ⟨hj, conn, hconn, cotangentValue Q.bundle.totalManifold, dist, hdist, ?_⟩
  let W (U : Field S) (a : curvatureParameters K R) :=
    principalHorizontalField Q.bundle conn U + principalFundamentalField Q.bundle conn a.val
  apply involutive_of_spanning_fields dist (fun Z => ∃ U a, W U a = Z)
  · intro q v hv
    rw [hdist] at hv
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨U, hU⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
      (B := tangentBundle S) (Q.bundle.proj q) (principalHorizontalEquiv Q.bundle conn q ⟨w, hw⟩)
    refine ⟨W U ⟨a, ha⟩, ⟨U, ⟨a, ha⟩, rfl⟩, ?_⟩
    change ((principalHorizontalEquiv Q.bundle conn q).symm (U.val (Q.bundle.proj q))).val +
      principalFundamental Q.bundle q a = w + principalFundamental Q.bundle q a
    rw [hU, LinearEquiv.symm_apply_apply]
  · rintro _ ⟨U, a, rfl⟩ q
    rw [hdist]
    exact Submodule.mem_sup.mpr ⟨_, ((principalHorizontalEquiv Q.bundle conn q).symm _).property,
      _, Submodule.mem_map_of_mem a.property, rfl⟩
  · rintro _ _ ⟨U, a, rfl⟩ ⟨V, b, rfl⟩ q
    rw [hdist]
    exact hbr hj conn hconn U V a b q

/-- The transported curvature subspace defines an involutive distribution on
the accessible principal bundle. -/
theorem hasCurvatureDistribution (R : Tensor B) (hR : Represents C R)
    {hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form}
    {X : CoordinateLiftFamily F frameConn} {u₀ : {_p : FrameTotal g // True}}
    {D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ {_p : FrameTotal g // True}
      F.topology _ _ X.field u₀} {K : FiberGroup hC X u₀ D}
    (Q : LeafPrincipal hC X u₀ D K)
    (hle : curvatureSpanInFrame C R u₀ ≤ holonomyLieAlgebra K) :
    HasCurvatureDistribution Q R := by
  by_cases hr : 1 < r
  · apply curvatureDistribution_on_leaf R Q hle
    letI := F.topology
    letI := D.topology
    letI := K.topology
    intro hj conn hconn U V a b q
    let W (Z : Field S) (z : PrincipalLieAlgebra K.manifold) :=
      principalHorizontalField Q.bundle conn Z + principalFundamentalField Q.bundle conn z
    let J := (LieAlgebra.Orthogonal.so (Fin r) ℝ).toSubmodule.subtype.comp
      (frameConn.lieMatrix.toLinearMap.comp (groupInclusionDifferential K))
    let A := principalOneForm Q.bundle conn.form q
    have hkernel := ker_sup_map_eq_comap (V := TangentSpace Q.bundle.totalManifold q)
      (W := PrincipalLieAlgebra K.manifold) A (principalFundamental Q.bundle q)
      (oneForm_fundamental_leftInverse Q.bundle conn q) (curvatureParameters K R)
    change (bracket (W U a.val) (W V b.val)).val q ∈
      A.ker ⊔ (curvatureParameters K R).map (principalFundamental Q.bundle q)
    rw [hkernel]
    change J (A ((bracket (W U a.val) (W V b.val)).val q)) ∈ curvatureSpanInFrame C R u₀
    have hformula := leaf_bracket_matrix hr Q hj conn hconn U V a.val b.val q
    change J (A ((bracket (W U a.val) (W V b.val)).val q)) =
      J (A ((bracket (W U 0) (W V 0)).val q)) + (J a.val * J b.val - J b.val * J a.val) at hformula
    have hzero (Z : Field S) : W Z 0 = principalHorizontalField Q.bundle conn Z := by
      apply Subtype.ext
      funext p
      change (principalHorizontalField Q.bundle conn Z).val p + principalFundamental Q.bundle p 0 = _
      rw [map_zero, add_zero]
    rw [hformula, hzero, hzero]
    have hhor := leaf_horizontalBracket_mem R hR hr Q hj conn hconn U V q
    change (bracket (principalHorizontalField Q.bundle conn U) (principalHorizontalField Q.bundle conn V)).val q ∈
      A.ker ⊔ (curvatureParameters K R).map (principalFundamental Q.bundle q) at hhor
    rw [hkernel] at hhor
    exact Submodule.add_mem _ hhor (curvatureSpan_commutator_mem K R hle a.property b.property)
  · exact hasCurvatureDistribution_of_small_rank Q R hle (by omega)

end HorizontalCurvature

/-- The accessible leaf carrying the vertical-algebra inclusion also carries
the involutive distribution associated to the transported curvature span. -/
theorem curvatureDistributionExists : CurvatureDistributionExists.{u,v} := by
  intro n r M _ _ S ι E _ _ _ B g C hC R hR
  obtain ⟨L, H, F, ω, X, h⟩ :=
    Geo0702.Holonomy.VerticalAlgebra.verticalAlgebraExists g C hC R hR
  letI := F.topology
  refine ⟨L, H, F, ω, X, fun u₀ => ?_⟩
  obtain ⟨D, K, Q, hVert, hle⟩ := h u₀
  exact ⟨D, K, Q, hVert, hle, curvatureIdeal K R, hasCurvatureDistribution R hR Q hle⟩

end Geo0702.Holonomy.CurvatureDistribution
