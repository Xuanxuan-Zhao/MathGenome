import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DNormalCollarSign
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Operations

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalFrameSign
noncomputable section
namespace JointTopology.NormalFrame
open SmoothManifolds BundleData BundleOperationsData SectionData Filter Topology
open scoped ContDiff
universe u
set_option maxHeartbeats 800000
variable {m : ℕ}

private theorem blockDet (s t : ℝ) (G : Euclidean m → Euclidean m)
    (z : Euclidean m) (h : DifferentiableAt ℝ G z) :
    (fderiv ℝ (fun w : ℝ × Euclidean m => (s * w.1, G w.2)) (t,z)).toLinearMap.det =
      s * (fderiv ℝ G z).toLinearMap.det := by
  let A := (LinearMap.mulLeft ℝ s).toContinuousLinearMap
  have H := A.hasFDerivAt.prodMap (p := (t,z)) h.hasFDerivAt
  change (fderiv ℝ (Prod.map A G) (t,z)).toLinearMap.det = _
  rw [H.fderiv]
  exact (LinearMap.det_prodMap (LinearMap.mulLeft ℝ s) (fderiv ℝ G z).toLinearMap).trans
    (by rw [LinearMap.det_mulLeft])

variable {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold (m+m) .euclidean N} {f : M → N}
  (B : NormalBundle S T f)

private theorem spatial (p : BundleDefs.NormalSection B) (x : M)
    (D : TangentSpace S x →ₗ[ℝ] BundleDefs.NormalFiber B x)
    (hd : DoubleData.IsZeroDerivative B p x D)
    (c : TangentIndex S) (i : M) (hc : x ∈ c.val.source) (hi : x ∈ domain B i)
    (U : Set (Euclidean m)) (ho : IsOpen U) (hx : (c.val x).val ∈ U)
    (P : Euclidean m → Euclidean ((m+m)-m)) (hp : ContDiffOn ℝ ∞ P U)
    (he : letI := (normal B).topology
          (fun y => P (c.val y).val) =ᶠ[𝓝 x]
            (fun y => ((normal B).bundle.trivialization i ⟨y,p.val y⟩).2)) :
    (fderiv ℝ (fun z => rankEquiv m (P z)) (c.val x).val).toLinearMap =
      (fiber B i x hi).toLinearMap.comp (D.comp (coord c x hc).symm.toLinearMap) := by
  let := (normal B).topology
  have hP := (hp.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hG := (rankEquiv m).toContinuousLinearMap.hasFDerivAt.comp
    (c.val x).val hP.hasFDerivAt
  change (fderiv ℝ ((rankEquiv m).toContinuousLinearMap ∘ P) _).toLinearMap = _
  rw [hG.fderiv]
  apply (Pi.basisFun ℝ (Fin m)).ext
  intro k
  rw [Pi.basisFun_apply]
  let v := (coord c x hc).symm (Pi.single k 1)
  change rankEquiv m (fderiv ℝ P (c.val x).val (Pi.single k 1)) =
    rankEquiv m (((normal B).bundle.trivialization i ⟨x,D v⟩).2)
  apply congrArg (rankEquiv m)
  funext j
  obtain ⟨g,hg,hv⟩ := hd.2.2 i hi j
  have hrep : TangentData.GermChartExtension S x c.val g (fun z => P z j) := by
    refine ⟨⟨U,ho,hx,contDiffOn_pi.mp hp j⟩, ?_⟩
    rw [hg]
    apply Germ.coe_eq.mpr
    filter_upwards [he] with y hy
    exact congrFun hy j
  have hvk (l : Fin m) : v.val (coordinateGerm S x c.val c.property hc l) =
      (Pi.single k 1 : Euclidean m) l :=
    congrFun ((coord c x hc).apply_symm_apply (Pi.single k 1)) l
  have h := hv v
  rw [derivation_coordinate_formula S x c.val c.property hc v g _ hrep,
    fderiv_apply hP j] at h
  simp [hvk, Pi.single_apply] at h
  exact h

theorem collarSign_conditional : lawsType.{u} → collarSignType.{u} := by
  intro laws m a M N tM tN S T f hm hS hf B e he o p H t x s hs hunit hcollar
  let := (normal B).topology
  obtain ⟨D,L,b,q,hd,hl,hq,hz⟩ := hs
  obtain ⟨i,hi⟩ := (normal B).bundle.covers x
  obtain ⟨c',hc',hx⟩ := S.smoothStructure.property.1.1 x
  let c : TangentIndex S := ⟨c',hc'⟩
  obtain ⟨U,ho,hU,P,hP,eP⟩ := (p.property i x hi).2 c.val c.property hx
  let G := fun z => rankEquiv m (P z)
  have hg : ContDiffAt ℝ 1 G (c.val x).val :=
    (rankEquiv m).contDiff.contDiffAt.comp _ ((hP.contDiffAt (ho.mem_nhds hU)).of_le (by simp))
  have detEq := (laws hm hS hf B e he o c i x hx hi).2.2.2.2.2 D L b q hd.2.1 hl hq
  have signEq : frameSign B o c i x * Real.sign (fderiv ℝ G (c.val x).val).toLinearMap.det = s := by
    unfold G
    rw [spatial B p x D hd c i hx hi U ho hU P hP eP, ← detEq, hz]
  refine ⟨?_,c,i,hx,hi,fun w => s * w.1,fun w => G w.2,
    contDiffAt_const.mul contDiffAt_fst,
    hg.comp (g := G) (f := Prod.snd) (t,(c.val x).val) contDiffAt_snd,EventuallyEq.rfl,?_,?_⟩
  · change H t x = 0
    rw [hcollar.self_of_nhds]
    exact hd.1
  · filter_upwards [(continuous_fst.tendsto (t,x)).eventually hcollar,
      (continuous_snd.tendsto (t,x)).eventually eP] with w hw hw'
    rw [hw]
    exact congrArg (rankEquiv m) hw'
  · change frameSign B o c i x * Real.sign
      (fderiv ℝ (fun w : ℝ × Euclidean m => (s * w.1,G w.2)) (t,(c.val x).val)).toLinearMap.det = 1
    rw [blockDet s t G _ (hg.differentiableAt one_ne_zero)]
    rcases hunit with rfl | rfl
    · rwa [one_mul]
    · rw [neg_one_mul,Real.sign_neg,mul_neg,signEq,neg_neg]

end JointTopology.NormalFrame

universe v8_closure_cb982e53b8ef4aad_u0
theorem _root_.«JointTopology».«NormalFrame».«collarSign» : _root_.«JointTopology».«NormalFrame».«collarSignType».{v8_closure_cb982e53b8ef4aad_u0} :=
  @_root_.«JointTopology».«NormalFrame».«collarSign_conditional».{v8_closure_cb982e53b8ef4aad_u0} (@_root_.«JointTopology».«NormalFrame».«laws».{v8_closure_cb982e53b8ef4aad_u0})
