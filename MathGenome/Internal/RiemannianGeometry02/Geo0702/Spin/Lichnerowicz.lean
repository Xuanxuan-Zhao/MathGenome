import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Lichnerowicz
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DiracSquare
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CliffordContraction
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0201
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0202

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 4000000

noncomputable section

namespace Geo0702.Spin.Lichnerowicz

open Set Bundle
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.TangentData SmoothManifolds.BundleData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
  P202.CurvatureData P202.RicciData
open Geo0702.CliffordSpec Geo0702.Spin.SpinModuleSpec Geo0702.Spin.SpinorBundleSpec
  Geo0702.Spin.InfinitesimalSpec Geo0702.SpinCoverSpec
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
  Specs.Geo0702.Spin.Dirac Specs.Geo0702.Spin.DiracSquare
open scoped InnerProductSpace

open private existsFrameOperator from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DiracSquare
open private markedFrame_isometry smooth_chartSection from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Spinors
open private exists_marked_frame from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinConnection
open private chartCover from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AssociatedBundle
open private totalSpace_cast from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced
open Specs.Geo0702.Holonomy.Induced (representative)

universe u

private theorem apply_clifford_contraction {n m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (toFiber : Spinors m →ₗ[ℝ] E) (c : Fin n → Module.End ℂ (Spinors m))
    (r : Fin n → Fin n → Fin n → Fin n → ℝ) (ψ : Spinors m) (scal : ℝ)
    (hContract : (1 / 8 : ℝ) • (∑ i, ∑ j, ∑ a, ∑ b,
        r i j a b • (c i * c j * c a * c b)) =
        ((1 / 4 : ℝ) * scal) • (1 : Module.End ℂ (Spinors m))) :
    (1 / 2 : ℝ) • ∑ i, ∑ j, toFiber (c i (c j ((1 / 4 : ℝ) • ∑ a, ∑ b,
      r i j a b • c a (c b ψ)))) = ((1 / 4 : ℝ) * scal) • toFiber ψ := by
  have hEval := congrArg (fun t : Module.End ℂ (Spinors m) => toFiber (t ψ)) hContract
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply,
    Module.End.one_apply, map_smul, map_sum] at hEval
  simp only [LinearMap.map_smul_of_tower, map_smul, map_sum, Finset.smul_sum, smul_smul] at ⊢ hEval
  simpa only [← mul_assoc, show (1 / 2 : ℝ) * (1 / 4 : ℝ) = 1 / 8 by norm_num] using hEval

theorem formula : Specs.Geo0702.Spin.Lichnerowicz.Formula.{u} := by
  classical
  intro n m M Q _ _ S K D g o F P hn hdim L hL T hT
  letI := F.frames.topology
  let B := P.val.bundle.toPrincipalBundle
  obtain ⟨alg, hπ, R, hR, e, A, ρ, hρ, α, ω, hω, J, H, rep, cl, C,
    hquot, hI, hH, hcl, hlocal, hmove, hherm, hcoeff, hproduct⟩ :=
    Geo0702.Spin.SpinConnection.metricSpinConnection F P hdim L hL
  letI := A.addCommGroup
  letI := A.module
  letI := A.topology
  have hSquare : CliffordSquare g cl := by
    intro x v ψ
    obtain ⟨chart, _, hx⟩ := B.covers x
    let p := chart.section ⟨x, hx⟩
    have hp : B.proj p = x := chart.section_proj ⟨x, hx⟩
    obtain ⟨χ, rfl⟩ := (rep x p hp).surjective ψ
    let z := (markedFrame F P p hp).symm v
    have hg := markedFrame_isometry F P p hp z z
    change g.form x ((markedFrame F P p hp) z) ((markedFrame F P p hp) z) = _ at hg
    rw [LinearEquiv.apply_symm_apply] at hg
    simp only [hcl, ← map_smul]
    apply congrArg (rep x p hp)
    apply ULift.ext
    have hs := congrArg alg (Geo0702.Spin.ι_square n z)
    rw [map_mul, hπ, alg.commutes] at hs
    change action n m z (action n m z χ.down) = (-g.form x v v) • χ.down
    rw [hg]
    exact LinearMap.congr_fun hs χ.down
  obtain ⟨op, hop⟩ := existsFrameOperator g L C cl hproduct
  have hDiracSq := Geo0702.Spin.DiracSquare.formula g L C cl op hL hSquare hproduct hop
  obtain ⟨Rt, hRt, _⟩ := Geo0702.BundleCurvature.tensor_exists_unique L
  obtain ⟨Rs, hRs, _⟩ := Geo0702.BundleCurvature.tensor_exists_unique C
  have htensor := (Geo0702.BundleCurvature.tangent_represents L Rt T hRt).mp hT
  have hSpin := Geo0702.Spin.SpinCurvature.spinCurvature F P A hdim L hL ω ρ hρ C hlocal
    (fun U hU σ hσ hp => (hcoeff U hU σ hσ hp).2.1) Rt Rs hRt hRs
  obtain ⟨spin, hspin, _, _⟩ := Geo0702.Spin.spinModuleConstruction n m hn hdim
  refine ⟨alg, hπ, R, hR, e, A, ρ, hρ, α, ω, hω, J, H, rep, cl, C,
    hquot, hI, hH, hcl, hlocal, hmove, hherm, op, hop, ?_⟩
  intro s x
  -- Compare the two curvature tensors in the frame marked by a principal chart section.
  obtain ⟨i, hx⟩ := chartCover B x
  let y : i.val.baseSet := ⟨x, hx⟩
  let p := i.val.section y
  have hp : B.proj p = x := i.val.section_proj y
  obtain ⟨f, hf⟩ := exists_marked_frame F P _ i.val.isOpen_baseSet _
    (smooth_chartSection P.val.bundle i) i.val.section_proj
  let b := f.basis y
  have hb (j : Fin n) : b j = markedFrame F P p hp (axis n j) := hf y j
  have hOrtho : IsOrthonormal g b := by
    intro i j
    rw [hb, hb, markedFrame_isometry F P]
    simp [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]
  choose X hX using fun j => P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle S) x (b j)
  rw [hDiracSq s x b X hOrtho hX]
  congr 1
  have hRsEval (i j : Fin n) := hRs (X i) (X j) s x
  simp_rw [← hRsEval, hX]
  let r (i j a b' : Fin n) := curvatureForm g T x (b i) (b j) (b a) (b b')
  have hSym := Geo0701.C0201.curvature_and_commutators.{u}.2.2.2.1 g L hL T hT x
  have hBianchi := Geo0701.C0201.curvature_and_commutators.{u}.2.2.2.2.1 g L hL T hT x
  have hCyclic (i j a b' : Fin n) : r i j a b' + r j a i b' + r a i j b' = 0 := by
    have heq := congrArg (fun v => pairing g x v (b b')) (hBianchi (b i) (b j) (b a))
    simpa only [r, curvatureForm, map_add, LinearMap.add_apply, map_zero,
      LinearMap.zero_apply] using heq
  have hScal : scalarCurvature g T x = ∑ i, ∑ j, r i j j i := by
    obtain ⟨hric, hscal⟩ := Geo0701.C0202.orthonormalContractions g T x b hOrtho
    rw [hscal]
    simp_rw [hric]
    exact Finset.sum_comm
  let std := EuclideanSpace.basisFun (Fin n) ℝ
  have hStd (j : Fin n) : std j = axis n j := EuclideanSpace.basisFun_apply (Fin n) ℝ j
  have hContract := Geo0702.Spin.cliffordContraction hn spin std r
    (fun i j a b' => (hSym (b j) (b i) (b a) (b b')).1)
    (fun i j a b' => (hSym (b i) (b j) (b b') (b a)).2.1)
    (fun i j a b' => (hSym (b a) (b b') (b i) (b j)).2.2) hCyclic
  simp only [hspin, hStd, ← hScal] at hContract
  obtain ⟨ψ, hψ⟩ := (rep x p hp).surjective (s.val x)
  let toFiber : Spinors m →ₗ[ℝ] A.Fiber x :=
    { toFun := fun z => rep x p hp ⟨z⟩
      map_add' := fun z w => (rep x p hp).map_add (ULift.up z) (ULift.up w)
      map_smul' := fun c z => (rep x p hp).map_smul c (ULift.up z) }
  have hAct (j : Fin n) (z : Spinors m) :
      cl x (b j) (toFiber z) = toFiber (action n m (axis n j) z) := by
    simp only [hb, toFiber, LinearMap.coe_mk, AddHom.coe_mk, hcl, LinearEquiv.symm_apply_apply]
  have hRep (χ : SpinFiberModel.{u} m) :
      (hp ▸ representative A p χ) = rep x p hp χ := by
    apply (Bundle.TotalSpace.mk_injective (F := Euclidean (2 ^ m + 2 ^ m)) x)
    apply A.toQuotient.injective
    rw [hquot]
    exact (congrArg A.toQuotient (totalSpace_cast hp (representative A p χ))).trans
      (Geo0702.Holonomy.Induced.toQuotient_representative A p χ)
  have hCurv (i' j : Fin n) :
      Rs.val x (b i') (b j) (s.val x) =
        toFiber ((1 / 4 : ℝ) • ∑ a, ∑ b', r i' j a b' •
          action n m (axis n a) (action n m (axis n b') ψ.down)) := by
    have heq := hSpin i.val.baseSet i.val.isOpen_baseSet i.val.section
      (smooth_chartSection P.val.bundle i) i.val.section_proj y (b i') (b j) ψ
    change Rs.val x (b i') (b j) (hp ▸ representative A p ψ) =
      (hp ▸ representative A p ⟨(1 / 4 : ℝ) • ∑ a : Fin n, ∑ d : Fin n,
        g.form x (Rt.val x (b i') (b j) (markedFrame F P p hp (axis n a)))
          (markedFrame F P p hp (axis n d)) •
          cOp n m (axis n a) (cOp n m (axis n d) ψ.down)⟩) at heq
    rw [← htensor] at heq
    simp only [← hb] at heq
    let z : Spinors m := (1 / 4 : ℝ) • ∑ a, ∑ d, r i' j a d •
      action n m (axis n a) (action n m (axis n d) ψ.down)
    change Rs.val x (b i') (b j) (s.val x) = toFiber z
    calc
      _ = Rs.val x (b i') (b j) (hp ▸ representative A p ψ) :=
        congrArg (Rs.val x (b i') (b j)) (hψ.symm.trans (hRep ψ).symm)
      _ = (hp ▸ representative A p ⟨z⟩) := heq
      _ = toFiber z := hRep ⟨z⟩
  have hTerm (i j : Fin n) :
      cl x (b i) (cl x (b j) (Rs.val x (b i) (b j) (s.val x))) =
        toFiber (action n m (axis n i) (action n m (axis n j)
          ((1 / 4 : ℝ) • ∑ a, ∑ d, r i j a d •
            action n m (axis n a) (action n m (axis n d) ψ.down)))) := by
    rw [hCurv i j, hAct j, hAct i]
  -- Evaluate the algebraic contraction on the coordinates of the spinor.
  refine (congrArg (fun z : A.Fiber x => (1 / 2 : ℝ) • z)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hTerm i j)).trans ?_
  exact (apply_clifford_contraction toFiber (fun i => action n m (axis n i)) r ψ.down
    (scalarCurvature g T x) hContract).trans
    (congrArg (fun z : A.Fiber x => ((1 / 4 : ℝ) * scalarCurvature g T x) • z) hψ)

end Geo0702.Spin.Lichnerowicz
