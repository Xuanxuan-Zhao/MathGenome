import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CliffordDescent
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Spinors
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

set_option autoImplicit false
noncomputable section

namespace Geo0702.Spin

open Bundle
open SmoothManifolds.ModelData
open CliffordSpec CliffordDescentSpec SpinCoverSpec SpinorBundleSpec
open Specs.Geo0702.Core.AssociatedBundle
open scoped ContDiff

open private realAction from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Spinors

universe u

set_option maxHeartbeats 300000 in
private theorem descent {n m : ℕ} (hdim : n = 2 * m ∨ n = 2 * m + 1)
    (algebraRep : Cl n →ₐ[ℝ] SpinModuleSpec.End m)
    (hAlgebraRep : ∀ v, algebraRep (ι n v) = SpinModuleSpec.action n m v) : Descent.{u} algebraRep := by
  intro M Q _ _ S C D g o F P
  letI := F.frames.topology
  let B := P.val.bundle.toPrincipalBundle
  obtain ⟨otherRep, hOtherRep, R, hR, e, _, A, J, H, rep, cl, tensor, hquot, hclass, hH, hJ, hcl,
    hcomplex, _, _, htensor, hframes⟩ := spinorBundleConstruction.{u} F P hdim
  letI := A.addCommGroup
  letI := A.module
  letI := A.topology
  -- The two representations agree because they agree on Clifford vectors.
  have hsame : otherRep = algebraRep := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    exact (hOtherRep v).trans (hAlgebraRep v).symm
  rw [hsame] at hR
  have happly (x : M) (p : Q) (hp : B.proj p = x) (v : SmoothManifolds.TangentData.TangentSpace S x)
      (ψ : SpinFiberModel.{u} m) :
      tensor x (TensorProduct.tmul ℝ v (rep x p hp ψ)) =
        rep x p hp ⟨SpinModuleSpec.action n m ((markedFrame F P p hp).symm v) ψ.down⟩ :=
    (htensor x v (rep x p hp ψ)).trans (hcl x p hp v ψ)
  refine ⟨R, hR, e, A, J, H, rep, tensor, hquot, hclass, hH, hJ, happly, ?_, ?_⟩
  · intro x v ψ
    simpa only [htensor] using hcomplex x v ψ
  · let coords := WithLp.linearEquiv 2 ℝ (Euclidean n)
    let f := (((realAction n m).comp coords.symm.toLinearMap).compl₂ e.symm.toLinearMap).compr₂ₛₗ
      e.toLinearMap
    refine ⟨f, ?_, ?_⟩
    · exact (f.toContinuousBilinearMap.contDiff.comp contDiff_fst).clm_apply contDiff_snd
    · intro i
      refine Exists.imp (fun b hb => ?_) (hframes i)
      intro x v ψ
      have hrep (η : SpinFiberModel.{u} m) :
          rep x.val (i.val.section x) (i.val.section_proj x) η =
            (A.bundle.trivialization i).symm x.val (e η) := by
        have h := A.toQuotient.injective
          ((hclass x.val (i.val.section x) (i.val.section_proj x) η).trans (A.chart_rep i x η).symm)
        exact eq_of_heq (Bundle.TotalSpace.mk.inj h).2
      have hframe : markedFrame F P (i.val.section x) (i.val.section_proj x) (coords.symm v) =
          (b.basis x).equivFun.symm v := by
        exact (hb x (coords.symm v)).trans
          (congrArg (b.basis x).equivFun.symm (coords.apply_symm_apply v))
      have hψ : rep x.val (i.val.section x) (i.val.section_proj x) (e.symm ψ) =
          (A.bundle.trivialization i).symm x.val ψ := by
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using hrep (e.symm ψ)
      let u := markedFrame F P (i.val.section x) (i.val.section_proj x)
      let r := rep x.val (i.val.section x) (i.val.section_proj x)
      let z := (b.basis x).equivFun.symm v
      have hv : u.symm z = coords.symm v :=
        (congrArg u.symm hframe.symm).trans (u.symm_apply_apply (coords.symm v))
      calc
        _ = tensor x.val (TensorProduct.tmul ℝ z (r (e.symm ψ))) :=
          congrArg (fun a => tensor x.val (TensorProduct.tmul ℝ z a)) hψ.symm
        _ = r ⟨SpinModuleSpec.action n m (u.symm z) (e.symm ψ).down⟩ :=
          happly x.val (i.val.section x) (i.val.section_proj x) z (e.symm ψ)
        _ = r ⟨SpinModuleSpec.action n m (coords.symm v) (e.symm ψ).down⟩ :=
          congrArg (fun w => r ⟨SpinModuleSpec.action n m w (e.symm ψ).down⟩) hv
        _ = _ := hrep _

theorem cliffordDescent : Conclusion.{u} := by
  refine ⟨mem_spin_iff_even_word, q_conjugation, q_surjective, q_kernel, circleDoubleCover, ?_⟩
  intro n hn
  obtain ⟨e, he⟩ := frameIdentification n
  obtain ⟨A, ⟨B⟩, hcover, hconnected⟩ := smoothDoubleCover n hn e he
  refine ⟨e, he, A, B, hcover, hconnected, ?_⟩
  intro m hdim
  obtain ⟨algebraRep, hAlgebraRep, ρ, hρ, hsmooth, hequiv⟩ := unitaryAction n m hn hdim
  exact ⟨algebraRep, hAlgebraRep, ρ, hρ, hsmooth e A B, hequiv, descent hdim algebraRep hAlgebraRep⟩

end Geo0702.Spin
