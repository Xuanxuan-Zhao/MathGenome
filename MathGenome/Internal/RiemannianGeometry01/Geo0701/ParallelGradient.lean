import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ParallelGradient
import MathGenome.Internal.RiemannianGeometry01.Geo0701.BochnerTrace
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0109
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.ParallelGradient

open _root_.SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.LeviCivitaData P202.MetricData
  P202.RicciData P202.ScalarData
open P202.Geometry

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private theorem pairing_comm (g : RiemannianMetric S) (p : M)
    (v w : TangentSpace S p) : pairing g p v w = pairing g p w v :=
  g.symmetric p v w

private theorem gradient_norm_sq (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (b : GlobalSmooth S) :
    let X := gradient g b
    gradient g (LeviCivita.fieldPairing g X X) = (2 : ℝ) • C.cov X X := by
  let X := gradient g b
  change gradient g (LeviCivita.fieldPairing g X X) = (2 : ℝ) • C.cov X X
  apply Subtype.ext
  funext p
  apply LeviCivita.pairing_ext g p
  intro Y
  rw [ScalarCalculus.gradient_pairing, ConnectionForms.section_smul_apply]
  change scalarDerivative S (fun q => pairing g q (X.val q) (X.val q)) p (Y.val p) =
    (pairing g p) ((2 : ℝ) • (C.cov X X).val p) (Y.val p)
  rw [hC.2 Y X X p, pairing_comm g p (X.val p) ((C.cov Y X).val p),
    LinearMap.BilinForm.smul_left]
  have hsym := Geo0701.C0109.scalar_calculus.2.2.2.1 g C hC b p (Y.val p) (X.val p)
  rw [ScalarCalculus.hessian_covariant_apply, ScalarCalculus.hessian_covariant_apply] at hsym
  change pairing g p ((C.cov Y X).val p) (X.val p) =
    pairing g p ((C.cov X X).val p) (Y.val p) at hsym
  rw [hsym, ← two_mul]

private theorem trace_square_hessian (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (b : GlobalSmooth S) (p : M)
    (e : Module.Basis (Fin n) ℝ (TangentSpace S p)) (he : IsOrthonormalBasis g p e) :
    let A := pointDerivative C (gradient g b).val p
    LinearMap.trace ℝ (TangentSpace S p) (A.comp A) =
      ∑ i, ∑ j, (hessian g C b p (e i) (e j)) ^ 2 := by
  let A := pointDerivative C (gradient g b).val p
  change LinearMap.trace ℝ (TangentSpace S p) (A.comp A) = _
  have hentry (v w : TangentSpace S p) :
      hessian g C b p v w = pairing g p (A v) w := rfl
  rw [RicciScalarBianchi.trace_basis e]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply, RicciScalarBianchi.orthonormal_repr g p e he,
    pairing_comm g p (e i) (A (A (e i)))]
  have hexpand : A (A (e i)) = ∑ j, e.repr (A (e i)) j • A (e j) := by
    conv_lhs => rw [← e.sum_repr (A (e i))]
    simp only [map_sum, map_smul]
  rw [hexpand, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.BilinForm.smul_left,
    RicciScalarBianchi.orthonormal_repr g p e he, pairing_comm g p (e j) (A (e i)),
    ← hentry, ← hentry, ScalarCalculus.hessian_symmetric g C hC b p (e j) (e i), pow_two]

theorem bochner_identity : Specs.Geo0701.ParallelGradient.bochner_identityType.{u} := by
  intro n a M _ S hS g C hC R hR b
  let X := gradient g b
  let f := LeviCivita.fieldPairing g X X
  refine ⟨f, fun p => rfl, ?_⟩
  intro p e he
  have hf : laplacian g C f p / 2 = divergence C (C.cov X X) p := by
    change divergence C (gradient g f) p / 2 = _
    rw [gradient_norm_sq g C hC b, GreenDivergenceCore.divergence_smul]
    ring
  rw [hf, BochnerTrace.divergence_acceleration hS g C hC R hR X p]
  rw [trace_square_hessian g C hC b p e he]
  rfl

private theorem scalarDerivative_const (r : ℝ) (p : M) (v : TangentSpace S p) :
    scalarDerivative S (fun _ => r) p v = 0 := by
  let f : GlobalSmooth S := algebraMap ℝ (GlobalSmooth S) r
  exact (ConnectionForms.scalarDerivative_representative (fun _ => r) f p
    (Filter.Eventually.of_forall (fun _ => rfl)) v).trans
    (SmoothManifolds.derivation_kills_constants (germEvaluation S p) v r)

theorem harmonic_unit_gradient_parallel :
    Specs.Geo0701.ParallelGradient.harmonic_unit_gradient_parallelType.{u} := by
  intro n a M _ S hS g C hC R hR hRic b hb hunit
  let X := gradient g b
  obtain ⟨f, hf, hBochner⟩ := bochner_identity hS g C hC R hR b
  have hfconst : f.val = fun _ => 1 := funext fun p => (hf p).trans (hunit p)
  have hgrad : gradient g f = (0 : Field S) := by
    apply Subtype.ext
    funext p
    apply LeviCivita.pairing_ext g p
    intro Y
    rw [ScalarCalculus.gradient_pairing, hfconst, scalarDerivative_const,
      ConnectionForms.section_zero_apply]
    change 0 = (pairing g p) 0 (Y.val p)
    rw [map_zero, LinearMap.zero_apply]
  have hA (p : M) : pointDerivative C X.val p = 0 := by
    obtain ⟨e, he⟩ := RicciScalarBianchi.exists_orthonormal_basis g p
    have h := hBochner p e he
    have hlap : laplacian g C f p = 0 := by
      unfold laplacian
      rw [hgrad, GreenDivergenceCore.divergence_zero]
    rw [hlap, funext hb, scalarDerivative_const, zero_div, add_zero] at h
    have hnonneg (i : Fin n) :
        0 ≤ ∑ j, (hessian g C b p (e i) (e j)) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsum : (∑ i, ∑ j, (hessian g C b p (e i) (e j)) ^ 2) = 0 :=
      le_antisymm (by linarith [hRic p (X.val p)]) (Finset.sum_nonneg fun i _ => hnonneg i)
    have hentry (i j : Fin n) : hessian g C b p (e i) (e j) = 0 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp
        hsum i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
        hi j (Finset.mem_univ j)
      rw [pow_two, mul_self_eq_zero] at hj
      exact hj
    apply e.ext
    intro i
    rw [LinearMap.zero_apply]
    apply e.repr.injective
    ext j
    rw [map_zero, Finsupp.zero_apply, RicciScalarBianchi.orthonormal_repr g p e he,
      pairing_comm g p (e j) (pointDerivative C X.val p (e i))]
    exact hentry i j
  refine ⟨fun p => ?_, fun Y => ?_⟩
  · unfold hessian
    change (pairing g p).compl₁₂ (pointDerivative C X.val p) LinearMap.id = 0
    rw [hA]
    ext v w
    simp
  · apply Subtype.ext
    funext p
    rw [ConnectionForms.section_zero_apply, ← ConnectionForms.pointDerivative_global
      (tangentBundle S) C]
    change pointDerivative C X.val p (Y.val p) = 0
    rw [hA, LinearMap.zero_apply]

end Geo0701.ParallelGradient
