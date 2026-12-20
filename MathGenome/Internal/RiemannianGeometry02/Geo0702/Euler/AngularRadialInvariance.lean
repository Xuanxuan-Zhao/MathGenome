import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularRadialInvariance
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularRadialGeometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerPullbackNaturality
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.AngularRadialGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

namespace Geo0702.Euler.AngularRadialInvariance

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData SmoothManifolds.FrameData SmoothManifolds.MapData SmoothManifolds.PartitionData
open SmoothManifolds.TangentData (GlobalSmooth)
open P202.ConnectionData
open Specs.Geo0702.Euler.AngularForm Specs.Geo0702.Euler.ExteriorCalculus
  Specs.Geo0702.Euler.Pfaffian Specs.Geo0702.Euler.PfaffianAlgebra
  Specs.Geo0702.Euler.PfaffianVariation
open Specs.Geo0702.Euler.AngularRadialInvariance
open Specs.Geo0702.Euler.AngularRadialGeometry
open SmoothManifolds.TangentData SmoothManifolds.CovectorData SmoothManifolds.FormPullbackData
open SmoothManifolds.BundleOperationsData
open _root_.Geo0702.Euler.EulerFrameComparison (pullback_comp_equality)
open P202.Geometry.PullbackConnections
open Filter
open Module
open scoped Topology

universe u v

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

section IntegrandPullback

open Geo0702.Euler.PfaffianLocalAlgebra (polarizedPullback curvature_pullback)
open private pullback_cast from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra

variable {l : ℕ} {b : ModelKind} {N : Type u} [TopologicalSpace N]
  {T : SmoothManifold l b N} {f : N → M}

def pullbackMatrix (hf : IsSmoothMap T S f) {r k : ℕ} :
    SquareForms S r k →ₗ[ℝ] SquareForms T r k where
  toFun A := Matrix.of fun i j => pullbackValue f hf k (A i j)
  map_add' A C := Matrix.ext fun i j => (pullbackValue f hf k).map_add (A i j) (C i j)
  map_smul' t A := Matrix.ext fun i j => (pullbackValue f hf k).map_smul t (A i j)

theorem angularIntegrand_pullback (hf : IsSmoothMap T S f) {m : ℕ} (hm : 0 < m)
    (B : SquareForms S (2*m) 1) (Ω : SquareForms S (2*m) 2) :
    pullbackValue f hf (2*m-1) (angularIntegrand hm B Ω) =
      angularIntegrand hm (pullbackMatrix hf B) (pullbackMatrix hf Ω) := by
  cases m with
  | zero => omega
  | succ m =>
    let h : (∑ i, transgressionDegrees m i) = 2*(m+1)-1 := by
      rw [Fin.sum_univ_succ]
      simp [transgressionDegrees, Nat.mul_comm]
      omega
    simp only [angularIntegrand, transgressionIntegrand, map_smul]
    rw [pullback_cast f hf h, polarizedPullback f hf (transgressionDegrees m)]
    rfl

theorem angularIntegrand_affine_pullback (hf : IsSmoothMap T S f) {m : ℕ} (hm : 0 < m)
    (A₀ A₁ : SquareForms S (2*m) 1) (t : ℝ) :
    pullbackValue f hf (2*m-1)
      (angularIntegrand hm (A₁ - A₀) (curvatureMatrixValue (affineMatrix A₀ A₁ t))) =
        angularIntegrand hm (pullbackMatrix hf A₁ - pullbackMatrix hf A₀)
          (curvatureMatrixValue (affineMatrix (pullbackMatrix hf A₀) (pullbackMatrix hf A₁) t)) := by
  rw [angularIntegrand_pullback]
  apply congrArg₂ (angularIntegrand hm)
  · apply Matrix.ext
    intro i j
    change pullbackValue f hf 1 (A₁ i j - A₀ i j) =
      pullbackValue f hf 1 (A₁ i j) - pullbackValue f hf 1 (A₀ i j)
    exact map_sub (pullbackValue f hf 1) _ _
  have hcurv : pullbackMatrix hf (curvatureMatrixValue (affineMatrix A₀ A₁ t)) =
      curvatureMatrixValue (pullbackMatrix hf (affineMatrix A₀ A₁ t)) :=
    curvature_pullback f hf (affineMatrix A₀ A₁ t)
  refine hcurv.trans (congrArg curvatureMatrixValue ?_)
  have ha : pullbackMatrix hf (affineMatrix A₀ A₁ t) =
      affineMatrix (pullbackMatrix hf A₀) (pullbackMatrix hf A₁) t := by
    let L := pullbackMatrix (r := 2*m) (k := 1) hf
    change L (A₀ + t • (A₁ - A₀)) = L A₀ + t • (L A₁ - L A₀)
    calc
      _ = L A₀ + L (t • (A₁ - A₀)) := L.map_add _ _
      _ = L A₀ + t • L (A₁ - A₀) := congrArg (L A₀ + ·) (L.map_smul _ _)
      _ = _ := by
        apply congrArg (fun X => L A₀ + t • X)
        apply Matrix.ext
        intro i j
        change pullbackValue f hf 1 (A₁ i j - A₀ i j) =
          pullbackValue f hf 1 (A₁ i j) - pullbackValue f hf 1 (A₀ i j)
        exact map_sub (pullbackValue f hf 1) _ _
  exact ha

end IntegrandPullback

section PolynomialIntegral

variable {V W : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem polynomialIntegral_map {d : ℕ} {f : ℝ → V} {I : V}
    (h : IsPolynomialIntegral d f I) (L : V →ₗ[ℝ] W) :
    IsPolynomialIntegral d (fun t => L (f t)) (L I) := by
  obtain ⟨c, hf, hI⟩ := h
  refine ⟨fun j => L (c j), fun t => ?_, ?_⟩
  · simp only [hf t, map_sum, map_smul]
  · simp only [hI, map_sum, map_smul]

theorem polynomialIntegral_eval {d : ℕ} {f : ℝ → V} {I : V}
    (h : IsPolynomialIntegral d f I) (L : V →ₗ[ℝ] ℝ) :
    L I = ∫ t in (0 : ℝ)..1, L (f t) := by
  obtain ⟨c, hf, hI⟩ := h
  have heval (t : ℝ) : L (f t) = ∑ j : Fin d, t ^ j.val * L (c j) := by
    simp only [hf t, map_sum, map_smul, smul_eq_mul]
  simp only [heval, hI, map_sum, map_smul, smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_mul_const, integral_pow]
    simp [div_eq_mul_inv]
  · intro j _
    exact ((continuous_id.pow j.val).mul continuous_const).intervalIntegrable _ _

theorem polynomialIntegral_unique {d d' : ℕ} {f : ℝ → V} {I J : V}
    (hI : IsPolynomialIntegral d f I) (hJ : IsPolynomialIntegral d' f J) : I = J := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ (I - J)).mp
  intro L
  rw [map_sub, polynomialIntegral_eval hI L, polynomialIntegral_eval hJ L, sub_self]

private theorem polynomialIntegral_fixed {d : ℕ} {f : ℝ → V} {I : V}
    (hI : IsPolynomialIntegral d f I) (L : V →ₗ[ℝ] V)
    (hfix : ∀ t, L (f t) = f t) : I = L I := by
  have hfun : (fun t => L (f t)) = f := funext hfix
  have hL : IsPolynomialIntegral d f (L I) :=
    Eq.mp (congrArg (fun F => IsPolynomialIntegral d F (L I)) hfun)
      (polynomialIntegral_map hI L)
  exact polynomialIntegral_unique hI hL

end PolynomialIntegral

theorem affinePolynomialIntegral_pullback
    {l m : ℕ} {b : ModelKind} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold l b N} {f : N → M} (hf : IsSmoothMap T S f)
    (hm : 0 < m) (A₀ A₁ : SquareForms S (2*m) 1) {d : ℕ}
    {Ψ : smoothFormValue S (2*m-1)}
    (h : IsPolynomialIntegral d (fun t =>
      angularIntegrand hm (A₁ - A₀) (curvatureMatrixValue (affineMatrix A₀ A₁ t))) Ψ) :
    IsPolynomialIntegral d (fun t =>
      angularIntegrand hm (pullbackMatrix hf A₁ - pullbackMatrix hf A₀)
        (curvatureMatrixValue (affineMatrix (pullbackMatrix hf A₀) (pullbackMatrix hf A₁) t)))
      (pullbackValue f hf (2*m-1) Ψ) := by
  obtain ⟨c, hc, hΨ⟩ := h
  refine ⟨fun i => pullbackValue f hf (2*m-1) (c i), ?_, ?_⟩
  · intro t
    refine (angularIntegrand_affine_pullback hf hm A₀ A₁ t).symm.trans ?_
    simp only [hc t, map_sum, map_smul]
  · simp only [hΨ, map_sum, map_smul]

set_option backward.isDefEq.respectTransparency true in
private theorem affinePolynomialIntegral_invariant
    {f : M → M} (hf : IsSmoothMap S S f) {m d : ℕ} (hm : 0 < m)
    (A₀ A₁ : SquareForms S (2*m) 1)
    (h₀ : pullbackMatrix hf A₀ = A₀) (h₁ : pullbackMatrix hf A₁ = A₁)
    {Ψ : smoothFormValue S (2*m-1)}
    (h : IsPolynomialIntegral d (fun t =>
      angularIntegrand hm (A₁ - A₀) (curvatureMatrixValue (affineMatrix A₀ A₁ t))) Ψ) :
    Ψ = pullbackValue f hf (2*m-1) Ψ := by
  let integrand (A B : SquareForms S (2*m) 1) (t : ℝ) : smoothFormValue S (2*m-1) :=
    angularIntegrand hm (B - A) (curvatureMatrixValue (affineMatrix A B t))
  let L : smoothFormValue S (2*m-1) →ₗ[ℝ] smoothFormValue S (2*m-1) :=
    pullbackValue f hf (2*m-1)
  have hI : IsPolynomialIntegral d (integrand A₀ A₁) Ψ := h
  have hfix (t : ℝ) : L (integrand A₀ A₁ t) = integrand A₀ A₁ t := by
    calc
      _ = integrand (pullbackMatrix hf A₀) (pullbackMatrix hf A₁) t :=
        angularIntegrand_affine_pullback hf hm A₀ A₁ t
      _ = _ := congrArg₂ (fun A B : SquareForms S (2*m) 1 => integrand A B t) h₀ h₁
  exact polynomialIntegral_fixed (V := smoothFormValue S (2*m-1))
    (d := d) (f := integrand A₀ A₁) (I := Ψ) hI L hfix

section Differential

variable {l d : ℕ} {b c : ModelKind} {N X : Type u}
  [TopologicalSpace N] [TopologicalSpace X]
  {T : SmoothManifold l b N} {Q : SmoothManifold d c X}

private theorem differential_comp_eq {f : X → N} {h : N → M}
    (hf : IsSmoothMap Q T f) (hh : IsSmoothMap T S h)
    (hhf : IsSmoothMap Q S (h ∘ f)) (x : X) :
    (SmoothManifolds.differential T S h hh (f x)).comp
      (SmoothManifolds.differential Q T f hf x) =
    SmoothManifolds.differential Q S (h ∘ f) hhf x := by
  obtain ⟨L, _, hL⟩ := SmoothManifolds.differential_exists Q S _ hhf x
  exact (hL _ (SmoothManifolds.differential_comp Q T S f h hf hh x _ _
    (SmoothManifolds.differential_spec Q T f hf x)
    (SmoothManifolds.differential_spec T S h hh (f x)))).trans
    (hL _ (SmoothManifolds.differential_spec Q S _ hhf x)).symm

end Differential

section CorrectedMatrix

variable {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}
  {U : Set M} {hU : IsOpen U}

open SmoothManifolds.SectionExtension (totalSection)
open P202.Geometry.ConnectionForms (local_frame_representative pointDerivative_congr
  section_evaluation_surjective pointDerivative_global)

private theorem corrected_connectionForm
    (g : SmoothFiberMetric B) (D D₁ : Connection B) (s : Section B)
    (hc : ∀ X f z, (D₁.cov X f).val z = (D.cov X f).val z +
      correction g D s X z (f.val z))
    (e : LocalFrame B U hU) (q : U) (i j : Fin r) (v : TangentSpace S q.val) :
    connectionForm D₁ e q i j v = connectionForm D e q i j v +
      (e.basis q).equivFun
        (g.form q.val (pointDerivative D s.val q.val v) (e.basis q j) • s.val q.val -
         g.form q.val (s.val q.val) (e.basis q j) • pointDerivative D s.val q.val v) i := by
  obtain ⟨t, ht⟩ := local_frame_representative B e q
  obtain ⟨X, hX⟩ := section_evaluation_surjective (tangentBundle S) q.val v
  have htq : (t j).val q.val = e.basis q j := by
    rw [(ht j).self_of_nhds, SmoothManifolds.SectionExtension.totalSection_of_mem
      _ _ q.property, e.basis_eq]
  have hder (C : Connection B) :
      pointDerivative C (totalSection (e.section_ j)) q.val v = (C.cov X (t j)).val q.val := by
    have h := pointDerivative_congr B C (t j).val _ q.val
      ⟨t j, Eventually.of_forall (fun _ => rfl)⟩ (ht j)
    calc
      _ = pointDerivative C (t j).val q.val v := DFunLike.congr_fun h.symm v
      _ = _ := hX ▸ pointDerivative_global B C (t j) q.val X
  change (e.basis q).equivFun (pointDerivative D₁ (totalSection (e.section_ j)) q.val v) i =
    (e.basis q).equivFun (pointDerivative D (totalSection (e.section_ j)) q.val v) i + _
  rw [hder D₁, hder D, hc, map_add, Pi.add_apply]
  have h := hX ▸ pointDerivative_global B D s q.val X
  rw [h, htq]
  rfl

private theorem connectionMatrix_pullback_of_connectionForm
    (D : Connection B) (e : LocalFrame B U hU)
    (R : U → U) (hR : IsSmoothMap (frameDomainValue S U hU).manifold
      (frameDomainValue S U hU).manifold R)
    (h : let O := frameDomainValue S U hU
      ∀ q i j (v : TangentSpace O.manifold q),
        connectionForm D e (R q) i j
          (SmoothManifolds.differential O.manifold S Subtype.val O.smooth_inclusion (R q)
            (SmoothManifolds.differential O.manifold O.manifold R hR q v)) =
        connectionForm D e q i j
          (SmoothManifolds.differential O.manifold S Subtype.val O.smooth_inclusion q v)) :
    pullbackMatrix hR (connectionMatrixValue D e) = connectionMatrixValue D e := by
  let O := frameDomainValue S U hU
  let L := SmoothManifolds.differential O.manifold O.manifold R hR
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext q
  apply (exteriorPower.oneEquiv ℝ (CotangentFiber O.manifold q)).injective
  change exteriorPower.oneEquiv ℝ _
    (pullbackField O.manifold O.manifold R L (connectionMatrixValue D e i j).val q) = _
  rw [Geo06.FormPullback.pullback_one_conditional]
  change (exteriorPower.oneEquiv ℝ _ ((exteriorPower.oneEquiv ℝ _).symm
      ((connectionForm D e (R q) i j).comp _))).comp _ =
    exteriorPower.oneEquiv ℝ _ ((exteriorPower.oneEquiv ℝ _).symm
      ((connectionForm D e q i j).comp _))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro v
  exact h q i j v

end CorrectedMatrix

open private preimageOpen eq_at_of_restriction_eq
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerPullbackNaturality

section Radial
open SmoothManifolds.FrameData (coefficients totalize totalize_of_mem)
open SmoothManifolds.SectionExtension (totalSection)
open P202.Geometry.ConnectionForms (pointDerivative_congr local_frame_formula
  local_coefficients_representative)
open SmoothManifolds.PartitionData (ScalarContDiffAt)

variable {r l : ℕ} {b : ModelKind} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}
  {T : SmoothManifold l b (Punctured (r := r) (E := E))}

variable (g : SmoothFiberMetric B)

private abbrev normalize (z : (Punctured (r := r) (E := E))) : (Punctured (r := r) (E := E)) := (radialProjection g z).val

variable (hp : IsSmoothMap T S (projection (r := r) (E := E)))
  (P : PullbackBundle B T (projection (r := r) (E := E))) (C : Connection B)
  (hr : IsSmoothMap T T (normalize g))

private theorem normalizedVector_normalize (z : (Punctured (r := r) (E := E))) :
    normalizedVector g (normalize g z) = normalizedVector g z := by
  have h : g.form (projection z) (normalizedVector g z) (normalizedVector g z) = 1 :=
    (radialProjection g z).property
  change (Real.sqrt (g.form (projection z) (normalizedVector g z) (normalizedVector g z)))⁻¹ •
      normalizedVector g z = normalizedVector g z
  rw [h, Real.sqrt_one, inv_one, one_smul]

variable {U : Set M} (hU : IsOpen U) (e : LocalFrame B U hU)

private def normalizeDomain (q : (projection (r := r) (E := E) ⁻¹' U)) : (projection (r := r) (E := E) ⁻¹' U) := ⟨normalize g q.val, q.property⟩

private theorem normalizeDomain_smooth (h : IsSmoothMap T T (normalize g)) :
    let O := frameDomainValue T (projection (r := r) (E := E) ⁻¹' U) (preimageOpen (projection (r := r) (E := E)) hp hU)
    IsSmoothMap O.manifold O.manifold (normalizeDomain g (U := U)) := by
  let O := frameDomainValue T (projection (r := r) (E := E) ⁻¹' U) (preimageOpen (projection (r := r) (E := E)) hp hU)
  exact Geo06.DeRhamCoverExactSequence.open_subset_map_smooth
    (U := ⟨(projection (r := r) (E := E)) ⁻¹' U, preimageOpen (projection (r := r) (E := E)) hp hU⟩)
    (V := ⟨(projection (r := r) (E := E)) ⁻¹' U, preimageOpen (projection (r := r) (E := E)) hp hU⟩) O O (normalize g) h (fun _ hmem => hmem)

private theorem pullFrame_basis_normalize :
    letI : TopologicalSpace (Bundle.TotalSpace (Euclidean r) (fun z : Punctured (r := r) (E := E) => E (projection z))) :=
      P.space.topology
    let c : LocalFrame P.space.bundle (projection (r := r) (E := E) ⁻¹' U) (preimageOpen (projection (r := r) (E := E)) hp hU) :=
      pullFrame B (projection (r := r) (E := E)) hp P hU e
    ∀ q : (projection (r := r) (E := E)) ⁻¹' U, c.basis (normalizeDomain g (U := U) q) = c.basis q := by
  letI : TopologicalSpace (Bundle.TotalSpace (Euclidean r) (fun z : Punctured (r := r) (E := E) => E (projection z))) :=
      P.space.topology
  dsimp only
  intro q
  rfl

private theorem connectionForm_normalize :
    letI : TopologicalSpace (Bundle.TotalSpace (Euclidean r) (fun z : Punctured (r := r) (E := E) => E (projection z))) :=
      P.space.topology
    let D : Connection P.space.bundle := P202.Geometry.PullbackConnections.pullback B (projection (r := r) (E := E)) hp P C
    let c : LocalFrame P.space.bundle (projection (r := r) (E := E) ⁻¹' U) (preimageOpen (projection (r := r) (E := E)) hp hU) :=
      pullFrame B (projection (r := r) (E := E)) hp P hU e
    ∀ (q : (projection (r := r) (E := E) ⁻¹' U)) (i j : Fin r) (v : TangentSpace T q.val),
      connectionForm (B := P.space.bundle) D c (normalizeDomain g (U := U) q) i j
        (SmoothManifolds.differential T T (normalize g) hr q.val v) =
      connectionForm (B := P.space.bundle) D c q i j v := by
  letI : TopologicalSpace (Bundle.TotalSpace (Euclidean r) (fun z : Punctured (r := r) (E := E) => E (projection z))) :=
      P.space.topology
  let D : Connection P.space.bundle := P202.Geometry.PullbackConnections.pullback B (projection (r := r) (E := E)) hp P C
  let c : LocalFrame P.space.bundle (projection (r := r) (E := E) ⁻¹' U) (preimageOpen (projection (r := r) (E := E)) hp hU) :=
      pullFrame B (projection (r := r) (E := E)) hp P hU e
  dsimp only
  intro q i j v
  have h := frame_rule_of_isPullback B (projection (r := r) (E := E)) hp P C D (pullback_isPullback B (projection (r := r) (E := E)) hp P C)
    U hU (preimageOpen (projection (r := r) (E := E)) hp hU) e c (fun _ _ => rfl)
  rw [h, h]
  have hh := differential_comp_eq hr hp hp q.val
  exact congrArg (connectionForm C e ⟨(projection (r := r) (E := E)) q.val, q.property⟩ i j)
    (DFunLike.congr_fun hh v)

include hU e in
private theorem invariant_section_pointDerivative :
    letI : TopologicalSpace (Bundle.TotalSpace (Euclidean r) (fun z : Punctured (r := r) (E := E) => E (projection z))) :=
      P.space.topology
    let D : Connection P.space.bundle := P202.Geometry.PullbackConnections.pullback B (projection (r := r) (E := E)) hp P C
    ∀ (s : Section P.space.bundle),
      (∀ z, s.val z = normalizedVector g z) →
      ∀ (q : (projection (r := r) (E := E) ⁻¹' U)) (v : TangentSpace T q.val),
        pointDerivative (B := P.space.bundle) D s.val (normalize g q.val)
          (SmoothManifolds.differential T T (normalize g) hr q.val v) =
        pointDerivative (B := P.space.bundle) D s.val q.val v := by
  letI : TopologicalSpace (Bundle.TotalSpace (Euclidean r) (fun z : Punctured (r := r) (E := E) => E (projection z))) :=
      P.space.topology
  let D : Connection P.space.bundle := P202.Geometry.PullbackConnections.pullback B (projection (r := r) (E := E)) hp P C
  let c : LocalFrame P.space.bundle (projection (r := r) (E := E) ⁻¹' U) (preimageOpen (projection (r := r) (E := E)) hp hU) :=
      pullFrame B (projection (r := r) (E := E)) hp P hU e
  let hV := preimageOpen (projection (r := r) (E := E)) hp hU
  dsimp only
  intro s hs q v
  let t : LocalSection P.space.bundle (projection (r := r) (E := E) ⁻¹' U) hV := restrictGlobalSection s _ hV
  let q' := normalizeDomain g (U := U) q
  have hb : c.basis q' = c.basis q := pullFrame_basis_normalize g hp P hU e q
  have hs' (z : (Punctured (r := r) (E := E))) : s.val (normalize g z) = s.val z :=
    (hs (normalize g z)).trans ((normalizedVector_normalize g z).trans (hs z).symm)
  let extended := totalSection (E := fun z : Punctured (r := r) (E := E) => E (projection z)) t.val
  have ht (z : projection (r := r) (E := E) ⁻¹' U) : extended z.val = s.val z.val :=
    SmoothManifolds.SectionExtension.totalSection_of_mem
      (E := fun z : Punctured (r := r) (E := E) => E (projection z)) t.val z.val z.property
  have hd (z : projection (r := r) (E := E) ⁻¹' U) :
      pointDerivative D s.val z.val = pointDerivative D extended z.val := by
    apply pointDerivative_congr P.space.bundle D _ _ z.val
      ⟨s, Eventually.of_forall (fun _ => rfl)⟩
    filter_upwards [hV.mem_nhds z.property] with w hw
    exact (ht ⟨w, hw⟩).symm
  have hcoeff (i : Fin r) (z : (projection (r := r) (E := E) ⁻¹' U)) :
      coefficients c t.val (normalizeDomain g (U := U) z) i =
      coefficients c t.val z i := by
    change (c.basis (normalizeDomain g (U := U) z)).equivFun (s.val (normalize g z.val)) i =
      (c.basis z).equivFun (s.val z.val) i
    have heq : c.basis (normalizeDomain g (U := U) z) = c.basis z :=
      pullFrame_basis_normalize g hp P hU e z
    rw [heq, hs' z.val]
    rfl
  apply (c.basis q).equivFun.injective
  funext i
  change (c.basis q).equivFun (pointDerivative (B := P.space.bundle) D s.val q'.val
    (SmoothManifolds.differential T T (normalize g) hr q.val v)) i = _
  rw [hd q', hd q]
  conv_lhs => rw [← hb]
  let L := SmoothManifolds.differential T T (normalize g) hr q.val
  have hleft := local_frame_formula P.space.bundle D c t q' (L v) i
  have hright := local_frame_formula P.space.bundle D c t q v i
  refine hleft.trans (Eq.trans ?_ hright.symm)
  have hΓ (j : Fin r) : connectionForm D c q' i j (L v) = connectionForm D c q i j v :=
    connectionForm_normalize g hp P C hr hU e q i j v
  simp only [hΓ, show coefficients c t.val q' = coefficients c t.val q from
    funext fun j => hcoeff j q]
  congr 1
  let coefficient (z : projection (r := r) (E := E) ⁻¹' U) := coefficients c t.val z i
  let f := totalize coefficient
  obtain ⟨F, hF⟩ := local_coefficients_representative P.space.bundle c t.val t.property q'
  have hf : ScalarContDiffAt (⊤ : ℕ∞) T.smoothStructure.val f q'.val :=
    SmoothManifolds.ScalarContDiffAt.congr ((SmoothManifolds.mem_globalSmoothAlgebra_iff T _).mp
      (F i).property q'.val) (hF i)
  change scalarDerivative T f q'.val (L v) = scalarDerivative T f q.val v
  have hscalar := scalar_chain_local (normalize g) hr f q.val hf v
  refine hscalar.symm.trans ?_
  have heq : (fun z => f (normalize g z)) =ᶠ[𝓝 q.val] f := by
    filter_upwards [(preimageOpen (projection (r := r) (E := E)) hp hU).mem_nhds q.property] with w hw
    have hw' : normalize g w ∈ projection (r := r) (E := E) ⁻¹' U := hw
    exact (totalize_of_mem coefficient (normalize g w) hw').trans
      ((hcoeff i ⟨w, hw⟩).trans (totalize_of_mem coefficient w hw).symm)
  have hf' := (hr q.val).1.tendsto.eventually (hF i)
  exact DFunLike.congr_fun
    (scalarDerivative_congr (S := T) _ _ _ ⟨pullScalar (normalize g) hr (F i), hf'⟩ heq) v

include hr in
private theorem radial_connectionMatrices :
    letI : TopologicalSpace (Bundle.TotalSpace (Euclidean r) (fun z : Punctured (r := r) (E := E) => E (projection z))) :=
      P.space.topology
    let D : Connection P.space.bundle := P202.Geometry.PullbackConnections.pullback B (projection (r := r) (E := E)) hp P C
    let c : LocalFrame P.space.bundle (projection (r := r) (E := E) ⁻¹' U) (preimageOpen (projection (r := r) (E := E)) hp hU) :=
      pullFrame B (projection (r := r) (E := E)) hp P hU e
    ∀ (g' : SmoothFiberMetric P.space.bundle) (s : Section P.space.bundle)
      (D₁ : Connection P.space.bundle),
      (∀ z, g'.form z = g.form (projection z)) →
      (∀ z, s.val z = normalizedVector g z) →
      (∀ (X : Field T) (f : Section P.space.bundle) (z : (Punctured (r := r) (E := E))),
        (D₁.cov X f).val z = (D.cov X f).val z +
        correction g' D s X z (f.val z)) →
      let O := frameDomainValue T (projection (r := r) (E := E) ⁻¹' U) (preimageOpen (projection (r := r) (E := E)) hp hU)
      ∀ (hR : IsSmoothMap O.manifold O.manifold (normalizeDomain g (U := U))),
      pullbackMatrix hR (connectionMatrixValue (B := P.space.bundle) D c) = connectionMatrixValue (B := P.space.bundle) D c ∧
      pullbackMatrix hR (connectionMatrixValue (B := P.space.bundle) D₁ c) = connectionMatrixValue (B := P.space.bundle) D₁ c := by
  letI : TopologicalSpace (Bundle.TotalSpace (Euclidean r) (fun z : Punctured (r := r) (E := E) => E (projection z))) :=
      P.space.topology
  let D : Connection P.space.bundle := P202.Geometry.PullbackConnections.pullback B (projection (r := r) (E := E)) hp P C
  let c : LocalFrame P.space.bundle (projection (r := r) (E := E) ⁻¹' U) (preimageOpen (projection (r := r) (E := E)) hp hU) :=
      pullFrame B (projection (r := r) (E := E)) hp P hU e
  let O := frameDomainValue T (projection (r := r) (E := E) ⁻¹' U) (preimageOpen (projection (r := r) (E := E)) hp hU)
  dsimp only
  intro g' s D₁ hg hs hc hR
  let R := normalizeDomain g (U := U)
  let incl : (projection (r := r) (E := E) ⁻¹' U) → (Punctured (r := r) (E := E)) := Subtype.val
  let hi := O.smooth_inclusion
  have hcomp : IsSmoothMap O.manifold T (normalize g ∘ incl) :=
    SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      T.smoothStructure.property.1.1 _ _ hi hr
  have hchain (q : (projection (r := r) (E := E) ⁻¹' U)) (v : TangentSpace O.manifold q) :
      SmoothManifolds.differential O.manifold T incl hi (R q)
        (SmoothManifolds.differential O.manifold O.manifold R hR q v) =
      SmoothManifolds.differential T T (normalize g) hr q.val
        (SmoothManifolds.differential O.manifold T incl hi q v) := by
    have h₁ := differential_comp_eq hR hi hcomp q
    have h₂ := differential_comp_eq hi hr hcomp q
    exact DFunLike.congr_fun (h₁.trans h₂.symm) v
  refine ⟨connectionMatrix_pullback_of_connectionForm (B := P.space.bundle) D c R hR ?_,
    connectionMatrix_pullback_of_connectionForm D₁ c R hR ?_⟩
  · dsimp only
    intro q i j v
    rw [hchain]
    exact connectionForm_normalize g hp P C hr hU e q i j _
  · dsimp only
    intro q i j v
    rw [hchain]
    rw [corrected_connectionForm g' D D₁ s hc, corrected_connectionForm g' D D₁ s hc]
    let w := SmoothManifolds.differential O.manifold T incl hi q v
    let w' := SmoothManifolds.differential T T (normalize g) hr q.val w
    have hA : connectionForm D c (R q) i j w' = connectionForm D c q i j w :=
      connectionForm_normalize g hp P C hr hU e q i j w
    have hθ : pointDerivative D s.val (R q).val w' = pointDerivative D s.val q.val w :=
      invariant_section_pointDerivative g hp P C hr hU e s hs q w
    have hb : c.basis (R q) = c.basis q := pullFrame_basis_normalize g hp P hU e q
    have hg' : g'.form (R q).val = g'.form q.val :=
      (hg _).trans (hg q.val).symm
    have hsq : s.val (R q).val = s.val q.val :=
      (hs _).trans ((normalizedVector_normalize g q.val).trans (hs _).symm)
    rw [hA, hθ, hb, hg', hsq]
    rfl

end Radial

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency true in
private theorem radialPullback_core
    {l m : ℕ} {b : ModelKind} {ι : Type v} {E : M → Type u}
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℝ (E z)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    {T : SmoothManifold l b (Punctured (r := 2*m) (E := E))}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : _root_.Geo0702.FrameData.BundleOrientation B)
    (C : Connection B) (hp : IsSmoothMap T S (projection (r := 2*m) (E := E)))
    (P : PullbackBundle B T (projection (r := 2*m) (E := E)))
    (hR : IsSmoothMap T T (normalize g)) :
    letI : TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m))
      (fun z : Punctured (r := 2*m) (E := E) => E (projection z))) := P.space.topology
    let D : Connection P.space.bundle :=
      P202.Geometry.PullbackConnections.pullback B projection hp P C
    ∀ (g' : SmoothFiberMetric P.space.bundle)
      (o' : _root_.Geo0702.FrameData.BundleOrientation P.space.bundle)
      (s : Section P.space.bundle) (D₁ : Connection P.space.bundle)
      (Ψ : smoothFormValue T (2*m-1)),
      (∀ z, g'.form z = g.form (projection z)) →
      (∀ z, o'.fiber z = o.fiber (projection z)) →
      (∀ z, s.val z = normalizedVector g z) →
      (∀ (X : Field T) (f : Section P.space.bundle) (z : Punctured (r := 2*m) (E := E)),
        (D₁.cov X f).val z = (D.cov X f).val z + correction g' D s X z (f.val z)) →
      (∀ U hV (e : LocalFrame P.space.bundle U hV),
        isPositiveOrthonormalValue g' o' e →
        IsPolynomialIntegral (2*m-1) (fun t =>
          let A₀ := connectionMatrixValue D e
          let A₁ := connectionMatrixValue D₁ e
          angularIntegrand hm (A₁ - A₀) (curvatureMatrixValue (affineMatrix A₀ A₁ t)))
          (pullbackValue Subtype.val
            (frameDomainValue T U hV).smooth_inclusion (2*m-1) Ψ)) →
      Ψ = pullbackValue (normalize g) hR (2*m-1) Ψ := by
  letI : TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m))
      (fun z : Punctured (r := 2*m) (E := E) => E (projection z))) := P.space.topology
  let D : Connection P.space.bundle :=
    P202.Geometry.PullbackConnections.pullback B projection hp P C
  dsimp only
  intro g' o' s D₁ Ψ hg ho hs hc hΨ
  let p := projection (r := 2*m) (E := E)
  let R := normalize g
  apply Subtype.ext
  funext z
  obtain ⟨j, hj⟩ := Geo0702.Euler.EulerGlobalAssembly.positiveDomain_cover g o (p z)
  let U : Set M := j.1
  let hV := preimageOpen p hp j.1.isOpen
  let c : LocalFrame P.space.bundle (p ⁻¹' U) hV :=
    pullFrame B p hp P j.1.isOpen j.2.val
  let O := frameDomainValue T (p ⁻¹' U) hV
  let incl : (p ⁻¹' U) → Punctured (r := 2*m) (E := E) := Subtype.val
  let hi := O.smooth_inclusion
  let R_U := normalizeDomain g (U := U)
  let hR_U : IsSmoothMap O.manifold O.manifold R_U :=
    normalizeDomain_smooth g hp j.1.isOpen hR
  have hpos : isPositiveOrthonormalValue g' o' c := by
    intro q
    change ((∀ i k, g'.form q.val (j.2.val.basis ⟨p q.val, q.property⟩ i)
      (j.2.val.basis ⟨p q.val, q.property⟩ k) = if i = k then 1 else 0) ∧
      (j.2.val.basis ⟨p q.val, q.property⟩).orientation = o'.fiber q.val)
    rw [hg q.val, ho q.val]
    exact j.2.property ⟨p q.val, q.property⟩
  have hI := hΨ (p ⁻¹' U) hV c hpos
  let A₀ : SquareForms O.manifold (2*m) 1 := connectionMatrixValue D c
  let A₁ : SquareForms O.manifold (2*m) 1 := connectionMatrixValue D₁ c
  let Ψ_U := pullbackValue incl hi (2*m-1) Ψ
  let L := pullbackMatrix (S := O.manifold) (T := O.manifold) (f := R_U)
    (r := 2*m) (k := 1) hR_U
  have hA : L A₀ = A₀ ∧ L A₁ = A₁ :=
    radial_connectionMatrices (T := T) (U := U) g hp P C hR j.1.isOpen j.2.val
      g' s D₁ hg hs hc hR_U
  have hEq : Ψ_U = pullbackValue R_U hR_U (2*m-1) Ψ_U :=
    affinePolynomialIntegral_invariant (S := O.manifold) (f := R_U) hR_U hm A₀ A₁ hA.1 hA.2 hI
  have hcomp : IsSmoothMap O.manifold T (R ∘ incl) :=
    SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      T.smoothStructure.property.1.1 _ _ hi hR
  have hSquare :
      pullbackValue incl hi (2*m-1) (pullbackValue R hR (2*m-1) Ψ) =
      pullbackValue R_U hR_U (2*m-1) Ψ_U :=
    (pullback_comp_equality incl R hi hR hcomp _ Ψ).trans
      (pullback_comp_equality R_U incl hR_U hi hcomp _ Ψ).symm
  exact eq_at_of_restriction_eq (V := ⟨p ⁻¹' U, hV⟩) O Ψ
    (pullbackValue R hR (2*m-1) Ψ) (hEq.trans hSquare.symm) ⟨z,hj⟩

/-- Radial pullback invariance, conditional on smoothness of radial
normalization as an endomorphism of the punctured total space. -/
theorem radialPullback_eq_conditional
    (radialSmooth : RadialProjectionPuncturedSmooth.{u,v}) :
    radialPullbackEqType.{u,v} := by
  intro n m a M _ S ι E _ _ _ B hm g o C hU T p hp P D g' o' s D₁ Ψ hg ho hs hc hΨ
  let hr : IsSmoothMap T T (normalize g) := radialSmooth g hU
  exact ⟨hr, radialPullback_core hm g o C hp P hr g' o' s D₁ Ψ hg ho hs hc hΨ⟩

end Geo0702.Euler.AngularRadialInvariance

universe v8_closure_96ac89cdb964ad3e_u0 v8_closure_96ac89cdb964ad3e_u1
theorem _root_.«Geo0702».«Euler».«AngularRadialInvariance».«radialPullback_eq» : _root_.«Specs».«Geo0702».«Euler».«AngularRadialInvariance».«radialPullbackEqType».{v8_closure_96ac89cdb964ad3e_u0, v8_closure_96ac89cdb964ad3e_u1} :=
  @_root_.«Geo0702».«Euler».«AngularRadialInvariance».«radialPullback_eq_conditional».{v8_closure_96ac89cdb964ad3e_u0, v8_closure_96ac89cdb964ad3e_u1} (@_root_.«Geo0702».«Euler».«AngularRadialGeometry».«radialProjection_punctured_smooth».{v8_closure_96ac89cdb964ad3e_u0, v8_closure_96ac89cdb964ad3e_u1})
