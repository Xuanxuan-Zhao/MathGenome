import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ScalarShapeRigidity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarDensityComparison

set_option autoImplicit false

open scoped BigOperators Topology ENNReal
open SmoothManifolds.ModelData
open P202.MetricData P202.JacobiMatrixData P202.RicciData
open P202.Geometry.PolarDensityComparison (operatorTrace operatorTrace_apply normal_curvature_trace)

namespace Geo0701.ScalarShapeRigidity

universe u

private theorem eq_zero_of_trace_square_nonpos {m : ℕ} (V : Operator m)
    (hV : ∀ x y, (∑ i, V x i * y i) = ∑ i, x i * V y i)
    (htrace : operatorTrace m (V * V) ≤ 0) : V = 0 := by
  classical
  let b := Pi.basisFun ℝ (Fin m)
  let A := LinearMap.toMatrix b b V.toLinearMap
  have hA (i j : Fin m) : A i j = A j i := by
    simpa [A, b, LinearMap.toMatrix_apply, Pi.single_apply] using
      hV (Pi.single j 1) (Pi.single i 1)
  rw [operatorTrace_apply, LinearMap.trace_eq_matrix_trace ℝ b] at htrace
  change Matrix.trace (LinearMap.toMatrix b b (V.toLinearMap * V.toLinearMap)) ≤ 0 at htrace
  rw [LinearMap.toMatrix_mul] at htrace
  change Matrix.trace (A * A) ≤ 0 at htrace
  have hsum : Matrix.trace (A * A) = ∑ i, ∑ j, A i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [← hA i j, pow_two]
  rw [hsum] at htrace
  have hzero : (∑ i, ∑ j, A i j ^ 2) = 0 :=
    le_antisymm htrace (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hAz : A = 0 := by
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))).mp hzero i (Finset.mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (A i j))).mp
      hi j (Finset.mem_univ _)
    simpa using hj
  apply ContinuousLinearMap.coe_injective
  apply (LinearMap.toMatrix b b).injective
  change A = LinearMap.toMatrix b b 0
  rw [map_zero]
  exact hAz

private theorem operatorTrace_one (m : ℕ) : operatorTrace m (1 : Operator m) = (m : ℝ) := by
  rw [operatorTrace_apply]
  change LinearMap.trace ℝ (Fin m → ℝ) 1 = _
  simp [LinearMap.trace_one]

theorem eq_of_trace_eq : Specs.Geo0701.ScalarShapeRigidity.eq_of_trace_eqType.{u} := by
  intro n M _ S g _ C hC R hR I q hq h0 hunit D hD k r _ hr hdom hbij hRic htr t ht
  let m := n - 1
  let U := riccati D t
  let c := ModelFunctions.comparisonCotangent k t
  let ρ := ricci R (q t).1 (q t).2 (q t).2
  have hmodel : t ∈ ModelFunctions.comparisonInterval k :=
    (ModelFunctions.mem_comparisonInterval k t).2
      ⟨ht.1, (ENNReal.ofReal_lt_ofReal_iff (ht.1.trans ht.2)).2 ht.2 |>.trans_le hr⟩
  have hcurv := normal_curvature_trace g C R hR D hD t (hdom ht) (hunit t (hdom ht))
  have hder := P202.Geometry.JacobiMatrix.riccati_derivative_of_bijective D t (hdom ht) (hbij t ht)
  have hTraceDer : HasDerivAt (fun s => operatorTrace m (riccati D s))
      (-(operatorTrace m (U * U) + ρ)) t := by
    have hdtr := (operatorTrace m).hasFDerivAt.comp_hasDerivAt t hder
    change HasDerivAt (fun s => operatorTrace m (riccati D s))
      (operatorTrace m (-(U * U + D.curvature t))) t at hdtr
    rw [map_neg, map_add, operatorTrace_apply (D.curvature t), hcurv] at hdtr
    exact hdtr
  have hModelDer : HasDerivAt (fun s => (m : ℝ) * ModelFunctions.comparisonCotangent k s)
      ((m : ℝ) * (-(c ^ 2) - k)) t :=
    (ModelIdentities.hasDerivAt_comparisonCotangent hmodel).const_mul _
  have hevent : (fun s => (m : ℝ) * ModelFunctions.comparisonCotangent k s) =ᶠ[𝓝 t]
      (fun s => operatorTrace m (riccati D s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (htr s hs).symm
  have hdiff := (hModelDer.congr_of_eventuallyEq hevent.symm).unique hTraceDer
  have hself (x y : Euclidean m) : (∑ i, U x i * y i) = ∑ i, x i * U y i := by
    simpa only [hD.1 t (hdom ht)] using
      P202.Geometry.JacobiMatrix.riccati_self_adjoint_of_bijective
        g C hC R hR I q hq h0 D t (hdom ht) (hbij t ht) x y
  let V := U - c • (1 : Operator m)
  have hV (x y : Euclidean m) : (∑ i, V x i * y i) = ∑ i, x i * V y i := by
    simp only [V, sub_apply, smul_apply, one_apply_eq_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, mul_sub, Finset.sum_sub_distrib, hself x y]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have htrU : operatorTrace m U = (m : ℝ) * c := htr t ht
  have hsquare : operatorTrace m (V * V) = operatorTrace m (U * U) - (m : ℝ) * c ^ 2 := by
    simp only [V, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      map_sub, map_smul, smul_eq_mul, operatorTrace_one, htrU]
    ring
  have hRic' : (m : ℝ) * k ≤ ρ := hRic t ht
  have hz := eq_zero_of_trace_square_nonpos V hV (by linarith only [hsquare, hRic', hdiff])
  have hscalar : U = c • (1 : Operator m) := sub_eq_zero.mp hz
  rw [hz, zero_mul, map_zero] at hsquare
  exact ⟨hscalar, by linarith only [hsquare, hdiff]⟩

end Geo0701.ScalarShapeRigidity
