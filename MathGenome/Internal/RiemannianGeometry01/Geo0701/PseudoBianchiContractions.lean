import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoBianchiContractions
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoCurvatureDerivative
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoTraceDerivative
import MathGenome.Internal.RiemannianGeometry01.Geo0701.MetricContractions
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.PseudoBianchiContractions

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.SecondBianchiData
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)
open P202.Geometry.RicciScalarBianchi (ricci_derivative_rule curvatureEndomorphism)
open Geo0701.PseudoMetricData.Specs
  (PseudoMetric IsLeviCivita curvatureTensor metricTrace ricci scalarCurvature sharp)
open Geo0701.PseudoCurvatureDerivative.Specs (curvatureDerivative)
open Geo0701.PseudoCovariantForms.Specs (derivative divergence firstTwoSlice)
open Geo0701.MetricTensorAlgebra.Specs (IsAlgebraicCurvature)

open private ricci_eq_trace raise raise_pairing from MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoTraceDerivative

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

noncomputable def curvatureDivergence : Specs.curvatureDivergenceType.{u} :=
  @Specs.curvatureDivergence

theorem ricci_derivative_eq_contraction : Specs.ricci_derivative_eq_contractionType.{u} := by
  intro n M _ S g C p d y t
  let X := fieldLift (S := S) p d
  let Y := fieldLift (S := S) p y
  let Z := fieldLift (S := S) p t
  have h := ricci_derivative_rule C (curvatureTensor C) X Y Z p
  simp only [← ricci_eq_trace g C, X, Y, Z, fieldLift_value] at h
  exact h.symm

private theorem ricci_derivative_eq_metricTrace
    (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (p : M) (d y t : TangentSpace S p) :
    derivative C (ricci g C) p d y t =
      metricTrace g p (Geo0701.MetricTensorAlgebra.Specs.contractionSlices
        Geo0701.MetricTensorAlgebra.Specs.ricciSlots (curvatureDerivative g C p d) ![y, t]) := by
  let : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  let A := curvatureEndomorphism (covariantDerivative C (curvatureTensor C) p d) y t
  let B := Geo0701.MetricTensorAlgebra.Specs.contractionSlices
    Geo0701.MetricTensorAlgebra.Specs.ricciSlots (curvatureDerivative g C p d) ![y, t]
  rw [ricci_derivative_eq_contraction]
  change LinearMap.trace ℝ (TangentSpace S p) A =
    LinearMap.trace ℝ (TangentSpace S p) (raise g p B)
  congr 1
  apply LinearMap.ext
  intro a
  apply (sharp g p).symm.injective
  apply LinearMap.ext
  intro b
  change g.form p (A a) b = g.form p (raise g p B a) b
  rw [raise_pairing]
  rfl

private theorem trace_signed (g : PseudoMetric S) (p : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace S p)) (ε : ι → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hb : ∀ i j, g.form p (b i) (b j) = if i = j then ε i else 0)
    (B : LinearMap.BilinForm ℝ (TangentSpace S p)) :
    metricTrace g p B = ∑ i, ε i * B (b i) (b i) := by
  let : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  unfold metricTrace
  exact @Geo0701.MetricContractions.metricTrace_eq_sum_signed (TangentSpace S p)
    inferInstance inferInstance (SmoothManifolds.tangent_dimension S p).1
    ι inferInstance inferInstance (g.form p) (g.nondegenerate p) b ε hε hb B

private theorem ricci_derivative_signed (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (p : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace S p)) (ε : ι → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hb : ∀ i j, g.form p (b i) (b j) = if i = j then ε i else 0)
    (d y t : TangentSpace S p) :
    derivative C (ricci g C) p d y t =
      ∑ i, ε i * curvatureDerivative g C p d ![b i, y, b i, t] := by
  rw [ricci_derivative_eq_metricTrace, trace_signed g p b ε hε hb]
  rfl

theorem curvature_divergence : Specs.curvature_divergenceType.{u} := by
  intro n M _ S g C hC p x y t
  let : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  obtain ⟨b, ε, hε, hb⟩ := Geo0701.MetricContractions.exists_signedOrthonormalBasis (V := TangentSpace S p)
    (g.form p) (g.nondegenerate p) ⟨g.symmetric p⟩
  let D := curvatureDerivative g C p
  have hAlg (d : TangentSpace S p) : IsAlgebraicCurvature (D d) :=
    Geo0701.PseudoCurvatureDerivative.curvatureDerivative_algebraic g C hC p d
  have h (a : TangentSpace S p) :
      D a ![x, y, a, t] = D x ![a, y, a, t] - D y ![a, x, a, t] := by
    have hc : D a ![x, y, a, t] + D x ![y, a, a, t] + D y ![a, x, a, t] = 0 :=
      Geo0701.PseudoCurvatureDerivative.curvatureDerivative_second_bianchi g C hC p a x y a t
    rw [(hAlg x).1 a y a t] at hc
    linarith
  change metricTrace g p (Specs.derivativeThirdSlice D x y t) = _
  rw [trace_signed g p b ε hε hb, ricci_derivative_signed g C p b ε hε hb,
    ricci_derivative_signed g C p b ε hε hb, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ε i * D (b i) ![x, y, b i, t] =
    ε i * D x ![b i, y, b i, t] - ε i * D y ![b i, x, b i, t]
  rw [h, mul_sub]

theorem contracted_bianchi : Specs.contracted_bianchiType.{u} := by
  intro n M _ S g C hC p z
  let : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  obtain ⟨b, ε, hε, hb⟩ := Geo0701.MetricContractions.exists_signedOrthonormalBasis (V := TangentSpace S p)
    (g.form p) (g.nondegenerate p) ⟨g.symmetric p⟩
  let D := curvatureDerivative g C p
  let r := derivative C (ricci g C) p
  have hAlg (d : TangentSpace S p) : IsAlgebraicCurvature (D d) :=
    Geo0701.PseudoCurvatureDerivative.curvatureDerivative_algebraic g C hC p d
  have hr (d y t : TangentSpace S p) :
      r d y t = ∑ i, ε i * D d ![b i, y, b i, t] :=
    ricci_derivative_signed g C p b ε hε hb d y t
  have hsym (d y t : TangentSpace S p) : r d y t = r d t y := by
    rw [hr, hr]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hAlg d).2.2.1 (b i) t (b i) y]
  obtain ⟨T, hT, _⟩ := Geo0701.PseudoCovariantForms.derivative_tensor C (ricci g C)
    (Geo0701.PseudoTraceDerivative.ricci_smooth g C)
  obtain ⟨B, hB, hScal⟩ := Geo0701.PseudoTraceDerivative.scalar_derivative g C hC p z
  have hdiv : divergence g C (ricci g C) p z = ∑ i, ε i * r (b i) (b i) z := by
    rw [Geo0701.PseudoCovariantForms.divergence_eq_trace g C (ricci g C) p (T.val p) (hT p),
      trace_signed g p b ε hε hb]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun s => ε i * s) (hT p (b i) (b i) z)
  rw [hdiv, hScal, trace_signed g p b ε hε hb]
  simp only [hB]
  have hleft (a : TangentSpace S p) :
      Specs.curvatureDivergence g p D a z a =
        -(∑ j, ε j * D (b j) ![a, b j, a, z]) := by
    change metricTrace g p (Specs.derivativeThirdSlice D a z a) = _
    rw [trace_signed g p b ε hε hb, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change ε j * D (b j) ![a, z, b j, a] = -(ε j * D (b j) ![a, b j, a, z])
    rw [(hAlg (b j)).2.2.1 (b j) a a z, (hAlg (b j)).1 a (b j) a z, mul_neg]
  have hsum (i : Fin (Module.finrank ℝ (TangentSpace S p))) :
      ε i * (-(∑ j, ε j * D (b j) ![b i, b j, b i, z])) =
        ε i * (r (b i) (b i) z - r z (b i) (b i)) := by
    rw [← hleft, curvature_divergence g C hC p]
    change ε i * (r (b i) z (b i) - r z (b i) (b i)) = _
    rw [hsym (b i) z (b i)]
  have htotal := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hsum i)
  simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at htotal
  have hswap :
      (∑ i, ε i * ∑ j, ε j * D (b j) ![b i, b j, b i, z]) =
        ∑ j, ε j * r (b j) (b j) z := by
    simp only [hr, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hswap] at htotal
  change (∑ i, ε i * r (b i) (b i) z) = 1 / 2 * ∑ i, ε i * r z (b i) (b i)
  linarith

end Geo0701.PseudoBianchiContractions
