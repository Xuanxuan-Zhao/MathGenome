import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoBianchiContractions

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
/-! The Weyl divergence in the slot and sign conventions of C02.13. -/

namespace Geo0701.WeylDivergence.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData
open P202.Geometry.CurvatureAlgebra (fieldLift)
open Geo0701.PseudoMetricData.Specs
open Geo0701.PseudoCovariantForms.Specs (IsSmooth derivative divergence cotton)
open Geo0701.MetricTensorAlgebra.Specs (CovariantFour)
open Geo0701.PseudoCurvatureDerivative.Specs (curvatureDerivative)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- The scalar evaluation rule for a covariant four-tensor, with one correction per slot. -/
noncomputable def fourDerivativeEval (C : Connection (tangentBundle S))
    (F : (q : M) → CovariantFour (TangentSpace S q)) (D X Y Z T : Field S) (p : M) : ℝ :=
  scalarDerivative S (fun q => F q ![X.val q, Y.val q, Z.val q, T.val q]) p (D.val p) -
    F p ![(C.cov D X).val p, Y.val p, Z.val p, T.val p] -
    F p ![X.val p, (C.cov D Y).val p, Z.val p, T.val p] -
    F p ![X.val p, Y.val p, (C.cov D Z).val p, T.val p] -
    F p ![X.val p, Y.val p, Z.val p, (C.cov D T).val p]

/-- Reference evaluation of the Weyl derivative on tangent vectors. -/
noncomputable def weylDerivative (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hn : 3 ≤ n) (p : M) (d x y z t : TangentSpace S p) : ℝ :=
  fourDerivativeEval (S := S) C (weyl g C hn) (fieldLift (S := S) p d) (fieldLift (S := S) p x) (fieldLift (S := S) p y)
    (fieldLift (S := S) p z) (fieldLift (S := S) p t) p

/-- The directional covariant derivative of Schouten wedged with the metric,
evaluated in the order (i,j,k,l). -/
noncomputable def schoutenDerivativeWedge (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hn : 3 ≤ n) (p : M) (d x y z t : TangentSpace S p) : ℝ :=
  let D := derivative C (schouten g C hn) p d
  D x z * g.form p y t + g.form p x z * D y t -
    D x t * g.form p y z - g.form p x t * D y z

local instance tangentFiniteDimensional (p : M) : FiniteDimensional ℝ (TangentSpace S p) :=
  (SmoothManifolds.tangent_dimension S p).1

/-- Inverse-metric contraction of the derivative direction against the third Weyl slot. -/
noncomputable def weylDivergence (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hn : 3 ≤ n) (p : M) (x y t : TangentSpace S p) : ℝ :=
  letI : Module.Free ℝ (TangentSpace S p) := Module.Free.of_divisionRing ℝ (TangentSpace S p)
  let b := Module.finBasis ℝ (TangentSpace S p)
  ∑ i, weylDerivative g C hn p (b i) x y (sharp g p (b.coord i)) t

abbrev weylDerivativeType := type_of% (@weylDerivative)
abbrev weylDivergenceType := type_of% (@weylDivergence)

def schouten_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ hn : 3 ≤ n, IsSmooth (schouten g C hn)

def weyl_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (hn : 3 ≤ n) (X Y Z T : Field S),
      (fun p => weyl g C hn p ![X.val p, Y.val p, Z.val p, T.val p]) ∈
        SmoothManifolds.globalSmoothAlgebra S

def schouten_divergenceType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (hn : 3 ≤ n) (p : M) (z : TangentSpace S p),
      divergence g C (schouten g C hn) p z =
        scalarDerivative S (fun q => metricTrace g q (schouten g C hn q)) p z

def weylDerivative_ruleType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (hn : 3 ≤ n) (D X Y Z T : Field S) (p : M),
      weylDerivative g C hn p (D.val p) (X.val p) (Y.val p) (Z.val p) (T.val p) =
        fourDerivativeEval C (weyl g C hn) D X Y Z T p

def weylDerivative_eq_subType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (hn : 3 ≤ n) (p : M) (d x y z t : TangentSpace S p),
      weylDerivative g C hn p d x y z t =
        curvatureDerivative g C p d ![x, y, z, t] - schoutenDerivativeWedge g C hn p d x y z t

/-- The inverse-metric contraction of the Schouten derivative wedged with the metric. -/
def schoutenDerivativeWedge_contractionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (hn : 3 ≤ n) (p : M) (x y t : TangentSpace S p),
      (letI : Module.Free ℝ (TangentSpace S p) := Module.Free.of_divisionRing ℝ (TangentSpace S p)
       let b := Module.finBasis ℝ (TangentSpace S p)
       ∑ i, schoutenDerivativeWedge g C hn p (b i) x y (sharp g p (b.coord i)) t) =
        cotton g C hn p x y t +
          g.form p y t * scalarDerivative S (fun q => metricTrace g q (schouten g C hn q)) p x -
          g.form p x t * scalarDerivative S (fun q => metricTrace g q (schouten g C hn q)) p y

/-- The paper's Weyl divergence identity, including dimension three. -/
def weyl_divergenceType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (hn : 3 ≤ n) (p : M) (x y t : TangentSpace S p),
      weylDivergence g C hn p x y t = ((n : ℝ) - 3) * cotton g C hn p x y t

end Geo0701.WeylDivergence.Specs
