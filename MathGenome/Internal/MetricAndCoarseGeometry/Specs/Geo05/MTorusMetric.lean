import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorus

namespace Geo05.MTorusMetricSpec

open MTorusSpec

def ProjectionQuotient : Prop :=
  IsOpenQuotientMap proj

def ProjectionFibers : Prop :=
  ∀ x y : E, proj x = proj y ↔
    ∃ k : Fin 2 → ℤ, x = y + fun i => (k i : ℝ)

def FiniteLatticeSublevel : Prop :=
  ∀ (F : PlaneNorm) (v : E) (R : ℝ),
    Set.Finite {k : Fin 2 → ℤ | F.1 (v + fun i => (k i : ℝ)) ≤ R}

def LatticeMinimum : Prop :=
  ∀ (F : PlaneNorm) (x y : E), ∃ k : Fin 2 → ℤ,
    flatDist F (torusEquiv F (proj x)) (torusEquiv F (proj y)) =
      F.1 (x - y + fun i => (k i : ℝ))

def MinimizingDisplacement : Prop :=
  ∀ (F : PlaneNorm) (p q : Flat F), ∃ v : E,
    proj v = p.toTorus - q.toTorus ∧ F.1 v = flatDist F p q

def DistanceComparison : Prop :=
  ∀ F : PlaneNorm, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ p q : Flat F, c * dist p.toTorus q.toTorus ≤ flatDist F p q ∧
      flatDist F p q ≤ C * dist p.toTorus q.toTorus

def MetricCompatibility : Prop :=
  ∀ F : PlaneNorm, ∃ m : MetricSpace (Flat F),
    m.toDist.dist = flatDist F ∧
    m.toUniformSpace.toTopologicalSpace = TopologicalSpace.induced Flat.toTorus inferInstance ∧
    @borel (Flat F) m.toUniformSpace.toTopologicalSpace = (inferInstance : MeasurableSpace (Flat F))

def ProjectionNonexpanding : Prop :=
  ∀ (F : PlaneNorm) (x y : E),
    flatDist F (torusEquiv F (proj x)) (torusEquiv F (proj y)) ≤ F.1 (x - y)

def SmallDisplacement : Prop :=
  ∀ F : PlaneNorm, ∃ r > 0, ∀ x y : E, F.1 (x - y) < r →
    flatDist F (torusEquiv F (proj x)) (torusEquiv F (proj y)) = F.1 (x - y)

def LiftFromBase : Prop :=
  ∀ (F : PlaneNorm) (x : E) (p : Flat F), ∃ y : E,
    torusEquiv F (proj y) = p ∧ F.1 (y - x) = flatDist F p (torusEquiv F (proj x))

end Geo05.MTorusMetricSpec
