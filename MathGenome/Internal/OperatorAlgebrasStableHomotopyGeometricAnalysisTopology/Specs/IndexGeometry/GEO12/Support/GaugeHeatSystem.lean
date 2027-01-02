import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeHeatBundle

noncomputable section
open Set
namespace IndexGeometry.GEO12.GaugeHeat
open Gauge Geometry C606 Sobolev Parabolic.Systems

def connectionOf {M : Manifold} {r : ℕ} {P : Frames M r} {m : RiemannianMetric M}
    {V : M → Set M} (D : ModelData P m V) (A₀ : LocalForms M r) (u : Field D.E) :
    LocalForms M r := fun a x => A₀ a x + D.decode a x (u x)

def systemExists : Prop :=
  C606.parabolic → ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} (P : Frames M r)
    (m : RiemannianMetric M) (A₀ : LocalForms M r), Connection P A₀ →
    ∃ (V : M → Set M) (D : ModelData P m V) (Q : QuasilinearData D.E),
      QuasilinearSystem D.G Q ∧ admissible D.G Q 0 0 ∧
      ∀ (u : Field D.E), D.E.SectionOn univ u → ∀ t, admissible D.G Q t u →
        ∀ a, ∃ F, Curvature (P.patch a) (connectionOf D A₀ u a) F ∧
          ∀ x ∈ P.patch a, ∀ w : Tangent M x,
            D.decode a x (quasiAt D.G Q x t u x) (fun _ => w) =
              C606.rhs m (A₀ a) (connectionOf D A₀ u a) F x w

end IndexGeometry.GEO12.GaugeHeat
