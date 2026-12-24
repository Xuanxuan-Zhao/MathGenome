import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClAnnulusdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.FatouComponents

open Set
open D12Complex (SphereCoordinate sphereCoordinate)
open scoped Topology

noncomputable section

namespace YeChenII.AnnulusSpec

open DiskSpec RatdefsSpec DynSpec ClRotationSpec ClAnnulusdefsSpec
open DegreeDefsSpec ClQuadSpec ClSectionSpec

/-- The parametrized cycle consists of distinct Fatou components with
biholomorphic transitions and the indicated inverse parametrizations. -/
def annulusCycle_conformal_type : Prop :=
  ∀ {d m : ℕ} {f : Rat d} {U : Set S} {r R : ℝ} {φ : ℂ → S} {ψ : S → ℂ}
    {lambda : ℂ}, IsRotationAnnulusChart f U m r R φ ψ lambda →
    let V := annulusCycleDomain (m := m) f φ r R
    let A := roundAnnulus r R
    let F := annulusCycleChart (m := m) f φ
    let H := annulusCycleInverse (m := m) f φ r R
    Pairwise (fun j k => Disjoint (V j) (V k)) ∧
    ∀ j : Fin m,
      (∀ a ∈ U, V j = fatouComponent f (ratIterate f j.val a)) ∧
      PlaneSphereHolomorphicOn A (F j) ∧ SpherePlaneHolomorphicOn (V j) (H j) ∧
      MapsTo (F j) A (V j) ∧ MapsTo (H j) (V j) A ∧
      InvOn (H j) (F j) A (V j) ∧
      SphereHolomorphicOn (V j) f.val ∧
      (∃ g : S → S, SphereHolomorphicOn (V (annulusCycleNext j)) g ∧
        MapsTo f.val (V j) (V (annulusCycleNext j)) ∧
        MapsTo g (V (annulusCycleNext j)) (V j) ∧
        InvOn g f.val (V j) (V (annulusCycleNext j)))

def annulusContourRadius_exists_type : Prop :=
  ∀ {d m : ℕ} {f : Rat d} {U : Set S} {r R : ℝ} {φ : ℂ → S} {ψ : S → ℂ}
    {lambda : ℂ}, IsRotationAnnulusChart f U m r R φ ψ lambda →
      ∃ s, IsAnnulusContourRadius f m φ r R s

/-- Angular translation in the given positive parametrizations expresses
orientation preservation and one traversal, including at the last step. -/
def annulusContours_geometry_type : Prop :=
  ∀ {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ}
    {lambda : ℂ}, IsRotationAnnulusChart f U m r R φ ψ lambda →
    IsAnnulusContourRadius f m φ r R s →
    let F := annulusCycleChart (m := m) f φ
    let C := fun j => annulusCircle (F j) s
    Pairwise (fun j k => Disjoint (C j) (C k)) ∧
    ∀ j : Fin m,
      ContinuousOn (F j) (Metric.sphere 0 s) ∧ InjOn (F j) (Metric.sphere 0 s) ∧
      (∀ t : ℝ, ∀ c : SphereCoordinate,
        annulusCircleParam (F j) s t ∈ (sphereCoordinate c).source →
        AnalyticAt ℝ (sphereCoordinate c ∘ annulusCircleParam (F j) s) t ∧
        deriv (sphereCoordinate c ∘ annulusCircleParam (F j) s) t ≠ 0) ∧
      sphericalArea (C j) = 0 ∧
      Disjoint (C j) (criticalSet univ f.val) ∧
      Disjoint (C j) (f.val '' criticalSet univ f.val) ∧
      BijOn f.val (C j) (C (annulusCycleNext j)) ∧
      (∃ θ : ℝ, ∀ t : ℝ,
        f.val (annulusCircleParam (F j) s t) =
          annulusCircleParam (F (annulusCycleNext j)) s (t + θ))

/-- Invariance holds on the entire open annular component. -/
def annulusQuadratic_invariant_type : Prop :=
  ∀ {d m : ℕ} {f : Rat d} {U : Set S} {r R : ℝ} {φ : ℂ → S} {ψ : S → ℂ}
    {lambda : ℂ}, IsRotationAnnulusChart f U m r R φ ψ lambda →
    ∀ j : Fin m,
      let V := annulusCycleDomain (m := m) f φ r R
      let Q := annulusCycleQuadratic (m := m) f φ r R
      sphereQuadraticHolomorphic (Q j) ∧
      (∀ p, (Q j).coefficient p ≠ 0) ∧
      sphereQuadraticPull (U := V j) f.val (Q (annulusCycleNext j)) = Q j

/-- The pullback integrand of the contracted one-form is independent of the
valid target chart, pointwise on the parameter domain. -/
def annulusContour_integrand_chart_type : Prop :=
  ∀ {A : Set ℂ} {V : Set S} {F : ℂ → S}
    (hF : PlaneSphereHolomorphicOn A F) (hV : MapsTo F A V)
    (q : SphereQuadraticDifferential V) (X : CoefficientSpec.SphereVectorField)
    {z : ℂ} (hz : z ∈ A) (c : SphereCoordinate)
    (hc : F z ∈ (sphereCoordinate c).source),
    let ω := sphereQuadraticContract q X
    ω.coefficient ⟨F z, hV hz⟩ *
        deriv (sphereCoordinate (degreeCoordinate (F z)) ∘ F) z =
      sphereDifferentialIn c ω (sphereCoordinate c (F z)) *
        deriv (sphereCoordinate c ∘ F) z

def annulusRotationFunctional_linear_type : Prop :=
  ∀ {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ}
    {lambda : ℂ}, IsRotationAnnulusChart f U m r R φ ψ lambda →
    IsAnnulusContourRadius f m φ r R s →
    let I := annulusRotationFunctional f m φ r R s
    (∀ X Y, I (X + Y) = I X + I Y) ∧ (∀ (a : ℂ) X, I (a • X) = a • I X)

end YeChenII.AnnulusSpec
