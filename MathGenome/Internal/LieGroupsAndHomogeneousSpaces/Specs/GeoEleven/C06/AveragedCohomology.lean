import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.InvariantCohomology
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RelativeComplex

open scoped ContDiff Manifold

namespace Specs.GeoEleven.AveragedCohomology

open DeRhamAlgebra FormAverage FormAverageHomotopy InvariantCohomology RelativeComplex

/-- The comparison includes existence of the full and invariant form complexes.
The inverse of inclusion on cohomology is induced by the Haar chain retraction. -/
def averagedDeRhamType : Prop :=
  ∀ {E F L G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace L] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [T2Space G] [SecondCountableTopology G] [CompactSpace G] [ConnectedSpace G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace M] [ChartedSpace L M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] {I : ModelWithCorners ℝ F L},
    _root_.GeoEleven.HasAmbientSmoothAtlas I M →
    _root_.GeoEleven.AmbientSmooth (𝓘(ℝ, E).prod I) I (fun p : G × M => p.1 • p.2) →
    ∃ (C : Construction I (actionMaps (M := M) G))
      (A : ChainProjection (E := E) I C) (K : ∀ q, C.full.forms (q + 1) →ₗ[ℝ] C.full.forms q),
      IsAveragingHomotopy C A K ∧ IsInducedByAveraging C A

def averagedDeRham_boundarylessType : Prop :=
  ∀ {E F L G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace L] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [T2Space G] [SecondCountableTopology G] [CompactSpace G] [ConnectedSpace G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace M] [ChartedSpace L M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] {I : ModelWithCorners ℝ F L} [IsManifold I ∞ M] [I.Boundaryless]
    [ContMDiffSMul 𝓘(ℝ, E) I ∞ G M],
    ∃ (C : Construction I (actionMaps (M := M) G))
      (A : ChainProjection (E := E) I C) (K : ∀ q, C.full.forms (q + 1) →ₗ[ℝ] C.full.forms q),
      IsAveragingHomotopy C A K ∧ IsInducedByAveraging C A

end Specs.GeoEleven.AveragedCohomology

namespace Specs.GeoEleven.RelativeComplex.Correspondence

open Specs.GeoEleven.DeRhamAlgebra

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
  [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Subgroup G} [ChartedSpace F (G ⧸ H)]
  {A : Submodule ℝ E}
  {e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, F) (QuotientGroup.mk (1 : G) : G ⧸ H)}
  {ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))}
  (R : Correspondence H A e ρ)

abbrev cycles (q : ℕ) := LinearMap.ker (R.d q)

def boundaries : ∀ q, Submodule ℝ (R.cycles q)
  | 0 => ⊥
  | q + 1 => LinearMap.range ((R.d q).codRestrict (R.cycles (q + 1)) fun a => R.d_sq q a)

abbrev cycleAddCommGroup (q : ℕ) : AddCommGroup ↥(R.cycles q) :=
  @Submodule.addCommGroup ℝ (Cochains A ρ q) _ (fixedCochains A ρ q).addCommGroup
    (fixedCochains A ρ q).module (R.cycles q)

def Cohomology (q : ℕ) :=
  @QuotientGrade ↥(R.cycles q) (R.cycleAddCommGroup q) (R.cycles q).module (R.boundaries q)

instance (q : ℕ) : AddCommGroup (R.Cohomology q) :=
  @quotientGradeAddCommGroup ↥(R.cycles q) (R.cycleAddCommGroup q) (R.cycles q).module
    (R.boundaries q)

instance (q : ℕ) : Module ℝ (R.Cohomology q) :=
  @quotientGradeModule ↥(R.cycles q) (R.cycleAddCommGroup q) (R.cycles q).module (R.boundaries q)

def classOf {q : ℕ} : R.cycles q →ₗ[ℝ] R.Cohomology q :=
  @QuotientGrade.mk ↥(R.cycles q) (R.cycleAddCommGroup q) (R.cycles q).module (R.boundaries q)

def evalCycle {q : ℕ} (a : R.forms.cycles q) : R.cycles q :=
  ⟨R.eval q a.val, by
    change R.d q (R.eval q a.val) = 0
    rw [← R.chain, show R.forms.d q a.val = 0 from a.property, map_zero]⟩

/-- The graded operations descend from the unit and exterior product on
relative cochains to closed cochains modulo exact cochains. -/
structure RelativeCohomologyAlgebra where
  gradedRing : DirectSum.GRing R.Cohomology
  gradedAlgebra : letI := gradedRing
    DirectSum.GAlgebra ℝ R.Cohomology
  one_eq : letI := gradedRing
    ∃ a : R.cycles 0, a.val = @GradedMonoid.GOne.one ℕ (Cochains A ρ) _
      R.gradedRing.toGSemiring.toGMonoid.toGOne ∧
      GradedMonoid.GOne.one (A := R.Cohomology) = R.classOf a
  mul_eq : letI := gradedRing
    ∀ {p q} (a : R.cycles p) (b : R.cycles q),
      ∃ c : R.cycles (p + q),
        c.val = @GradedMonoid.GMul.mul ℕ (Cochains A ρ) _
          R.gradedRing.toGSemiring.toGNonUnitalNonAssocSemiring.toGMul p q a.val b.val ∧
        GradedMonoid.GMul.mul (A := R.Cohomology) (R.classOf a) (R.classOf b) = R.classOf c

/-- The equivalence takes the relative class obtained by evaluation to the de
Rham class of the invariant representative included in the full complex. -/
def ComputesDeRham : Prop :=
  ∃ (D : FormComplex 𝓘(ℝ, F) (∅ : Set ((G ⧸ H) → (G ⧸ H))))
    (U : CohomologyAlgebra R.forms) (V : CohomologyAlgebra D)
    (inc : Inclusion R.forms D U V) (W : RelativeCohomologyAlgebra R),
    letI := V.gradedRing
    letI := V.gradedAlgebra
    letI := W.gradedRing
    letI := W.gradedAlgebra
    ∃ iso : DirectSum ℕ R.Cohomology ≃ₐ[ℝ] DirectSum ℕ D.Cohomology,
      ∀ q (a : R.forms.cycles q),
        iso (DirectSum.of R.Cohomology q (R.classOf (R.evalCycle a))) =
          DirectSum.of D.Cohomology q (inc.grades q (R.forms.classOf a))

end Specs.GeoEleven.RelativeComplex.Correspondence

namespace Specs.GeoEleven.AveragedCohomology

open Specs.GeoEleven.RelativeComplex

/-- The cohomology algebra of the smooth left-coset space is computed by the
relative complex with the bracket differential and invariance under all of H. -/
def relativeDeRhamType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    (H : Subgroup G), IsClosed (H : Set G) →
    ∃ (t : T2Space (G ⧸ H)) (s : SecondCountableTopology (G ⧸ H))
      (A B : Submodule ℝ E),
      letI := t
      letI := s
      (A : Set E) = ClosedDirections.directionsValue H ∧ IsCompl A B ∧
      ∃ (c : ChartedSpace B (G ⧸ H)),
        letI := c
        ∃ (m : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H)),
        letI := m
        _root_.GeoEleven.SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ H) ∧
        ∃ (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, B) (QuotientGroup.mk (1 : G) : G ⧸ H))
          (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))),
          (∀ v : E, e (A.mkQ v) =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ H) (1 : G) v) ∧
          (∀ (h : H) (v : E),
            ρ h (A.mkQ v) = A.mkQ (Adjoint.adjointLinearValue (h : G) v)) ∧
          ∃ R : Correspondence H A e ρ, R.ComputesDeRham

end Specs.GeoEleven.AveragedCohomology
