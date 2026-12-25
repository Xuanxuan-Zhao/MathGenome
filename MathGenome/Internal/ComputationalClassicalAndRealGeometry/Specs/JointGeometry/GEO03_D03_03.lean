import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_RealizationEquations

/-! Polynomial realization of finite projective configurations, with optional signs. -/

namespace JointGeometry.ProjectiveRealizationSpec

open RealizationSpec RealizationEquationsSpec MvPolynomial

/-- A homogeneous coordinate in the chart with matrix `m` (output index first). -/
noncomputable def chartCoordinate {A P L : Type*} [CommRing A]
    (m : Fin 3 → Fin 3 → A) (i : P) (k : Fin 3) :
    MvPolynomial (Variables P L) A :=
  ∑ j, C (m k j) * X (Sum.inl i, j)

/-- Require last chart coordinate one for each occurrence in a signed triple. -/
noncomputable def normalizationEquations {A P L : Type*} [CommRing A]
    (m : Fin 3 → Fin 3 → A) (signs : List (OrientationConstraint P)) :
    List (MvPolynomial (Variables P L) A) :=
  signs.flatMap fun q =>
    [chartCoordinate m q.first 2 - 1, chartCoordinate m q.second 2 - 1,
      chartCoordinate m q.third 2 - 1]

/-- A signed determinant of the three homogeneous rows in the prescribed chart. -/
noncomputable def orientationTests {A P L : Type*} [CommRing A]
    (m : Fin 3 → Fin 3 → A) (signs : List (OrientationConstraint P)) :
    List (MvPolynomial (Variables P L) A × SignType) :=
  signs.map fun q =>
    (Matrix.det ![chartCoordinate m q.first, chartCoordinate m q.second,
      chartCoordinate m q.third], q.sign)

/-- Satisfaction of the polynomial equations and polynomial sign tests for a chart. -/
def SatisfiesOrientation {A F P L : Type*} [CommRing A] [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] (b : A →+* F) (x : Variables P L → F)
    (m : Fin 3 → Fin 3 → A) (signs : List (OrientationConstraint P)) : Prop :=
  (∀ f ∈ normalizationEquations m signs, f.eval₂ b x = 0) ∧
  (∀ t ∈ orientationTests m signs, SignType.sign (t.1.eval₂ b x) = t.2)

/-- The matrix of a chart over its ambient field. -/
def chartMatrix {F : Type*} [Field F] (chart : OrientedChart F) : Fin 3 → Fin 3 → F :=
  fun k j => chart (Pi.single j 1) k

/-- The finite system over the coefficient subfield is solvable exactly when the
geometric configuration is realizable over the ambient field. -/
def realizableIffSatisfiable := ∀ {F P L : Type*} [Field F] {S : Subfield F}
    [Finite P] [Finite L] (G : Configuration S P L),
  (∃ a : Assignment F P L, IsRealization G a) ↔
    ∃ x : Variables P L → F, Satisfies S.subtype x (constraints G)

/-- A conjunctive equation-only system after introducing the auxiliary scalars. -/
def realizableIffEquations := ∀ {F P L : Type*} [Field F] {S : Subfield F}
    [Finite P] [Finite L] (G : Configuration S P L),
  (∃ a : Assignment F P L, IsRealization G a) ↔
    ∃ x : Variables P L ⊕ Aux (constraints G) → F,
      ∀ f ∈ conjunctive (constraints G), f.eval₂ S.subtype x = 0

/-- The polynomial extension represents each particular oriented realization.
The matrix entries may lie in any coefficient ring mapping to the chart entries.
In particular, when the chart matrix lies in `S`, all tests can be taken over `S`. -/
def orientedAssignmentIff := ∀ {F P L A : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {S : Subfield F} [Finite P] [Finite L] [CommRing A]
    (G : Configuration S P L) (chart : OrientedChart F) (signs : List (OrientationConstraint P))
    (b : A →+* F) (m : Fin 3 → Fin 3 → A)
    (_hm : ∀ k j, b (m k j) = chartMatrix chart k j) (a : Assignment F P L),
  IsOrientedRealization G chart signs a ↔
    ∃ (p : P → NonzeroCoordinates F) (l : L → NonzeroCoordinates F),
      assignmentOfCoordinates p l = a ∧
      Satisfies S.subtype (valuation (fun i => (p i).val) (fun j => (l j).val)) (constraints G) ∧
      SatisfiesOrientation b (valuation (fun i => (p i).val) (fun j => (l j).val)) m signs

/-- With arbitrary chart coordinates in the ambient ordered field, solvability
of the combined polynomial system is equivalent to oriented realizability. -/
def orientedRealizableIffSatisfiable := ∀ {F P L : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {S : Subfield F} [Finite P] [Finite L]
    (G : Configuration S P L) (chart : OrientedChart F) (signs : List (OrientationConstraint P)),
  (∃ a : Assignment F P L, IsOrientedRealization G chart signs a) ↔
    ∃ x : Variables P L → F,
      Satisfies S.subtype x (constraints G) ∧
      SatisfiesOrientation (RingHom.id F) x (chartMatrix chart) signs

end JointGeometry.ProjectiveRealizationSpec
