import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Theories
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LineClasses
import Mathlib.RingTheory.FormalGroup.Basic

noncomputable section
namespace IndexGeometry.TOP05.OrientationSpec
open JointGeometry.Spectra.Specs JointTopology.Bundles LineSpaces Cohomology
open scoped unitInterval DirectSum

/-- The point with disjoint basepoint. -/
abbrev S0 := Spaces.plus (TopCat.of (PUnit : Type))

/-- In the affine chart [z:1], use the outer interval for the real axis
and the inner interval for the imaginary axis, both increasing. -/
def axis (t : I) : ℝ := 1 / (1 - (t : ℝ)) - 1 / (t : ℝ)

/-- Coordinate data for the identification CP¹ = Σ² S⁰.
The excluded point [1:0] is the zero-cell. -/
structure ProjectiveModel where
  zeroCW : IsObject S0
  oneCW : IsObject (suspension S0)
  twoCW : IsObject (suspension (suspension S0))
  chart : suspension (suspension S0) ≃ₜ CP
  affine : ∀ s t : I, 0 < s → s < 1 → 0 < t → t < 1 →
    (chart (suspMk _ s (suspMk S0 t (Sum.inl PUnit.unit)))).space =
      Submodule.span ℂ {Projective.pad (n := 1) ![Complex.mk (axis s) (axis t), 1]}
  infinity : (chart (suspension (suspension S0)).point).space =
    Submodule.span ℂ {Projective.pad (n := 1) ![1, 0]}
  projectiveCW : IsObject (based (Infinite ℂ)
    (incl ℂ (chart (suspension (suspension S0)).point)))

variable (M : ProjectiveModel)
abbrev pointCW : CW := ⟨S0, M.zeroCW⟩
abbrev sphereCW : CW := Susp (Susp (pointCW M) M.oneCW) M.twoCW
abbrev infiniteCW : CW := ⟨_, M.projectiveCW⟩

def bottomCell : BasedMap (sphereCW M).val (infiniteCW M).val :=
  ⟨(incl ℂ).comp ⟨M.chart, M.chart.continuous⟩, rfl⟩

/-- Apply this to the tautological bundle of LineSpec.classification. -/
def universalLine (T : JointTopology.VBundle ℂ (Infinite ℂ)) (_ : LineClass.Taut T) (_ : T.rank = 1) :=
  T.dual

/-- Cohomological indexing for a representing spectrum. -/
def coefficient (E : Sequential.SequentialSpectrum) (j : ℤ) :=
  Sequential.stableGroup E (-j)

variable (E : Theory.{0})

/-- Only the degree-zero unit of the external product is needed to test
normalization. The predicate works for any such pointed theory. -/
def IsOrientation (one : E.H 0 (pointCW M)) (x : E.H 2 (infiniteCW M)) : Prop :=
  E.pull 2 (X := sphereCW M) (Y := infiniteCW M) (bottomCell M) x =
    E.shift 1 (Susp (pointCW M) M.oneCW) M.twoCW
      (E.shift 0 (pointCW M) M.oneCW one)

abbrev ComplexOrientation (one : E.H 0 (pointCW M)) :=
  {x : E.H 2 (infiniteCW M) // IsOrientation M E one x}

abbrev piece (i : ℤ) := ↥(E.H (2*i) (pointCW M))

variable (R : Type) [CommRing R]

/-- Presentation of the even coefficient ring for the given unit and
point products. Index i denotes cohomological degree 2i. -/
structure EvenCoefficients (one : E.H 0 (pointCW M))
    (mul : ∀ i j, piece M E i → piece M E j → piece M E (i+j)) where
  assemble : (⨁ i : ℤ, piece M E i) ≃+ R
  unit : assemble (DirectSum.of (piece M E) 0 one) = 1
  product : ∀ i j a b,
    assemble (DirectSum.of (piece M E) (i+j) (mul i j a b)) =
      assemble (DirectSum.of (piece M E) i a) * assemble (DirectSum.of (piece M E) j b)

variable {M E R} {one : E.H 0 (pointCW M)}
  {mul : ∀ i j, piece M E i → piece M E j → piece M E (i+j)}

/-- The law is homogeneous of degree two when both variables have degree two. -/
structure GradedLaw (C : EvenCoefficients M E R one mul) where
  law : FormalGroup R
  comm : law.IsComm
  homogeneous : ∀ d : Fin 2 →₀ ℕ,
    let k : ℤ := 1 - (d 0 : ℤ) - (d 1 : ℤ)
    ∃ a : piece M E k, law.toPowerSeries.coeff d =
      C.assemble (DirectSum.of (piece M E) k a)

/-- The p-fold sum in the monoid of formal points, also usable after base change. -/
def pSeries (F : FormalGroup R) (p : ℕ) : PowerSeries R :=
  let x : F.Point Unit := ⟨PowerSeries.X, PowerSeries.HasSubst.X'⟩
  (p • x : F.Point Unit).val

/-- No height is assigned to a nonzero series with nonunit initial coefficient. -/
def HasHeight (F : FormalGroup R) (p : ℕ) [Fact p.Prime] [CharP R p] (h : WithTop ℕ) : Prop :=
  (h = ⊤ ∧ pSeries F p = 0) ∨
  ∃ n : ℕ, h = ↑n ∧ (∀ i < p^n, (pSeries F p).coeff i = 0) ∧
    (pSeries F p).coeff (p^n) ≠ 0 ∧ IsUnit ((pSeries F p).coeff (p^n))

-- Signatures
abbrev ProjectiveModelValue := @ProjectiveModel
abbrev ProjectiveModelType := BundleSpec.signature (@ProjectiveModel)
abbrev bottomCellType := BundleSpec.signature (@bottomCell)
abbrev universalLineType := BundleSpec.signature (@universalLine)
abbrev coefficientType := BundleSpec.signature (@coefficient)
abbrev IsOrientationType := BundleSpec.signature (@IsOrientation)
abbrev ComplexOrientationType := BundleSpec.signature (@ComplexOrientation)
abbrev EvenCoefficientsValue := @EvenCoefficients
abbrev EvenCoefficientsType := BundleSpec.signature (@EvenCoefficients)
abbrev GradedLawValue := @GradedLaw
abbrev GradedLawType := BundleSpec.signature (@GradedLaw)
abbrev pSeriesType := BundleSpec.signature (@pSeries)
abbrev HasHeightType := BundleSpec.signature (@HasHeight)

end IndexGeometry.TOP05.OrientationSpec
