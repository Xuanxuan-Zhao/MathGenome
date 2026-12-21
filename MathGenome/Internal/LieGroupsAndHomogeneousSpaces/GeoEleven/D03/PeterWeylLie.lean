import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.PeterWeylLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.CompactHarmonics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.HilbertSplitting
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.RegularIsotypes
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.SmoothRepresentation
import Batteries.Tactic.OpenPrivate

namespace GeoEleven.D03.PeterWeylLie

open AN06.Groups MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL
open Specs.GeoEleven.D03.PeterWeylLie
open Specs.GeoEleven.D03.ComplexActions renaming isotypicSubspace → regularIsotype

universe e u v w

variable {E : Type e} {G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [CompactSpace G]

omit [CompactSpace G] in
private theorem smoothCoefficient [LieGroup 𝓘(ℝ, E) ∞ G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d : ℕ} (ρ : UnitaryRepresentation G V) (b : OrthonormalBasis (Fin d) ℂ V)
    (i j : Fin d) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (CompactHarmonics.continuousCoefficient ρ b i j : G → ℂ) := by
  let : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
  let := Specs.GeoEleven.MatrixGL.matrixGLChartedSpace d ℂ
  let π := unitaryToContinuous ρ
  have hMatrix := matrixRepresentation_smooth (E := E) b.toBasis π
  have hEntry : ContDiff ℝ ∞ (fun A : Matrix (Fin d) (Fin d) ℂ => A i j) :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff
  have hSmooth := hEntry.contMDiff.comp (Units.contMDiff_val.comp hMatrix)
  convert hSmooth using 1
  ext g
  change inner ℂ (b i) (ρ g (b j)) =
    LinearMap.toMatrix b.toBasis b.toBasis ((unitaryToRepresentation ρ) g) i j
  rw [LinearMap.toMatrix_apply]
  exact (b.repr_apply_apply _ _).symm

theorem coefficients (hG : Specs.GeoEleven.LieGroups.RealLieGroupValue E G) :
    coefficientTheorem.{e,u,v} hG := by
  let : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  intro V _ _ d ρ b hρ
  exact ⟨fun a => smoothCoefficient (ρ a.1) (b a.1) a.2.1 a.2.2,
    CompactHarmonics.uniformDensity G V d ρ b hρ,
    CompactHarmonics.hilbertBasis G V d ρ b hρ⟩

theorem hilbertSum (hG : Specs.GeoEleven.LieGroups.RealLieGroupValue E G)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRepresentation G V) : hilbertSumTheorem hG ρ :=
  GeoEleven.D03.hilbertSplitting hG ρ

theorem scalarLeftIsotype (hG : Specs.GeoEleven.LieGroups.RealLieGroupValue E G)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    (ρ : UnitaryRepresentation G V) (b : OrthonormalBasis (Fin d) ℂ V) :
    scalarIsotypeTheorem hG ρ b := by
  let : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  intro hρ
  have hdual := MatrixBlockAction.contragredientIrreducible ρ hρ
  have hBlock := (RegularIsotypes.scalarIsotypes ρ b hρ
    BochnerTranslations.leftRegular BochnerTranslations.rightRegular
    BochnerTranslations.leftRegular_continuousToL2
    BochnerTranslations.rightRegular_continuousToL2).1 hdual
  refine ⟨hdual, hBlock, ?_, ?_, ?_⟩
  · rw [hBlock]
    unfold Specs.GeoEleven.D03.MatrixBlockAction.matrixBlock
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  · rw [hBlock]
    exact MatrixBlockAction.matrixBlockFinrank (b := b) hρ
  · have hColumns := MatrixBlockAction.columnDecomposition (b := b) hρ
    choose T hRange _ hIntertwine using MatrixBlockAction.columnCopy (b := b) hρ
      BochnerTranslations.leftRegular BochnerTranslations.leftRegular_continuousToL2
    exact ⟨T, ⟨hIntertwine, by simpa only [hRange, hBlock] using hColumns.1,
      by simpa only [hRange] using hColumns.2⟩, hRange⟩

open private equiv_trans equiv_symm from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.CompactHarmonics in
omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
private theorem isotype_eq_of_equivalent
    {H V W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (left : UnitaryRepresentation G H) {σ : UnitaryRepresentation G V}
    {τ : UnitaryRepresentation G W} (hσ : σ.IsIrreducible) (hτ : τ.IsIrreducible)
    (h : σ.Equivalent τ) :
    regularIsotype left σ hσ = regularIsotype left τ hτ := by
  unfold Specs.GeoEleven.D03.ComplexActions.isotypicSubspace
  congr 1
  apply le_antisymm
  · apply iSup_le
    rintro ⟨S, hS, hSσ⟩
    exact le_iSup_of_le ⟨S, hS, equiv_trans hSσ h⟩ le_rfl
  · apply iSup_le
    rintro ⟨S, hS, hSτ⟩
    exact le_iSup_of_le ⟨S, hS, equiv_trans hSτ (equiv_symm h)⟩ le_rfl

open private dualBasis from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.MatrixBlockAction in
theorem scalarLeftIsotypeOf (hG : Specs.GeoEleven.LieGroups.RealLieGroupValue E G)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    (σ : UnitaryRepresentation G V) (b : OrthonormalBasis (Fin d) ℂ V) :
    scalarIsotypeOfTheorem hG σ b := by
  let : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  intro hσ
  let τ := MatrixBlockAction.contragredient σ
  let c := dualBasis b
  have hτ : τ.IsIrreducible := MatrixBlockAction.contragredientIrreducible σ hσ
  obtain ⟨hdual, hBlock, hFin, hRank, T, ⟨hEquiv, hSpan, hOrth⟩, _⟩ :=
    scalarLeftIsotype hG τ c hτ
  have hDouble := MatrixBlockAction.contragredientInvolutive σ
  let left : UnitaryRepresentation G (BochnerTranslations.HaarL2 G ℂ) :=
    BochnerTranslations.leftRegular
  have hIso := isotype_eq_of_equivalent left hσ hdual hDouble
  dsimp only
  rw [hIso]
  obtain ⟨U, hU⟩ := hDouble
  let J := fun j => (T j).comp U.toLinearIsometry
  have hRange (j : Fin d) : (J j).toLinearMap.range = (T j).toLinearMap.range := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨U v, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := U.surjective w
      exact ⟨v, rfl⟩
  refine ⟨⟨c, hBlock⟩, hFin, hRank, J, ?_, ?_, ?_⟩
  · intro j a v
    change T j (U (σ a v)) = _
    rw [hU]
    exact hEquiv j a (U v)
  · simpa only [hRange] using hSpan
  · simpa only [hRange] using hOrth

theorem vectorLeftIsotype (hG : Specs.GeoEleven.LieGroups.RealLieGroupValue E G)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    (ρ : UnitaryRepresentation G V) (b : OrthonormalBasis (Fin d) ℂ V)
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ}
    (c : OrthonormalBasis (Fin n) ℂ W) : vectorIsotypeTheorem hG ρ b c := by
  let : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let : FiniteDimensional ℂ W := c.toBasis.finiteDimensional_of_finite
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  intro hρ
  have hdual := MatrixBlockAction.contragredientIrreducible ρ hρ
  exact ⟨hdual, RegularIsotypes.vectorIsotype ρ b c hρ hdual
    BochnerTranslations.leftRegular BochnerTranslations.leftRegular_continuousToL2⟩

end GeoEleven.D03.PeterWeylLie
