import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions

open Module
open scoped ContDiff Manifold

namespace Specs.GeoEleven.DensityDefs

section Linear

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Finite frames include the empty basis. The finite indexing type may be changed by
reindexing, so in particular ordered bases can always be indexed by `Fin n`. -/
def FrameValues (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  ∀ {ι : Type} [Fintype ι], Basis ι ℝ V → ℝ

/-- Absolute determinant of a linear map in specified domain and codomain frames. The
equivalence between their indices only serves to make the coordinate matrix square. -/
noncomputable def coordinateAbsDet {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : Basis ι ℝ V) (c : Basis κ ℝ W) (e : ι ≃ κ) (L : V →ₗ[ℝ] W) : ℝ := by
  classical
  exact |(c.toMatrix (L ∘ b) |>.submatrix e id).det|

/-- A density transforms by the absolute determinant of the basis change. -/
structure IsDensity (d : FrameValues V) : Prop where
  change {ι : Type} [Fintype ι] (b c : Basis ι ℝ V) :
    d c = coordinateAbsDet c b (Equiv.refl ι) LinearMap.id * d b
  reindex {ι κ : Type} [Fintype ι] [Fintype κ] (b : Basis ι ℝ V) (e : ι ≃ κ) :
    d (b.reindex e) = d b

def DensityValue (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  {d : FrameValues V // IsDensity d}

def IsPositiveValue (d : DensityValue V) : Prop :=
  ∀ {ι : Type} [Fintype ι] (b : Basis ι ℝ V), 0 < d.val b

noncomputable def pullbackValues (L : V ≃ₗ[ℝ] W) (d : DensityValue W) : FrameValues V :=
  fun b => d.val (b.map L)

noncomputable def pullbackValue (L : V ≃ₗ[ℝ] W) (d : DensityValue W) : DensityValue V := by
  refine ⟨pullbackValues L d, ⟨?_, ?_⟩⟩
  · intro ι _ b c
    change d.val (c.map L) = _ * d.val (b.map L)
    rw [d.property.change (b.map L) (c.map L)]
    congr 1
    unfold coordinateAbsDet
    congr 2
    ext i j
    simp [Basis.toMatrix_apply, Basis.map]
  · intro ι κ _ _ b e
    have h : (b.reindex e).map L = (b.map L).reindex e := by ext i; simp
    exact (congrArg (fun c => d.val c) h).trans (d.property.reindex (b.map L) e)

/-- The value of the first density divided by that of the second. A positive
denominator is the intended use. -/
noncomputable def ratioValue [FiniteDimensional ℝ V] (d u : DensityValue V) : ℝ :=
  d.val (Module.finBasis ℝ V) / u.val (Module.finBasis ℝ V)

noncomputable def frameEquiv {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : Basis ι ℝ V) (c : Basis κ ℝ V) : ι ≃ κ :=
  Fintype.equivOfCardEq ((Module.finrank_eq_card_basis b).symm.trans
    (Module.finrank_eq_card_basis c))

/-- The density with coefficient `a` at the given reference frame, at the level
of its values on frames. -/
noncomputable def fromBasisValues {ι : Type} [Fintype ι] (b : Basis ι ℝ V)
    (a : ℝ) : FrameValues V :=
  fun c => coordinateAbsDet c b (frameEquiv c b) LinearMap.id * a

/-- Product density coefficients, using juxtaposed reference bases in the two factors. -/
noncomputable def productValues [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (d : DensityValue V) (u : DensityValue W) : FrameValues (V × W) :=
  fromBasisValues ((Module.finBasis ℝ V).prod (Module.finBasis ℝ W))
    (d.val (Module.finBasis ℝ V) * u.val (Module.finBasis ℝ W))

def coordinateAbsDet_reindexType : Prop :=
  ∀ {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (b : Basis ι ℝ V) (c : Basis κ ℝ W) (L : V →ₗ[ℝ] W) (e : ι ≃ κ)
    (p : ι ≃ ι') (q : κ ≃ κ') (e' : ι' ≃ κ'),
    coordinateAbsDet (b.reindex p) (c.reindex q) e' L = coordinateAbsDet b c e L

def fromBasis_isDensityType : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type} [Fintype ι]
    (b : Basis ι ℝ V) (a : ℝ), IsDensity (fromBasisValues b a)

def fromBasis_apply_selfType : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type} [Fintype ι]
    (b : Basis ι ℝ V) (a : ℝ), (fromBasisValues b a) b = a

def ratio_applyType : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (d u : DensityValue V), IsPositiveValue u →
    ∀ {ι : Type} [Fintype ι] (b : Basis ι ℝ V), ratioValue d u = d.val b / u.val b

def product_isDensityType : Prop :=
  ∀ {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (d : DensityValue V) (u : DensityValue W),
    IsDensity (productValues d u)

def product_applyType : Prop :=
  ∀ {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (d : DensityValue V) (u : DensityValue W)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : Basis ι ℝ V) (c : Basis κ ℝ W),
    productValues d u (b.prod c) = d.val b * u.val c

end Linear

section Manifold

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)

def DensityFieldValue := ∀ x : M, DensityValue (TangentSpace I x)

def PositiveFieldValue (d : DensityFieldValue (M := M) I) : Prop :=
  ∀ x, IsPositiveValue (d x)

variable [IsManifold I ∞ M]

/-- The coordinate frame pulled back by the derivative of the chart at the
point where the coefficient is evaluated. -/
noncomputable def chartFrameValue {ι : Type} (b : Basis ι ℝ E) {p x : M}
    (hx : x ∈ (extChartAt I p).source) : Basis ι ℝ (TangentSpace I x) :=
  let L := (isInvertible_mfderiv_extChartAt hx).choose
  b.map ((L.trans (tangentSpaceCastModel (𝓘(ℝ, E)) (extChartAt I p x))).symm.toLinearEquiv)

/-- Chart coefficients are extended by zero outside the open chart source. -/
noncomputable def chartCoefficientValue {ι : Type} [Fintype ι]
    (d : DensityFieldValue (M := M) I) (b : Basis ι ℝ E) (p : M) (x : M) : ℝ := by
  classical
  exact if h : x ∈ (extChartAt I p).source then (d x).val (chartFrameValue I b h) else 0

/-- Smoothness is the smoothness of the coefficients in the chart frames of a fixed
model basis. These frames cover the manifold. -/
def SmoothFieldValue (d : DensityFieldValue (M := M) I) : Prop :=
  ∀ p : M, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
    (chartCoefficientValue I d (Module.finBasis ℝ E) p) (extChartAt I p).source

/-- A density Jacobian is the absolute determinant in tangent frames, weighted by
the target density coefficient and divided by the source coefficient. -/
noncomputable def absJacobianValue (h : Module.finrank ℝ E = Module.finrank ℝ F)
    (f : M → N) (d : DensityFieldValue (M := M) I) (u : DensityFieldValue (M := N) J) (x : M) : ℝ :=
  let b := (Module.finBasis ℝ E).map (tangentSpaceCastModel I x).symm.toLinearEquiv
  let c := (Module.finBasisOfFinrankEq ℝ F h.symm).map
    (tangentSpaceCastModel J (f x)).symm.toLinearEquiv
  (u (f x)).val c * coordinateAbsDet b c (Equiv.refl _) (mfderiv I J f x).toLinearMap /
    (d x).val b

end Manifold

def absJacobian_applyType : Prop :=
  ∀ {E F H K M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    (h : Module.finrank ℝ E = Module.finrank ℝ F) (f : M → N)
    (d : DensityFieldValue (M := M) I) (u : DensityFieldValue (M := N) J), PositiveFieldValue (M := M) I d →
    ∀ (x : M) {ι κ : Type} [Fintype ι] [Fintype κ]
      (b : Basis ι ℝ (TangentSpace I x)) (c : Basis κ ℝ (TangentSpace J (f x))) (e : ι ≃ κ),
      absJacobianValue I J h f d u x =
        (u (f x)).val c * coordinateAbsDet b c e (mfderiv I J f x).toLinearMap / (d x).val b

def absJacobian_eq_zero_iffType : Prop :=
  ∀ {E F H K M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    (h : Module.finrank ℝ E = Module.finrank ℝ F) (f : M → N)
    (d : DensityFieldValue (M := M) I) (u : DensityFieldValue (M := N) J),
    PositiveFieldValue (M := M) I d → PositiveFieldValue (M := N) J u → ∀ x,
      absJacobianValue I J h f d u x = 0 ↔ ¬ Function.Injective (mfderiv I J f x)

/- Binding types -/
def FrameValuesType := type_of% (@FrameValues)
def DensityType := type_of% (@DensityValue)
def coordinateAbsDetType := type_of% (@coordinateAbsDet)
def IsPositiveType := type_of% (@IsPositiveValue)
def pullbackType := type_of% (@pullbackValue)
def ratioType := type_of% (@ratioValue)
def fromBasisValuesType := type_of% (@fromBasisValues)
def productValuesType := type_of% (@productValues)
def DensityFieldType := type_of% (@DensityFieldValue)
def PositiveFieldType := type_of% (@PositiveFieldValue)
def chartFrameType := type_of% (@chartFrameValue)
def chartCoefficientType := type_of% (@chartCoefficientValue)
def SmoothFieldType := type_of% (@SmoothFieldValue)
def absJacobianType := type_of% (@absJacobianValue)

end Specs.GeoEleven.DensityDefs
