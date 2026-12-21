import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GeodesicDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RiemannianDefs
import Mathlib.Topology.Homotopy.Path

open Set Bundle
open scoped ContDiff Manifold Topology

namespace GeoEleven

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A finite subdivision of a closed interval. A singleton has zero pieces. -/
structure PathSubdivision (a b : ℝ) where
  count : ℕ
  node : Fin (count + 1) → ℝ
  strictMono_node : StrictMono node
  first : node 0 = a
  last : node (Fin.last count) = b

/-- A smooth closed piece, expressed by local ambient extensions in charts. -/
def SmoothPathPiece (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∃ f : ℝ → E, ContDiffAt ℝ ∞ f t ∧
    f =ᶠ[𝓝[Icc a b] t] (extChartAt I (γ t) ∘ γ)

/-- The restriction to a closed interval is continuous and has finitely many smooth
pieces. At either end of a piece the chart expression admits a local smooth ambient
extension from that piece. Values of `curve` outside the interval are immaterial. -/
structure PiecewiseSmoothPathData (I : ModelWithCorners ℝ E H) (a b : ℝ) where
  curve : ℝ → M
  ordered : a ≤ b
  continuousOn : ContinuousOn curve (Icc a b)
  smoothPieces : ∃ d : PathSubdivision a b, ∀ (i : Fin d.count),
    SmoothPathPiece I curve (d.node i.castSucc) (d.node i.succ)

end GeoEleven

namespace Specs.GeoEleven.HolonomyDefs

open _root_.GeoEleven
open Specs.GeoEleven.AffineDefs
open Specs.GeoEleven.GeodesicDefs
open Specs.GeoEleven.RiemannianDefs

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

abbrev PiecewiseSmoothPathValue (I : ModelWithCorners ℝ E H) (a b : ℝ) :=
  PiecewiseSmoothPathData (M := M) I a b

/-- Piecewise smooth paths with prescribed starting and finishing points. -/
def BasedSmoothPathValue (I : ModelWithCorners ℝ E H) (a b : ℝ) (p q : M) :=
  {γ : PiecewiseSmoothPathValue I a b // γ.curve a = p ∧ γ.curve b = q}

abbrev BasedSmoothLoopValue (I : ModelWithCorners ℝ E H) (a b : ℝ) (p : M) :=
  BasedSmoothPathValue I a b p p

/-- The underlying continuous path in the affine unit-interval parameter. -/
def basedSmoothPathToPathValue {a b : ℝ} {p q : M} (γ : BasedSmoothPathValue I a b p q) :
    Path p q := by
  let tOf (t : unitInterval) : ℝ := a + (b - a) * (t : ℝ)
  have hba := sub_nonneg.mpr γ.val.ordered
  have ht : MapsTo tOf univ (Icc a b) := by
    intro t _
    exact ⟨by dsimp [tOf]; linarith [mul_nonneg hba t.property.1],
      by dsimp [tOf]; linarith [mul_le_mul_of_nonneg_left t.property.2 hba]⟩
  refine ⟨⟨fun t ↦ γ.val.curve (tOf t), ?_⟩, ?_, ?_⟩
  · apply continuousOn_univ.mp (γ.val.continuousOn.comp ?_ ht)
    exact (continuous_const.add (continuous_const.mul continuous_subtype_val)).continuousOn
  · simpa [tOf] using γ.property.1
  · have ht1 : tOf 1 = b := by simp [tOf]
    exact (congrArg γ.val.curve ht1).trans γ.property.2

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- The Levi-Civita conditions on the intrinsic affine connection. -/
def IsLeviCivitaConnectionValue (g : RiemannianMetricData (M := M) I)
    (conn : AffineConnectionValue (M := M) I) : Prop :=
  (∀ X Y : SmoothVectorFieldValue (M := M) I, affineTorsionValue conn X Y = 0) ∧
  ∀ (X Y Z : SmoothVectorFieldValue (M := M) I) (x : M),
    mfderiv I 𝓘(ℝ) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) =
      g.inner x (conn.cov X Y x) (Z x) + g.inner x (Y x) (conn.cov X Z x)

/-- The endpoint relation of parallel transport. A single field gives the same
tangent vector at each shared endpoint of consecutive pieces. -/
def IsParallelTransportValue (conn : AffineConnectionValue (M := M) I)
    {a b : ℝ} {p q : M} (γ : BasedSmoothPathValue I a b p q)
    (v : TangentSpace I p) (w : TangentSpace I q) : Prop :=
  ∃ (d : PathSubdivision a b) (V : (t : ℝ) → TangentSpace I (γ.val.curve t)),
    (∀ i : Fin d.count,
      SmoothPathPiece I γ.val.curve (d.node i.castSucc) (d.node i.succ) ∧
      ParallelAlongOnValue conn γ.val.curve V (Icc (d.node i.castSucc) (d.node i.succ))) ∧
    (⟨γ.val.curve a, V a⟩ : TangentBundle I M) = ⟨p, v⟩ ∧
    (⟨γ.val.curve b, V b⟩ : TangentBundle I M) = ⟨q, w⟩

/-- Full tangent holonomy consists of actual transports of based loops. -/
def fullHolonomyValue (g : RiemannianMetricData (M := M) I)
    (conn : AffineConnectionValue (M := M) I) (_hconn : IsLeviCivitaConnectionValue g conn)
    (p : M) : Set (TangentSpace I p ≃ₗ[ℝ] TangentSpace I p) :=
  {A | ∃ (a b : ℝ) (γ : BasedSmoothLoopValue I a b p),
    ∀ v, IsParallelTransportValue conn γ v (A v)}

/-- Restricted tangent holonomy uses loops null-homotopic with the base point fixed. -/
def restrictedHolonomyValue (g : RiemannianMetricData (M := M) I)
    (conn : AffineConnectionValue (M := M) I) (_hconn : IsLeviCivitaConnectionValue g conn)
    (p : M) : Set (TangentSpace I p ≃ₗ[ℝ] TangentSpace I p) :=
  {A | ∃ (a b : ℝ) (γ : BasedSmoothLoopValue I a b p),
    Path.Homotopic (basedSmoothPathToPathValue γ) (Path.refl p) ∧
    ∀ v, IsParallelTransportValue conn γ v (A v)}

/-- Holonomy invariance of a real subspace of the tangent fiber at the base point. -/
def HolonomyInvariantValue (g : RiemannianMetricData (M := M) I)
    (conn : AffineConnectionValue (M := M) I) (hconn : IsLeviCivitaConnectionValue g conn)
    (p : M) (W : Submodule ℝ (TangentSpace I p)) : Prop :=
  ∀ A ∈ fullHolonomyValue g conn hconn p, W.map A.toLinearMap = W

/-- Positive-dimensional irreducibility for full tangent holonomy at `p`. -/
def HolonomyIrreducibleAtValue (g : RiemannianMetricData (M := M) I)
    (conn : AffineConnectionValue (M := M) I) (hconn : IsLeviCivitaConnectionValue g conn)
    (p : M) : Prop :=
  0 < Module.finrank ℝ (TangentSpace I p) ∧
    ∀ W : Submodule ℝ (TangentSpace I p), HolonomyInvariantValue g conn hconn p W → W = ⊥ ∨ W = ⊤

section Product

variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ F K} [IsManifold J ∞ N]

/-- The orthogonal sum of the two metrics, pulled back by the product projections. -/
def productTangentFormValue (g : RiemannianMetricData (M := M) I)
    (h : RiemannianMetricData (M := N) J) : TangentBilinearForm (M := M × N) (I.prod J) :=
  fun x ↦ pullbackTangentFormValue Prod.fst g.inner x + pullbackTangentFormValue Prod.snd h.inner x

/-- The orthogonal sum is the form of a Riemannian metric on the ordinary smooth product. -/
def exists_productRiemannianMetricType : Prop :=
  ∀ {E H M F K N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    (g : RiemannianMetricData (M := M) I) (h : RiemannianMetricData (M := N) J),
    ∃ k : RiemannianMetricData (M := M × N) (I.prod J), k.inner = productTangentFormValue g h

variable {G L P : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace L] [TopologicalSpace P] [ChartedSpace L P]
  {K' : ModelWithCorners ℝ G L} [IsManifold K' ∞ P]

/-- A diffeomorphism from the smooth product onto `P` is an isometric product
presentation when the pullback is the orthogonal sum of the factor metrics. -/
def IsRiemannianProductValue (g : RiemannianMetricData (M := M) I)
    (h : RiemannianMetricData (M := N) J) (k : RiemannianMetricData (M := P) K')
    (f : Diffeomorph (I.prod J) K' (M × N) P ∞) : Prop :=
  pullbackTangentFormValue f k.inner = productTangentFormValue g h

end Product

set_option linter.checkUnivs false
def PiecewiseSmoothPathType := type_of% @PiecewiseSmoothPathValue
def BasedSmoothPathType := type_of% @BasedSmoothPathValue
def BasedSmoothLoopType := type_of% @BasedSmoothLoopValue
def basedSmoothPathToPathType := type_of% @basedSmoothPathToPathValue
def IsLeviCivitaConnectionType := type_of% @IsLeviCivitaConnectionValue
def IsParallelTransportType := type_of% @IsParallelTransportValue
def fullHolonomyType := type_of% @fullHolonomyValue
def restrictedHolonomyType := type_of% @restrictedHolonomyValue
def HolonomyInvariantType := type_of% @HolonomyInvariantValue
def HolonomyIrreducibleAtType := type_of% @HolonomyIrreducibleAtValue
def productTangentFormType := type_of% @productTangentFormValue
def IsRiemannianProductType := type_of% @IsRiemannianProductValue

end

end Specs.GeoEleven.HolonomyDefs
