import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldOrientations
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberStokesSliceIntegrals
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesProductCharts
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesCoefficientDerivatives
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberStokesProductCalculus
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormPullback
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrdinaryStokes
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothPartitions
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Compactness.LocallyFinite

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesSliceIntegrals
/-! D04.05 on products, with base tangent arguments preceding fiber arguments. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Geo06.FiberStokesProductCalculus

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.BoundaryOrientationData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.ExteriorDerivativeResults
  SmoothManifolds.OrientationData
  SmoothManifolds.OrientationProductData SmoothManifolds.LocalIntegrationData
open Specs.Geo06.FiberStokesProductCalculus
open Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.VerticalBundle
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.ExteriorDerivative (exteriorDerivativeValue)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Set

universe u v w


section SignedDegrees

variable {n : ℕ} {a : ModelKind} {U : Type u} [TopologicalSpace U]
  {S : SmoothManifold n a U}

/-- All equations in a negative degree hold in its zero space. -/
theorem degreeField_subsingleton {j : ℤ} (hj : j < 0) :
    Subsingleton (DegreeField S j) := by
  simpa only [DegreeField, ite_eq_right (not_le.mpr hj)] using (inferInstance : Subsingleton PUnit)

theorem signedDerivative_of_negative (C : CotangentBundle S) {j : ℤ}
    (hj : j < 0) (f : DegreeField S j) :
    signedDerivative C f = signedZero S (j + 1) := by
  unfold signedDerivative
  split
  · omega
  · rfl

private theorem degreeField_eq_field (S : SmoothManifold n a U) {j : ℤ} {l : ℕ}
    (h : j = (l : ℤ)) : DegreeField S j = Field S l := by
  subst j
  simp [DegreeField]

private def toField (S : SmoothManifold n a U) {j : ℤ} {l : ℕ}
    (h : j = (l : ℤ)) (f : DegreeField S j) : Field S l :=
  cast (degreeField_eq_field S h) f

private theorem signedAdd_toField {j : ℤ} {l : ℕ} (h : j = (l : ℤ))
    (f g : DegreeField S j) :
    toField S h (signedAdd f g) = toField S h f + toField S h g := by
  subst j
  unfold signedAdd
  split
  · rfl
  · omega

private theorem signedSmul_toField {j : ℤ} {l : ℕ} (h : j = (l : ℤ))
    (c : ℝ) (f : DegreeField S j) :
    toField S h (signedSmul c f) = c • toField S h f := by
  subst j
  unfold signedSmul
  split
  · rfl
  · omega

private theorem signedZero_toField {j : ℤ} {l : ℕ} (h : j = (l : ℤ)) :
    toField S h (signedZero S j) = 0 := by
  subst j
  unfold signedZero
  split
  · rfl
  · omega

private theorem signedDerivative_toField (C : CotangentBundle S)
    {j : ℤ} {l : ℕ} (h : j = (l : ℤ)) (f : DegreeField S j) :
    toField S (show j + 1 = ((l + 1 : ℕ) : ℤ) by omega) (signedDerivative C f) =
      exteriorDerivativeValue C l (toField S h f) := by
  subst j
  unfold signedDerivative
  split
  · rfl
  · omega

private theorem toField_cast {i j : ℤ} {l : ℕ} (e : i = j) (h : j = (l : ℤ))
    (f : DegreeField S i) :
    toField S h (e ▸ f) = toField S (e.trans h) f := by
  subst j
  rfl

private theorem fiberIntegral_toField
    {m k l : ℕ} {b : ModelKind} {M : Type u} [TopologicalSpace M]
    {P : SmoothManifold m b M} {p : M → U} {hp : IsSmoothMap P S p}
    {V : VerticalTangentBundle P S p hp} (o : VerticalOrientation V)
    (ω : Field P k) (h : (k : ℤ) - ((m - n : ℕ) : ℤ) = (l : ℤ)) :
    toField S h (fiberIntegral o ω) =
      fiberIntegralInDegree o (cast (congrArg (Field P) (show k = l + (m - n) by omega)) ω) := by
  have hk : 0 ≤ (k : ℤ) - ((m - n : ℕ) : ℤ) := by omega
  have hl : ((k : ℤ) - ((m - n : ℕ) : ℤ)).toNat = l := by omega
  unfold fiberIntegral
  split
  · rename_i hh
    let j := (k : ℤ) - ((m - n : ℕ) : ℤ)
    have he : j.toNat + (m - n) = k := by omega
    have aux (a b : ℕ) (hab : a = b) (ha : a + (m - n) = k) (hb : b + (m - n) = k) :
        HEq (fiberIntegralInDegree o (cast (congrArg (Field P) ha.symm) ω))
          (fiberIntegralInDegree o (cast (congrArg (Field P) hb.symm) ω)) := by
      subst b
      rfl
    change cast (degreeField_eq_field S h)
      (cast ((ite_eq_left hh).symm) (fiberIntegralInDegree o (he.symm ▸ ω))) = _
    have cast_eq_rec {i j : ℕ} (e : i = j) (α : Field P i) :
        (e ▸ α : Field P j) = cast (congrArg (Field P) e) α := by
      subst j
      rfl
    rw [cast_eq_rec]
    have haux := aux j.toNat l hl he (by omega)
    apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).trans haux)
  · omega

/-- The ordinary-degree equation with positive output degree gives the
corresponding equation in the shared signed-degree spaces. -/
theorem signed_stokes_of_inDegree
    {n m m' k l : ℕ} {a b c : ModelKind} {U E E' : Type u}
    [TopologicalSpace U] [TopologicalSpace E] [TopologicalSpace E']
    {S : SmoothManifold n a U} {P : SmoothManifold m b E} {Q : SmoothManifold m' c E'}
    {p : E → U} {p' : E' → U} {hp : IsSmoothMap P S p} {hp' : IsSmoothMap Q S p'}
    {V : VerticalTangentBundle P S p hp} {V' : VerticalTangentBundle Q S p' hp'}
    (q : VerticalOrientation V) (q' : VerticalOrientation V')
    (ω : Field P k) (ω' : Field Q k) (hl : k = l + (m - n)) (hb : m - n = (m' - n) + 1)
    (heq :
      fiberIntegralInDegree q
          (cast (congrArg (Field P) (show k + 1 = (l + 1) + (m - n) by omega))
            (exteriorDerivativeValue V.source k ω)) =
        exteriorDerivativeValue V.target l
          (fiberIntegralInDegree q (cast (congrArg (Field P) hl) ω)) +
        (-1 : ℝ) ^ (l + 1) • fiberIntegralInDegree q'
          (cast (congrArg (Field Q) (show k = (l + 1) + (m' - n) by omega)) ω')) :
    fiberIntegral q (exteriorDerivativeValue V.source k ω) =
      signedAdd
        (derivative_degree k _ ▸ signedDerivative V.target (fiberIntegral q ω))
        (signedSmul ((-1 : ℝ) ^ (((k : ℤ) - ((m - n : ℕ) : ℤ) + 1).toNat))
          ((show (k : ℤ) - ((m' - n : ℕ) : ℤ) =
            ((k + 1 : ℕ) : ℤ) - ((m - n : ℕ) : ℤ) by omega) ▸ fiberIntegral q' ω')) := by
  let j : ℤ := (k : ℤ) - ((m - n : ℕ) : ℤ)
  have h : j = (l : ℤ) := by dsimp [j]; omega
  have he : ((k + 1 : ℕ) : ℤ) - ((m - n : ℕ) : ℤ) = ((l + 1 : ℕ) : ℤ) := by omega
  apply (Equiv.cast (degreeField_eq_field S he)).injective
  change toField S he _ = toField S he _
  rw [signedAdd_toField, signedSmul_toField, toField_cast, toField_cast,
    signedDerivative_toField V.target h, fiberIntegral_toField, fiberIntegral_toField,
    fiberIntegral_toField]
  have hexp : (j + 1).toNat = l + 1 := by omega
  change _ = _ + (-1 : ℝ) ^ (j + 1).toNat • _
  rw [hexp]
  exact heq


private theorem field_eq_zero_of_dimension {n k : ℕ} {a : ModelKind}
    {U : Type u} [TopologicalSpace U] {S : SmoothManifold n a U}
    (C : CotangentBundle S) (hk : n < k) (ω : Field S k) : ω = 0 := by
  have : IsEmpty (Index n k) := ⟨fun I => by
    let e := Set.powersetCard.ofFinEmbEquiv.symm I
    have hle := Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at hle
    omega⟩
  funext y
  obtain ⟨c, hc, hy⟩ := S.smoothStructure.property.1.1 y
  change ω y = 0
  exact (Geo06.DifferentialForms.coefficient_expansion C k c hc ω ⟨y, hy⟩).trans
    (Finset.sum_of_isEmpty _)

/-- Signed fields above the base dimension vanish by alternation. -/
theorem degreeField_subsingleton_of_dimension
    {n : ℕ} {a : ModelKind} {U : Type u} [TopologicalSpace U]
    {S : SmoothManifold n a U} (C : CotangentBundle S) {j : ℤ} (hj : (n : ℤ) < j) :
    Subsingleton (DegreeField S j) := by
  have hn : 0 ≤ j := by omega
  have h : j = (j.toNat : ℤ) := by omega
  constructor
  intro f g
  apply (Equiv.cast (degreeField_eq_field S h)).injective
  change toField S h f = toField S h g
  exact (field_eq_zero_of_dimension C (by omega) _).trans
    (field_eq_zero_of_dimension C (by omega) _).symm

/-- For an empty projection source the shared signed-degree pushforward
is zero in every degree, including when the boundary product is empty. -/
theorem fiberIntegral_empty_source
    {m k : ℕ} {b : ModelKind} {E : Type u} [TopologicalSpace E] [IsEmpty E]
    {P : SmoothManifold m b E} {p : E → U} {hp : IsSmoothMap P S p}
    {V : VerticalTangentBundle P S p hp} (H : IsFiberSubmersion P S p)
    (o : VerticalOrientation V) (ω : Field P k) (hω : IsRegularField V.source ⊤ k ω) :
    fiberIntegral o ω = signedZero S ((k : ℤ) - ((m - n : ℕ) : ℤ)) := by
  by_cases hk : k < m - n
  · exact (degreeField_subsingleton (S := S) (by omega)).elim _ _
  · let l := k - (m - n)
    have he : (k : ℤ) - ((m - n : ℕ) : ℤ) = (l : ℤ) := by dsimp [l]; omega
    apply (Equiv.cast (degreeField_eq_field S he)).injective
    change toField S he _ = toField S he _
    rw [fiberIntegral_toField, signedZero_toField]
    let η := cast (congrArg (Field P) (show k = l + (m - n) by omega)) ω
    have hcast {i j : ℕ} (e : i = j) (α : Field P i) (hα : IsRegularField V.source ⊤ i α) :
        IsRegularField V.source ⊤ j (cast (congrArg (Field P) e) α) := by
      subst j
      exact hα
    have hη : IsRegularField V.source ⊤ (l + (m - n)) η := hcast (by omega) ω hω
    funext y
    exact Geo06.OrientedFiberIntegral.fiber_integral_empty o H η hη y inferInstance

end SignedDegrees
section FixedChartLocalization

open Filter MeasureTheory
open SmoothManifolds.ModelData SmoothManifolds.TangentBundleData
  SmoothManifolds.FormPullbackData SmoothManifolds.PartitionData
open scoped Topology

/-- A compact fiber admits one finite chart localization for all of its top
forms, with a fixed compact support in each ambient chart coordinate space. -/
theorem exists_fixed_compact_chart_integrals
    {r : ℕ} {b : ModelKind} {K : Type u} [TopologicalSpace K] [CompactSpace K]
    (T : SmoothManifold r b K) (o : Orientation T) (s : SignedCharts T)
    (hs : RepresentsSignedCharts o.val s) (C : FiberCoordinates T) :
    ∃ (c : {c // c ∈ T.smoothStructure.val} → ModelChart r b K)
      (hc : ∀ i, c i ∈ T.smoothStructure.val)
      (ρ : {c // c ∈ T.smoothStructure.val} → K → ℝ)
      (I : Finset {c // c ∈ T.smoothStructure.val})
      (A : {c // c ∈ T.smoothStructure.val} → Set (Euclidean r)),
      (∀ i, ScalarSmooth T.smoothStructure.val (ρ i)) ∧
      (∀ i, A i = (fun z => (c i z).val) '' sectionSupport (ρ i)) ∧
      (∀ i, IsCompact (A i) ∧ A i ⊆ Subtype.val '' (c i).target) ∧
      (∀ (η : CompactTopForm T) i, IntegrableOn (signedCoordinateCoefficient s C (c i) (hc i)
        (fun z => ρ i z • η.field z)) (A i)) ∧
      ∀ η : CompactTopForm T,
        Specs.Geo06.OrientedIntegration.integralValue o η =
          ∑ i ∈ I, ∫ y in A i, signedCoordinateCoefficient s C (c i) (hc i)
            (fun z => ρ i z • η.field z) y := by
  classical
  let J := {c // c ∈ T.smoothStructure.val}
  let c : J → ModelChart r b K := Subtype.val
  let hc : ∀ i : J, c i ∈ T.smoothStructure.val := Subtype.property
  obtain ⟨ρ, hρ, hsub⟩ := Geo06.SmoothPartitions.exists_smooth_partition T
    (fun i : J => (c i).source) (fun i => (c i).open_source)
    (fun x => by
      obtain ⟨e, he, hx⟩ := T.smoothStructure.property.1.1 x
      exact ⟨⟨e, he⟩, hx⟩)
  let I := hρ.2.2.1.finite_nonempty_of_compact.toFinset
  let A (i : J) := (fun z => (c i z).val) '' sectionSupport (ρ i)
  have hA (i : J) : IsCompact (A i) ∧ A i ⊆ Subtype.val '' (c i).target := by
    constructor
    · apply (isClosed_closure.isCompact).image_of_continuousOn
      exact (continuous_subtype_val.comp_continuousOn (c i).continuousOn).mono (hsub i)
    · rintro z ⟨x, hx, rfl⟩
      exact ⟨c i x, (c i).map_source (hsub i hx), rfl⟩
  have hρc (i : J) : Continuous (ρ i) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (continuous_apply (0 : Fin 1)).continuousAt.comp ((hρ.1 i x).1)
  refine ⟨c, hc, ρ, I, A, hρ.1, fun _ => rfl, hA, ?_, ?_⟩
  · intro η i
    let θ := SmoothManifolds.GlobalIntegrationResults.weightForm (ρ i) (hρc i) η
    apply (Geo06.OrientedIntegration.coordinate_integrable T s C (c i) (hc i) θ ?_).integrableOn
    exact fun _ hz => hsub i (SmoothManifolds.GlobalIntegrationResults.weight_support T r η.field (ρ i) hz).1
  intro η
  let term (i : J) := coordinateIntegral s C (c i) (hc i) (fun z => ρ i z • η.field z)
  have hloc : SmoothManifolds.GlobalIntegrationData.IsLocalization c ρ η :=
    ⟨hρc, hρ.2.2.1, hsub, univ, isOpen_univ, subset_univ _, fun z _ => hρ.2.2.2 z⟩
  rw [Geo06.OrientedIntegration.localization T o (Specs.Geo06.OrientedIntegration.integralValue o)
    (Geo06.OrientedIntegration.integral_spec o) s hs C c hc ρ η hloc]
  change ∑ᶠ i, term i = _
  have hzero : ∀ i ∉ I, term i = 0 := by
    intro i hi
    have hempty : ¬ (sectionSupport (ρ i)).Nonempty :=
      fun hz => hi ((Set.Finite.mem_toFinset hρ.2.2.1.finite_nonempty_of_compact).2 hz)
    have hρi (z : K) : ρ i z = 0 := by
      by_contra hn
      exact hempty ⟨z, subset_closure hn⟩
    have hz : (fun z => ρ i z • η.field z) = 0 := by
      funext z
      simp only [hρi, zero_smul, Pi.zero_apply]
    exact (congrArg (coordinateIntegral s C (c i) (hc i)) hz).trans
      (SmoothManifolds.GlobalConstructionResults.coordinate_zero s C (c i) (hc i))
  refine (finsum_eq_sum_of_support_subset (f := term) (s := I) (fun i hi => by
    by_contra hn
    exact hi (hzero i hn))).trans ?_
  apply Finset.sum_congr rfl
  intro i hi
  let F := signedCoordinateCoefficient s C (c i) (hc i) (fun z => ρ i z • η.field z)
  change ∫ y, F y = ∫ y in A i, F y
  rw [← integral_indicator (hA i).1.isClosed.measurableSet]
  have hFi : (A i).indicator F = F := by
    funext y
    by_cases hy : y ∈ A i
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      symm
      unfold F signedCoordinateCoefficient extendModel modelSignedCoefficient
      split
      next hm =>
        split
        next ht =>
          have hz : ρ i ((c i).symm ⟨y, hm⟩) = 0 := by
            by_contra hne
            apply hy
            refine ⟨(c i).symm ⟨y, hm⟩, subset_closure hne, ?_⟩
            exact congrArg Subtype.val ((c i).right_inv ht)
          have h0 : (fun z => ρ i z • η.field z) ((c i).symm ⟨y, hm⟩) = 0 := by
            simp only [hz, zero_smul]
          unfold topCoefficient
          rw [h0]
          simp
        · rfl
      · rfl
  rw [hFi]

end FixedChartLocalization
theorem productPushforwardC1_of_smooth
    {n r : ℕ} {a c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {P : SmoothManifold (n + r) c (U × K)}
    {hf : IsSmoothMap P S Prod.fst} {V : VerticalTangentBundle P S Prod.fst hf}
    (q : VerticalOrientation V)
    (hsmooth : ∀ {l : ℕ} (η : Field P (l + (n + r - n))),
      IsRegularField V.source ⊤ _ η →
        ∀ C : CotangentBundle S, IsRegularField C ⊤ l (fiberIntegralInDegree q η))
    {k : ℕ} (ω : Field P k) (hω : IsRegularField V.source ⊤ k ω) :
    ProductPushforwardC1 q ω := by
  intro hk
  let l := k - (n + r - n)
  have he : k = l + (n + r - n) := by dsimp [l]; omega
  have hcast {i j : ℕ} (e : i = j) (η : Field P i) (hη : IsRegularField V.source ⊤ i η) :
      IsRegularField V.source ⊤ j (e ▸ η) := by
    subst j
    exact hη
  let η : Field P (l + (n + r - n)) := he ▸ ω
  have hη : IsRegularField V.source ⊤ (l + (n + r - n)) η := hcast he ω hω
  change IsRegularField V.target 1 l (fiberIntegralInDegree q η)
  have hβ : IsRegularField V.target ⊤ l (fiberIntegralInDegree q η) := hsmooth η hη V.target
  exact regularField_mono V.target l le_top hβ



section ChartAssembly

open Filter MeasureTheory
open SmoothManifolds.ModelData SmoothManifolds.ProductData SmoothManifolds.TangentBundleData
  SmoothManifolds.ExteriorDerivativeResults
  SmoothManifolds.FormPullbackData SmoothManifolds.PartitionData
open SmoothManifolds.CovectorData (coordinateVector)
open scoped Topology BigOperators
open Specs.Geo06.FiberStokesProductCharts
open Specs.Geo06.FiberStokesCoefficientDerivatives
open Specs.Geo06.FiberStokesSliceIntegrals (IsSliceContraction)
open Geo06.FiberStokesProductCharts (pairedTangent_projection_coordinates
  product_projection_coordinates product_slice_differential exists_paired_form_extension)
open Geo06.FiberStokesCoefficientDerivatives (chartMultiplier_locallyExtendsAt
  signedCoordinateCoefficient_eq_chartMultiplier_mul)

private def ambientTarget {m : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (c : ModelChart m a X) : Set (Euclidean m) := Subtype.val '' c.target

private theorem chart_mem_ambientTarget {m : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] (c : ModelChart m a X) {x : X} (hx : x ∈ c.source) :
    (c x).val ∈ ambientTarget c :=
  ⟨c x, c.map_source hx, rfl⟩

private def ambientChartInverse {m : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (c : ModelChart m a X) {t : Euclidean m} (ht : t ∈ ambientTarget c) : X :=
  c.symm (Classical.choose ht)

private theorem ambientChartInverse_mem {m : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (c : ModelChart m a X) {t : Euclidean m} (ht : t ∈ ambientTarget c) :
    ambientChartInverse c ht ∈ c.source := c.map_target (Classical.choose_spec ht).1

private theorem chart_ambientChartInverse {m : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] (c : ModelChart m a X) {t : Euclidean m}
    (ht : t ∈ ambientTarget c) : (c (ambientChartInverse c ht)).val = t :=
  (congrArg Subtype.val (c.right_inv (Classical.choose_spec ht).1)).trans
    (Classical.choose_spec ht).2

private theorem coordinateCoefficient_on_chart
    {r : ℕ} {b : ModelKind} {K : Type u} [TopologicalSpace K]
    {T : SmoothManifold r b K} (D : FiberCoordinates T)
    (f : ModelChart r b K) (hf : f ∈ T.smoothStructure.val) (η : Field T r)
    (t : K) (ht : t ∈ f.source) :
    coordinateCoefficient D f hf η (f t).val = topCoefficient D f hf t ht η := by
  have htarget : f t ∈ f.target := f.map_source ht
  have h1 : coordinateCoefficient D f hf η (f t).val =
      topCoefficient D f hf (f.symm (f t)) (f.map_target htarget) η :=
    SmoothManifolds.StokesResults.coordinateCoefficient_at D f hf η (f t) htarget
  let G : f.source → ℝ := fun z => topCoefficient D f hf z.val z.property η
  let u : f.source := ⟨f.symm (f t), f.map_target htarget⟩
  let v : f.source := ⟨t, ht⟩
  have h : u = v := Subtype.ext (f.left_inv ht)
  have h2 := congrArg G h
  change topCoefficient D f hf (f.symm (f t)) (f.map_target htarget) η =
    topCoefficient D f hf t ht η at h2
  exact h1.trans h2

private theorem coordinateCoefficient_chart {m : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] {S : SmoothManifold m a X} (C : FiberCoordinates S)
    (c : ModelChart m a X) (hc : c ∈ S.smoothStructure.val)
    {x : X} (hx : x ∈ c.source) (θ : Field S m) :
    coordinateCoefficient C c hc θ (c x).val =
      evaluate (TangentSpace S x) m (θ x)
        (fun j => modelTangent C c hc x hx ((Pi.basisFun ℝ (Fin m)) j)) := by
  rw [coordinateCoefficient_on_chart C c hc θ x hx]
  unfold topCoefficient
  apply congrArg (evaluate (TangentSpace S x) m (θ x))
  funext j
  rw [Pi.basisFun_apply]
  unfold SmoothManifolds.CovectorData.coordinateVector modelTangent
  rfl

private theorem evaluate_field_cast {m i j : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] {S : SmoothManifold m a X}
    (h : i = j) (θ : Field S i) (x : X) (v : Fin j → TangentSpace S x) :
    evaluate (TangentSpace S x) j (cast (congrArg (Field S) h) θ x) v =
      evaluate (TangentSpace S x) i (θ x) (v ∘ Fin.cast h) := by
  subst j
  rfl

private theorem regular_field_cast {m i j : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] {S : SmoothManifold m a X} (C : CotangentBundle S)
    (h : i = j) (θ : Field S i) (hθ : IsRegularField C ⊤ i θ) :
    IsRegularField C ⊤ j (cast (congrArg (Field S) h) θ) := by
  subst j
  exact hθ

private theorem regular_exteriorDerivative {m k : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] {S : SmoothManifold m a X} (C : CotangentBundle S)
    (θ : Field S k) (hθ : IsRegularField C ⊤ k θ) :
    IsRegularField C ⊤ (k + 1) (exteriorDerivativeValue C k θ) :=
  derivative_regular C k ⊤ ⊤ le_top _ _ hθ
    (Geo06.ExteriorDerivative.chart_formula C k θ (regularField_mono C k le_top hθ))

private theorem evaluate_sum_setIntegral
    {n m l : ℕ} {ι : Type u} (I : Finset ι) (A : ι → Set (Euclidean m))
    (H : ι → Euclidean m → Form (Euclidean n) l)
    (hH : ∀ i ∈ I, IntegrableOn (H i) (A i)) (v : Fin l → Euclidean n) :
    (∑ i ∈ I, ∫ t in A i, H i t) v = ∑ i ∈ I, ∫ t in A i, H i t v := by
  let E := ContinuousAlternatingMap.apply ℝ (Euclidean n) ℝ v
  change E (∑ i ∈ I, ∫ t in A i, H i t) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i hi => (E.integral_comp_comm (hH i hi)).symm)

private theorem locallyExtendsAt_continuousOn {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : Set X) (F : X → Y) (hF : ∀ x ∈ s, LocallyExtendsAt s F x) : ContinuousOn F s := by
  intro x hx
  obtain ⟨N, G, hN, hxN, hG, hGF⟩ := hF x hx
  apply ((hG.contDiffAt (hN.mem_nhds hxN)).continuousAt.continuousWithinAt).congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hxN), self_mem_nhdsWithin] with y hyN hys
    exact (hGF ⟨hyN, hys⟩).symm
  · exact (hGF ⟨hxN, hx⟩).symm


private theorem ambientChartInverse_chart {m : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] (c : ModelChart m a X) {x : X} (hx : x ∈ c.source)
    (ht : (c x).val ∈ ambientTarget c) : ambientChartInverse c ht = x := by
  have he : Classical.choose ht = c x := Subtype.ext (Classical.choose_spec ht).2
  exact (congrArg c.symm he).trans (c.left_inv hx)

private theorem exists_chart_product_coefficient
    {n m k : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold m b K}
    {P : SmoothManifold (n + m) c (U × K)}
    (M : ProductPresentation S T P) (C : CotangentBundle M.product)
    (B : CotangentBundle P) (ω : Field P k) (hω : IsRegularField B ⊤ k ω)
    (e : ModelChart n .euclidean U) (f : ModelChart m b K)
    (he : e ∈ M.base.smoothStructure.val) (hf : f ∈ T.smoothStructure.val) :
    ∃ A : Euclidean n × Euclidean m → Form (Euclidean n × Euclidean m) k,
      (∀ (p : U × K) (hp : p ∈ (productChart M.coords e f).source)
        (v : Fin k → Euclidean n × Euclidean m),
        A ((e p.1).val, (f p.2).val) v = evaluate (TangentSpace P p) k (ω p)
          (fun j => pairedTangent M C.tangent.fiberCoordinates e f he hf p hp (v j))) ∧
      ∀ (p : U × K) (hp : p ∈ (productChart M.coords e f).source),
        ∃ (N : Set (Euclidean n × Euclidean m))
          (G : Euclidean n × Euclidean m → Form (Euclidean n × Euclidean m) k),
          IsOpen N ∧ ((e p.1).val, (f p.2).val) ∈ N ∧ ContDiffOn ℝ 1 G N ∧
          EqOn G A (N ∩ (ambientTarget e ×ˢ ambientTarget f)) ∧
          ∀ v : Fin (k + 1) → Euclidean n × Euclidean m,
            extDeriv G ((e p.1).val, (f p.2).val) v =
              evaluate (TangentSpace P p) (k + 1) (exteriorDerivativeValue B k ω p)
                (fun j => pairedTangent M C.tangent.fiberCoordinates e f he hf p hp (v j)) := by
  classical
  let d := productChart M.coords e f
  have hd : d.source = e.source ×ˢ f.source :=
    (SmoothManifolds.productChart_source_apply M.coords e f).1
  choose W F hW hpoint hF hEval hDeriv using fun p : d.source =>
    exists_paired_form_extension M B C k ω hω e f he hf p.val p.property
  let inv (z : Euclidean n × Euclidean m) (hz : z ∈ ambientTarget e ×ˢ ambientTarget f) :
      d.source := ⟨(ambientChartInverse e hz.1, ambientChartInverse f hz.2),
    hd.symm ▸ ⟨ambientChartInverse_mem e hz.1, ambientChartInverse_mem f hz.2⟩⟩
  let A (z : Euclidean n × Euclidean m) := if hz : z ∈ ambientTarget e ×ˢ ambientTarget f then
    F (inv z hz) z else 0
  have hA (p : U × K) (hp : p ∈ d.source) :
      A ((e p.1).val, (f p.2).val) = F ⟨p, hp⟩ ((e p.1).val, (f p.2).val) := by
    have hm : p ∈ e.source ×ˢ f.source := hd ▸ hp
    have ht : ((e p.1).val, (f p.2).val) ∈ ambientTarget e ×ˢ ambientTarget f :=
      ⟨chart_mem_ambientTarget e hm.1, chart_mem_ambientTarget f hm.2⟩
    unfold A
    rw [dite_eq_left ht]
    congr 1
    apply Subtype.ext
    exact Prod.ext (ambientChartInverse_chart e hm.1 ht.1) (ambientChartInverse_chart f hm.2 ht.2)
  refine ⟨A, ?_, ?_⟩
  · intro p hp v
    rw [hA p hp]
    exact hEval ⟨p, hp⟩ p hp (hpoint ⟨p, hp⟩) v
  · intro p hp
    let q : d.source := ⟨p, hp⟩
    refine ⟨W q, F q, hW q, hpoint q, (hF q).of_le (WithTop.coe_le_coe.mpr le_top), ?_, hDeriv q⟩
    intro z hz
    let t := inv z hz.2
    have ht : ((e t.val.1).val, (f t.val.2).val) = z :=
      Prod.ext (chart_ambientChartInverse e hz.2.1) (chart_ambientChartInverse f hz.2.2)
    have hzW : ((e t.val.1).val, (f t.val.2).val) ∈ W q := ht.symm ▸ hz.1
    apply ContinuousAlternatingMap.ext
    intro v
    rw [← ht, hA t.val t.property]
    exact (hEval q t.val t.property hzW v).trans
      (hEval t t.val t.property (hpoint t) v).symm


private theorem euclidean_chart_target_open {n : ℕ} {U : Type u} [TopologicalSpace U]
    (e : ModelChart n .euclidean U) : IsOpen (Subtype.val '' e.target) := by
  exact (Geo06.ManifoldModels.euclideanModelHomeomorph n).isOpenMap e.target e.open_target

/-- Compute the derivative of an integrated coefficient on an ordinary base
chart after transporting the tangent tuple to the original base. -/
private theorem exteriorDerivative_of_base_chart_integral
    {n l : ℕ} {a : ModelKind} {U : Type u} [TopologicalSpace U]
    {S : SmoothManifold n a U} (R : SmoothManifold n .euclidean U)
    (A : CotangentBundle S) (B : CotangentBundle R) (hid : IsSmoothMap R S id)
    (e : ModelChart n .euclidean U) (he : e ∈ R.smoothStructure.val)
    (α : Field S l) (hα : IsRegularField A 1 l α) (x : U) (hx : x ∈ e.source)
    (G : Euclidean n → Euclidean n [⋀^Fin l]→L[ℝ] ℝ)
    (hG : ∀ (y : U) (hy : y ∈ e.source) (v : Fin l → Euclidean n),
      G (e y).val v = evaluate (TangentSpace S y) l (α y)
        (fun i => differentialValue R S id hid y
          ((B.tangent.fiberCoordinates.equiv e he y hy).symm (v i))))
    (v : Fin (l + 1) → Euclidean n) :
    evaluate (TangentSpace S x) (l + 1) (exteriorDerivativeValue A l α x)
      (fun i => differentialValue R S id hid x
        ((B.tangent.fiberCoordinates.equiv e he x hx).symm (v i))) =
      extDeriv G (e x).val v := by
  let η : Field R l := smoothPullbackValue R S id hid α
  obtain ⟨hη, hExterior⟩ := Geo06.ExteriorDerivative.c1_naturality B A id hid l α hα
  change IsRegularField B 1 l η at hη
  change smoothPullbackValue R S id hid (exteriorDerivativeValue A l α) =
    exteriorDerivativeValue B l η at hExterior
  let E := Euclidean.coefficientAlternatingEquiv n l
  obtain ⟨W, hW, hxW, F, hF, hMatch⟩ := hη e he ⟨x, hx⟩
  have hCoefficients : ∀ (y : U) (hy : y ∈ e.source), (e y).val ∈ W →
      G (e y).val = E (F (e y).val) := by
    intro y hy hyW
    ext w
    rw [hG y hy w]
    have hPull := Geo06.FormPullback.pullback_apply R S id
      (differentialValue R S id hid) l α y
      (fun i => (B.tangent.fiberCoordinates.equiv e he y hy).symm (w i))
    change evaluate (TangentSpace R y) l (η y) _ =
      evaluate (TangentSpace S y) l (α y)
        (fun i => differentialValue R S id hid y
          ((B.tangent.fiberCoordinates.equiv e he y hy).symm (w i))) at hPull
    have hEq : F (e y).val = fun i => coefficients B l e he η ⟨y, hy⟩ i :=
      hMatch ⟨y, hy⟩ hyW
    rw [← hPull, hEq]
    let J := B.tangent.fiberCoordinates.equiv e he y hy
    change evaluate (TangentSpace R y) l (η y) (fun i => J.symm (w i)) =
      Euclidean.coefficientAlternatingEquiv n l
        ((((Pi.basisFun ℝ (Fin n)).map J.symm).dualBasis.exteriorPower l).equivFun (η y)) w
    with_reducible exact
      (@coefficientAlternating_evaluate.{u} (TangentSpace R y) _ _ n l J (η y) w).symm
  have hNear : G =ᶠ[𝓝 (e x).val] (fun y => E (F y)) := by
    have hOpen := hW.inter (euclidean_chart_target_open e)
    have hMem : (e x).val ∈ W ∩ Subtype.val '' e.target :=
      ⟨hxW, ⟨e x, e.map_source hx, rfl⟩⟩
    filter_upwards [hOpen.mem_nhds hMem] with z hz
    obtain ⟨hzW, t, ht, rfl⟩ := hz
    have hInv := e.right_inv ht
    have heW : (e (e.symm t)).val ∈ W := by simpa only [hInv] using hzW
    simpa only [hInv] using hCoefficients (e.symm t) (e.map_target ht) heW
  have hPull := Geo06.FormPullback.pullback_apply R S id (differentialValue R S id hid)
    (l + 1) (exteriorDerivativeValue A l α) x
    (fun i => (B.tangent.fiberCoordinates.equiv e he x hx).symm (v i))
  change evaluate (TangentSpace R x) (l + 1)
    (smoothPullbackValue R S id hid (exteriorDerivativeValue A l α) x) _ =
    evaluate (TangentSpace S x) (l + 1) (exteriorDerivativeValue A l α x)
      (fun i => differentialValue R S id hid x
        ((B.tangent.fiberCoordinates.equiv e he x hx).symm (v i))) at hPull
  rw [← hPull, hExterior, Geo06.ExteriorDerivative.chart_formula B l η hη e he x hx,
    coordinateDerivative_evaluate_extension B l e he η x hx W hW hxW F hF hMatch]
  exact congrArg (fun f : Euclidean n [⋀^Fin (l + 1)]→L[ℝ] ℝ => f v) hNear.extDeriv_eq.symm

open private differential_id_roundtrip from MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesProductCharts

private theorem base_chart_tangent_surjective
    {n : ℕ} {a : ModelKind} {U : Type u} [TopologicalSpace U]
    {S : SmoothManifold n a U} (R : SmoothManifold n .euclidean U)
    (B : CotangentBundle R) (hid : IsSmoothMap R S id) (hinv : IsSmoothMap S R id)
    (e : ModelChart n .euclidean U) (he : e ∈ R.smoothStructure.val)
    (x : U) (hx : x ∈ e.source) :
    Function.Surjective (fun v => differentialValue R S id hid x
      ((B.tangent.fiberCoordinates.equiv e he x hx).symm v)) := by
  intro v
  let C := B.tangent.fiberCoordinates.equiv e he x hx
  refine ⟨C (differentialValue S R id hinv x v), ?_⟩
  change differentialValue R S id hid x
      (C.symm (C (differentialValue S R id hinv x v))) = v
  rw [C.symm_apply_apply]
  exact differential_id_roundtrip hinv hid x v


open private chart_coefficients_evaluate from MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesProductCharts

private theorem chart_derivative_of_alternating_extension
    {m k : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {S : SmoothManifold m a X} (C : CotangentBundle S)
    (c : ModelChart m a X) (hc : c ∈ S.smoothStructure.val)
    (ω : Field S k) (hω : IsRegularField C 1 k ω)
    (p : X) (hp : p ∈ c.source)
    (W : Set (Euclidean m)) (hW : IsOpen W) (hpW : (c p).val ∈ W)
    (F : Euclidean m → Form (Euclidean m) k) (hF : ContDiffOn ℝ 1 F W)
    (hEq : ∀ q : c.source, (c q.val).val ∈ W → ∀ w : Fin k → Euclidean m,
      F (c q.val).val w = evaluate (TangentSpace S q.val) k (ω q.val)
        (fun i => modelTangent C.tangent.fiberCoordinates c hc q.val q.property (w i)))
    (w : Fin (k + 1) → Euclidean m) :
    extDeriv F (c p).val w =
      evaluate (TangentSpace S p) (k + 1) (exteriorDerivativeValue C k ω p)
        (fun i => modelTangent C.tangent.fiberCoordinates c hc p hp (w i)) := by
  let E := Euclidean.coefficientAlternatingEquiv m k
  let G : Euclidean m → Index m k → ℝ := fun z => E.symm (F z)
  have hG : ContDiffOn ℝ 1 G W := E.symm.contDiff.comp_contDiffOn hF
  have hcoeff (q : c.source) (hq : (c q.val).val ∈ W) :
      G (c q.val).val = fun I => coefficients C k c hc ω q I := by
    apply E.injective
    change E (E.symm (F (c q.val).val)) = _
    rw [E.apply_symm_apply]
    ext v
    exact (hEq q hq v).trans (chart_coefficients_evaluate C c hc ω q.val q.property v).symm
  rw [Geo06.ExteriorDerivative.chart_formula C k ω hω c hc p hp]
  have hd := (coordinateDerivative_evaluate_extension C k c hc ω p hp W hW hpW G hG hcoeff w).symm
  have hFG : (fun z => E (G z)) = F := funext fun z => E.apply_symm_apply (F z)
  rw [hFG] at hd
  exact hd

private theorem pairedTangent_horizontal
    {n r : ℕ} {a b c : ModelKind} {U K : Type u} [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold r b K}
    {P : SmoothManifold (n + r) c (U × K)}
    (M : ProductPresentation S T P) (hP : IsSmoothProduct S T P)
    (C : FiberCoordinates M.product) (B : FiberCoordinates M.base) (D : FiberCoordinates T)
    (e : ModelChart n .euclidean U) (f : ModelChart r b K)
    (he : e ∈ M.base.smoothStructure.val) (hf : f ∈ T.smoothStructure.val)
    (y : U) (t : K) (hy : y ∈ e.source) (ht : t ∈ f.source)
    (hyt : (y, t) ∈ (productChart M.coords e f).source) (v : Euclidean n) :
    pairedTangent M C e f he hf (y, t) hyt (v, 0) = horizontalLift M hP B e he y hy v t := by
  apply (productTangentEquiv hP (y, t)).injective
  rw [pairedTangent_projection_coordinates M hP C B D e f he hf (y, t) hy ht hyt]
  change (_, modelTangent D f hf t ht 0) =
    (productTangentEquiv hP (y, t)) ((productTangentEquiv hP (y, t)).symm _)
  rw [map_zero]
  exact ((productTangentEquiv hP (y, t)).apply_symm_apply _).symm

private theorem pairedTangent_vertical
    {n r : ℕ} {a b c : ModelKind} {U K : Type u} [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold r b K}
    {P : SmoothManifold (n + r) c (U × K)}
    (M : ProductPresentation S T P) (hP : IsSmoothProduct S T P)
    (C : FiberCoordinates M.product) (B : FiberCoordinates M.base) (D : FiberCoordinates T)
    (e : ModelChart n .euclidean U) (f : ModelChart r b K)
    (he : e ∈ M.base.smoothStructure.val) (hf : f ∈ T.smoothStructure.val)
    (y : U) (t : K) (hy : y ∈ e.source) (ht : t ∈ f.source)
    (hyt : (y, t) ∈ (productChart M.coords e f).source)
    (hSlice : IsSmoothMap T P (fun s => (y, s)))
    (hDS : ∀ (s : K) (w : TangentSpace T s),
      productTangentEquiv hP (y, s)
        (differentialValue T P (fun s => (y, s)) hSlice s w) = (0, w))
    (w : Euclidean r) :
    pairedTangent M C e f he hf (y, t) hyt (0, w) =
      differentialValue T P (fun s => (y, s)) hSlice t (modelTangent D f hf t ht w) := by
  apply (productTangentEquiv hP (y, t)).injective
  rw [pairedTangent_projection_coordinates M hP C B D e f he hf (y, t) hy ht hyt, hDS]
  simp

private theorem extDeriv_vertical_contraction_in_chart
    {n r l : ℕ} {a b c : ModelKind} {U K : Type u} [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold (r + 1) b K}
    {P : SmoothManifold (n + (r + 1)) c (U × K)}
    (M : ProductPresentation S T P) (hP : IsSmoothProduct S T P)
    (C : FiberCoordinates M.product) (B : FiberCoordinates M.base) (D : CotangentBundle T)
    (e : ModelChart n .euclidean U) (f : ModelChart (r + 1) b K)
    (he : e ∈ M.base.smoothStructure.val) (hf : f ∈ T.smoothStructure.val)
    (y : U) (t : K) (hy : y ∈ e.source) (ht : t ∈ f.source)
    (hSlice : IsSmoothMap T P (fun s => (y, s)))
    (hDS : ∀ (s : K) (w : TangentSpace T s), productTangentEquiv hP (y, s)
      (differentialValue T P (fun s => (y, s)) hSlice s w) = (0, w))
    (v : Fin (l + 1) → Euclidean n)
    (ω : Field P ((l + 1) + r)) (η : Field T r) (hη : IsRegularField D 1 r η)
    (hContract : IsSliceContraction hSlice ω (fun s i => horizontalLift M hP B e he y hy (v i) s) η)
    (W : Set (Euclidean n × Euclidean (r + 1))) (hW : IsOpen W)
    (htW : ((e y).val, (f t).val) ∈ W)
    (F : Euclidean n × Euclidean (r + 1) → Form (Euclidean n × Euclidean (r + 1)) ((l + 1) + r))
    (hF : ContDiffOn ℝ 1 F W)
    (hEq : ∀ (q : U × K) (hq : q ∈ (productChart M.coords e f).source),
      ((e q.1).val, (f q.2).val) ∈ W → ∀ w : Fin ((l + 1) + r) → Euclidean n × Euclidean (r + 1),
      F ((e q.1).val, (f q.2).val) w = evaluate (TangentSpace P q) ((l + 1) + r) (ω q)
        (fun i => pairedTangent M C e f he hf q hq (w i)))
    (w : Fin (r + 1) → Euclidean (r + 1)) :
    extDeriv (fun z => verticalCoefficient v (F ((e y).val, z))) (f t).val w =
      evaluate (TangentSpace T t) (r + 1) (exteriorDerivativeValue D r η t)
        (fun i => modelTangent D.tangent.fiberCoordinates f hf t ht (w i)) := by
  let g : Euclidean (r + 1) → Euclidean n × Euclidean (r + 1) := fun z => ((e y).val, z)
  have hg : ContDiff ℝ 1 g := contDiff_const.prodMk contDiff_id
  have hcomp := hF.comp hg.contDiffOn (show MapsTo g (g ⁻¹' W) W from fun _ hz => hz)
  have hSmooth := (verticalCoefficient v).contDiff.comp_contDiffOn hcomp
  refine chart_derivative_of_alternating_extension D f hf η hη t ht
    (g ⁻¹' W) (hW.preimage hg.continuous) htW _ hSmooth ?_ w
  intro q hq u
  have hyq : (y, q.val) ∈ (productChart M.coords e f).source := by
    rw [(SmoothManifolds.productChart_source_apply M.coords e f).1]
    exact ⟨hy, q.property⟩
  change verticalCoefficient v (F ((e y).val, (f q.val).val)) u = _
  rw [verticalCoefficient_apply, hEq (y, q.val) hyq hq]
  rw [hContract q.val (fun i => modelTangent D.tangent.fiberCoordinates f hf q.val q.property (u i))]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact pairedTangent_horizontal M hP C B D.tangent.fiberCoordinates e f he hf y q.val
      hy q.property hyq (v j)
  · simp only [Fin.append_right]
    exact pairedTangent_vertical M hP C B D.tangent.fiberCoordinates e f he hf y q.val
      hy q.property hyq hSlice hDS (u j)



private theorem regular_pushforward_in_degree
    {n m k l : ℕ} {a c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {P : SmoothManifold (n + m) c (U × K)}
    {hf : IsSmoothMap P S Prod.fst} {V : VerticalTangentBundle P S Prod.fst hf}
    (q : VerticalOrientation V) (ω : Field P k) (hC1 : ProductPushforwardC1 q ω)
    (hr : n + m - n ≤ k) (hl : k - (n + m - n) = l) :
    IsRegularField V.target 1 l
      (fiberIntegralInDegree q (cast (congrArg (Field P) (show k = l + (n + m - n) by omega)) ω)) := by
  subst l
  have hcast {i j : ℕ} (e : i = j) (θ : Field P i) :
      cast (congrArg (Field P) e) θ = (e ▸ θ : Field P j) := by
    subst j
    rfl
  rw [hcast]
  exact hC1 hr

private theorem integrated_horizontal_coefficient_eq
    {n r l : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold (r + 1) b K}
    {P : SmoothManifold (n + (r + 1)) c (U × K)}
    (M : ProductPresentation S T P) (hP : IsSmoothProduct S T P)
    (C : FiberCoordinates M.product) (B : FiberCoordinates M.base) (D : FiberCoordinates T)
    (H : IsFiberSubmersion P S Prod.fst)
    {V : VerticalTangentBundle P S Prod.fst hP.1}
    (q : VerticalOrientation V) (o : Orientation T)
    (ho : Specs.Geo06.FiberStokesSliceIntegrals.IsSecondFactorOrientation
      (hg := hP.2.1) (Nat.add_sub_cancel_left n (r + 1)) o q)
    (hEval : Specs.Geo06.FiberStokesSliceIntegrals.product_integral_evaluationType.{u})
    (ω : Field P ((l + 1) + r)) (hω : IsRegularField V.source ⊤ ((l + 1) + r) ω)
    (e : ModelChart n .euclidean U) (he : e ∈ M.base.smoothStructure.val)
    (s : SignedCharts T) {ι : Type u} (I : Finset ι) (f : ι → ModelChart (r + 1) b K)
    (hf : ∀ i, f i ∈ T.smoothStructure.val) (ρ : ι → K → ℝ) (Kc : ι → Set (Euclidean (r + 1)))
    (hKc : ∀ i ∈ I, IsCompact (Kc i)) (hKcTarget : ∀ i ∈ I, Kc i ⊆ ambientTarget (f i))
    (hLoc : ∀ ξ : CompactTopForm T,
      Specs.Geo06.OrientedIntegration.integralValue o ξ =
        ∑ i ∈ I, ∫ t in Kc i, signedCoordinateCoefficient s D (f i) (hf i)
          (fun z => ρ i z • ξ.field z) t)
    (A : ι → Euclidean n × Euclidean (r + 1) → Form (Euclidean n × Euclidean (r + 1)) ((l + 1) + r))
    (hA : ∀ i ∈ I, ∀ (p : U × K) (hp : p ∈ (productChart M.coords e (f i)).source)
      (v : Fin ((l + 1) + r) → Euclidean n × Euclidean (r + 1)),
      A i ((e p.1).val, (f i p.2).val) v =
        evaluate (TangentSpace P p) ((l + 1) + r) (ω p)
          (fun j => pairedTangent M C e (f i) he (hf i) p hp (v j)))
    (x : U) (hx : x ∈ e.source) (v : Fin l → Euclidean n)
    (hInt : ∀ i ∈ I, IntegrableOn
      (fun t => chartMultiplier s (f i) (hf i) (ρ i) t •
        horizontalCoefficient (Pi.basisFun ℝ (Fin (r + 1))) (A i ((e x).val, t))) (Kc i)) :
    (∑ i ∈ I, ∫ t in Kc i, chartMultiplier s (f i) (hf i) (ρ i) t •
      horizontalCoefficient (Pi.basisFun ℝ (Fin (r + 1))) (A i ((e x).val, t))) v =
      evaluate (TangentSpace S x) l
        (fiberIntegralInDegree q (cast (congrArg (Field P)
          (show (l + 1) + r = l + (n + (r + 1) - n) by omega)) ω) x)
        (fun j => differentialValue M.base S id M.chartToBase x (modelTangent B e he x hx (v j))) := by
  classical
  let hr := Nat.add_sub_cancel_left n (r + 1)
  let hdeg : (l + 1) + r = l + (r + 1) := (Nat.add_right_comm l r 1).symm
  let θ : Field P (l + (r + 1)) := cast (congrArg (Field P) hdeg) ω
  let vS : Fin l → TangentSpace S x :=
    fun j => differentialValue M.base S id M.chartToBase x (modelTangent B e he x hx (v j))
  let L (t : K) (j : Fin l) : TangentSpace P (x, t) :=
    horizontalLift M hP B e he x hx (v j) t
  obtain ⟨hSlice, hDS⟩ := product_slice_differential hP x
  have hL (t : K) (j : Fin l) : differentialValue P S Prod.fst hP.1 (x, t) (L t j) = vS j := by
    let E := productTangentEquiv hP (x, t)
    have hcoord := (product_projection_coordinates hP (x, t) E
      (Geo06.FiberStokesProductCharts.productTangentEquiv_spec hP (x, t)) (L t j)).1
    have hsplit : E (L t j) = (vS j, 0) := E.apply_symm_apply _
    exact hcoord.symm.trans (congrArg Prod.fst hsplit)
  obtain ⟨ξ, hξ, hIntegral⟩ := hEval hr H q o ho x hSlice θ
    (regular_field_cast V.source hdeg ω hω) vS L hL
  have hCast : cast (congrArg (Field P) (congrArg (l + ·) hr.symm)) θ =
      cast (congrArg (Field P) (show (l + 1) + r = l + (n + (r + 1) - n) by omega)) ω := by
    unfold θ
    rw [cast_cast]
  rw [hCast] at hIntegral
  change _ = evaluate (TangentSpace S x) l
    (fiberIntegralInDegree q (cast (congrArg (Field P)
       (show (l + 1) + r = l + (n + (r + 1) - n) by omega)) ω) x) vS
  rw [hIntegral, hLoc ξ]
  let frame := Pi.basisFun ℝ (Fin (r + 1))
  rw [evaluate_sum_setIntegral I Kc _ hInt v]
  apply Finset.sum_congr rfl
  intro i hi
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict (μ := volume) (hKc i hi).isClosed.measurableSet] with y hy
  let hyTarget := hKcTarget i hi hy
  let t := ambientChartInverse (f i) hyTarget
  have ht : t ∈ (f i).source := ambientChartInverse_mem (f i) hyTarget
  have hty : (f i t).val = y := chart_ambientChartInverse (f i) hyTarget
  have hxt : (x, t) ∈ (productChart M.coords e (f i)).source := by
    rw [(SmoothManifolds.productChart_source_apply M.coords e (f i)).1]
    exact ⟨hx, ht⟩
  rw [signedCoordinateCoefficient_eq_chartMultiplier_mul, ← hty, coordinateCoefficient_chart D (f i) (hf i) ht]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  congr 1
  rw [horizontalCoefficient_apply, hA i hi (x, t) hxt]
  rw [hξ t (fun j => modelTangent D (f i) (hf i) t ht (frame j)),
    evaluate_field_cast hdeg ω (x, t)]
  congr 1
  funext j
  let hcast := Fin.cast hdeg j
  change pairedTangent M C e (f i) he (hf i) (x, t) hxt
      (Fin.append (fun i => (v i, 0)) (fun i => (0, frame i)) hcast) =
    Fin.append (L t)
      (fun j => differentialValue T P (fun t => (x, t)) hSlice t
        (modelTangent D (f i) (hf i) t ht (frame j))) hcast
  refine Fin.addCases (fun j => ?_) (fun j => ?_) hcast
  · simp only [Fin.append_left]
    exact pairedTangent_horizontal M hP C B D e (f i) he (hf i) x t hx ht hxt (v j)
  · simp only [Fin.append_right]
    exact pairedTangent_vertical M hP C B D e (f i) he (hf i) x t hx ht hxt hSlice hDS (frame j)

private theorem product_stokes_in_degree
    (evaluateSlice : Specs.Geo06.FiberStokesSliceIntegrals.product_integral_evaluationType.{u})
    (stokesSlice : Specs.Geo06.FiberStokesSliceIntegrals.fixed_slice_stokesType.{u})
    {n r l : ℕ} {a b c d : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K] [CompactSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold (r + 1) b K}
    {D : SmoothManifold r .euclidean (intrinsicBoundary T)}
    (hD : IsNaturalBoundary T D) (o : Orientation T) (oD : Orientation D)
    (hoD : IsInducedOrientation o oD)
    {P : SmoothManifold (n + (r + 1)) c (U × K)}
    {Q : SmoothManifold (n + r) d (U × intrinsicBoundary T)}
    (hP : IsSmoothProduct S T P) (hQ : IsSmoothProduct S D Q)
    (hι : IsSmoothMap Q P (productBoundaryInclusion T))
    (HP : IsFiberSubmersion P S Prod.fst) (HQ : IsFiberSubmersion Q S Prod.fst)
    {V : VerticalTangentBundle P S Prod.fst hP.1}
    {VD : VerticalTangentBundle Q S Prod.fst hQ.1}
    (q : VerticalOrientation V) (qD : VerticalOrientation VD)
    (hq : IsSecondFactorOrientation (hg := hP.2.1) o q)
    (hqD : IsSecondFactorOrientation (hg := hQ.2.1) oD qD)
    (ω : Field P ((l + 1) + r)) (hω : IsRegularField V.source ⊤ ((l + 1) + r) ω)
    (hC1 : ProductPushforwardC1 q ω) :
    fiberIntegralInDegree q (l := l + 1)
      (cast (congrArg (Field P) (by omega))
        (exteriorDerivativeValue V.source ((l + 1) + r) ω)) =
    exteriorDerivativeValue V.target l
      (fiberIntegralInDegree q (l := l) (cast (congrArg (Field P) (by omega)) ω)) +
      (-1 : ℝ) ^ (l + 1) • fiberIntegralInDegree qD (l := l + 1)
        (cast (congrArg (Field Q) (by omega))
          (smoothPullbackValue Q P (productBoundaryInclusion T) hι ω)) := by
  classical
  let k := (l + 1) + r
  let δω : Field P ((l + 1) + (r + 1)) := exteriorDerivativeValue V.source k ω
  let α : Field S l := fiberIntegralInDegree q (cast (congrArg (Field P) (by omega)) ω)
  let γ : Field S (l + 1) := fiberIntegralInDegree qD
    (cast (congrArg (Field Q) (by omega))
      (smoothPullbackValue Q P (productBoundaryInclusion T) hι ω))
  have hα : IsRegularField V.target 1 l α := by
    have hrk : n + (r + 1) - n ≤ k := by dsimp [k]; omega
    have hl : k - (n + (r + 1) - n) = l := by dsimp [k]; omega
    exact regular_pushforward_in_degree q ω hC1 hrk hl
  change fiberIntegralInDegree q (l := l + 1) (cast (congrArg (Field P) (by omega)) δω) =
    exteriorDerivativeValue V.target l α + (-1 : ℝ) ^ (l + 1) • γ
  obtain ⟨M⟩ := Geo06.FiberStokesProductCharts.exists_product_chart_presentation S T P hP HP.base_boundary
  obtain ⟨B⟩ := Geo06.CotangentBundles.exists_cotangent M.base
  obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent M.product
  obtain ⟨E⟩ := Geo06.CotangentBundles.exists_cotangent T
  obtain ⟨s, hs, _⟩ := (Geo06.ManifoldOrientations.signed_charts T o.val).mp o.property
  obtain ⟨f, hf, ρ₀, I, A, hρ₀, _, hA, hInt, hLocal⟩ :=
    exists_fixed_compact_chart_integrals T o s hs E.tangent.fiberCoordinates
  funext y
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective V.target y (l + 1)).injective
  apply AlternatingMap.ext
  intro v₀
  obtain ⟨e, he, hy⟩ := M.base.smoothStructure.property.1.1 y
  let liftBase (y : U) (hy : y ∈ e.source) (u : Euclidean n) :=
    differentialValue M.base S id M.chartToBase y (modelTangent B.tangent.fiberCoordinates e he y hy u)
  have hSurj : Function.Surjective (liftBase y hy) :=
    base_chart_tangent_surjective M.base B M.chartToBase M.baseToChart e he y hy
  let v : Fin (l + 1) → Euclidean n := fun i => Classical.choose (hSurj (v₀ i))
  have hv : (fun i => liftBase y hy (v i)) = v₀ :=
    funext fun i => Classical.choose_spec (hSurj (v₀ i))
  rw [← hv]
  let L := fun t i => horizontalLift M hP B.tangent.fiberCoordinates e he y hy (v i) t
  have hL (t : K) (i : Fin (l + 1)) : productTangentEquiv hP (y, t) (L t i) = (liftBase y hy (v i), 0) :=
    (productTangentEquiv hP (y, t)).apply_symm_apply _
  have hProj (t : K) (i : Fin (l + 1)) :
      differentialValue P S Prod.fst hP.1 (y, t) (L t i) = liftBase y hy (v i) := by
    exact ((product_projection_coordinates hP (y, t) (productTangentEquiv hP (y, t))
      (Geo06.FiberStokesProductCharts.productTangentEquiv_spec hP (y, t)) (L t i)).1).symm.trans
      (congrArg Prod.fst (hL t i))
  obtain ⟨hSlice, hDS⟩ := product_slice_differential hP y
  obtain ⟨η, β, hη, hηreg, hβ, hStokes⟩ :=
    stokesSlice hD o oD hoD hP hQ hι HP HQ (V := V) qD hqD E y hSlice ω hω
      (fun i => liftBase y hy (v i)) L hL
      (fun i => Geo06.FiberStokesProductCharts.horizontalLift_smooth M hP V.source
        B.tangent.fiberCoordinates e he y hy (v i))
  obtain ⟨ξ, hξ, hBulk⟩ := evaluateSlice (hg := hP.2.1) (Nat.add_sub_cancel_left n (r + 1))
    HP q o hq y hSlice δω (regular_exteriorDerivative V.source ω hω) (fun i => liftBase y hy (v i)) L hProj
  change Specs.Geo06.OrientedIntegration.integralValue o β =
    evaluate (TangentSpace S y) (l + 1) (γ y) (fun i => liftBase y hy (v i)) at hStokes
  let J := {f // f ∈ T.smoothStructure.val}
  let w : J → Fin (r + 1) → Euclidean (r + 1) := fun _ => Pi.basisFun ℝ (Fin (r + 1))
  let μρ (i : J) := chartMultiplier s (f i) (hf i) (ρ₀ i)
  let bulk (i : J) := coordinateCoefficient E.tangent.fiberCoordinates (f i) (hf i) ξ.field
  let vertical (i : J) := coordinateCoefficient E.tangent.fiberCoordinates (f i) (hf i) β.field
  choose F hF hExt using fun i : J => exists_chart_product_coefficient M C V.source ω hω e (f i) he (hf i)
  have hρ (i : J) (t : Euclidean (r + 1)) (ht : t ∈ A i) :
      LocallyExtendsAt (ambientTarget (f i)) (μρ i) t := by
    obtain ⟨W, R, hW, htW, hR, hEq⟩ :=
      chartMultiplier_locallyExtendsAt s (f i) (hf i) (ρ₀ i) (hρ₀ i) t ((hA i).2 ht)
    exact ⟨W, R, hW, htW, hR.of_le (WithTop.coe_le_coe.mpr le_top), hEq⟩
  have hLocalF (i : J) (p : Euclidean n × Euclidean (r + 1))
      (hp : p ∈ ambientTarget e ×ˢ A i) :
      LocallyExtendsAt (ambientTarget e ×ˢ ambientTarget (f i)) (F i) p := by
    let z := (ambientChartInverse e hp.1, ambientChartInverse (f i) ((hA i).2 hp.2))
    have hz : z ∈ (productChart M.coords e (f i)).source := by
      rw [(SmoothManifolds.productChart_source_apply M.coords e (f i)).1]
      exact ⟨ambientChartInverse_mem e hp.1, ambientChartInverse_mem (f i) ((hA i).2 hp.2)⟩
    obtain ⟨W, G, hW, hpt, hG, hEq, _⟩ := hExt i z hz
    have hzpt : ((e z.1).val, (f i z.2).val) = p :=
      Prod.ext (chart_ambientChartInverse e hp.1) (chart_ambientChartInverse (f i) ((hA i).2 hp.2))
    exact ⟨W, G, hW, hzpt ▸ hpt, hG, hEq⟩
  have hMix (i : J) :
      HasMixedDerivatives (ambientTarget e) (ambientTarget (f i)) (A i) (e y).val v (w i)
        (F i) (bulk i) (vertical i) := by
    intro z hz
    let t := ambientChartInverse (f i) ((hA i).2 hz)
    have ht := ambientChartInverse_mem (f i) ((hA i).2 hz)
    have htz : (f i t).val = z := chart_ambientChartInverse (f i) ((hA i).2 hz)
    have hyt : (y, t) ∈ (productChart M.coords e (f i)).source := by
      rw [(SmoothManifolds.productChart_source_apply M.coords e (f i)).1]
      exact ⟨hy, ht⟩
    obtain ⟨W, G, hW, hpt, hG, hEq, hDG⟩ := hExt i (y, t) hyt
    rw [← htz]
    refine ⟨W, G, hW, hpt, hG, hEq, ?_, ?_⟩
    · change coordinateCoefficient E.tangent.fiberCoordinates (f i) (hf i) ξ.field (f i t).val = _
      rw [hDG, coordinateCoefficient_chart E.tangent.fiberCoordinates (f i) (hf i) ht, hξ]
      congr 1
      funext j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simp only [Fin.append_left]
        exact (pairedTangent_horizontal M hP C.tangent.fiberCoordinates B.tangent.fiberCoordinates
          E.tangent.fiberCoordinates e (f i) he (hf i) y t hy ht hyt (v a)).symm
      · simp only [Fin.append_right]
        exact (pairedTangent_vertical M hP C.tangent.fiberCoordinates B.tangent.fiberCoordinates
          E.tangent.fiberCoordinates e (f i) he (hf i) y t hy ht hyt hSlice hDS (w i b)).symm
    · change coordinateCoefficient E.tangent.fiberCoordinates (f i) (hf i) β.field (f i t).val = _
      rw [coordinateCoefficient_chart E.tangent.fiberCoordinates (f i) (hf i) ht, hβ]
      symm
      refine extDeriv_vertical_contraction_in_chart M hP C.tangent.fiberCoordinates
        B.tangent.fiberCoordinates E e (f i) he (hf i) y t hy ht hSlice hDS v ω η
        (regularField_mono E r le_top (hηreg E)) hη W hW hpt G hG ?_ (w i)
      intro p hp hpW v'
      have hp' : p ∈ e.source ×ˢ (f i).source :=
        (SmoothManifolds.productChart_source_apply M.coords e (f i)).1 ▸ hp
      rw [hEq ⟨hpW, chart_mem_ambientTarget e hp'.1, chart_mem_ambientTarget (f i) hp'.2⟩]
      exact hF i p hp v'
  have hWeighted (θ : CompactTopForm T) (i : J) :
      signedCoordinateCoefficient s E.tangent.fiberCoordinates (f i) (hf i)
        (fun t => ρ₀ i t • θ.field t) =
      fun z => μρ i z * coordinateCoefficient E.tangent.fiberCoordinates (f i) (hf i) θ.field z :=
    funext fun z => signedCoordinateCoefficient_eq_chartMultiplier_mul s E.tangent.fiberCoordinates
      (f i) (hf i) (ρ₀ i) θ.field z
  have hIntVert (i : J) : IntegrableOn (fun t => μρ i t * vertical i t) (A i) := by
    rw [← hWeighted β i]
    exact hInt β i
  let G (x : Euclidean n) : Form (Euclidean n) l := ∑ i ∈ I, ∫ t in A i,
    μρ i t • horizontalCoefficient (w i) (F i (x, t))
  have hIntHoriz (x : U) (hx : x ∈ e.source) (i : J) :
      IntegrableOn (fun t => μρ i t • horizontalCoefficient (w i) (F i ((e x).val, t))) (A i) := by
    have hρc : ContinuousOn (μρ i) (A i) := by
      apply locallyExtendsAt_continuousOn
      intro z hz
      obtain ⟨W, R, hW, hzW, hR, hEq⟩ := hρ i z hz
      refine ⟨W, R, hW, hzW, hR, ?_⟩
      intro t ht
      exact hEq ⟨ht.1, (hA i).2 ht.2⟩
    have hFc : ContinuousOn (fun t => F i ((e x).val, t)) (A i) := by
      apply locallyExtendsAt_continuousOn
      intro z hz
      obtain ⟨W, R, hW, hzW, hR, hEq⟩ :=
        hLocalF i ((e x).val, z) ⟨chart_mem_ambientTarget e hx, hz⟩
      let g : Euclidean (r + 1) → Euclidean n × Euclidean (r + 1) := fun t => ((e x).val, t)
      have hg : ContDiff ℝ 1 g := contDiff_const.prodMk contDiff_id
      refine ⟨g ⁻¹' W, R ∘ g, hW.preimage hg.continuous, hzW,
        hR.comp hg.contDiffOn (fun _ h => h), ?_⟩
      exact fun t ht => hEq ⟨ht.1, chart_mem_ambientTarget e hx, (hA i).2 ht.2⟩
    have hContinuous : ContinuousOn (fun t => μρ i t • horizontalCoefficient (w i) (F i ((e x).val, t))) (A i) :=
      hρc.smul ((horizontalCoefficient (w i)).continuous.comp_continuousOn hFc)
    exact hContinuous.integrableOn_compact (hA i).1
  have hG (x : U) (hx : x ∈ e.source) (u : Fin l → Euclidean n) :
      G (e x).val u = evaluate (TangentSpace S x) l (α x) (fun j => liftBase x hx (u j)) :=
    integrated_horizontal_coefficient_eq M hP C.tangent.fiberCoordinates B.tangent.fiberCoordinates
      E.tangent.fiberCoordinates HP q o hq evaluateSlice ω hω e he s I f hf ρ₀ A
      (fun i _ => (hA i).1) (fun i _ => (hA i).2) hLocal F (fun i _ => hF i)
      x hx u (fun i _ => hIntHoriz x hx i)
  have hDα : evaluate (TangentSpace S y) (l + 1) (exteriorDerivativeValue V.target l α y)
      (fun i => liftBase y hy (v i)) = extDeriv G (e y).val v :=
    exteriorDerivative_of_base_chart_integral M.base V.target B M.chartToBase e he α hα y hy G hG v
  have hSplit := Geo06.FiberStokesCoefficientDerivatives.sum_integral_extDeriv_base_first_of_local_extensions
    I (volume : Measure (Euclidean (r + 1))) (ambientTarget e) (euclidean_chart_target_open e)
    (e y).val (chart_mem_ambientTarget e hy) (fun i => ambientTarget (f i)) A
    (fun i _ => (hA i).1) (fun i _ => (hA i).2) v w F μρ bulk vertical
    (fun i _ => hLocalF i) (fun i _ => hρ i) (fun i _ => hMix i) (fun i _ => hIntVert i)
  have hSum (θ : CompactTopForm T) :
      Specs.Geo06.OrientedIntegration.integralValue o θ = ∑ i ∈ I, ∫ z in A i,
        μρ i z * coordinateCoefficient E.tangent.fiberCoordinates (f i) (hf i) θ.field z := by
    simpa only [hWeighted] using hLocal θ
  rw [← hSum ξ, ← hSum β, ← hDα, ← hBulk, hStokes] at hSplit
  simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, AlternatingMap.add_apply,
    AlternatingMap.smul_apply, smul_eq_mul]
  exact hSplit

end ChartAssembly

section ProductSlices

variable {m n r : ℕ} {a b c : ModelKind} {U K : Type u}
  [TopologicalSpace U] [TopologicalSpace K]
  {S : SmoothManifold n a U} {T : SmoothManifold r b K}
  {P : SmoothManifold m c (U × K)}
  {hf : IsSmoothMap P S Prod.fst} {hg : IsSmoothMap P T Prod.snd}
  {V : VerticalTangentBundle P S Prod.fst hf}

/-- The scalar coefficient of the intrinsic pushforward on a product is the
oriented integral of the ordinary restriction to the fixed slice. -/
private theorem scalar_product_integral
    (evalIntegral : Specs.Geo06.FiberStokesSliceIntegrals.product_integral_evaluationType.{u})
    (hr : m - n = r) (H : IsFiberSubmersion P S Prod.fst)
    (q : VerticalOrientation V) (o : Orientation T)
    (hOri : Specs.Geo06.FiberStokesSliceIntegrals.IsSecondFactorOrientation (hg := hg) hr o q)
    (y : U) (hSlice : IsSmoothMap T P (fun z => (y, z)))
    (ω : Field P r) (hω : IsRegularField V.source ⊤ r ω) :
    ∃ η : CompactTopForm T,
      η.field = smoothPullbackValue T P (fun z => (y, z)) hSlice ω ∧
      evaluate (TangentSpace S y) 0
        (fiberIntegralInDegree q (l := 0) (cast (congrArg (Field P) (hr.symm.trans (Nat.zero_add _).symm)) ω) y)
        Fin.elim0 = Specs.Geo06.OrientedIntegration.integralValue o η := by
  subst r
  let ω' : Field P (0 + (m - n)) := cast (congrArg (Field P) (Nat.zero_add _).symm) ω
  have hω' : IsRegularField V.source ⊤ (0 + (m - n)) ω' := by
    have hcast {i j : ℕ} (e : i = j) (α : Field P i) (hα : IsRegularField V.source ⊤ i α) :
        IsRegularField V.source ⊤ j (cast (congrArg (Field P) e) α) := by
      subst j
      exact hα
    exact hcast (Nat.zero_add _).symm ω hω
  obtain ⟨ξ, hξ, hInt⟩ := evalIntegral (hg := hg) rfl H q o hOri y hSlice
    ω' hω' Fin.elim0 (fun _ => Fin.elim0) (fun _ i => Fin.elim0 i)
  refine ⟨ξ, ?_, hInt⟩
  obtain ⟨C, _, _⟩ := Geo06.ExteriorDerivative.exists_smooth_calculus T
  funext z
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective C z (m - n)).injective
  apply AlternatingMap.ext
  intro w
  unfold smoothPullbackValue
  rw [Geo06.FormPullback.pullback_apply T P]
  refine (hξ z w).trans ?_
  have hcast {i j : ℕ} (e : i = j) (α : Field P i) (p : U × K)
      (v : Fin j → TangentSpace P p) :
      evaluate (TangentSpace P p) j ((cast (congrArg (Field P) e) α) p) v =
        evaluate (TangentSpace P p) i (α p) (v ∘ Fin.cast e) := by
    subst j
    rfl
  unfold ω' at *
  rw [hcast (Nat.zero_add (m - n)).symm]
  congr 1
  funext j
  have hi : Fin.cast (Nat.zero_add (m - n)).symm j = Fin.natAdd 0 j := Fin.ext (by simp)
  rw [Function.comp_apply, hi, Fin.append_right]

end ProductSlices

private theorem smooth_pullback_square
    {m n r s k : ℕ} {a b c d : ModelKind} {X Y Z W : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    {M : SmoothManifold m a X} {N : SmoothManifold n b Y}
    {P : SmoothManifold r c Z} {Q : SmoothManifold s d W}
    {f : X → Y} {g : Y → W} {f' : X → Z} {g' : Z → W}
    (hf : IsSmoothMap M N f) (hg : IsSmoothMap N Q g)
    (hf' : IsSmoothMap M P f') (hg' : IsSmoothMap P Q g')
    (h : g ∘ f = g' ∘ f') (ω : Field Q k) :
    smoothPullbackValue M N f hf (smoothPullbackValue N Q g hg ω) =
      smoothPullbackValue M P f' hf' (smoothPullbackValue P Q g' hg' ω) := by
  have comp {v : ℕ} {e : ModelKind} {L : Type u} [TopologicalSpace L]
      {R : SmoothManifold v e L} {f : X → L} {g : L → W}
      (hf : IsSmoothMap M R f) (hg : IsSmoothMap R Q g) :
      ∃ hs : IsSmoothMap M Q (g ∘ f),
        smoothPullbackValue M Q (g ∘ f) hs ω =
          smoothPullbackValue M R f hf (smoothPullbackValue R Q g hg ω) := by
    let hs : IsSmoothMap M Q (g ∘ f) := fun x =>
      SmoothManifolds.manifoldContDiffAt_comp R.smoothStructure.property.1.1 (hf x) (hg (f x))
    refine ⟨hs, ?_⟩
    exact Geo06.FormPullback.pullback_comp M R Q f g hf hg _ _ _
      (Geo06.TangentDifferential.differential_spec M R f hf)
      (Geo06.TangentDifferential.differential_spec R Q g hg)
      (Geo06.TangentDifferential.differential_spec M Q (g ∘ f) hs) k ω
  obtain ⟨hs, he⟩ := comp hf hg
  obtain ⟨hs', he'⟩ := comp hf' hg'
  have eqPull (f g : X → W) (hf : IsSmoothMap M Q f) (hg : IsSmoothMap M Q g)
      (heq : f = g) : smoothPullbackValue M Q f hf ω = smoothPullbackValue M Q g hg ω := by
    subst g
    rfl
  exact he.symm.trans ((eqPull _ _ hs hs' h).trans he')

/-- The product identity in the degree one below the bulk fiber rank. -/
theorem product_stokes_scalar
    {n r : ℕ} {a b c d : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K] [CompactSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold (r + 1) b K}
    {D : SmoothManifold r .euclidean (intrinsicBoundary T)}
    (evalIntegral : Specs.Geo06.FiberStokesSliceIntegrals.product_integral_evaluationType.{u})
    (hD : IsNaturalBoundary T D) (o : Orientation T) (oD : Orientation D)
    (hoD : IsInducedOrientation o oD)
    {P : SmoothManifold (n + (r + 1)) c (U × K)}
    {Q : SmoothManifold (n + r) d (U × intrinsicBoundary T)}
    (hP : IsSmoothProduct S T P) (hQ : IsSmoothProduct S D Q)
    (hι : IsSmoothMap Q P (productBoundaryInclusion T))
    (HP : IsFiberSubmersion P S Prod.fst) (HQ : IsFiberSubmersion Q S Prod.fst)
    {V : VerticalTangentBundle P S Prod.fst hP.1}
    {VD : VerticalTangentBundle Q S Prod.fst hQ.1}
    (q : VerticalOrientation V) (qD : VerticalOrientation VD)
    (hq : IsSecondFactorOrientation (hg := hP.2.1) o q)
    (hqD : IsSecondFactorOrientation (hg := hQ.2.1) oD qD)
    (ω : Field P r) (hω : IsRegularField V.source ⊤ r ω) :
    toField S (l := 0) (by omega)
        (fiberIntegral q (exteriorDerivativeValue V.source r ω)) =
      toField S (l := 0) (by omega)
        (fiberIntegral qD (smoothPullbackValue Q P (productBoundaryInclusion T) hι ω)) := by
  rw [fiberIntegral_toField, fiberIntegral_toField]
  funext y
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective V.target y 0).injective
  apply AlternatingMap.ext
  intro v
  have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
  subst v
  let j : K → U × K := fun z => (y, z)
  let jD : intrinsicBoundary T → U × intrinsicBoundary T := fun z => (y, z)
  obtain ⟨hj, _⟩ := Geo06.FiberStokesProductCharts.product_slice_differential hP y
  obtain ⟨hjD, _⟩ := Geo06.FiberStokesProductCharts.product_slice_differential hQ y
  let δω := exteriorDerivativeValue V.source r ω
  let ωD := smoothPullbackValue Q P (productBoundaryInclusion T) hι ω
  have hrω : IsRegularField V.source 1 r ω := SmoothManifolds.ExteriorDerivativeResults.regularField_mono V.source r le_top hω
  have hdω : IsRegularField V.source ⊤ (r + 1) δω :=
    SmoothManifolds.ExteriorDerivativeResults.derivative_regular V.source r ⊤ ⊤ le_top _ _ hω
      (Geo06.ExteriorDerivative.chart_formula V.source r ω hrω)
  have hωD : IsRegularField VD.source ⊤ r ωD :=
    Geo06.FormPullback.pullback_regular Q P VD.source V.source (productBoundaryInclusion T) hι _
      (Geo06.TangentDifferential.differential_spec Q P (productBoundaryInclusion T) hι) r ⊤ ω hω
  obtain ⟨η, hη, hEval⟩ :=
    scalar_product_integral evalIntegral (hg := hP.2.1) (by omega) HP q o hq y hj δω hdω
  obtain ⟨ηD, hηD, hEvalD⟩ :=
    scalar_product_integral evalIntegral (hg := hQ.2.1) (by omega) HQ qD oD hqD y hjD ωD hωD
  obtain ⟨C, _, _⟩ := Geo06.ExteriorDerivative.exists_smooth_calculus T
  let α := smoothPullbackValue T P j hj ω
  obtain ⟨hα, hαd⟩ :=
    Geo06.ExteriorDerivative.c1_naturality C V.source j hj r ω hrω
  obtain ⟨β, βD, hβ, hβD, hStokes⟩ :=
    Geo06.OrdinaryStokes.stokes_on_natural_boundary T C o D hD oD hoD α hα
      (Geo06.OrdinaryStokes.compact_support T α)
  have hbulk : η = β := by
    have hEq : η.field = β.field := hη.trans (hαd.trans hβ.symm)
    cases η
    cases β
    cases hEq
    rfl
  have hface : ηD = βD := by
    have hEq : ηD.field = βD.field :=
      hηD.trans ((smooth_pullback_square hjD hι hD.1 hj rfl ω).trans hβD.symm)
    cases ηD
    cases βD
    cases hEq
    rfl
  have hE := hEval.trans ((congrArg (Specs.Geo06.OrientedIntegration.integralValue o) hbulk).trans
    (hStokes.trans ((congrArg (Specs.Geo06.OrientedIntegration.integralValue oD) hface).symm.trans
      hEvalD.symm)))
  exact hE

/-- The full signed-degree identity through degree one below the bulk fiber
rank, including the scalar contribution and the empty-boundary case. -/
theorem product_stokes_low_degree
    {n r : ℕ} {a b c d : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K] [CompactSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold (r + 1) b K}
    {D : SmoothManifold r .euclidean (intrinsicBoundary T)}
    (evalIntegral : Specs.Geo06.FiberStokesSliceIntegrals.product_integral_evaluationType.{u})
    (hD : IsNaturalBoundary T D) (o : Orientation T) (oD : Orientation D)
    (hoD : IsInducedOrientation o oD)
    {P : SmoothManifold (n + (r + 1)) c (U × K)}
    {Q : SmoothManifold (n + r) d (U × intrinsicBoundary T)}
    (hP : IsSmoothProduct S T P) (hQ : IsSmoothProduct S D Q)
    (hι : IsSmoothMap Q P (productBoundaryInclusion T))
    (HP : IsFiberSubmersion P S Prod.fst) (HQ : IsFiberSubmersion Q S Prod.fst)
    {V : VerticalTangentBundle P S Prod.fst hP.1}
    {VD : VerticalTangentBundle Q S Prod.fst hQ.1}
    (q : VerticalOrientation V) (qD : VerticalOrientation VD)
    (hq : IsSecondFactorOrientation (hg := hP.2.1) o q)
    (hqD : IsSecondFactorOrientation (hg := hQ.2.1) oD qD)
    {k : ℕ} (hk : k ≤ r) (ω : Field P k) (hω : IsRegularField V.source ⊤ k ω) :
    fiberIntegral q (exteriorDerivativeValue V.source k ω) =
      signedAdd
        (derivative_degree k _ ▸ signedDerivative V.target (fiberIntegral q ω))
        (signedSmul ((-1 : ℝ) ^ (((k : ℤ) - ((n + (r + 1) - n : ℕ) : ℤ) + 1).toNat))
          (product_boundary_degree n r k ▸
            fiberIntegral qD (smoothPullbackValue Q P (productBoundaryInclusion T) hι ω))) := by
  rcases lt_or_eq_of_le hk with h | rfl
  · exact (degreeField_subsingleton (S := S) (by omega)).elim _ _
  · let j : ℤ := (k : ℤ) - ((n + (k + 1) - n : ℕ) : ℤ)
    have hneg : j < 0 := by dsimp [j]; omega
    have he : ((k + 1 : ℕ) : ℤ) - ((n + (k + 1) - n : ℕ) : ℤ) = ((0 : ℕ) : ℤ) := by omega
    apply (Equiv.cast (degreeField_eq_field S he)).injective
    change toField S he _ = toField S he _
    rw [signedAdd_toField, signedSmul_toField, toField_cast, toField_cast,
      signedDerivative_of_negative V.target hneg, signedZero_toField, zero_add]
    have hexp : j + 1 = 0 := by dsimp [j]; omega
    change toField S he _ = (-1 : ℝ) ^ (j + 1).toNat • _
    simp only [hexp, Int.toNat_zero, pow_zero, one_smul]
    exact product_stokes_scalar evalIntegral hD o oD hoD hP hQ hι HP HQ q qD hq hqD ω hω



/-- Product Stokes derived from the intrinsic fixed-slice evaluation and
ordinary Stokes on the oriented second factor. -/
theorem product_stokes_conditional
    (evaluateSlice : Specs.Geo06.FiberStokesSliceIntegrals.product_integral_evaluationType.{u})
    (stokesSlice : Specs.Geo06.FiberStokesSliceIntegrals.fixed_slice_stokesType.{u}) :
    product_stokesType.{u} := by
  intro n r a b c d U K _ _ _ S T D hD o oD hoD P Q hP hQ _ hι HP HQ V VD q qD hq hqD k ω hω hC1
  by_cases hk : k ≤ r
  · exact product_stokes_low_degree evaluateSlice hD o oD hoD hP hQ hι HP HQ q qD hq hqD hk ω hω
  by_cases hn : n < k - r
  · exact (degreeField_subsingleton_of_dimension V.target (by omega)).elim _ _
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = (l + 1) + r := ⟨k - r - 1, by omega⟩
  exact signed_stokes_of_inDegree q qD ω
    (smoothPullbackValue Q P (productBoundaryInclusion T) hι ω)
    (l := l) (by omega) (by omega)
      (product_stokes_in_degree evaluateSlice stokesSlice hD o oD hoD hP hQ hι HP HQ q qD hq hqD ω hω hC1)

end Geo06.FiberStokesProductCalculus

universe v8_closure_56869139750a7b73_u0
theorem _root_.«Geo06».«FiberStokesProductCalculus».«product_stokes» : _root_.«Specs».«Geo06».«FiberStokesProductCalculus».«product_stokesType».{v8_closure_56869139750a7b73_u0} :=
  @_root_.«Geo06».«FiberStokesProductCalculus».«product_stokes_conditional».{v8_closure_56869139750a7b73_u0} (@_root_.«Geo06».«FiberStokesSliceIntegrals».«product_integral_evaluation».{v8_closure_56869139750a7b73_u0}) (@_root_.«Geo06».«FiberStokesSliceIntegrals».«fixed_slice_stokes».{v8_closure_56869139750a7b73_u0})
