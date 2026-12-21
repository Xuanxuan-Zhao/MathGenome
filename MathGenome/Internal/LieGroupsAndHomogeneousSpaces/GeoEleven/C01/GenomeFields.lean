import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.GenomeFields
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeSections
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.LieBracket
import Batteries.Tactic.OpenPrivate

open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentBundleData
  SmoothManifolds.VectorFieldData
  SmoothManifolds.LieBracketData SmoothManifolds.FiniteRegularityData SmoothManifolds.DistributionData
open GeoEleven.GenomeAtlas GeoEleven.GenomeTangent
open Specs.GeoEleven.GenomeFields
open VectorField

namespace GeoEleven.GenomeFields

set_option backward.isDefEq.respectTransparency false

open private fixedCharts from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeSections

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, Euclidean n)
local notation "TS" => SmoothManifolds.TangentData.TangentSpace

variable {a : E ≃L[ℝ] Euclidean n} {c : OpenPartialHomeomorph M E}
  {x : M}

omit [IsManifold I ∞ M] in
private theorem inverseChart_smooth
    (hc : c ∈ IsManifold.maximalAtlas I ∞ M) (hx : x ∈ c.source) :
    ContMDiffAt J I ∞ ((c.symm : E → M) ∘ a.symm) (a (c x)) := by
  have ha : ContMDiff J I ∞ (a.symm : Euclidean n → E) :=
    contMDiff_iff_contDiff.mpr a.symm.toContinuousLinearMap.contDiff
  have hs : ContMDiffAt I I ∞ c.symm (a.symm (a (c x))) := by
    simpa only [a.symm_apply_apply] using
      (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx))
  exact hs.comp _ ha.contMDiffAt

omit [IsManifold I ∞ M] in
private theorem inverseChart_derivative
    (hc : c ∈ IsManifold.maximalAtlas I ∞ M) (hx : x ∈ c.source) :
    mfderiv J I ((c.symm : E → M) ∘ a.symm) (a (c x)) =
      (mfderiv I I c.symm (c x)).comp (a.symm : Euclidean n →L[ℝ] E) := by
  have h := (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx)).mdifferentiableAt
    (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have ha := a.symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt (x := a (c x))
  have hs : MDifferentiableAt I I c.symm (a.symm (a (c x))) := by
    rw [a.symm_apply_apply]
    exact h
  calc
    _ = (mfderiv I I c.symm (a.symm (a (c x)))).comp
        (mfderiv J I a.symm (a (c x))) := mfderiv_comp _ hs ha.mdifferentiableAt
    _ = (mfderiv I I c.symm (a.symm (a (c x)))).comp
        (a.symm : Euclidean n →L[ℝ] E) :=
      congrArg (fun D : Euclidean n →L[ℝ] E =>
        (mfderiv I I c.symm (a.symm (a (c x)))).comp D) ha.mfderiv
    _ = _ := congrArg (fun D : E →L[ℝ] E => D.comp (a.symm : Euclidean n →L[ℝ] E))
      (mfderiv_congr_point (f := (c.symm : E → M)) (a.symm_apply_apply (c x)))

omit [IsManifold I ∞ M] in
private theorem inverseChart_invertible
    (hc : c ∈ IsManifold.maximalAtlas I ∞ M) (hx : x ∈ c.source) :
    (mfderiv J I ((c.symm : E → M) ∘ a.symm) (a (c x))).IsInvertible := by
  have hc₁ := IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) hc
  have hi : (mfderiv I I c.symm (c x)).IsInvertible := by
    simpa using isInvertible_mfderivWithin_extend_symm hc₁
      ((c.extend I).map_source (by simpa using hx))
  rw [inverseChart_derivative hc hx]
  exact hi.comp ContinuousLinearMap.isInvertible_equiv

private theorem chartField_value
    (hc : c ∈ IsManifold.maximalAtlas I ∞ M) (hx : x ∈ c.source) (X : (y : M) → TangentSpace I y) :
    chartField a c X (a (c x)) = a (mfderiv I I c x (X x)) := by
  have hc₁ := IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) hc
  have hcomp : (mfderiv I I c.symm (c x)).comp (mfderiv I I c x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    simpa using mfderivWithin_extend_symm_comp_mfderiv_extend' hc₁ hx
  change (mfderiv J I ((c.symm : E → M) ∘ a.symm) (a (c x))).inverse
    (X (c.symm (a.symm (a (c x))))) = _
  apply (inverseChart_invertible (a := a) hc hx).inverse_apply_eq.mpr
  rw [inverseChart_derivative hc hx]
  change X (c.symm (a.symm (a (c x)))) =
    mfderiv I I c.symm (c x) (a.symm (a (mfderiv I I c x (X x))))
  rw [a.symm_apply_apply, c.left_inv hx, a.symm_apply_apply]
  exact (congrArg (fun D : E →L[ℝ] E => D (X x)) hcomp).symm

variable {B : TangentBundleStructure S}

private theorem coefficients_eq
    (hc : c ∈ IsManifold.maximalAtlas I ∞ M) (hx : x ∈ c.source)
    {L : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] TS S x}
    (hchart : Specs.GeoEleven.GenomeSections.FixedCharts B L a)
    (he : chart a c ∈ S.smoothStructure.val) (X : (y : M) → TangentSpace I y) :
    coefficients B (fun y => L y (X y)) (chart a c) he x =
      chartField a c X (a (c x)) := by
  classical
  unfold coefficients
  rw [dite_eq_left (show x ∈ (chart a c).source from hx)]
  exact (hchart c hc he x hx (X x)).trans (chartField_value hc hx X).symm

private theorem coordinateDerivative_iff
    (hc : c ∈ IsManifold.maximalAtlas I ∞ M) (hx : x ∈ c.source)
    {L : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] TS S x}
    (hchart : Specs.GeoEleven.GenomeSections.FixedCharts B L a)
    (he : chart a c ∈ S.smoothStructure.val) (X : (y : M) → TangentSpace I y)
    (D : Euclidean n →L[ℝ] Euclidean n) (hd : DifferentiableAt ℝ (chartField a c X) (a (c x))) :
    HasCoordinateDerivative (chart a c)
      (coefficients B (fun y => L y (X y)) (chart a c) he) x D ↔
      HasFDerivAt (chartField a c X) D (a (c x)) := by
  have hEq : (fun y => chartField a c X ((chart a c y).val)) =ᶠ[𝓝 x]
      coefficients B (fun y => L y (X y)) (chart a c) he := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact (coefficients_eq hc hy hchart he X).symm
  refine ⟨fun h => ?_, fun h => ⟨_, h, hEq⟩⟩
  have hD := SmoothManifolds.FiniteRegularity.extension_independence
    (chart a c) _ x hx D _ h ⟨_, hd.hasFDerivAt, hEq⟩
  exact hD.symm ▸ hd.hasFDerivAt

theorem chartComparison : chartComparisonType := by
  intro E M _ _ _ _ _ n S a hS B L hL U hU X Y hX hY c hc he x hx hxc
  let : FiniteDimensional ℝ E := FiniteDimensional.of_injective a.toLinearEquiv.toLinearMap a.injective
  let : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hchart := fixedCharts B L hS hL
  have hg := inverseChart_smooth (a := a) hc hxc
  have hg' := inverseChart_invertible (a := a) hc hxc
  have hAt (V : (y : M) → TangentSpace 𝓘(ℝ, E) y)
      (hV : Specs.GeoEleven.Fields.SmoothFieldOnValue 𝓘(ℝ, E) V U) :
      ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M))
        (((c.symm : E → M) ∘ a.symm) (a (c x))) := by
    simpa only [Function.comp_apply, a.symm_apply_apply, c.left_inv hxc] using
      (hV x hx).contMDiffAt (hU.mem_nhds hx)
  have hDiff (V : (y : M) → TangentSpace 𝓘(ℝ, E) y)
      (hV : Specs.GeoEleven.Fields.SmoothFieldOnValue 𝓘(ℝ, E) V U) :
      DifferentiableAt ℝ (chartField a c V) (a (c x)) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mp
      ((hAt V hV).mpullback_vectorField_preimage hg hg'
        (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp))).differentiableAt (by simp)
  have hDX := hDiff X hX
  have hDY := hDiff Y hY
  refine ⟨hDX, hDY, fun D => coordinateDerivative_iff hc hxc hchart he X D hDX,
    fun D => coordinateDerivative_iff hc hxc hchart he Y D hDY, ?_⟩
  simp only [coefficients_eq hc hxc hchart he]
  have hb := mpullback_mlieBracket (hAt X hX |>.mdifferentiableAt (by simp))
    (hAt Y hY |>.mdifferentiableAt (by simp)) hg (by simp)
  have hVector (P Q : Euclidean n → Euclidean n) :
      mlieBracket 𝓘(ℝ, Euclidean n) P Q = lieBracket ℝ P Q := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]
  rw [hVector] at hb
  exact hb

private theorem apply_eq_sum (D : Euclidean n →L[ℝ] Euclidean n) (v : Euclidean n) (j : Fin n) :
    D v j = ∑ i, v i * D (Pi.single i 1) j := by
  have hv : (∑ i : Fin n, v i • (Pi.single i 1 : Euclidean n)) = v := by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using (Finset.univ_sum_single v)
  calc
    D v j = D (∑ i : Fin n, v i • (Pi.single i 1 : Euclidean n)) j :=
      congrArg (fun w => D w j) hv.symm
    _ = _ := by simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]

theorem localBracketComparison : localBracketComparisonType := by
  intro E M _ _ _ _ _ n S a hS B L hL U hU X Y hX hY Z
  let X' : Section S := fun x => L x (X x)
  let Y' : Section S := fun x => L x (Y x)
  let W : Section S := fun x => L x (mlieBracket 𝓘(ℝ, E) X Y x)
  change HasLocalBracket B U X' Y' Z ↔ ∀ x ∈ U, Z x = W x
  have hchart (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
      (x : M) (hx : x ∈ U) (hxe : x ∈ e.source) :
      (∃ D K, HasCoordinateDerivative e (coefficients B X' e he) x D ∧
        HasCoordinateDerivative e (coefficients B Y' e he) x K) ∧
      ∀ D K, HasCoordinateDerivative e (coefficients B X' e he) x D →
        HasCoordinateDerivative e (coefficients B Y' e he) x K →
        ∀ j, coefficients B W e he x j = ∑ i,
          (coefficients B X' e he x i * K (Pi.single i 1) j -
            coefficients B Y' e he x i * D (Pi.single i 1) j) := by
    obtain ⟨c, hc, rfl⟩ := hS ▸ he
    obtain ⟨hdX, hdY, hDX, hDY, hformula⟩ :=
      chartComparison a hS B L hL U hU X Y hX hY c hc he x hx hxe
    refine ⟨⟨_, _, (hDX _).mpr hdX.hasFDerivAt, (hDY _).mpr hdY.hasFDerivAt⟩,
      fun D K hD hK j => ?_⟩
    rw [(hDX D).mp hD |>.fderiv, (hDY K).mp hK |>.fderiv] at hformula
    have h := congrFun hformula j
    rw [Pi.sub_apply, apply_eq_sum K, apply_eq_sum D, ← Finset.sum_sub_distrib] at h
    exact h
  constructor
  · intro h x hx
    let c := chartAt E x
    let e := chart a c
    have he : e ∈ S.smoothStructure.val :=
      hS.symm ▸ ⟨c, IsManifold.chart_mem_maximalAtlas x, rfl⟩
    have hxe : x ∈ e.source := mem_chart_source E x
    obtain ⟨D, K, hD, hK⟩ := h.1 e he x hx hxe
    have heq : coefficients B Z e he x = coefficients B W e he x :=
      funext fun j => (h.2 e he x hx hxe D K hD hK j).trans
        ((hchart e he x hx hxe).2 D K hD hK j).symm
    classical
    simp only [coefficients, dite_eq_left hxe] at heq
    exact (B.fiberCoordinates.equiv e he x hxe).injective heq
  · intro h
    refine ⟨fun e he x hx hxe => (hchart e he x hx hxe).1, ?_⟩
    intro e he x hx hxe D K hD hK j
    classical
    simpa only [coefficients, dite_eq_left hxe, h x hx] using (hchart e he x hx hxe).2 D K hD hK j

theorem globalBracketComparison : globalBracketComparisonType := by
  intro E M _ _ _ _ _ n S a hS B L hL b hb X Y hX hY X' Y' hX' hY'
  have hsX : Specs.GeoEleven.Fields.SmoothFieldOnValue 𝓘(ℝ, E) X univ := hX.contMDiffOn
  have hsY : Specs.GeoEleven.Fields.SmoothFieldOnValue 𝓘(ℝ, E) Y univ := hY.contMDiffOn
  have ⟨hderiv, hcoord⟩ := SmoothManifolds.LieBrackets.bracket_coordinates S B b hb X' Y'
  have hlocal : HasLocalBracket B univ X'.val Y'.val (b X' Y').val :=
    ⟨fun e he x _ hx => hderiv e he x hx,
      fun e he x _ hx => hcoord e he x hx⟩
  rw [funext hX', funext hY'] at hlocal
  exact fun x => (localBracketComparison a hS B L hL univ isOpen_univ X Y hsX hsY
    (b X' Y').val).mp hlocal x (mem_univ x)

end GeoEleven.GenomeFields
