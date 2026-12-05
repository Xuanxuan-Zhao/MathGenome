import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.WhitneyProjectionDirections
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.EmbeddedComparison
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.GoodProjections
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace Geo06.WhitneyProjectionDirections

open Specs.Geo06.WhitneyProjectionDirections
open _root_.SmoothManifolds (ModelKind chartContDiffAt_of_compatible)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.MapData SmoothManifolds.FiniteRegularityData
  SmoothManifolds.ProjectiveData SmoothManifolds.SphereTorusData
  SmoothManifolds.GoodProjectionData SmoothManifolds.GoodProjections
open SmoothManifolds.FiniteRegularity (coordinateDerivative_eq chartDerivative_exists chartDerivative_comp chartDerivative_id)
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal

universe u v

open private atlas_mono from MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiniteRegularityTangent
open private euclidean_singleton_atlas from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.EmbeddedComparison

def IsContDiffImmersionInto : IsContDiffImmersionIntoType.{u,v} :=
  @IsContDiffImmersionIntoValue.{u,v}

theorem euclidean_immersion_iff : euclidean_immersion_iffType.{u} := by
  intro n q a M _ r A e hr
  have horder : (r : WithTop ℕ∞) ≠ 0 := by
    have hle : (1 : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hr
    exact (lt_of_lt_of_le (by decide) hle).ne'
  constructor
  · intro he
    constructor
    · intro p
      refine ⟨he.1.continuousAt, fun c hc hp => ?_⟩
      obtain ⟨U, hU, hpU, G, hG, heq, _⟩ := he.2 p c hc hp
      exact ⟨U, hU, hpU, G, hG, heq⟩
    · intro p c hc hp
      obtain ⟨U, hU, hpU, G, hG, heq, hinj⟩ := he.2 p c hc hp
      rw [coordinateDerivative_eq c e p hp _
        ⟨G, ((hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt horder).hasFDerivAt, heq⟩]
      exact hinj
  · rintro ⟨hreg, hinj⟩
    refine ⟨continuous_iff_continuousAt.mpr fun p => (hreg p).1, fun p c hc hp => ?_⟩
    obtain ⟨U, hU, hpU, G, hG, heq⟩ := (hreg p).2 c hc hp
    refine ⟨U, hU, hpU, G, hG, heq, ?_⟩
    rw [← coordinateDerivative_eq c e p hp _
      ⟨G, ((hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt horder).hasFDerivAt, heq⟩]
    exact hinj p c hc hp

/-- The Euclidean extension test agrees with immersion defined using the
intrinsic coordinate-quotient differential and the global Euclidean chart. -/
theorem euclidean_immersion_iff_manifold {n q : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart n a M)} {e : M → Euclidean q}
    (hA : IsContDiffAtlas r A) (hr : 1 ≤ r) :
    IsContDiffImmersionIntoValue r A e ↔
      ManifoldContDiff r A {SmoothManifolds.euclideanChart q} e ∧
      Geo06.ManifoldMapClasses.IsImmersion A {SmoothManifolds.euclideanChart q} e := by
  let d := SmoothManifolds.euclideanChart q
  have hd (p : M) : e p ∈ d.source := mem_univ _
  have hA₁ := atlas_mono hA hr
  have hB₁ := atlas_mono (euclidean_singleton_atlas q) (show (1 : ℕ∞) ≤ ⊤ from le_top)
  have hreg : (∀ p, ManifoldContDiffToEuclideanAt r A e p) ↔
      ManifoldContDiff r A {d} e := by
    constructor
    · intro h p
      refine ⟨(h p).1, fun c hc d' hd' hp hpd => ?_⟩
      obtain rfl : d' = d := mem_singleton_iff.mp hd'
      exact (h p).2 c hc hp
    · intro h p
      exact ⟨(h p).1, fun c hc hp => (h p).2 c hc d rfl hp (hd p)⟩
  have hpoint (h : ManifoldContDiff r A {d} e) (p : M) :
      ManifoldContDiffAt 1 A {d} e p := by
    refine ⟨(h p).1, fun c hc d' hd' hp hpd => ?_⟩
    obtain ⟨U, hU, hpU, G, hG, hEq⟩ := (h p).2 c hc d' hd' hp hpd
    exact ⟨U, hU, hpU, G, hG.of_le (by exact_mod_cast hr), hEq⟩
  rw [euclidean_immersion_iff hr, hreg]
  change (_ ∧ _) ↔ (_ ∧ ∀ p,
    Specs.Geo06.ManifoldMapClasses.IsImmersionAtValue A {d} e p)
  refine and_congr_right fun h => ⟨?_, ?_⟩
  · intro hi p
    obtain ⟨c, hc, hp⟩ := hA.1 p
    exact ((Geo06.ManifoldMapClasses.chart_invariants hA₁ hB₁ e p (hpoint h p)
      c d hc rfl hp (hd p)).2.1).mpr (hi p c hc hp)
  · intro hi p c hc hp
    exact ((Geo06.ManifoldMapClasses.chart_invariants hA₁ hB₁ e p (hpoint h p)
      c d hc rfl hp (hd p)).2.1).mp (hi p)

section LocalExtensions

variable {n q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {r : ℕ∞} {A : Set (ModelChart n a M)} {e : M → Euclidean q}

/-- The coordinate derivative transforms by the derivative of the actual
transition map, including on the half-space face. -/
private theorem coordinateDerivative_change_chart (hA : IsContDiffAtlas r A)
    (hr : 1 ≤ r) (he : IsContDiffImmersionIntoValue r A e) {p : M}
    {c c' : ModelChart n a M} (hc : c ∈ A) (hc' : c' ∈ A)
    (hp : p ∈ c.source) (hp' : p ∈ c'.source) :
    coordinateDerivative c' e p =
      (coordinateDerivative c e p).comp (chartDerivative c' c id p) := by
  obtain ⟨U, hU, hpU, F, hF, hEq, _⟩ := he.2 p c hc hp
  have horder : (r : WithTop ℕ∞) ≠ 0 := by
    have hle : (1 : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hr
    exact (lt_of_lt_of_le (by decide) hle).ne'
  have hDF := ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt horder).hasFDerivAt
  have hext := chartContDiffAt_of_compatible (hA.2 c' hc' c hc) hp' hp
  obtain ⟨G, hDG, hGe⟩ := chartDerivative_exists r hr c' c id p hext
  rw [coordinateDerivative_eq c e p hp _ ⟨F, hDF, hEq⟩]
  apply coordinateDerivative_eq c' e p hp'
  refine ⟨F ∘ G, ?_, (hGe.fun_comp F).trans hEq⟩
  have hbase : G (c' p).val = (c p).val := hGe.eq_of_nhds
  exact (show HasFDerivAt F (fderiv ℝ F (c p).val) (G (c' p).val) by
    rw [hbase]; exact hDF).comp _ hDG

/-- One extension represents the values and derivatives on a source
neighborhood. The ambient domain is open even when the chart meets the face. -/
private theorem exists_extension_neighborhood (hA : IsAtlas A) (hr : 1 ≤ r)
    (he : IsContDiffImmersionIntoValue r A e) (p : M) :
    ∃ (c : ModelChart n a M) (W : Set M) (U : Set (Euclidean n))
      (F : Euclidean n → Euclidean q),
      c ∈ A ∧ IsOpen W ∧ p ∈ W ∧ IsOpen U ∧ ContDiffOn ℝ r F U ∧
      ∀ x ∈ W, x ∈ c.source ∧ (c x).val ∈ U ∧ F (c x).val = e x ∧
        coordinateDerivative c e x = fderiv ℝ F (c x).val := by
  obtain ⟨c, hc, hp⟩ := hA p
  obtain ⟨U, hU, hpU, F, hF, hEq, _⟩ := he.2 p c hc hp
  have hnhds : ∀ᶠ x in 𝓝 p, x ∈ c.source ∧ (c x).val ∈ U ∧
      (fun y => F (c y).val) =ᶠ[𝓝 x] e := by
    filter_upwards [c.open_source.mem_nhds hp,
      (continuous_subtype_val.continuousAt.comp (c.continuousAt hp)).preimage_mem_nhds
        (hU.mem_nhds hpU), hEq.eventuallyEq_nhds] with x hx hxU hxEq
    exact ⟨hx, hxU, hxEq⟩
  obtain ⟨W, hWsub, hW, hpW⟩ := mem_nhds_iff.mp hnhds
  refine ⟨c, W, U, F, hc, hW, hpW, hU, hF, ?_⟩
  intro x hx
  obtain ⟨hxc, hxU, hxEq⟩ := hWsub hx
  have horder : (r : WithTop ℕ∞) ≠ 0 := by
    have hle : (1 : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hr
    exact (lt_of_lt_of_le (by decide) hle).ne'
  exact ⟨hxc, hxU, hxEq.eq_of_nhds, coordinateDerivative_eq c e x hxc _
    ⟨F, ((hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt horder).hasFDerivAt, hxEq⟩⟩

end LocalExtensions

private theorem lower_dimensional_image_null {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {q : ℕ} {s : Set E} {f : E → Euclidean q}
    (hf : DifferentiableOn ℝ f s) (hdim : Module.finrank ℝ E < q) :
    volume (f '' s) = 0 := by
  have hμ : (μH[(q : ℝ)] : Measure E) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt (by exact_mod_cast hdim)
  have h := hf.hausdorffMeasure_image_eq_zero (Nat.cast_nonneg q) (by rw [hμ]; rfl)
  have htarget : (μH[(q : ℝ)] : Measure (Euclidean q)) = volume := by
    simpa only [Fintype.card_fin] using @hausdorffMeasure_pi_real (Fin q) _
  rwa [htarget] at h

/-- The ambient cone over the secant directions. Including zero in the
parameter images simplifies the dimension estimate. -/
private def secantCone {M : Type u} {q : ℕ} (e : M → Euclidean q) : Set (Euclidean q) :=
  {z | ∃ (p p' : M) (t : ℝ), t • (e p - e p') = z}

/-- The ambient cone of full tangent images. Each fiber image is already
closed under scalar multiplication. -/
private def tangentCone {n q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (A : Set (ModelChart n a M)) (e : M → Euclidean q) : Set (Euclidean q) :=
  {z | ∃ (p : M) (c : ModelChart n a M), c ∈ A ∧ p ∈ c.source ∧
    ∃ v, coordinateDerivative c e p v = z}

private theorem secantCone_null {n q : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] [SecondCountableTopology M] {r : ℕ∞}
    {A : Set (ModelChart n a M)} {e : M → Euclidean q}
    (hA : IsAtlas A) (hr : 1 ≤ r) (he : IsContDiffImmersionIntoValue r A e)
    (hdim : 2 * n + 1 < q) : volume (secantCone e) = 0 := by
  classical
  choose c W U F hc hW hpW hU hF hrep using exists_extension_neighborhood hA hr he
  obtain ⟨I, hI, hcover⟩ := isLindelof_univ.elim_countable_subcover W hW
    (fun p _ => mem_iUnion.mpr ⟨p, hpW p⟩)
  let : Countable I := hI.to_subtype
  let D (i j : I) : Set (ℝ × Euclidean n × Euclidean n) := univ ×ˢ (U i ×ˢ U j)
  let H (i j : I) (z : ℝ × Euclidean n × Euclidean n) : Euclidean q :=
    z.1 • (F i z.2.1 - F j z.2.2)
  have horder : (r : WithTop ℕ∞) ≠ 0 := by
    have hle : (1 : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hr
    exact (lt_of_lt_of_le (by decide) hle).ne'
  have hnull (i j : I) : volume (H i j '' D i j) = 0 := by
    apply lower_dimensional_image_null
    · have hFi := (hF i).differentiableOn horder
      have hFj := (hF j).differentiableOn horder
      have hfst : Differentiable ℝ (fun z : ℝ × Euclidean n × Euclidean n => z.2.1) :=
        differentiable_fst.comp differentiable_snd
      have hsnd : Differentiable ℝ (fun z : ℝ × Euclidean n × Euclidean n => z.2.2) :=
        differentiable_snd.comp differentiable_snd
      exact differentiableOn_fst.smul
        ((hFi.comp hfst.differentiableOn (fun _ (hz : _ ∈ D i j) => hz.2.1)).sub
         (hFj.comp hsnd.differentiableOn (fun _ (hz : _ ∈ D i j) => hz.2.2)))
    · simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin]
      omega
  apply measure_mono_null _ (measure_iUnion_null fun i => measure_iUnion_null (hnull i))
  rintro z ⟨x, y, t, rfl⟩
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  obtain ⟨j, hj, hy⟩ := mem_iUnion₂.mp (hcover (mem_univ y))
  obtain ⟨_, hxU, hxF, _⟩ := hrep i x hx
  obtain ⟨_, hyU, hyF, _⟩ := hrep j y hy
  exact mem_iUnion₂.mpr ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨(t, (c i x).val, (c j y).val),
    ⟨mem_univ _, hxU, hyU⟩, by change t • (F i _ - F j _) = _; rw [hxF, hyF]⟩⟩

private theorem tangentCone_null {n q : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] [SecondCountableTopology M] {r : ℕ∞}
    {A : Set (ModelChart n a M)} {e : M → Euclidean q}
    (hA : IsContDiffAtlas r A) (hr : 2 ≤ r) (he : IsContDiffImmersionIntoValue r A e)
    (hdim : 2 * n < q) : volume (tangentCone A e) = 0 := by
  classical
  have hr₁ : 1 ≤ r := le_trans (by decide) hr
  choose c W U F hc hW hpW hU hF hrep using exists_extension_neighborhood hA.1 hr₁ he
  obtain ⟨I, hI, hcover⟩ := isLindelof_univ.elim_countable_subcover W hW
    (fun p _ => mem_iUnion.mpr ⟨p, hpW p⟩)
  let : Countable I := hI.to_subtype
  let D (i : I) : Set (Euclidean n × Euclidean n) := U i ×ˢ univ
  let H (i : I) (z : Euclidean n × Euclidean n) : Euclidean q :=
    fderiv ℝ (F i) z.1 z.2
  have horder : (1 : WithTop ℕ∞) + 1 ≤ (r : WithTop ℕ∞) := by
    change ((1 : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ _
    rw [← WithTop.coe_add, one_add_one_eq_two]
    exact WithTop.coe_le_coe.mpr hr
  have hnull (i : I) : volume (H i '' D i) = 0 := by
    apply lower_dimensional_image_null
    · have hF' := (hF i).fderiv_of_isOpen (hU i) horder
      exact ((hF'.differentiableOn one_ne_zero).comp differentiableOn_fst
        (fun _ hz => hz.1)).clm_apply differentiableOn_snd
    · simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
      omega
  apply measure_mono_null _ (measure_iUnion_null hnull)
  rintro z ⟨p, c', hc', hp', v, rfl⟩
  obtain ⟨i, hi, hpW'⟩ := mem_iUnion₂.mp (hcover (mem_univ p))
  obtain ⟨hp, hpU, _, hD⟩ := hrep i p hpW'
  refine mem_iUnion.mpr ⟨⟨i, hi⟩, ⟨((c i p).val, chartDerivative c' (c i) id p v),
    ⟨hpU, mem_univ _⟩, ?_⟩⟩
  rw [coordinateDerivative_change_chart hA hr₁ he (hc i) hc' hp hp', hD]
  rfl

/-- Radial normalization sends the punctured coordinate space onto the
sum-of-squares sphere used in the projective-space definition. -/
private theorem squareSum_pos {q : ℕ} {z : Euclidean q} (hz : z ≠ 0) :
    0 < squareSum z := by
  have hn : 0 ≤ squareSum z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply lt_of_le_of_ne hn
  intro h
  apply hz
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (z j))).mp
    h.symm i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi

private noncomputable def radialRepresentative {d : ℕ}
    (z : (({0} : Set (Euclidean (d + 1)))ᶜ : Set (Euclidean (d + 1)))) : Sphere d :=
  ⟨(Real.sqrt (squareSum z.val))⁻¹ • z.val, by
    have hp := squareSum_pos (show z.val ≠ 0 from z.property)
    change (∑ j, ((Real.sqrt (squareSum z.val))⁻¹ * z.val j) ^ 2) = 1
    simp_rw [← div_eq_inv_mul, div_pow]
    rw [← Finset.sum_div, Real.sq_sqrt hp.le]
    exact div_self hp.ne'⟩

private theorem radialRepresentative_continuous (d : ℕ) :
    Continuous (@radialRepresentative d) := by
  have hs : Continuous (fun z : (({0} : Set (Euclidean (d + 1)))ᶜ : Set _) =>
      Real.sqrt (squareSum z.val)) :=
    Real.continuous_sqrt.comp ((SmoothManifolds.SphereTorus.continuous_squareSum _).comp
      continuous_subtype_val)
  exact (hs.inv₀ (fun z => (Real.sqrt_pos.2
    (squareSum_pos (show z.val ≠ 0 from z.property))).ne')).smul
      continuous_subtype_val |>.subtype_mk _

private theorem radialRepresentative_surjective (d : ℕ) :
    Function.Surjective (@radialRepresentative d) := by
  intro x
  have hx : x.val ≠ 0 := by
    intro h
    have hone := x.property
    simp [h, squareSum] at hone
  refine ⟨⟨x.val, hx⟩, Subtype.ext ?_⟩
  change (Real.sqrt (squareSum x.val))⁻¹ • x.val = x.val
  rw [show squareSum x.val = 1 from x.property, Real.sqrt_one, inv_one, one_smul]

/-- A null ambient set cannot cover the nonzero representatives of a
nonempty open set in projective space. -/
private theorem dense_of_null_representatives {d : ℕ} {B : Set (Euclidean (d + 1))}
    {s : Set (RealProjectiveSpace d)} (hB : volume B = 0)
    (hs : ∀ (L : RealProjectiveSpace d) (z : Euclidean (d + 1)), z ≠ 0 →
      directionSubmodule L = Submodule.span ℝ {z} → z ∉ B → L ∈ s) :
    Dense s := by
  let P := projectiveProjection ∘ @radialRepresentative d
  have hquot : Continuous (@projectiveProjection d) := continuous_quotient_mk'
  have hP : Continuous P := hquot.comp (radialRepresentative_continuous d)
  have hsurj : Function.Surjective P :=
    Quotient.mk_surjective.comp (radialRepresentative_surjective d)
  refine dense_iff_inter_open.mpr fun W hW ⟨L, hL⟩ => ?_
  let Ω := Subtype.val '' (P ⁻¹' W)
  have hΩ : IsOpen Ω := isClosed_singleton.isOpen_compl.isOpenMap_subtype_val _
    (hW.preimage hP)
  obtain ⟨x, rfl⟩ := hsurj L
  have hne : Ω.Nonempty := ⟨x.val, ⟨x, hL, rfl⟩⟩
  have hnsub : ¬ Ω ⊆ B := fun hsub =>
    (hΩ.measure_ne_zero volume hne) (measure_mono_null hsub hB)
  obtain ⟨_, ⟨z, hzW, rfl⟩, hzB⟩ := not_subset.mp hnsub
  have hz : z.val ≠ 0 := z.property
  refine ⟨P z, hzW, hs (P z) z.val hz ?_ hzB⟩
  change directionSubmodule (projectiveProjection (radialRepresentative z)) = _
  rw [directionSubmodule_projection]
  exact Submodule.span_singleton_smul_eq
    (inv_ne_zero (Real.sqrt_pos.2 (squareSum_pos hz)).ne').isUnit _

private theorem coefficient_inverse {q : ℕ} {z w : Euclidean q}
    (hw : w ≠ 0) (h : w ∈ Submodule.span ℝ {z}) :
    ∃ t : ℝ, t • w = z := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have hc₀ : c ≠ 0 := by
    intro hzero
    exact hw (by rw [← hc, hzero, zero_smul])
  exact ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc₀]⟩

private theorem immersion_of_avoids_tangents {n d : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart n a M)}
    {e : M → Euclidean (d + 1)} (he : IsContDiffImmersionIntoValue r A e) (hr : 1 ≤ r)
    {L : RealProjectiveSpace d} {z : Euclidean (d + 1)}
    (hline : directionSubmodule L = Submodule.span ℝ {z}) (hz : z ∉ tangentCone A e) :
    IsContDiffImmersionIntoValue r A (projectedMap L e) := by
  let P : Euclidean (d + 1) →L[ℝ] ProjectionSpace L :=
    (projectionLinear L).rangeRestrict.toContinuousLinearMap
  have horder : (r : WithTop ℕ∞) ≠ 0 := by
    have hle : (1 : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hr
    exact (lt_of_lt_of_le (by decide) hle).ne'
  refine ⟨P.continuous.comp he.1, fun p c hc hp => ?_⟩
  obtain ⟨U, hU, hpU, F, hF, hEq, hInj⟩ := he.2 p c hc hp
  have hDF := ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt horder).hasFDerivAt
  have hder := coordinateDerivative_eq c e p hp _ ⟨F, hDF, hEq⟩
  refine ⟨U, hU, hpU, P ∘ F, P.contDiff.comp_contDiffOn hF, hEq.fun_comp P, ?_⟩
  rw [(P.hasFDerivAt.comp _ hDF).fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply hInj
  rw [map_zero]
  by_contra hne
  have hvL : fderiv ℝ F (c p).val v ∈ Submodule.span ℝ {z} := by
    rw [← hline, ← projection_eq_zero_iff]
    exact congrArg Subtype.val hv
  obtain ⟨t, ht⟩ := coefficient_inverse hne hvL
  exact hz ⟨p, c, hc, hp, t • v, by rw [hder, map_smul, ht]⟩

private theorem injective_of_avoids_secants {d : ℕ} {M : Type u}
    {e : M → Euclidean (d + 1)} (he : Function.Injective e)
    {L : RealProjectiveSpace d} {z : Euclidean (d + 1)}
    (hline : directionSubmodule L = Submodule.span ℝ {z}) (hz : z ∉ secantCone e) :
    Function.Injective (projectedMap L e) := by
  intro p p' hp
  apply he
  apply sub_eq_zero.mp
  by_contra hne
  have hmem : e p - e p' ∈ Submodule.span ℝ {z} := by
    rw [← hline, ← projection_eq_zero_iff, map_sub, sub_eq_zero]
    exact congrArg Subtype.val hp
  obtain ⟨t, ht⟩ := coefficient_inverse hne hmem
  exact hz ⟨p, p', t, ht⟩

theorem injective_immersion_directions_dense : injective_immersion_directions_denseType.{u} := by
  intro n d a M _ _ _ r A e hA hr he hi hd V hV
  have hr₁ : 1 ≤ r := le_trans (by decide) hr
  apply dense_of_null_representatives
    (measure_union_null (Measure.addHaar_submodule volume V hV)
      (measure_union_null (secantCone_null hA.1 hr₁ he hd)
        (tangentCone_null hA hr he (by omega))))
  intro L z _ hline hz
  refine ⟨?_, injective_of_avoids_secants hi hline (fun h => hz (Or.inr (Or.inl h))),
    immersion_of_avoids_tangents he hr₁ hline (fun h => hz (Or.inr (Or.inr h)))⟩
  intro hLV
  apply hz
  left
  exact hLV (hline ▸ Submodule.subset_span (mem_singleton z))

theorem immersion_directions_dense : immersion_directions_denseType.{u} := by
  intro n d a M _ _ _ r A e hA hr he hd V hV
  have hr₁ : 1 ≤ r := le_trans (by decide) hr
  apply dense_of_null_representatives
    (measure_union_null (Measure.addHaar_submodule volume V hV) (tangentCone_null hA hr he hd))
  intro L z _ hline hz
  refine ⟨?_, immersion_of_avoids_tangents he hr₁ hline (fun h => hz (Or.inr h))⟩
  intro hLV
  apply hz
  left
  exact hLV (hline ▸ Submodule.subset_span (mem_singleton z))

section MixedAtlases

open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas ModelTransitionContDiff chartToHalfSpace)
open private converted_chart_source converted_chart_germs from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps

def IsMixedContDiffImmersionInto : IsMixedContDiffImmersionIntoType.{u,v} :=
  @IsMixedContDiffImmersionIntoValue.{u,v}

/-- Germ extensions into a normed space transport by the actual chart
transition. The derivative of the reverse transition gives a left inverse. -/
private theorem immersion_in_chart_of_transition {n : ℕ} {a b : ModelKind} {M : Type u}
    [TopologicalSpace M] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ∞} {f : M → F} {c : ModelChart n a M} {d : ModelChart n b M} {p : M}
    (hr : 1 ≤ r) (hc : p ∈ c.source)
    (hcd : ChartContDiffAt r c d id p) (hdc : ChartContDiffAt r d c id p)
    (h : ∃ U : Set (Euclidean n), IsOpen U ∧ (d p).val ∈ U ∧
      ∃ G : Euclidean n → F, ContDiffOn ℝ r G U ∧
        (fun x => G (d x).val) =ᶠ[𝓝 p] f ∧ Function.Injective (fderiv ℝ G (d p).val)) :
    ∃ U : Set (Euclidean n), IsOpen U ∧ (c p).val ∈ U ∧
      ∃ G : Euclidean n → F, ContDiffOn ℝ r G U ∧
        (fun x => G (c x).val) =ᶠ[𝓝 p] f ∧ Function.Injective (fderiv ℝ G (c p).val) := by
  obtain ⟨U, hU, hpU, G, hG, heG, hiG⟩ := h
  have hcd' := hcd
  obtain ⟨W, hW, hpW, H, hH, heH⟩ := hcd'
  have hbase : H (c p).val = (d p).val := heH.eq_of_nhds
  have hΩ : IsOpen (W ∩ H ⁻¹' U) := hH.continuousOn.isOpen_inter_preimage hW hU
  have hpΩ : (c p).val ∈ W ∩ H ⁻¹' U := ⟨hpW, by
    change H (c p).val ∈ U
    rwa [hbase]⟩
  refine ⟨W ∩ H ⁻¹' U, hΩ, hpΩ, G ∘ H,
    hG.comp (hH.mono inter_subset_left) inter_subset_right, (heH.fun_comp G).trans heG, ?_⟩
  have horder : (r : WithTop ℕ∞) ≠ 0 := by
    have hle : (1 : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hr
    exact (lt_of_lt_of_le (by decide) hle).ne'
  have hDH := ((hH.contDiffAt (hW.mem_nhds hpW)).differentiableAt horder).hasFDerivAt
  have hDG := ((hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt horder).hasFDerivAt
  have hDH' : chartDerivative c d id p = fderiv ℝ H (c p).val :=
    coordinateDerivative_eq c _ p hc _ ⟨H, hDH, heH⟩
  have hcomp := chartDerivative_comp r hr c d c id id p hc continuousAt_id hcd hdc
  change chartDerivative c c id p =
    (chartDerivative d c id p).comp (chartDerivative c d id p) at hcomp
  rw [chartDerivative_id c p hc] at hcomp
  have hJ : Function.Injective (chartDerivative c d id p) := by
    apply Function.LeftInverse.injective (g := chartDerivative d c id p)
    intro x
    exact (congrArg (fun L : Euclidean n →L[ℝ] Euclidean n => L x) hcomp).symm
  have hDG' : HasFDerivAt G (fderiv ℝ G (d p).val) (H (c p).val) := by
    rwa [hbase]
  rw [(hDG'.comp _ hDH).fderiv, ← hDH']
  exact hiG.comp hJ

/-- Conversion to the uniform half-space atlas preserves the actual Cʳ
immersion condition in both directions. -/
theorem mixed_immersion_iff_halfSpace {n : ℕ} {M : Type u} [TopologicalSpace M]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ∞} {A : Set (MixedModelChartValue n M)} {f : M → F}
    {q : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)}
    (hq : q.source = univ) (hqdiff : ModelTransitionContDiff r q) (hr : 1 ≤ r) :
    IsMixedContDiffImmersionIntoValue r A f ↔
      IsContDiffImmersionIntoValue r (chartToHalfSpace q '' A) f := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rintro p _ ⟨c, hc, rfl⟩ hp
    have hp' : p ∈ c.2.source := by rwa [converted_chart_source q hq c] at hp
    obtain ⟨hcd, hdc⟩ := converted_chart_germs hq hqdiff c hp'
    exact immersion_in_chart_of_transition hr hp hdc hcd ((h.2 c hc).2 p c.2 rfl hp')
  · intro h
    refine ⟨h.1, fun c hc => ⟨h.1, ?_⟩⟩
    rintro p c' hc' hp
    obtain rfl : c' = c.2 := mem_singleton_iff.mp hc'
    have hp' : p ∈ (chartToHalfSpace q c).source := by
      rwa [converted_chart_source q hq c]
    obtain ⟨hcd, hdc⟩ := converted_chart_germs hq hqdiff c hp
    exact immersion_in_chart_of_transition hr hp hcd hdc
      (h.2 p _ (mem_image_of_mem _ hc) hp')

theorem mixed_injective_immersion_directions_dense :
    mixed_injective_immersion_directions_denseType.{u} := by
  intro n d M _ _ _ r A e hA hr he hi hd V hV
  have hr₁ : 1 ≤ r := le_trans (by decide) hr
  obtain ⟨q, hq, hqr, _⟩ := Geo06.SmoothAtlases.exists_modelChange n
  have hA' := (Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace hq (hqr r) A).mp hA
  have he' := (mixed_immersion_iff_halfSpace hq (hqr r) hr₁).mp he
  exact (injective_immersion_directions_dense e hA' hr he' hi hd V hV).mono
    (fun L hL => ⟨hL.1, hL.2.1, (mixed_immersion_iff_halfSpace hq (hqr r) hr₁).mpr hL.2.2⟩)

theorem mixed_immersion_directions_dense : mixed_immersion_directions_denseType.{u} := by
  intro n d M _ _ _ r A e hA hr he hd V hV
  have hr₁ : 1 ≤ r := le_trans (by decide) hr
  obtain ⟨q, hq, hqr, _⟩ := Geo06.SmoothAtlases.exists_modelChange n
  have hA' := (Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace hq (hqr r) A).mp hA
  have he' := (mixed_immersion_iff_halfSpace hq (hqr r) hr₁).mp he
  exact (immersion_directions_dense e hA' hr he' hd V hV).mono
    (fun L hL => ⟨hL.1, (mixed_immersion_iff_halfSpace hq (hqr r) hr₁).mpr hL.2⟩)

end MixedAtlases

end Geo06.WhitneyProjectionDirections
