import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.SpacelikeLevels
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConeAlgebra
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SmoothOrientation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TemporalOrder
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TimelikeOrbits
import MathGenome.Internal.RiemannianGeometry01.Geo0701.GradientLevel
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal

open SmoothManifolds (differential differential_spec tangent_dimension globalToGerm
  derivation_kills_constants intrinsicBoundary_euclidean)
open SmoothManifolds.AtlasData
open SmoothManifolds.MapClassData SmoothManifolds.TangentData
open SmoothManifolds.VectorFieldData
open Geo0701.PseudoMetricData.Specs (gradient)
open Specs.Geo0702.Causal.TimeFunctions
open P202.ConnectionData (scalarDerivative)
open P202.MetricData Set Filter

universe u

open private scalar_submersion from MathGenome.Internal.RiemannianGeometry01.Geo0701.GradientLevel

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem temporal_gradient_timelike (X : Spacetime S) (T : GlobalSmooth S)
    (hT : IsTemporalFunction X T) (p : M) :
    IsTimelike X.metric.toPseudoMetric (gradient X.metric.toPseudoMetric T p) := by
  let v := gradient X.metric.toPseudoMetric T p
  obtain ⟨w, _, hw⟩ := X.timeOrientation.component p
  have h : -v ∈ X.timeOrientation.future p := hT p
  rw [hw] at h
  have hn : IsTimelike X.metric.toPseudoMetric (-v) :=
    @connectedComponentIn_subset _ (fiberTopology S p)
      {z | IsTimelike X.metric.toPseudoMetric z} w (-v) h
  let B := X.metric.toPseudoMetric.form p
  have hneg : B (-v) (-v) < 0 := hn.2
  rw [LinearMap.BilinForm.neg_left (B₁ := B) v (-v),
    LinearMap.BilinForm.neg_right (B₁ := B) v v, neg_neg] at hneg
  refine ⟨?_, hneg⟩
  intro hv
  change v = 0 at hv
  rw [hv, LinearMap.BilinForm.zero_left (B := B) (0 : TangentSpace S p)] at hneg
  exact (lt_irrefl (0 : ℝ)) hneg

/-- The inclusion annihilates the scalar derivative. Rank-nullity identifies its image
with the kernel for real-valued functions on a base in any universe. -/
private theorem level_tangent (T : GlobalSmooth S) (s : ℝ)
    (R : SmoothManifold (n - 1) .euclidean (T.val ⁻¹' {s}))
    (hι : IsSmoothEmbedding R S Subtype.val) (p : T.val ⁻¹' {s})
    (hsurj : Function.Surjective (scalarDerivative S T.val p.val)) :
    let K := differential R S Subtype.val hι.1 p
    Function.Injective K ∧ LinearMap.range K = LinearMap.ker (scalarDerivative S T.val p.val) := by
  let K := differential R S Subtype.val hι.1 p
  let L := scalarDerivative S T.val p.val
  have hK := differential_spec R S Subtype.val hι.1 p
  have hinj : Function.Injective K :=
    (SmoothManifolds.MapClasses.smooth_tangent_invariants R S Subtype.val hι.1 p K hK).2.1.mp
      (hι.2.2.1 p)
  refine ⟨hinj, ?_⟩
  have hle : LinearMap.range K ≤ LinearMap.ker L := by
    rintro _ ⟨v, rfl⟩
    change L (K v) = 0
    rw [P202.Geometry.ConnectionForms.scalarDerivative_representative
      T.val T p.val EventuallyEq.rfl]
    let z : SmoothGerm R p := algebraMap ℝ (SmoothGerm R p) s
    have hz : Germ.ofFun (T.val ∘ (Subtype.val : (T.val ⁻¹' {s}) → M)) = z.val := by
      change Germ.ofFun (T.val ∘ Subtype.val) = Germ.ofFun (fun _ => s)
      congr 1
      funext x
      exact x.property
    rw [hK v (globalToGerm S p.val T) z T.val rfl hz]
    exact derivation_kills_constants (germEvaluation R p) v s
  let := (tangent_dimension S p.val).1
  have hnull := LinearMap.finrank_range_add_finrank_ker (K := ℝ)
    (V := TangentSpace S p.val) (V₂ := ℝ) L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    (tangent_dimension S p.val).2] at hnull
  have hdim : Module.finrank ℝ (LinearMap.range K) = n - 1 :=
    (LinearMap.finrank_range_of_inj hinj).trans (tangent_dimension R p).2
  let : Module.Finite ℝ L.ker :=
    FiniteDimensional.finiteDimensional_submodule (K := ℝ) (V := TangentSpace S p.val) L.ker
  apply Submodule.eq_of_le_of_finrank_eq (K := ℝ) (V := TangentSpace S p.val) hle
  rw [hdim]
  omega

theorem spacelike_cauchy_levels :
    Specs.Geo0702.Causal.SpacelikeLevels.SpacelikeCauchyLevels.{u} := by
  intro n M _ S X hX T hT hrange s
  have htime := isCauchyTimeFunction_of_temporal X T hT hrange
  have hunit (p : M) : ∃ v : TangentSpace S p, scalarDerivative S T.val p v = 1 := by
    let g := X.metric.toPseudoMetric
    let v := gradient g T p
    have hv : g.form p v v < 0 := (temporal_gradient_timelike X T hT p).2
    refine ⟨(g.form p v v)⁻¹ • v, ?_⟩
    rw [map_smul]
    change (g.form p v v)⁻¹ * Geo0701.PseudoMetricData.Specs.differential T p v = 1
    rw [← Geo0701.PseudoMetricData.gradient_pairing g T p v]
    exact inv_mul_cancel₀ hv.ne
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p⟩
    obtain ⟨W, hW, hfuture⟩ := SmoothOrientation.smoothFutureField X.timeOrientation
    let V : SmoothField (tangentStructure S) := ⟨W, hW⟩
    obtain ⟨F, hF⟩ := Geo0702.Flow.autonomous_flow.1 S (tangentStructure S) V
    obtain ⟨a, ha, _⟩ := timelike_orbits_meet_cauchy_levels X hX V hfuture F hF T.val htime p s
    exact ⟨F.curve p a, ha.2⟩
  · intro c I hc
    have hs : s ∈ (T.val ∘ c) '' I := by
      rw [hrange c I hc]
      exact mem_univ _
    obtain ⟨a, ha, hea⟩ := hs
    refine ⟨c a, ⟨mem_image_of_mem c ha, hea⟩, ?_⟩
    rintro _ ⟨⟨b, hb, rfl⟩, heb⟩
    have eq_of_order {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y)
        (he : T.val (c x) = T.val (c y)) : c x = c y := by
      by_contra hn
      have hArc := hc.2.1.2 x y hxy (hc.2.1.1.out hx hy)
      exact (htime.1.2 _ _ ⟨x, y, c, hArc, rfl, rfl⟩ hn).ne he
    have hea' : T.val (c a) = s := hea
    have heb' : T.val (c b) = s := heb
    rcases le_total b a with hba | hab
    · exact eq_of_order hb ha hba (heb'.trans hea'.symm)
    · exact (eq_of_order ha hb hab (hea'.trans heb'.symm)).symm
  · obtain ⟨E, _, _, _, ⟨d, hd, hs, _, hid⟩, _⟩ := P202.Geometry.BonnetMyers.euclidean_line
    obtain ⟨hsm, hsub⟩ := scalar_submersion T hunit E d hd hs hid
    obtain ⟨R, hι, _, _, _⟩ := SmoothManifolds.RegularLevels.regular_fiber_structure S E T.val
      (intrinsicBoundary_euclidean S) (intrinsicBoundary_euclidean E) hsm s (fun p _ => hsub p)
    refine ⟨R, hι, fun p => ?_⟩
    have hsurj : Function.Surjective (scalarDerivative S T.val p.val) := by
      obtain ⟨v, hv⟩ := hunit p.val
      intro r
      exact ⟨r • v, by rw [map_smul, hv, smul_eq_mul, mul_one]⟩
    obtain ⟨hinj, hker⟩ := level_tangent T s R hι p hsurj
    refine ⟨hinj, hker, fun v => ?_, fun v hv => ?_⟩
    · rw [LinearMap.mem_ker, Geo0701.PseudoMetricData.gradient_pairing]
    · let K := differential R S Subtype.val hι.1 p
      have hmem : K v ∈ LinearMap.ker (scalarDerivative S T.val p.val) := by
        rw [← hker]
        exact ⟨v, rfl⟩
      apply ConeAlgebra.timelikeOrthogonalPositive p.val _ _
        (temporal_gradient_timelike X T hT p.val)
      · intro hz
        apply hv
        exact hinj (hz.trans K.map_zero.symm)
      · rw [Geo0701.PseudoMetricData.gradient_pairing]
        exact hmem

end Geo0702.Causal
