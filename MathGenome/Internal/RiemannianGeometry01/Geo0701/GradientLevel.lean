import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.GradientLevel
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0101
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0109
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.BonnetMyers

set_option autoImplicit false

namespace Geo0701.GradientLevel

open SmoothManifolds
  SmoothManifolds.MapClassData SmoothManifolds.FiniteRegularityData
open P202.MetricData P202.ConnectionData P202.ScalarData
open Set Filter
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- In the identity chart on the real line, a vector with scalar derivative one
produces a surjective chart derivative. -/
private theorem scalar_submersion (b : GlobalSmooth S)
    (hdb : ∀ p, ∃ v : TangentSpace S p, scalarDerivative S b.val p v = 1)
    (T : SmoothManifold 1 .euclidean ℝ) (d : ModelChart 1 .euclidean ℝ)
    (hd : d ∈ T.smoothStructure.val) (hs : d.source = univ)
    (hid : ∀ x : ℝ, (d x).val 0 = x) :
    IsSmoothMap S T b.val ∧ IsSubmersion S T b.val := by
  have hcoords (x : ℝ) : (d x).val = fun _ => x := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa only [hi] using hid x
  have hsmooth := (mem_globalSmoothAlgebra_iff S b.val).mp b.property
  have hdsource (p : M) : b.val p ∈ d.source := by rw [hs]; exact mem_univ _
  have hchart (p : M) (e : ModelChart n .euclidean M)
      (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source) :
      ChartContDiffAt ⊤ e d b.val p := by
    change LocalCoordinateExtension ⊤ (fun x => (e x).val) (fun x => (d (b.val x)).val) p
    simp only [hcoords]
    exact (hsmooth p).2 e he hp
  have hb : IsSmoothMap S T b.val := by
    intro p
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _
      S.smoothStructure.property.1 T.smoothStructure.property.1 b.val p).mpr
    exact ⟨((scalarContDiffAt_iff ⊤ _ _ _).mp (hsmooth p)).1,
      e, he, d, hd, hp, hdsource p, hchart p e he hp⟩
  refine ⟨hb, ?_⟩
  intro p
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨U, hU, hpU, H, hH, heH⟩ := hchart p e he hp
  have hHd : DifferentiableAt ℝ H (e p).val :=
    (hH.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hJ : chartDerivative e d b.val p = fderiv ℝ H (e p).val :=
    FiniteRegularity.coordinateDerivative_eq e _ p hp _ ⟨H, hHd.hasFDerivAt, heH⟩
  let F : Euclidean n → ℝ := fun z => H z 0
  let k := globalToGerm S p b
  have hk : GermChartExtension S p e k F := by
    refine ⟨⟨U, hU, hpU, (contDiffOn_pi.mp hH) 0⟩, ?_⟩
    apply Germ.coe_eq.mpr
    exact heH.mono fun x hx => (congrFun hx 0).trans (hid _)
  obtain ⟨v, hv⟩ := hdb p
  let w : Euclidean n := coordinateDerivationMap S p e he hp v
  have hw : w = ∑ i, (v.val (coordinateGerm S p e he hp i)) • Pi.single i (1 : ℝ) := by
    ext j
    change v.val (coordinateGerm S p e he hp j) = _
    simp [Pi.single_apply]
  have hval : fderiv ℝ F (e p).val w = 1 := by
    rw [hw, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [← derivation_coordinate_formula S p e he hp v k F hk,
      ← P202.Geometry.ConnectionForms.scalarDerivative_representative
        b.val b p EventuallyEq.rfl v]
    exact hv
  have hw0 : chartDerivative e d b.val p w 0 = 1 := by
    rw [hJ]
    have hF := fderiv_apply hHd (0 : Fin 1)
    exact (congrArg (fun A : Euclidean n →L[ℝ] ℝ => A w) hF).symm.trans hval
  have hsurj : Function.Surjective (chartDerivative e d b.val p) := by
    intro y
    refine ⟨(y 0) • w, ?_⟩
    rw [map_smul]
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    change y 0 * chartDerivative e d b.val p w 0 = y 0
    rw [hw0, mul_one]
  have hb1 := manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ b.val le_top hb
  exact (MapClasses.chart_invariants S T b.val hb1 p e d he hd hp
    (hdsource p)).2.2.mpr hsurj

/-- The inclusion annihilates the scalar differential. Rank-nullity then
identifies its image without a universe restriction on the real-valued map. -/
private theorem range_differential_zero_level (b : GlobalSmooth S)
    (R : SmoothManifold (n - 1) .euclidean (b.val ⁻¹' ({0} : Set ℝ)))
    (hι : IsSmoothEmbedding R S Subtype.val) (p : b.val ⁻¹' ({0} : Set ℝ))
    (hsurj : Function.Surjective (scalarDerivative S b.val p.val)) :
    LinearMap.range (differential R S Subtype.val hι.1 p) =
      LinearMap.ker (scalarDerivative S b.val p.val) := by
  let K := differential R S Subtype.val hι.1 p
  let L := scalarDerivative S b.val p.val
  have hK := differential_spec R S Subtype.val hι.1 p
  have hinj : Function.Injective K :=
    (MapClasses.smooth_tangent_invariants R S Subtype.val hι.1 p K hK).2.1.mp
      (hι.2.2.1 p)
  have hle : LinearMap.range K ≤ LinearMap.ker L := by
    rintro _ ⟨v, rfl⟩
    change L (K v) = 0
    rw [P202.Geometry.ConnectionForms.scalarDerivative_representative
      b.val b p.val EventuallyEq.rfl]
    let z : SmoothGerm R p := algebraMap ℝ (SmoothGerm R p) 0
    have hz : Germ.ofFun (b.val ∘ (Subtype.val : b.val ⁻¹' ({0} : Set ℝ) → M)) =
        z.val := by
      change Germ.ofFun (b.val ∘ Subtype.val) = Germ.ofFun (fun _ => (0 : ℝ))
      congr 1
      funext x
      exact x.property
    rw [hK v (globalToGerm S p.val b) z b.val rfl hz]
    exact derivation_kills_constants (germEvaluation R p) v 0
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

theorem zero_level : Specs.Geo0701.GradientLevel.zeroLevelType.{u} := by
  intro n M _ S g b hn hunit hzero
  have hgrad := Geo0701.C0109.scalar_calculus.1 g b
  have hdunit (p : M) : scalarDerivative S b.val p ((gradient g b).val p) = 1 := by
    have hsq := P202.Geometry.MetricFoundation.tangentNorm_sq g p ((gradient g b).val p)
    rw [hunit p, one_pow, hgrad] at hsq
    exact hsq.symm
  obtain ⟨T, _, _, _, ⟨d, hd, hs, _, hid⟩, _⟩ := P202.Geometry.BonnetMyers.euclidean_line
  obtain ⟨hb, hsub⟩ :=
    scalar_submersion b (fun p => ⟨_, hdunit p⟩) T d hd hs hid
  obtain ⟨R, hι, hR, _, _⟩ := RegularLevels.regular_fiber_structure S T b.val
    (intrinsicBoundary_euclidean S) (intrinsicBoundary_euclidean T) hb 0 (fun p _ => hsub p)
  obtain ⟨metric, hmetric⟩ :=
    Geo0701.C0101.metric_distance.2.1 R S Subtype.val hι.1 hι.2.2.1 g
  refine ⟨R, hι, metric, hR, hmetric, ?_⟩
  intro p
  refine ⟨range_differential_zero_level b R hι p ?_, ?_⟩
  · intro y
    refine ⟨y • (gradient g b).val p.val, ?_⟩
    rw [map_smul, hdunit p.val, smul_eq_mul, mul_one]
  · intro v
    rw [LinearMap.mem_ker, ← hgrad]

end Geo0701.GradientLevel
