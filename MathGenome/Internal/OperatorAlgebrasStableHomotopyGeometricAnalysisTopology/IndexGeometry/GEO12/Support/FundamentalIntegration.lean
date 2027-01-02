import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ClosedFiberIntegration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalSliceSimplexIntegral
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CapProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.FundamentalIntegration
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerClassComparison
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.RelativeIntegration
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.SmoothSingularComparison
open P202Specs.DeRhamComparison P202Specs.EilenbergZilber
open P202Specs.CohomologyPairs P202Specs.CupProduct
open Top03Specs.DeRham.RelativeCochains
open Specs.Geo0702.Euler.RelativeIntegration
open Specs.Geo0702.Euler.DeRhamBridge (calculus comparisonValue)
open Specs.Geo0702.Euler.ExteriorCalculus
open P202Specs.UniversalCoefficientsCohomology (cycleClass)
open P202.UniversalCoefficientsCohomology (cycleClass_map cycleClass_surjective evaluation_formula cycleClass_eq)
open Geo0702.Euler.EulerClassComparison
open private generator inclusion_generator integral_generator cycleOfSimplex from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerClassComparison
namespace IndexGeometry.GEO12.DeRhamCompare.FundamentalIntegration
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
variable {M : Manifold} {q : ℕ}

@[simp] theorem realChains_single (σ : Simplex (TopCat.of M) q) :
    realChains M q (Finsupp.single σ 1) = Finsupp.single σ 1 := by
  simp [realChains]

theorem realChains_boundary (z : IC M (q+1)) :
    boundary ℝ ℝ (TopCat.of M) q (realChains M (q+1) z) =
      realChains M q (boundary ℤ ℤ (TopCat.of M) q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => rw [map_add,map_add,map_add,map_add,hz,hw]
  | single σ r =>
    have e : Finsupp.single σ r = r • Finsupp.single σ (1 : ℤ) := by simp
    rw [e,map_zsmul,map_zsmul,map_zsmul,map_zsmul,realChains_single,
      P202.SingularChains.boundary_single,P202.SingularChains.boundary_single]
    simp only [map_sum,map_zsmul,realChains_single]

abbrev cocycles (M : Manifold) (q : ℕ) :=
  (ordinaryCochains ℝ ℝ (TopCat.of M)).cycles (q : ℤ)

theorem evaluate_rep (w : SmoothRep M q) (z : IC M q) (hw : Represents w z)
    (ω : (calculus M.presentation).closed q) (y : cocycles M q)
    (hy : (ordinaryCochains ℝ ℝ (TopCat.of M)).homologyπ (q : ℤ) y =
      comparisonValue M.presentation q (deRhamClassValue M.presentation q ω)) :
    P202Specs.DeRhamRing.integralCochain M.presentation (cotangentValue M.presentation)
      ω.val.val (repChain w).val =
    cocycleValue ℝ (TopCat.of M) q y (realChains M q z) := by
  obtain ⟨c,hc,he⟩ := hw
  have hi := (Geo0702.Euler.DeRhamBridge.integrationComparison M.presentation).2 q ω
  have ht := P202.DeRhamRing.evaluation_nonnegative_cycles ℝ (TopCat.of M) q y c
  rw [hc,he,hy] at ht
  exact (P202.DeRhamRing.integrationClass_ordinaryEvaluation M.presentation
    (cotangentValue M.presentation) ω.val.val _ hi w).symm.trans ht

abbrev relCycles (U : TopologicalSpace.Opens M) (q : ℕ) :=
  P202Specs.UniversalCoefficients.Algebraic.cycles (ordinaryRow U).X₁ (q : ℤ)

def absoluteCycle (U : TopologicalSpace.Opens M) (y : relCycles U q) : cocycles M q :=
  (((ordinaryRow U).X₂.sc (q : ℤ)).moduleCatCyclesIso.inv
    (P202Specs.UniversalCoefficients.Algebraic.cyclesMap (ordinaryRow U).f (q : ℤ) y))

theorem absoluteCycle_class (U : TopologicalSpace.Opens M) (y : relCycles U q) :
    (ordinaryCochains ℝ ℝ (TopCat.of M)).homologyπ (q : ℤ) (absoluteCycle U y) =
    Geo0702.Cohomology.Spec.forgetRelative ℝ (openPair U) (q : ℤ)
      (cycleClass ℝ _ (q : ℤ) y) := by
  change _ = homologyMap (ordinaryRow U).f (q : ℤ) (cycleClass ℝ _ (q : ℤ) y)
  rw [cycleClass_map, cycleClass_eq]
  rfl

abbrev proj (U : TopologicalSpace.Opens M) :=
  P202Specs.RelativeSingularChains.projection (ordinaryFunctor ℝ ℝ) (openPair U)

theorem absoluteCycle_apply (U : TopologicalSpace.Opens M) (y : relCycles U q)
    (b : Chains ℝ (TopCat.of M) q) :
    cocycleValue ℝ (TopCat.of M) q (absoluteCycle U y) b =
    (show (P202Specs.RelativeSingularChains.ordinary ℝ ℝ (openPair U)).X (q : ℤ) →ₗ[ℝ] ℝ
      from y.val) ((proj U).f (q : ℤ) ((ordinaryNonnegativeIso ℝ ℝ (TopCat.of M) q).inv b)) := by
  let D := (ordinaryRow U).X₂
  let t := P202Specs.UniversalCoefficients.Algebraic.cyclesMap (ordinaryRow U).f (q : ℤ) y
  have ht : D.iCycles (q : ℤ) (absoluteCycle U y) = t.val :=
    congrArg (fun f => f t) (D.sc (q : ℤ)).moduleCatCyclesIso_inv_iCycles
  exact congrArg (fun c : D.X (q : ℤ) =>
    (show (ordinaryComplex ℝ ℝ (TopCat.of M)).X (q : ℤ) →ₗ[ℝ] ℝ from c)
      ((ordinaryNonnegativeIso ℝ ℝ (TopCat.of M) q).inv b)) ht

open P202.CapProducts P202Specs.RelativeSingularChains

theorem remainder_zero (U : TopologicalSpace.Opens M) (y : relCycles U q)
    (a : IC M q) (ha : ∀ τ ∈ a.support, ∀ t, simplexEquiv (TopCat.of M) q τ t ∈ U) :
    cocycleValue ℝ (TopCat.of M) q (absoluteCycle U y) (realChains M q a) = 0 := by
  let P := openPair U
  have ho : outsideProjection ℝ ℝ P q (realChains M q a) = 0 := by
    ext τ
    change realChains M q a τ.val = 0
    have he : ∀ b : IC M q, realChains M q b τ.val = (b τ.val : ℝ) := by
      intro b
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add b c hb hc => simp only [map_add,Finsupp.add_apply,hb,hc,Int.cast_add]
      | single σ r =>
        classical
        by_cases h : σ = τ.val <;> simp [realChains,h]
    rw [he, Finsupp.notMem_support_iff.mp (fun h => τ.property (ha _ h)), Int.cast_zero]
  have hz : (proj U).f (q : ℤ)
      ((ordinaryNonnegativeIso ℝ ℝ (TopCat.of M) q).inv (realChains M q a)) = 0 := by
    change realChains M q a ∈ (outsideProjection ℝ ℝ P q).ker at ho
    rw [P202.RelativeSingularChains.outsideProjection_ker] at ho
    apply (projection_kernel ℝ P _ _).mpr
    obtain ⟨b,hb⟩ := ho
    refine ⟨(ordinaryNonnegativeIso ℝ ℝ P.sub q).inv b,?_⟩
    exact (ordinary_chainMap_inv ℝ P.inclusion q b).trans
      (congrArg (ordinaryNonnegativeIso ℝ ℝ P.space q).inv hb)
  rw [absoluteCycle_apply, hz, map_zero]

theorem reduce_cycle (U : TopologicalSpace.Opens M) (y : relCycles U q)
    (z : IC M q) (σ : Simplex (TopCat.of M) q) (s : ℤ)
    (b : IC M (q+1)) (a : IC M q)
    (ha : ∀ τ ∈ a.support, ∀ t, simplexEquiv (TopCat.of M) q τ t ∈ U)
    (hz : z = Finsupp.single σ s + (@id (IC M q) (boundary ℤ ℤ (TopCat.of M) q b)) + a) :
    cocycleValue ℝ (TopCat.of M) q (absoluteCycle U y) (realChains M q z) =
    (s : ℝ) * cocycleValue ℝ (TopCat.of M) q (absoluteCycle U y) (Finsupp.single σ 1) := by
  have hd : cocycleValue ℝ (TopCat.of M) q (absoluteCycle U y)
      (boundary ℝ ℝ (TopCat.of M) q (realChains M (q+1) b)) = 0 :=
    DFunLike.congr_fun (P202.CupProduct.cocycleValue_delta ℝ (TopCat.of M) q
      (absoluteCycle U y)) (realChains M (q+1) b)
  have e : Finsupp.single σ s = s • Finsupp.single σ (1 : ℤ) := by simp
  rw [hz,id_eq,e,map_add,map_add,map_add,map_add,remainder_zero U y a ha,← realChains_boundary,
    hd,add_zero,add_zero,map_zsmul,realChains_single,map_zsmul,zsmul_eq_mul]


theorem relative_lift (U : TopologicalSpace.Opens M)
    (c : SmoothRelativeCycle M.presentation U (q : ℤ))
    (ω : (calculus M.presentation).closed q)
    (hω : (formsRestriction M.presentation U).f (q : ℤ) ω.val = 0) :
    ∃ y : relCycles U q,
    (ordinaryCochains ℝ ℝ (TopCat.of M)).homologyπ (q : ℤ) (absoluteCycle U y) =
      comparisonValue M.presentation q (deRhamClassValue M.presentation q ω) ∧
    (show (ordinary ℝ ℝ (openPair U)).X (q : ℤ) →ₗ[ℝ] ℝ from y.val)
      ((quotientChainMap M.presentation U).f (q : ℤ) c.chain) =
        integral M.presentation (q : ℤ) ω.val c.chain := by
  let S := M.presentation
  let E : ComparisonFamily.{0} := Geo0702.Euler.RelativeIntegration.comparison.{0}.choose
  have hv : IsVanishingComparison E := Geo0702.Euler.RelativeIntegration.comparison.{0}.choose_spec.2.2.2.2.2
  let x := (hv S U q ω hω).choose
  have hx := (hv S U q ω hω).choose_spec.2.1
  have he := (hv S U q ω hω).choose_spec.2.2
  obtain ⟨y,hy⟩ := cycleClass_surjective ℝ (ordinaryRow U).X₁ (q : ℤ)
    (E S U (q : ℤ) (cycleClass ℝ _ _ x))
  refine ⟨y, (absoluteCycle_class U y).trans
    ((congrArg (Geo0702.Cohomology.Spec.forgetRelative ℝ (openPair U) (q : ℤ)) hy).trans hx), ?_⟩
  obtain ⟨t,ht⟩ := Geo0702.Euler.RelativeIntegration.relativeCycle S U (q : ℤ) c
  have hh := he c t ht
  rw [← hy] at hh
  change P202Specs.UniversalCoefficientsCohomology.evaluation ℝ ℝ
    (ordinary ℝ ℝ (openPair U)) (q : ℤ) (cycleClass ℝ _ _ y) (cycleClass ℝ _ _ t) = _ at hh
  have hval := (evaluation_formula ℝ ℝ (ordinary ℝ ℝ (openPair U))
    (q : ℤ) y t).symm.trans hh
  rw [ht] at hval
  exact hval

/-- Compute the period on any representative using a single smooth relative simplex. -/
theorem localized_period (U : TopologicalSpace.Opens M)
    (w : SmoothRep M q) (z : IC M q) (hw : Represents w z)
    (σ : SmoothSimplex M.presentation q) (s : ℤ)
    (b : IC M (q+1)) (a : IC M q)
    (ha : ∀ τ ∈ a.support, ∀ t, simplexEquiv (TopCat.of M) q τ t ∈ U)
    (hz : z = Finsupp.single σ.val s + (@id (IC M q) (boundary ℤ ℤ (TopCat.of M) q b)) + a)
    (c : SmoothRelativeCycle M.presentation U (q : ℤ))
    (hc : c.chain = generator M.presentation σ)
    (ω : (calculus M.presentation).closed q)
    (hω : (formsRestriction M.presentation U).f (q : ℤ) ω.val = 0) :
    P202Specs.DeRhamRing.integralCochain M.presentation (cotangentValue M.presentation)
      ω.val.val (repChain w).val = (s : ℝ) *
        SmoothManifolds.IntegrationCochainData.simplexIntegral M.presentation
          (cotangentValue M.presentation) ω.val.val (p104Simplex M.presentation σ) := by
  obtain ⟨y,hy,hval⟩ := relative_lift U c ω hω
  rw [evaluate_rep w z hw ω (absoluteCycle U y) hy,
    reduce_cycle U y z σ.val s b a ha hz, absoluteCycle_apply]
  rw [hc, integral_generator] at hval
  change (show (ordinary ℝ ℝ (openPair U)).X (q : ℤ) →ₗ[ℝ] ℝ from y.val)
    ((proj U).f (q : ℤ) ((ordinaryInclusion M.presentation).f (q : ℤ)
      (generator M.presentation σ))) = _ at hval
  rw [inclusion_generator] at hval
  exact congrArg ((s : ℝ) * ·) hval

/-- A simplex whose faces lie in the open set gives a relative smooth cycle,
including in degree zero. -/
theorem simplex_relative (U : TopologicalSpace.Opens M) (σ : SmoothSimplex M.presentation q)
    (h : ∀ t : Convexity.StdSimplex ℝ (Fin (q+1)), (∃ i, t.weights i = 0) → simplexEquiv (TopCat.of M) q σ.val t ∈ U) :
    ∃ c : SmoothRelativeCycle M.presentation U (q : ℤ), c.chain = generator M.presentation σ := by
  let S := M.presentation
  cases q with
  | zero =>
    have hz : CategoryTheory.Limits.IsZero ((smoothOrdinaryComplex S).X (-1)) :=
      (smoothComplex S).isZero_extend_X (degreeEmbedding 0) (-1) (by
        intro k
        change (0 : ℤ) + k ≠ -1
        omega)
    refine ⟨⟨generator S σ,0,?_⟩,rfl⟩
    change _ = (smoothOrdinaryComplex S).d 0 (-1) _
    rw [hz.eq_of_tgt ((smoothOrdinaryComplex S).d 0 (-1)) 0, map_zero]
    rfl
  | succ k =>
    let τ (j : Fin (k+2)) : P202.DeRhamComparison.SupportedSmoothSimplex S U k :=
      ⟨⟨face j σ.val, isSmoothSimplex_face S σ.property j⟩, by
        rintro _ ⟨t,rfl⟩
        rw [P202.SingularChains.simplexEquiv_face]
        apply h
        refine ⟨j,?_⟩
        rw [P202.SingularChains.faceInclusion_weights,Finsupp.mapDomain_of_notMem_range _ _
          (by rintro ⟨i,hi⟩; exact j.succAbove_ne i hi)]⟩
    let e := openSmoothBasis S U k
    refine ⟨cycleOfSimplex S U σ (fun j => e.symm (τ j)) (fun j => ?_),rfl⟩
    exact (Top03.DeRham.smooth_basis S U k _).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply (τ j)))

open scoped _root_.Manifold Topology
open Convexity Set
variable {n : ℕ}
def Centered (x : M) (σ : Simplex (TopCat.of M) M.dim) (r : ℝ) : Prop :=
  ∀ t, let y := simplexEquiv (TopCat.of M) M.dim σ t
       y ∈ (extChartAt M.model x).source ∧
       ∀ i : Fin M.dim, extChartAt M.model x y i =
         extChartAt M.model x x i + r * (t.weights i.succ - ((M.dim : ℝ)+1)⁻¹)
theorem center_weights (t : StdSimplex ℝ (Fin (n+1)))
    (ht : ∀ i : Fin n, t.weights i.succ = ((n : ℝ)+1)⁻¹) :
    ∀ j, t.weights j = ((n : ℝ)+1)⁻¹ := by
  intro j
  cases j using Fin.cases with
  | succ i => exact ht i
  | zero =>
    have hs : ∑ j, t.weights j = 1 := by simp
    rw [Fin.sum_univ_succ] at hs
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] at hs
    have h : ((n : ℝ)+1) * ((n : ℝ)+1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linarith

theorem centered_hits {x : M} {σ : Simplex (TopCat.of M) M.dim} {r : ℝ}
    (hr : 0 < r) (hc : Centered x σ r) (t)
    (ht : simplexEquiv (TopCat.of M) M.dim σ t = x) :
    ∀ j, t.weights j = ((M.dim : ℝ)+1)⁻¹ := by
  apply center_weights
  intro i
  have he := (hc t).2 i
  rw [ht] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
    r * (t.weights i.succ - ((M.dim : ℝ)+1)⁻¹) = 0)).resolve_left hr.ne')

theorem avoiding_neighborhood [CompactSpace M] {x : M} {σ : Simplex (TopCat.of M) M.dim} {r : ℝ}
    (hr : 0 < r) (hc : Centered x σ r) (a : IC M M.dim)
    (ha : ∀ τ ∈ a.support, ∀ t, simplexEquiv (TopCat.of M) M.dim τ t ≠ x) :
    ∃ V ∈ 𝓝 x, IsClosed V ∧
      (∀ τ ∈ a.support, ∀ t, simplexEquiv (TopCat.of M) M.dim τ t ∉ V) ∧
      ∀ t : StdSimplex ℝ (Fin (M.dim+1)), (∃ i, t.weights i = 0) →
        simplexEquiv (TopCat.of M) M.dim σ t ∉ V := by
  let f := simplexEquiv (TopCat.of M) M.dim
  let B := ⋃ τ ∈ a.support, Set.range (f τ)
  have hB : IsCompact B := a.support.isCompact_biUnion
    (fun τ _ => isCompact_range (f τ).continuous)
  let D := {t : StdSimplex ℝ (Fin (M.dim+1)) | ∃ i, t.weights i = 0}
  have hD : IsClosed D := by
    rw [show D = ⋃ i, {t : StdSimplex ℝ (Fin (M.dim+1)) | t.weights i = 0} by ext; simp [D]]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_eq (StdSimplex.continuous_weights_apply ℝ i) continuous_const
  have hK := hB.union (hD.isCompact.image (f σ).continuous)
  have hx : x ∉ B ∪ f σ '' D := by
    rintro (h | ⟨t,⟨i,hi⟩,ht⟩)
    · obtain ⟨τ,hτ,t,ht⟩ := Set.mem_iUnion₂.mp h
      exact ha τ hτ t ht
    · rw [centered_hits hr hc t ht i] at hi
      exact (by positivity : 0 < ((M.dim : ℝ)+1)⁻¹).ne' hi
  obtain ⟨V,hV,hcl,hs⟩ := exists_mem_nhds_isClosed_subset (hK.isClosed.isOpen_compl.mem_nhds hx)
  exact ⟨V,hV,hcl,fun τ hτ t ht => hs ht (.inl (Set.mem_iUnion₂.mpr ⟨τ,hτ,t,rfl⟩)),
    fun t h ht => hs ht (.inr ⟨t,h,rfl⟩)⟩

open SmoothManifolds Atlas
theorem centered_smooth {x : M} {σ : Simplex (TopCat.of M) M.dim} {r : ℝ}
    (hc : Centered x σ r) : IsSmoothSimplex M.presentation M.dim σ := by
  let f := simplexEquiv (TopCat.of M) M.dim σ ∘ toBarycentric M.dim
  have hf : Continuous f := (simplexEquiv (TopCat.of M) M.dim σ).continuous.comp
    (continuous_toBarycentric M.dim)
  refine ⟨hf,?_⟩
  intro t d hd ht
  have hid : MapData.IsSmoothMap M.presentation M.presentation id :=
    manifoldContDiff_id _ _ M.presentation.smoothStructure.property.1
  have he : f t ∈ (chart M x).source := by
    have h := (hc (toBarycentric M.dim t)).1
    rw [extChartAt_source] at h
    exact h
  have hg := (hid (f t)).2 (chart M x) (M.compatible (chart_mem_atlas _ x)) d hd he ht
  have hp := LocalCoordinateExtension.precomp hg (hf.continuousAt (x := t)) rfl
  apply LocalCoordinateExtension.comp hp
  let A : ModelData.Euclidean M.dim → ModelData.Euclidean M.dim :=
    fun z i => extChartAt M.model x x i + r * (z i - ((M.dim : ℝ)+1)⁻¹)
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := by
    apply contDiff_pi.mpr
    intro i
    exact contDiff_const.add (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin M.dim => ℝ) i).sub contDiff_const))
  refine ⟨Set.univ,isOpen_univ,Set.mem_univ _,A,hA.contDiffOn,Filter.Eventually.of_forall ?_⟩
  intro u
  funext i
  exact ((hc (toBarycentric M.dim u)).2 i).symm.trans
    (congrFun (M.inclusion (chart M x (f u))) i)

open Geo0702.Euler.DiagonalSliceSimplexIntegral
open private smooth_pullback_zero_at from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalSliceSimplexIntegral

def closedTop (ω : smoothFormValue M.presentation M.dim) :
    (calculus M.presentation).closed M.dim := by
  refine ⟨ω, ?_⟩
  change exteriorDerivativeValue M.presentation M.dim ω = 0
  apply Subtype.ext
  funext p
  exact ExteriorAlgebraResults.fields_above_dimension (cotangentValue M.presentation)
    (M.dim+1) (Nat.lt_succ_self M.dim) (exteriorDerivativeValue M.presentation M.dim ω).val p

theorem restriction_zero (U : TopologicalSpace.Opens M) (ω : smoothFormValue M.presentation q)
    (hω : ∀ x ∈ U, ω.val x = 0) :
    (formsRestriction M.presentation U).f (q : ℤ) ω = 0 := by
  let h := P202.DeRhamComparison.openSubmanifold_inclusion_smooth M.presentation U
  change pullbackValue Subtype.val h q ω = 0
  apply Subtype.ext
  funext p
  exact smooth_pullback_zero_at h ω.val p (hω p.val p.property)

/-- Local integration on a fundamental class, independent of the representative. -/
theorem local_formula (h : Closed M) (o : Orientation M) (z : IC M M.dim)
    (hz : Fundamental o z) (w : SmoothRep M M.dim) (hw : Represents w z) (x : M) :
    ∃ (σ : SmoothSimplex M.presentation M.dim) (r : ℝ) (V : Set M),
      0 < r ∧ Centered x σ.val r ∧ V ∈ 𝓝 x ∧
      ∀ ω : smoothFormValue M.presentation M.dim, (∀ y ∉ V, ω.val y = 0) →
      P202Specs.DeRhamRing.integralCochain M.presentation (cotangentValue M.presentation)
        ω.val (repChain w).val = o.sign x (Geometry.basis x) *
          IntegrationCochainData.simplexIntegral M.presentation (cotangentValue M.presentation)
            ω.val (p104Simplex M.presentation σ) := by
  have : CompactSpace M := h.1
  obtain ⟨σ,r,s,b,a,hr,hs,hc,ha,he⟩ := hz.2 x
  let τ : SmoothSimplex M.presentation M.dim := ⟨σ,centered_smooth hc⟩
  obtain ⟨V,hV,hcl,hrem,hface⟩ := avoiding_neighborhood hr hc a ha
  let U : TopologicalSpace.Opens M := ⟨Vᶜ,hcl.isOpen_compl⟩
  obtain ⟨c,hc'⟩ := simplex_relative U τ hface
  refine ⟨τ,r,V,hr,hc,hV,?_⟩
  intro ω hω
  rw [← hs]
  exact localized_period U w z hw τ s b a hrem he c hc' (closedTop ω)
    (restriction_zero U ω hω)

end IndexGeometry.GEO12.DeRhamCompare.FundamentalIntegration
end

noncomputable section
open P202Specs.SmoothSingularComparison P202Specs.DeRhamComparison
open Specs.Geo0702.Euler.ExteriorCalculus
namespace IndexGeometry.GEO12.DeRhamCompare.FundamentalIntegration
variable {M : Manifold} {q : ℕ}
open scoped _root_.Manifold Topology
open SmoothManifolds Atlas Set
-- Change of variables and global assembly.
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open P202.MetricData BundleOperationsData FormPullbackData ExteriorData
open LocalIntegrationData IntegrationCochainData SimplexPullbackIntegral
open CornerData (simplexSet)
open SmoothSingularData (SingularSimplex)
open Geo0702.Euler.DiagonalSliceSimplexIntegral
open private integral_affine_simplex from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalSliceSimplexIntegral
section Affine
variable {n : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X] {S : SmoothManifold n a X}
set_option maxHeartbeats 3000000
/-- General model version of the affine substitution in DiagonalSliceSimplexIntegral.
The chart values themselves supply membership in the model. -/
theorem affine_period (c : ModelChart n a X)
    (hc : c ∈ S.smoothStructure.val) (β : smoothFormValue S n)
    (A : Euclidean n ≃ᵃ[ℝ] Euclidean n) (hA : 0 < LinearMap.det A.linear.toLinearMap)
    (σ : SingularSimplex S n)
    (hsource : ∀ x, σ.val x ∈ c.source)
    (hchart : ∀ x, (c (σ.val x)).val = A x.val)
    (hout : ∀ z ∉ A '' simplexSet n,
      coordinateCoefficient (tangentStructure S).fiberCoordinates c hc β.val z = 0) :
    simplexIntegral S (cotangentValue S) β.val σ =
      ∫ z, coordinateCoefficient (tangentStructure S).fiberCoordinates c hc β.val z := by
  rw [integral_affine_simplex A hA _ hout]
  unfold simplexIntegral
  simp only [← MeasureTheory.integral_indicator (simplex_isCompact n).measurableSet]
  congr 1
  funext z
  by_cases hz : z ∈ simplexSet n
  · let x : SmoothSingularData.Simplex n := ⟨z,hz⟩
    simp only [ambientPullbackCoefficient, hz, dite_true, Set.indicator_of_mem hz]
    rw [← coordinatePullback_top (C := cotangentValue S) β.val σ x,
      coordinatePullback_chart β.val σ x c hc (hsource x)]
    let L := A.linear.toContinuousLinearEquiv.toContinuousLinearMap
    have ha : HasFDerivAt A L z := by
      have he : (A : Euclidean n → Euclidean n) = fun w => L w + A 0 := by
        funext w
        change A w = A.linear w + A 0
        simpa only [vadd_eq_add, add_zero] using A.map_vadd (0 : Euclidean n) w
      rw [he]
      exact L.hasFDerivAt.add_const (A 0)
    rw [chartExpression_jacobian σ c x A ha.differentiableAt
      (Filter.Eventually.of_forall (fun y => (hchart y).symm)), ha.fderiv]
    let b := Pi.basisFun ℝ (Fin n)
    let K := (cotangentValue S).tangent.fiberCoordinates
    let E := K.equiv c hc (σ.val x) (hsource x)
    let F := (evaluate (TangentSpace S (σ.val x)) n (β.val (σ.val x))).compLinearMap E.symm.toLinearMap
    have hco : coordinateCoefficient (tangentStructure S).fiberCoordinates c hc β.val (A z) = F b := by
      rw [show A z = (c (σ.val x)).val from (hchart x).symm]
      unfold coordinateCoefficient extendModel modelCoefficient
      simp only [(c (σ.val x)).property, dite_true, Subtype.coe_eta,
        c.map_source (hsource x), c.left_inv (hsource x)]
      have hE : (tangentStructure S).fiberCoordinates.equiv c hc (σ.val x) (hsource x) = E :=
        SmoothManifolds.TangentBundle.chartCoordinates_unique
          ((tangentStructure S).fiberCoordinates.isCoordinates c hc (σ.val x) (hsource x))
          (K.isCoordinates c hc (σ.val x) (hsource x))
      unfold topCoefficient SmoothManifolds.CovectorData.coordinateVector
      rw [hE]
      change _ = (evaluate (TangentSpace S (σ.val x)) n (β.val (σ.val x)))
        (fun i => E.symm (b i))
      simp only [b, Pi.basisFun_apply]
    rw [hco]
    change (evaluate (TangentSpace S (σ.val x)) n (β.val (σ.val x)))
      (fun i => E.symm (A.linear (Pi.single i 1))) = _
    have hF : F (A.linear.toLinearMap ∘ b) =
      (evaluate (TangentSpace S (σ.val x)) n (β.val (σ.val x)))
        (fun i => E.symm (A.linear (Pi.single i 1))) := by
      change (evaluate (TangentSpace S (σ.val x)) n (β.val (σ.val x)))
        (fun i => E.symm (A.linear (b i))) = _
      simp only [b, Pi.basisFun_apply]
    rw [← hF]
    conv_lhs => rw [F.eq_smul_basis_det b]
    rw [smul_apply, b.det_comp, b.det_self, mul_one, smul_eq_mul, mul_comm]
  · simp [hz]
end Affine

def center (d : ℕ) : Euclidean d := fun _ => ((d : ℝ)+1)⁻¹

def dilation (x : M) {r : ℝ} (hr : 0 < r) : Euclidean M.dim ≃ᵃ[ℝ] Euclidean M.dim :=
  ((AffineEquiv.constVAdd ℝ _ (-center M.dim)).trans
    (LinearEquiv.smulOfUnit (M := Euclidean M.dim) (Units.mk0 r hr.ne')).toAffineEquiv).trans
      (AffineEquiv.constVAdd ℝ _ (extChartAt M.model x x))

theorem dilation_positive (x : M) {r : ℝ} (hr : 0 < r) :
    0 < LinearMap.det (dilation x hr).linear.toLinearMap := by
  change 0 < LinearMap.det (r • (LinearMap.id : Euclidean M.dim →ₗ[ℝ] Euclidean M.dim))
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  exact pow_pos hr _

theorem dilation_apply (x : M) {r : ℝ} (hr : 0 < r) (z : Euclidean M.dim) (i : Fin M.dim) :
    dilation x hr z i = extChartAt M.model x x i + r * (z i - ((M.dim : ℝ)+1)⁻¹) := by
  change _ + r * (-((M.dim : ℝ)+1)⁻¹ + z i) = _
  rw [add_comm (-_),← sub_eq_add_neg]

theorem center_interior (d : ℕ) : simplexSet d ∈ 𝓝 (center d) := by
  have hp : ∀ᶠ z : Euclidean d in 𝓝 (center d), ∀ i, 0 < z i :=
    Filter.eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (lt_mem_nhds (by change 0 < ((d : ℝ)+1)⁻¹; positivity))
  have hs : ∑ i, center d i < 1 := by
    simp only [center, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
    rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [hp, (continuous_finsetSum Finset.univ (fun i _ =>
    continuous_apply i)).continuousAt.eventually (gt_mem_nhds hs)] with z hz h
  exact ⟨fun i => (hz i).le, le_of_lt h⟩

theorem dilation_nhds (x : M) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y in 𝓝 x, (chart M x y).val ∈ dilation x hr '' simplexSet M.dim := by
  let A := dilation x hr
  have h : A (center M.dim) = extChartAt M.model x x := by
    funext i
    simp [A, dilation_apply,center]
  have hsymm : Continuous A.symm := A.symm.continuous_of_finiteDimensional
  have hc : ContinuousAt (fun y => (chart M x y).val) x :=
    continuous_subtype_val.continuousAt.comp ((chart M x).continuousAt (mem_chart_source _ _))
  have he : A.symm (chart M x x).val = center M.dim := by
    rw [← M.inclusion, ← show A (center M.dim) = M.model (chart M x x) from h, A.symm_apply_apply]
  have ht := hsymm.continuousAt.comp hc
  filter_upwards [ht.preimage_mem_nhds (show simplexSet M.dim ∈ 𝓝 (A.symm (chart M x x).val)
    by rw [he]; exact center_interior _)] with y hy
  exact ⟨_,hy,A.apply_symm_apply _⟩

open private regular_weighted from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ClosedFiberIntegration

open OrientationData (SignedCharts signValue)
open GlobalIntegrationData (IsIntegral)
open IndexGeometry.GEO12.Geometry (chartSign basis chartFrame)
open Specs.Geo0702.Euler.DeRhamBridge (calculus comparisonValue)
open P202Specs.SingularChains

theorem top_regular (ω : smoothFormValue M.presentation M.dim) :
    ExteriorDerivativeData.IsRegularField (cotangentValue M.presentation) ⊤ M.dim ω.val :=
  (Geo06.DifferentialForms.smooth_iff_regular _ _ _ _).mp
    (((canonicalCalculusValue M.presentation).val.mem_forms M.dim ω.val).mp ω.property)

def compactTop [CompactSpace M] (ω : smoothFormValue M.presentation M.dim) :
    CompactTopForm M.presentation :=
  ⟨ω.val, StokesResults.continuous_top_of_coefficients _ _
    (ExteriorDerivativeResults.regular_continuous _ _ ⊤ _ (top_regular ω)),
    isClosed_closure.isCompact⟩

def timesScalar (ω : smoothFormValue M.presentation M.dim) (f : M → ℝ)
    (hf : PartitionData.ScalarSmooth M.presentation.smoothStructure.val f) :
    smoothFormValue M.presentation M.dim := by
  refine ⟨fun x => f x • ω.val x,?_⟩
  apply ((canonicalCalculusValue M.presentation).val.mem_forms _ _).mpr
  apply (Geo06.DifferentialForms.smooth_iff_regular _ _ _ _).mpr
  exact regular_weighted (top_regular ω) hf

abbrev period (w : SmoothRep M M.dim) (ω : smoothFormValue M.presentation M.dim) :=
  P202Specs.DeRhamRing.integralCochain M.presentation (cotangentValue M.presentation)
    ω.val (repChain w).val

theorem period_sum (w : SmoothRep M M.dim) {ι : Type} (t : Finset ι)
    (f : ι → smoothFormValue M.presentation M.dim) (ω : smoothFormValue M.presentation M.dim)
    (h : ω.val = ∑ i ∈ t, (f i).val) :
    period w ω = ∑ i ∈ t, period w (f i) := by
  let S := M.presentation
  let z := HomologicalComplex.homologyMap (ordinaryInclusion S) (M.dim : ℤ)
    ((smoothOrdinaryComplex S).homologyπ (M.dim : ℤ) w)
  let ev := P202Specs.UniversalCoefficients.evaluation ℝ ℝ
    (ordinaryComplex ℝ ℝ (TopCat.of M)) (M.dim : ℤ)
  have he (u : smoothFormValue M.presentation M.dim) :
      period w u = ev (comparisonValue S M.dim (deRhamClassValue S M.dim (closedTop u))) z :=
    (P202.DeRhamRing.integrationClass_ordinaryEvaluation S (cotangentValue S) u.val _
      ((Geo0702.Euler.DeRhamBridge.integrationComparison S).2 M.dim (closedTop u)) w).symm
  have hs : closedTop ω = ∑ i ∈ t, closedTop (f i) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact h
  simp only [he,hs,map_sum,LinearMap.sum_apply]

theorem chartSign_self (o : Orientation M) (x : M) :
    chartSign o x x = o.sign x (basis x) := by
  have he : chartFrame x x = ⇑(basis x) := by
    funext i
    unfold chartFrame Geometry.extend
    have hi := isInvertible_mfderiv_extChartAt (I := M.model) (x := x) (y := x)
      (by rw [extChartAt_source]; exact mem_chart_source _ _)
    exact hi.inverse_apply_eq.mpr rfl
  unfold chartSign
  rw [he]
  have hmat : (Matrix.of fun i j => (basis x).repr (basis x j) i) = 1 := by
    ext i j
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [hmat]; simp

def Matches (o : Orientation M) (s : SignedCharts M.presentation) : Prop :=
  ∀ a y (hy : y ∈ (chart M a).source), chartSign o a y =
      signValue (s.sign (chart M a) (M.compatible (chart_mem_atlas _ a)) ⟨y,hy⟩)

theorem sign_nhds (o : Orientation M) (s : SignedCharts M.presentation)
    (hs : Matches o s) (x : M) :
    ∀ᶠ y in 𝓝 x, chartSign o x y = o.sign x (basis x) := by
  let c := chart M x
  have hx : x ∈ c.source := mem_chart_source _ _
  rw [← nhdsWithin_eq_nhds.mpr (c.open_source.mem_nhds hx)]
  apply (eventually_nhds_subtype_iff c.source ⟨x,hx⟩
    (fun y => chartSign o x y = o.sign x (basis x))).mp
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    (s.locallyConstant c (M.compatible (chart_mem_atlas _ x))) ⟨x,hx⟩] with y hy
  rw [hs x y y.property, ← chartSign_self o x, hs x x hx]
  exact congrArg signValue hy

abbrev coordsK (M : Manifold) := (tangentStructure M.presentation).fiberCoordinates

theorem unsigned_support (x : M) (ω : smoothFormValue M.presentation M.dim)
    (B : Set (Euclidean M.dim)) (hb : ∀ y ∈ ModelData.sectionSupport ω.val, (chart M x y).val ∈ B)
    (z : Euclidean M.dim) (hz : z ∉ B) :
    coordinateCoefficient (coordsK M) (chart M x) (M.compatible (chart_mem_atlas _ x))
      ω.val z = 0 := by
  let c := chart M x
  unfold coordinateCoefficient extendModel modelCoefficient
  split
  · rename_i hm
    split
    · rename_i ht
      let u : ModelData.ModelSpace M.dim M.kind := ⟨z,hm⟩
      have h0 : ω.val (c.symm u) = 0 := by
        by_contra hn
        have hv : (c (c.symm u)).val ∈ B := hb _ (subset_closure hn)
        rw [c.right_inv ht] at hv
        exact hz hv
      simp [topCoefficient,show ω.val ((chart M x).symm ⟨z,hm⟩) = 0 from h0]
    · rfl
  · rfl

theorem signed_integral (x : M) (ω : smoothFormValue M.presentation M.dim)
    (o : Orientation M) (s : SignedCharts M.presentation) (hs : Matches o s)
    (he : ∀ y ∈ ModelData.sectionSupport ω.val, chartSign o x y = o.sign x (basis x)) :
    coordinateIntegral s (coordsK M) (chart M x) (M.compatible (chart_mem_atlas _ x)) ω.val =
    o.sign x (basis x) * ∫ z, coordinateCoefficient (coordsK M) (chart M x)
      (M.compatible (chart_mem_atlas _ x)) ω.val z := by
  rw [← MeasureTheory.integral_const_mul]
  unfold coordinateIntegral
  congr 1
  funext z
  unfold signedCoordinateCoefficient coordinateCoefficient extendModel
    modelSignedCoefficient modelCoefficient
  split
  · rename_i hm
    split
    · rename_i ht
      let u : ModelData.ModelSpace M.dim M.kind := ⟨z,hm⟩
      by_cases h0 : ω.val ((chart M x).symm u) = 0
      · simp [topCoefficient,show ω.val ((chart M x).symm ⟨z,hm⟩) = 0 from h0]
      · exact congrArg (· * _) ((hs x _ ((chart M x).map_target ht)).symm.trans
          (he _ (subset_closure h0)))
    · exact (mul_zero _).symm
  · exact (mul_zero _).symm

theorem centered_period (x : M) {r : ℝ} (hr : 0 < r)
    (σ : SmoothSimplex M.presentation M.dim) (hc : Centered x σ.val r)
    (ω : smoothFormValue M.presentation M.dim)
    (hb : ∀ y ∈ ModelData.sectionSupport ω.val, (chart M x y).val ∈ dilation x hr '' simplexSet M.dim) :
    simplexIntegral M.presentation (cotangentValue M.presentation) ω.val
      (p104Simplex M.presentation σ) =
    ∫ z, coordinateCoefficient (coordsK M) (chart M x)
      (M.compatible (chart_mem_atlas _ x)) ω.val z := by
  refine affine_period (chart M x) _ ω _ (dilation_positive x hr) _ ?_ ?_
    (unsigned_support x ω _ hb)
  · intro t
    have h := (hc (toBarycentric M.dim t)).1
    rw [extChartAt_source] at h
    exact h
  · intro t
    funext i
    rw [dilation_apply, ← M.inclusion]
    exact (hc (toBarycentric M.dim t)).2 i

theorem local_agreement [CompactSpace M] (h : Closed M) (o : Orientation M)
    (z : IC M M.dim) (hz : Fundamental o z) (w : SmoothRep M M.dim) (hw : Represents w z)
    (O : OrientationData.Orientation M.presentation) (s : SignedCharts M.presentation)
    (hs : OrientationData.RepresentsSignedCharts O.val s) (hm : Matches o s)
    (I : CompactTopForm M.presentation → ℝ) (hI : IsIntegral O I) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ ω : smoothFormValue M.presentation M.dim, ModelData.sectionSupport ω.val ⊆ U →
        period w ω = I (compactTop ω) := by
  obtain ⟨σ,r,V,hr,hc,hV,hp⟩ := local_formula h o z hz w hw x
  have he : ∀ᶠ y in 𝓝 x, y ∈ V ∧ y ∈ (chart M x).source ∧
      (chart M x y).val ∈ dilation x hr '' simplexSet M.dim ∧
      chartSign o x y = o.sign x (basis x) :=
    Filter.Eventually.and hV (Filter.Eventually.and
      ((chart M x).open_source.mem_nhds (mem_chart_source _ _))
      ((dilation_nhds x hr).and (sign_nhds o s hm x)))
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp he
  refine ⟨U,ho,hx,?_⟩
  intro ω hω
  have hv : ∀ y ∉ V, ω.val y = 0 := by
    intro y hy
    by_contra hn
    exact hy (hU (hω (subset_closure hn))).1
  refine (hp ω hv).trans ?_
  rw [centered_period x hr σ hc ω (fun y hy => (hU (hω hy)).2.2.1)]
  exact (signed_integral x ω o s hm (fun y hy => (hU (hω hy)).2.2.2)).symm.trans
    (hI.2.2 s hs (coordsK M) (chart M x) (M.compatible (chart_mem_atlas _ x))
      (compactTop ω) (fun _ hy => (hU (hω hy)).2.1)).symm

theorem global_agreement [CompactSpace M] (w : SmoothRep M M.dim)
    (O : OrientationData.Orientation M.presentation)
    (I : CompactTopForm M.presentation → ℝ) (hI : IsIntegral O I)
    (hloc : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ ω : smoothFormValue M.presentation M.dim, ModelData.sectionSupport ω.val ⊆ U →
        period w ω = I (compactTop ω))
    (ω : smoothFormValue M.presentation M.dim) :
    period w ω = I (compactTop ω) := by
  choose U ho hx hu using hloc
  obtain ⟨ρ,hρ,hsub⟩ := exists_smooth_partition M.presentation U ho (fun x => ⟨x,hx x⟩)
  let f := fun i => timesScalar ω (ρ i) (hρ.1 i)
  obtain ⟨t,_,ht⟩ := StokesResults.finite_weight_decomposition ω.val
    (compactTop ω).compact_support ρ hρ.2.2.1 hρ.2.2.2
  rw [period_sum w t f ω ht, GlobalIntegrationResults.integral_finset_sum hI t
    (fun i => compactTop (f i)) (compactTop ω) ht]
  apply Finset.sum_congr rfl
  intro i _
  apply hu i
  apply Set.Subset.trans _ (hsub i)
  apply closure_mono
  intro p hp
  change ρ i p • ω.val p ≠ 0 at hp
  exact fun h => hp (by rw [show ρ i p = 0 from h, zero_smul])

theorem evaluation : Specs.IndexGeometry.GEO12.DeRhamCompare.FundamentalIntegration.evaluation := by
  intro M h o P z hz w hw a _ ω he
  have : CompactSpace M := h.1
  obtain ⟨O,s,hs,hm⟩ := Support.Integration.signedCharts M o
  obtain ⟨I,hI,_⟩ := GlobalIntegrationResults.exists_integral M.presentation O
  refine (global_agreement w O I hI (local_agreement h o z hz w hw O s hs hm I hI) ω).trans ?_
  refine Support.Integration.formComparison M o O s hs I hI (coordsK M) (compactTop ω)
    a P hm ?_
  intro y x hx
  have e : CovectorData.coordinateVector (coordsK M) (chart M y)
      (M.compatible (chart_mem_atlas _ y)) x hx =
      fun i => tangentEquiv M x (chartFrame y x i) :=
    funext fun i => by simpa only [CovectorData.coordinateVector,Pi.basisFun_apply] using
      Support.Integration.frameCoords (coordsK M) y x hx i
  unfold topCoefficient
  rw [e]
  exact (he x (chartFrame y x)).symm

end IndexGeometry.GEO12.DeRhamCompare.FundamentalIntegration
end
