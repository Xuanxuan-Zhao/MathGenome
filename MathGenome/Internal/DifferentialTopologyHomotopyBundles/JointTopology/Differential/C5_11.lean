import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DOpenImmerse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_7
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Whitney
open SmoothManifolds DoubleData BundleDefs
  FrameData BundleMetricData Filter Set Topology FiniteRegularityData
open scoped RealInnerProductSpace ContDiff
universe u
set_option maxHeartbeats 1600000

variable {m n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]

private lemma pairing {E : M → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean n) E)]
    {S : Manifold m a M} (D : BundleData.SmoothVectorBundle S n M E)
    (g : SmoothFiberMetric D) {p q : ∀ x, E x}
    (hp : IsSmoothSection D p) (hq : IsSmoothSection D q) (x : M) :
    VectorSmoothAt S.smoothStructure.val (fun y => g.form y (p y) (q y)) x := by
  obtain ⟨i,hi⟩ := D.covers x
  let b := fun y (j : Fin n) => (D.trivialization i).symm y (Pi.single j 1)
  let v := fun (s : ∀ y, E y) y => (D.trivialization i ⟨y,s y⟩).2
  have exp (s : ∀ y, E y) (y) (hy : y ∈ D.baseSet i) :
      ∑ j, v s y j • b y j = s y := by
    let e := D.fiberCoordinates i y hy
    change ∑ j, e (s y) j • e.symm (Pi.single j 1) = s y
    simp_rw [← map_smul, ← map_sum]
    rw [show ∑ j, e (s y) j • (Pi.single j 1 : Euclidean n) = e (s y) from
      by simpa using (Pi.basisFun ℝ (Fin n)).sum_repr (e (s y)), e.symm_apply_apply]
  have coeff (s : ∀ y, E y) (hs : IsSmoothSection D s) (j : Fin n) :
      VectorSmoothAt S.smoothStructure.val (fun y => v s y j) x :=
    (show VectorSmoothAt S.smoothStructure.val (v s) x from hs i x hi).postcomp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff
  have h : VectorSmoothAt S.smoothStructure.val
      (fun y => ∑ j, ∑ k, v p y j * (v q y k * g.form y (b y j) (b y k))) x := by
    apply VectorSmoothAt.sum
    intro j
    apply VectorSmoothAt.sum
    intro k
    exact ((coeff p hp j).prod (((coeff q hq k).prod (g.smooth i j k x hi)).postcomp
      (contDiff_fst.mul contDiff_snd))).postcomp (contDiff_fst.mul contDiff_snd)
  apply h.congr
  filter_upwards [(show IsOpen (D.baseSet i) from D.trivialization_baseSet i ▸ (D.trivialization i).open_baseSet).mem_nhds hi] with y hy
  conv_rhs => rw [← exp p y hy, ← exp q y hy]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma dualSection {r : ℕ} {E : M → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {S : Manifold m a M} (Q : BundleData.SmoothVectorBundle S r M E)
    {T : Manifold n .euclidean (Euclidean n)}
    (ht : BoundaryInverseData.euclideanChart _ ∈ T.smoothStructure.val)
    (p : ∀ x, E x) (hp : IsSmoothSection Q p) (hn : ∀ x, p x ≠ 0)
    (P : ∀ x, Euclidean n →ₗ[ℝ] E x)
    (hs : ∀ v, IsSmoothSection Q (fun x => P x v)) (ho : ∀ x, Function.Surjective (P x)) :
    ∃ α : M → EuclideanSpace ℝ (Fin n), IsSmooth S T (fun x => WithLp.ofLp (α x)) ∧
      (∀ x, α x ≠ 0) ∧ ∀ x v, P x v = 0 → ⟪WithLp.toLp 2 v, α x⟫ = 0 := by
  obtain ⟨g⟩ := BundleMetrics.exists_smoothFiberMetric Q
  let l : M → Euclidean n →ₗ[ℝ] ℝ := fun x => (g.form x (p x)).comp (P x)
  let b := Pi.basisFun ℝ (Fin n)
  let α := fun x => WithLp.toLp 2 (fun j => l x (b j))
  have rep (x) (v : Euclidean n) : ⟪WithLp.toLp 2 v, α x⟫ = l x v := by
    conv_rhs => rw [← b.sum_repr v]
    simp [PiLp.inner_apply,α,b,mul_comm]
  refine ⟨α,?_,?_,?_⟩
  · intro x
    have hv : VectorSmoothAt S.smoothStructure.val (fun y => WithLp.ofLp (α y)) x := by
      apply VectorSmoothAt.pi
      intro j
      exact pairing Q g hp (hs (b j)) x
    obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      T.smoothStructure.property.1 _ x).mpr
    exact ⟨hv.1,c,hc,_,ht,hx,mem_univ _,hv.2 c hc hx⟩
  · intro x hx
    obtain ⟨v,hv⟩ := ho x (p x)
    have h := rep x v
    rw [hx,inner_zero_right] at h
    change 0 = g.form x (p x) (P x v) at h
    rw [hv] at h
    exact (g.positive x _ (hn x)).ne h
  · intro x v hv
    rw [rep]
    change g.form x (p x) (P x v) = 0
    rw [hv,map_zero]

private lemma quotientMap {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (L : V →ₗ[ℝ] W) (d : W ≃ₗ[ℝ] Euclidean n) :
    ∃ P : Euclidean n →ₗ[ℝ] (W ⧸ LinearMap.range L),
      (∀ v, P v = (LinearMap.range L).mkQ (d.symm v)) ∧
      Function.Surjective P ∧ ∀ w, P (d (L w)) = 0 := by
  refine ⟨(LinearMap.range L).mkQ.comp d.symm.toLinearMap,fun _ => rfl,
    (LinearMap.range L).mkQ_surjective.comp d.symm.surjective,fun w => ?_⟩
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩

open SectionData TangentData DifferentialData
open private spanning smooth FrameFamily from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSectionGeneral

/-- The metric dual of the normal section pulls back through the quotient
to a conormal covector. Take its Euclidean dual in the Cartesian frame. -/
private lemma conormal {X : Type} [TopologicalSpace X] {S : Manifold m a X}
    {T : Manifold (m+m) .euclidean (Euclidean (m+m))}
    (ht : BoundaryInverseData.euclideanChart _ ∈ T.smoothStructure.val)
    {f : X → Euclidean (m+m)} (hf : IsSmooth S T f)
    (B : NormalBundle S T f) (p : NormalSection B) (hp : ∀ x, p.val x ≠ 0) :
    ∃ α : X → EuclideanSpace ℝ (Fin (m+m)), IsSmooth S T (fun x => WithLp.ofLp (α x)) ∧
    (∀ x, α x ≠ 0) ∧
    ∀ x (L : TangentData.TangentSpace S x →ₗ[ℝ] TangentData.TangentSpace T (f x)),
      IsDifferential S T f x L →
      ∀ D : TangentData.TangentSpace T (f x) ≃ₗ[ℝ] Euclidean (m+m),
      IsChartCoordinates T (f x) (BoundaryInverseData.euclideanChart _) D →
      ∀ w, ⟪WithLp.toLp 2 (D (L w)), α x⟫ = 0 := by
  let e : BundleOperationsData.TangentIndex T := ⟨_,ht⟩
  have he : e.val.source = univ := rfl
  let := (normal B).topology
  let Q := (normal B).bundle
  obtain ⟨A,hA⟩ := spanning B e he
  let d := fun x => B.ambientTangent.fiberCoordinates.equiv e.val e.property (f x) (mem_univ _)
  choose P eq sur kill using fun x : X => quotientMap (V := TangentData.TangentSpace S x)
    (W := TangentData.TangentSpace T (f x)) (n := m+m) (B.differential x) (d x)
  have sp (v) : IsSmoothSection Q (fun x => P x v) := by
    rw [show (fun x => P x v) = project B e he v from funext fun x => eq x v]
    exact smooth Q _ A hA v
  obtain ⟨α,ha,hn,ho⟩ := dualSection Q ht p.val p.property hp P sp sur
  refine ⟨α,ha,hn,?_⟩
  intro x L hL D hD w
  have hd : D = d x := TangentBundle.chartCoordinates_unique hD
    (B.ambientTangent.fiberCoordinates.isCoordinates _ ht _ (mem_univ _))
  rw [hd,(differential_exists S T f hf x).unique hL (B.isDifferential x)]
  exact ho x _ (kill x w)

open private chart_interior_of_boundary_empty from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

private def RegularChart (c : ModelChart m a M) (x : M) (f : M → Euclidean n) :=
  ∃ G : Euclidean m → Euclidean n, (∀ᶠ z in 𝓝 (c x).val, ContDiffAt ℝ ∞ G z) ∧
    (fun y => G (c y).val) =ᶠ[𝓝 x] f ∧ Function.Injective (fderiv ℝ G (c x).val)

private lemma readChart {S : Manifold m a M} {T : Manifold n .euclidean (Euclidean n)}
    {f : M → Euclidean n} (hf : IsSmoothImmersion S T f)
    {d} (hd : d ∈ T.smoothStructure.val) (hs : d.source = univ) (hv : ∀ z, (d z).val = z)
    {c} (hc : c ∈ S.smoothStructure.val) {x} (hx : x ∈ c.source) :
    RegularChart c x f := by
  have hdx : f x ∈ d.source := hs.symm ▸ mem_univ _
  obtain ⟨U,ho,hu,G,hG,he⟩ := (hf.1 x).2 c hc d hd hx hdx
  have hi := (MapClasses.chart_invariants S T f
    (manifoldContDiff_of_le ⊤ 1 _ _ f (by simp) hf.1) x c d hc hd hx hdx).2.1.mp (hf.2 x)
  have h := hG.contDiffAt (ho.mem_nhds hu)
  change Function.Injective (coordinateDerivative c (fun y => (d (f y)).val) x) at hi
  rw [FiniteRegularity.coordinateDerivative_eq c _ x hx _
    ⟨G,(h.differentiableAt (by simp)).hasFDerivAt,he⟩] at hi
  exact ⟨G,(ho.eventually_mem hu).mono fun z hz => hG.contDiffAt (ho.mem_nhds hz),he.trans (Eventually.of_forall fun y => hv (f y)),hi⟩

private lemma writeCharts {S : Manifold m a M} {T : Manifold n .euclidean (Euclidean n)}
    (ht : BoundaryInverseData.euclideanChart n ∈ T.smoothStructure.val)
    {f : M → Euclidean n}
    (h : ∀ x, ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧ RegularChart c x f) :
    IsSmoothImmersion S T f := by
  have hs : IsSmooth S T f := by
    intro x
    obtain ⟨c,hc,hx,G,hG,he,_⟩ := h x
    have ct : ContinuousAt (fun y => (c y).val) x :=
      continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
    obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hG
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      T.smoothStructure.property.1 f x).mpr
    exact ⟨(hG.self_of_nhds.continuousAt.comp (f := fun y => (c y).val) ct).congr he,c,hc,_,ht,hx,mem_univ _,U,ho,hu,G,
      fun z hz => (show ContDiffAt ℝ ∞ G z from hU hz).contDiffWithinAt,he⟩
  refine ⟨hs,fun x => ?_⟩
  obtain ⟨c,hc,hx,G,hG,he,hi⟩ := h x
  apply (MapClasses.chart_invariants S T f (manifoldContDiff_of_le ⊤ 1 _ _ f (by simp) hs)
    x c _ hc ht hx (mem_univ _)).2.1.mpr
  change Function.Injective (coordinateDerivative c f x)
  rw [FiniteRegularity.coordinateDerivative_eq c f x hx _
    ⟨G,(hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt,he⟩]
  exact hi

theorem circleNoImmersion_conditional : Contracts.circleNoImmersionType := by
  intro a S hb T ht f hf
  let L : Euclidean 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf.1 x).1
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (L.continuous.comp cf).continuousOn
  obtain ⟨c,hc,hcx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨G,hG,he,hi⟩ := readChart hf ht rfl (fun _ => rfl) hc hcx
  let C := InteriorInverse.ambientChart c
  have hxC : x ∈ C.source := ⟨hcx,chart_interior_of_boundary_empty S hb hc hcx⟩
  have hm : IsLocalMax (L ∘ G) (C x) := by
    change ∀ᶠ z in 𝓝 (C x), L (G z) ≤ L (G (C x))
    rw [← C.map_nhds_eq hxC, eventually_map]
    filter_upwards [he] with y hy
    change L (G (c y).val) ≤ L (G (c x).val)
    rw [hy,show G (c x).val = f x from he.self_of_nhds]
    exact hx (mem_univ y)
  have h0 := hm.fderiv_eq_zero
  rw [(L.hasFDerivAt.comp (C x) (hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).fderiv] at h0
  have bad : (1 : Euclidean 1) = 0 := by
    apply hi
    rw [map_zero]
    funext i
    have ei : i = 0 := Subsingleton.elim _ _
    subst i
    exact DFunLike.congr_fun h0 1
  exact one_ne_zero bad

private def HasImm (S : Manifold m a M) (n : ℕ) :=
  ∃ f : M → Euclidean n, ∀ x, ∀ c ∈ S.smoothStructure.val, x ∈ c.source → RegularChart c x f

private lemma transportClosed (S : Manifold m a M) [ConnectedSpace M] [CompactSpace M]
    (hb : IsBoundaryless S) {N : Type} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] (e : M ≃ₜ N)
    (H : ∀ [ConnectedSpace N] [CompactSpace N] (R : Manifold m a N),
      IsBoundaryless R → HasImm R n) : HasImm S n := by
  let := e.surjective.connectedSpace e.continuous
  let := e.compactSpace
  have hA := transportAtlas_isContDiffAtlas ⊤ _ e S.smoothStructure.property.1
  let R : Manifold m a N := ⟨⟨inferInstance,inferInstance,_,hA.1⟩,_,maximalExtension_isMaximal hA⟩
  let d := fun c : ModelChart m a M => e.symm.toOpenPartialHomeomorph.trans c
  have hd (c) (hc : c ∈ S.smoothStructure.val) : d c ∈ R.smoothStructure.val :=
    subset_maximalExtension hA ⟨c,hc,rfl⟩
  have br : IsBoundaryless R := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (e.symm y)
    have h := (intrinsicBoundary_iff_chart R _ (hd c hc) y
      ((mem_transportedChart_source e c y).mpr hx)).mp hy
    have he : e.symm y ∈ JointTopology.boundary S :=
      (intrinsicBoundary_iff_chart S _ hc _ hx).mpr h
    rw [hb] at he
    exact he
  obtain ⟨f,hf⟩ := H R br
  refine ⟨f ∘ e,fun x c hc hx => ?_⟩
  have hdx : e x ∈ (d c).source := (mem_transportedChart_source e c _).mpr (by simpa)
  obtain ⟨G,hG,he,hi⟩ := hf (e x) _ (hd c hc) hdx
  have eq (y) : d c (e y) = c y := congrArg c (e.symm_apply_apply y)
  rw [eq] at hG hi
  refine ⟨G,hG,?_,hi⟩
  filter_upwards [(e.continuous.tendsto x).eventually he] with y hy
  change G (d c (e y)).val = _ at hy
  rwa [eq] at hy

private lemma glue (S : Manifold m a M) (hb : IsBoundaryless S)
    (H : ∀ (U : Set M) [ConnectedSpace U] (R : Manifold m a U),
      IsBoundaryless R → HasImm R n) : HasImm S n := by
  classical
  let := TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  have piece (U : Set M) (h : ∃ x, U = connectedComponent x) :
      ∃ f : M → Euclidean n, ∀ x ∈ U, ∀ c ∈ S.smoothStructure.val, x ∈ c.source →
        RegularChart c x f := by
    have ho : IsOpen U := by obtain ⟨x,rfl⟩ := h; exact isOpen_connectedComponent
    have hco : IsConnected U := by obtain ⟨x,rfl⟩ := h; exact isConnected_connectedComponent
    let := isConnected_iff_connectedSpace.mp hco
    obtain ⟨R,_,hr,_⟩ := exists_openSubset_smoothManifold S U ho
    let d := fun c : ModelChart m a M => c.subtypeRestr (s := ⟨U,ho⟩) (inferInstance : Nonempty U)
    have hd (c) (hc : c ∈ S.smoothStructure.val) : d c ∈ R.smoothStructure.val := by
      rw [hr]
      exact subset_maximalExtension (openSubsetAtlas_isContDiffAtlas _ _
        S.smoothStructure.property.1 U ho) ⟨inferInstance,c,hc,rfl⟩
    have mem (c : ModelChart m a M) (x : U) (hx : x.val ∈ c.source) : x ∈ (d c).source := by
      simpa only [d,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hx
    have br : IsBoundaryless R := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 y.val
      have he : y.val ∈ JointTopology.boundary S :=
        (intrinsicBoundary_iff_chart S c hc _ hx).mpr
          ((intrinsicBoundary_iff_chart R _ (hd c hc) y (mem c y hx)).mp hy)
      rw [hb] at he
      exact he
    obtain ⟨g,hg⟩ := H U R br
    refine ⟨fun y => if h : y ∈ U then g ⟨y,h⟩ else 0,fun x hx c hc hcx => ?_⟩
    let p : U := ⟨x,hx⟩
    obtain ⟨G,hG,he,hi⟩ := hg p _ (hd c hc) (mem c p hcx)
    refine ⟨G,hG,?_,hi⟩
    rw [← show map (Subtype.val : U → M) (𝓝 p) = 𝓝 x from
      ho.isOpenMap_subtype_val.map_nhds_eq continuous_subtype_val.continuousAt]
    apply eventually_map.mpr
    filter_upwards [he] with y hy
    simpa only [dite_eq_left y.property] using (show G (c y.val).val = g y from hy)
  choose f hf using piece
  refine ⟨fun x => f (connectedComponent x) ⟨x,rfl⟩ x,fun x c hc hx => ?_⟩
  obtain ⟨G,hG,he,hi⟩ := hf _ ⟨x,rfl⟩ x mem_connectedComponent c hc hx
  refine ⟨G,hG,he.trans ?_,hi⟩
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))] with y hy
  exact congrArg (fun U : {U : Set M // ∃ z, U = connectedComponent z} => f U.val U.property y)
    (show (⟨connectedComponent x, x,rfl⟩ : {U : Set M // ∃ z, U = connectedComponent z}) = ⟨connectedComponent y,y,rfl⟩ from Subtype.ext (connectedComponent_eq hy))

/-- A weak embedding supplies a small copy of a compact component.
Only its underlying homeomorphism is needed for atlas transport. -/
private lemma assemble (hopen : Contracts.openImmerseType.{u})
    (closed : ∀ {m : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
      [ConnectedSpace X] [CompactSpace X] (S : Manifold m a X),
      IsBoundaryless S → 2 ≤ m → HasImm S (m+m-1)) :
    Contracts.strongWhitneyImmersionType.{u} := by
  intro m a M _ S hb hm
  obtain ⟨T,ht⟩ := BoundaryInverse.smoothManifold_of_globalChart
    (BoundaryInverseData.euclideanChart (2*m-1)) rfl
  have h : HasImm S (2*m-1) := by
    apply glue S hb
    intro U _ R hr
    by_cases h : IsCompact (univ : Set U)
    · let := isCompact_univ_iff.mp h
      obtain ⟨_,_,g,he,_⟩ := WeakWhitney.existsProperEmbedding R
      obtain ⟨e,_⟩ := he.2.2.2
      rw [two_mul]
      exact transportClosed R hr e fun Q hq => closed Q hq hm
    obtain ⟨A,ha,f,hf⟩ := hopen R hr hm h
    exact ⟨f,fun _ _ hc _hx => readChart hf ha rfl (fun _ => rfl) hc _hx⟩
  obtain ⟨f,hf⟩ := h
  refine ⟨T,ht,f,writeCharts ht fun x => ?_⟩
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  exact ⟨c,hc,hx,hf x c hc hx⟩

open private initial orientChart removeAll from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_6
open private fromPlanes planeExpr toPi plane from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalBalance

/-- Run the balance and cancellation steps of 5.6 directly in the
ordinary Cartesian target used by compression. -/
private lemma compactCase {X : Type} [TopologicalSpace X] [ConnectedSpace X] [CompactSpace X]
    (S : Manifold m a X) (hb : IsBoundaryless S) (hm : 2 ≤ m) : HasImm S (m+m-1) := by
  have hc : IsClosedManifold S := ⟨inferInstance,hb⟩
  obtain ⟨T,ht⟩ := BoundaryInverse.smoothManifold_of_globalChart
    (BoundaryInverseData.euclideanChart (m+m)) rfl
  obtain ⟨U,hu⟩ := BoundaryInverse.smoothManifold_of_globalChart
    (BoundaryInverseData.euclideanChart (m+m-1)) rfl
  let e : BundleOperationsData.TangentIndex T := ⟨_,ht⟩
  have he : e.val.source = univ := rfl
  obtain ⟨R,⟨j,hj,hs,hv⟩,g,hi,htg,hd⟩ := initial hm hc
  have ig : IsSmoothImmersion S T g := by
    apply writeCharts ht
    intro x
    obtain ⟨c,hc',hx⟩ := S.smoothStructure.property.1.1 x
    exact ⟨c,hc',hx,readChart hi hj hs hv hc' hx⟩
  have tr : ∀ x y, DoublePair g x y → TransverseDouble S T g x y := by
    obtain ⟨B⟩ := SubbundleResults.immersion S T g ig
    have planeAt (x : X) (c) (hc' : c ∈ S.smoothStructure.val) (hx : x ∈ c.source) :
        plane B e he x =
          (LinearMap.range (coordinateDerivative c g x).toLinearMap).map
            (toPi m).symm.toLinearEquiv.toLinearMap := by
      obtain ⟨G,hG,eq,_⟩ := readChart ig ht rfl (fun _ => rfl) hc' hx
      rw [FiniteRegularity.coordinateDerivative_eq c g x hx _
        ⟨G,(hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt,eq⟩]
      exact planeExpr e he B ig.1 hc' (R := G) ⟨hx,hG,eq⟩
    intro x y h
    obtain ⟨c,hc',hx⟩ := S.smoothStructure.property.1.1 x
    obtain ⟨d,hd',hy⟩ := S.smoothStructure.property.1.1 y
    apply fromPlanes e he B ig.1 h
    rw [planeAt x c hc' hx,planeAt y d hd' hy]
    exact Submodule.isCompl_map (toPi m).symm.toLinearEquiv (hd x y h c hc' hx d hd' hy)
  obtain ⟨o⟩ := orientChart e he
  obtain ⟨f,_,hf,tf,df,B,p,_,hz⟩ := NormalIndex.balance S T g hm hc ig htg tr e he o
  obtain ⟨q,hq⟩ := removeAll hm hc B o p hz
  obtain ⟨α,ha,hn,ho⟩ := conormal ht hf.1 B q hq
  obtain ⟨k,hk⟩ := compression hm S T ht f hf tf df α ha hn ho U hu
  exact ⟨k,fun _ _ h h' => readChart hk hu rfl (fun _ => rfl) h h'⟩

theorem strongWhitneyImmersion_conditional (hopen : Contracts.openImmerseType.{u}) :
    Contracts.strongWhitneyImmersionType.{u} :=
  assemble hopen (fun S => compactCase S)

end JointTopology.Whitney

section
universe manual_level0
theorem _root_.«JointTopology».«Whitney».«strongWhitneyImmersion» : _root_.«JointTopology».«Contracts».«strongWhitneyImmersionType».{manual_level0} :=
  @_root_.«JointTopology».«Whitney».«strongWhitneyImmersion_conditional».{manual_level0} (@_root_.«JointTopology».«Contracts».«openImmerse».{manual_level0})
end

theorem _root_.«JointTopology».«Whitney».«circleNoImmersion» : _root_.«JointTopology».«Contracts».«circleNoImmersionType» :=
  @_root_.«JointTopology».«Whitney».«circleNoImmersion_conditional»
