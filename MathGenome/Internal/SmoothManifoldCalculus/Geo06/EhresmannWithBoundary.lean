import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EhresmannWithBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryHorizontalLifts
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryTangentFlow
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SubmersionCoordinateTransport
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothCutoffs
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.SectionExtension

/-! Local triviality of a proper submersion with boundary. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

namespace Geo06.EhresmannWithBoundary

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.MapClassData
  SmoothManifolds.BoundaryRegularLevelData SmoothManifolds.ProductData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData SmoothManifolds.VectorFieldData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.SectionExtensionData SmoothManifolds.PartitionData SmoothManifolds.FrameData
open Specs.Geo06.EhresmannWithBoundary
open Specs.Geo06.BoundaryHorizontalLifts (HorizontalMorphism IsBoundaryHorizontal)
open Specs.Geo06.BoundaryTangentFlow (IsTangentToBoundary)
open Specs.Geo06.BoundarySubmersionFibers (HasFiberSmoothnessTest)
open Specs.Geo06.VerticalBundle (VerticalTangentBundle FiberTangentIdentification)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.MaximalSmoothFlow (CurveFamily IsMaximalFamily flowDomain)
open Specs.Geo06.MaximalIntegralCurves (IsIntegralCurveOnValue)
open Specs.Geo06.SubmersionCoordinateTransport (coordinateCube CoordinateLifts FiberMapProperty)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Set Filter
open scoped Topology ContDiff

universe u
open private smooth_into_open from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SubmersionCoordinateTransport
open private productMapProperty_changeFactors from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts

private theorem smooth_comp
    {n m k : ℕ} {a b c : ModelKind} {M N P : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N} {U : SmoothManifold k c P}
    {f : M → N} {g : N → P} (hf : IsSmoothMap S T f) (hg : IsSmoothMap T U g) :
    IsSmoothMap S U (g ∘ f) :=
  fun p => SmoothManifolds.manifoldContDiffAt_comp T.smoothStructure.property.1.1
    (hf p) (hg (f p))

/-- A compact set of states admits the same two-sided restart interval. -/
private theorem uniform_restart
    {M : Type u} [TopologicalSpace M] {F : CurveFamily M}
    (hOpen : IsOpen (flowDomain F)) (hZero : ∀ q, 0 ∈ (F.interval q).carrier)
    (K : Set M) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ K,
      δ ∈ (F.interval q).carrier ∧ -δ ∈ (F.interval q).carrier := by
  obtain ⟨U, V, hU, _, h0U, hKV, hUV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) hK hOpen
      (by rintro ⟨t, q⟩ ⟨ht, _⟩
          simp only [mem_singleton_iff] at ht
          subst t
          exact hZero q)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU 0 (h0U (mem_singleton 0))
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hp : δ ∈ U := hsub (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ]
    dsimp [δ]
    linarith)
  have hn : -δ ∈ U := hsub (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
    dsimp [δ]
    linarith)
  exact ⟨δ, hδ, fun q hq => ⟨hUV (show (δ, q) ∈ U ×ˢ V from ⟨hp, hKV hq⟩),
    hUV (show (-δ, q) ∈ U ×ˢ V from ⟨hn, hKV hq⟩)⟩⟩

private theorem compact_support_complete
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {B : TangentBundleStructure S} (X : SmoothField B)
    (hX : IsTangentToBoundary X) (hK : IsCompact (sectionSupport X.val))
    (F : CurveFamily M) (hF : IsMaximalFamily X F) (p : M) :
    (F.interval p).carrier = univ := by
  classical
  have hOpen := (Geo06.BoundaryTangentFlow.domain_open_smooth S B X hX F hF).1
  have hLaw := Geo06.BoundaryTangentFlow.lifespan_flow_law S B X hX F hF
  by_cases hRange : ∀ t ∈ (F.interval p).carrier, F.curve p t ∈ sectionSupport X.val
  · obtain ⟨δ, hd, hδ⟩ := uniform_restart hOpen (fun q => (hF q).1) _ hK
    have hstep (t : ℝ) (ht : t ∈ (F.interval p).carrier) :
        t + δ ∈ (F.interval p).carrier ∧ t - δ ∈ (F.interval p).carrier := by
      obtain ⟨hp, hn⟩ := hδ (F.curve p t) (hRange t ht)
      rw [(hLaw p t ht).1] at hp hn
      change t + -δ ∈ (F.interval p).carrier at hn
      exact ⟨hp, by simpa only [sub_eq_add_neg] using hn⟩
    have hAbove : ¬ BddAbove (F.interval p).carrier := by
      intro hb
      obtain ⟨t, ht, hbt⟩ := exists_lt_of_lt_csSup (F.interval p).nonempty
        (show sSup (F.interval p).carrier - δ < sSup (F.interval p).carrier by linarith)
      have := le_csSup hb (hstep t ht).1
      linarith
    have hBelow : ¬ BddBelow (F.interval p).carrier := by
      intro hb
      obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt (F.interval p).nonempty
        (show sInf (F.interval p).carrier < sInf (F.interval p).carrier + δ by linarith)
      have := csInf_le hb (hstep t ht).2
      linarith
    exact (F.interval p).ordConnected.isPreconnected.eq_univ_of_unbounded hBelow hAbove
  · push Not at hRange
    obtain ⟨t, ht, hnot⟩ := hRange
    let q := F.curve p t
    have hz : X.val q = 0 := by
      by_contra h
      exact hnot (subset_closure h)
    have hconst : IsIntegralCurveOnValue X univ (fun _ => q) := by
      refine ⟨continuousOn_const, fun s _ e he hq => ⟨contDiffAt_const, ?_⟩⟩
      rw [hz, map_zero]
      exact hasDerivAt_const s _
    have hwhole := (hF q).2.2.2 D13Unified.OpenTimeInterval.whole
      (fun _ => q) (mem_univ _) rfl hconst
    have hall : (F.interval q).carrier = univ := eq_univ_of_forall fun t => hwhole.1 (mem_univ t)
    apply eq_univ_of_forall
    intro r
    have hr : r - t ∈ (F.interval q).carrier := by rw [hall]; exact mem_univ _
    rw [(hLaw p t ht).1] at hr
    change t + (r - t) ∈ (F.interval p).carrier at hr
    convert hr using 1
    ring

/-- The coordinate chain rule sends a lifted integral curve to a base integral curve. -/
private theorem integral_curve_map
    {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {VE : TangentBundleStructure S} {VB : TangentBundleStructure T}
    {X : SmoothField VE} {Y : SmoothField VB} (p : E → B) (hp : IsSmoothMap S T p)
    (hrel : ∀ q, differentialValue S T p hp q (X.val q) = Y.val (p q))
    {I : Set ℝ} (hI : IsOpen I) {γ : ℝ → E} (hγ : IsIntegralCurveOnValue X I γ) :
    IsIntegralCurveOnValue Y I (p ∘ γ) := by
  have hpcont : Continuous p := continuous_iff_continuousAt.mpr fun q => (hp q).1
  refine ⟨hpcont.comp_continuousOn hγ.1, ?_⟩
  intro t ht d hd hdt
  obtain ⟨e, he, het⟩ := S.smoothStructure.property.1.1 (γ t)
  obtain ⟨U, hU, hu, H, hH, hrep⟩ := (hp (γ t)).2 e he d hd het hdt
  have hct := hγ.1.continuousAt (hI.mem_nhds ht)
  have heq := hrep.comp_tendsto hct
  obtain ⟨hc, hv⟩ := hγ.2 t ht e he het
  have hHat := hH.contDiffAt (hU.mem_nhds hu)
  have hs := hHat.comp t hc
  have hdH := (hHat.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hv
  have hvel := Geo06.TangentDifferential.differential_jacobian S T p hp (γ t) _
    (Geo06.TangentDifferential.differential_spec S T p hp (γ t))
    e d he hd het hdt (VE.fiberCoordinates.equiv e he (γ t) het)
    (VB.fiberCoordinates.equiv d hd (p (γ t)) hdt)
    (VE.fiberCoordinates.isCoordinates e he (γ t) het)
    (VB.fiberCoordinates.isCoordinates d hd (p (γ t)) hdt)
    U H hU hu hH hrep (X.val (γ t))
  rw [hrel (γ t)] at hvel
  exact ⟨hs.congr_of_eventuallyEq heq.symm,
    hvel ▸ hdH.congr_of_eventuallyEq heq.symm⟩


private theorem tangent_of_boundary_range
    {m : ℕ} {a : ModelKind} {E : Type u} [TopologicalSpace E]
    {S : SmoothManifold m a E} {VE : TangentBundleStructure S} (X : SmoothField VE)
    {D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)}
    (hD : IsNaturalBoundaryStructure S D)
    (hX : ∀ q : intrinsicBoundary S,
      X.val q.val ∈ LinearMap.range (differentialValue D S Subtype.val hD.1 q)) :
    IsTangentToBoundary X := by
  intro q hq e he hqe
  cases m with
  | zero => trivial
  | succ m =>
    cases a with
    | euclidean => trivial
    | halfSpace =>
      let x : intrinsicBoundary S := ⟨q, hq⟩
      let L := differentialValue D S Subtype.val hD.1 x
      have h := SmoothManifolds.boundary_inclusion_image S D hD x e he hqe L
        (Geo06.TangentDifferential.differential_spec D S _ hD.1 x)
        (VE.fiberCoordinates.equiv e he q hqe)
        (VE.fiberCoordinates.isCoordinates e he q hqe)
      exact (h.2 (X.val q)).mp (hX x)

private theorem centered_chart
    {n : ℕ} {B : Type u} [TopologicalSpace B]
    (T : SmoothManifold n .euclidean B) (b : B) :
    ∃ c : ModelChart n .euclidean B, c ∈ T.smoothStructure.val ∧
      b ∈ c.source ∧ (c b).val = 0 := by
  obtain ⟨e, he, hb⟩ := T.smoothStructure.property.1.1 b
  let H := Homeomorph.subRight (e b).val
  let M := Geo06.ManifoldModels.euclideanModelHomeomorph n
  let c := e.transHomeomorph ((M.trans H).trans M.symm)
  have hForward : ContDiff ℝ (⊤ : ℕ∞) H := contDiff_id.sub contDiff_const
  have hBackward : ContDiff ℝ (⊤ : ℕ∞) H.symm := contDiff_id.add contDiff_const
  have hc : SmoothManifolds.SliceData.CompatibleChart T c :=
    SmoothManifolds.SliceStructures.compatibleChart_of_change T e he c H.toOpenPartialHomeomorph
      hForward.contDiffOn hBackward.contDiffOn (fun _ hy => hy) (fun _ _ => ⟨mem_univ _, rfl⟩)
  have hcm : c ∈ maximalExtension (⊤ : ℕ∞) T.smoothStructure.val := by
    intro d hd
    exact SmoothManifolds.contDiffCompatible_of_germs
      (fun p hp hd' => (hc d hd p hp hd').1)
      (fun p hd' hp => (hc d hd p hp hd').2)
  have heq := T.smoothStructure.property.2 _
    (SmoothManifolds.maximalExtension_isMaximal T.smoothStructure.property.1).1
    (SmoothManifolds.subset_maximalExtension T.smoothStructure.property.1)
  exact ⟨c, heq ▸ hcm, hb, by change (e b).val - (e b).val = 0; exact sub_self _⟩

private theorem cutoff_coordinate_fields
    {n : ℕ} {B : Type u} [TopologicalSpace B] {T : SmoothManifold n .euclidean B}
    {VB : TangentBundleStructure T} (RB : TangentRealization VB)
    {c : ModelChart n .euclidean B} (hc : c ∈ T.smoothStructure.val)
    {b : B} (hb : b ∈ c.source) (hcb : (c b).val = 0) :
    letI := RB.space.topology
    ∃ r : ℝ, 0 < r ∧
      (∀ x : ModelSpace n .euclidean, (∀ i, |x.val i| ≤ r) → x ∈ c.target) ∧
      ∃ X : Fin n → (q : B) → TangentSpace T q,
        (∀ i, SmoothSection RB.space.bundle (X i)) ∧
        (∀ i, IsCompact (sectionSupport (X i))) ∧
        (∀ i q (hq : q ∈ coordinateCube c r),
          VB.fiberCoordinates.equiv c hc q hq.1 (X i q) = Pi.single i 1) := by
  classical
  letI := RB.space.topology
  let e := Geo06.ManifoldModels.euclideanModelHomeomorph n
  have h0 : (0 : Euclidean n) ∈ e '' c.target := ⟨c b, c.map_source hb, hcb⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (e.isOpenMap _ c.open_target) 0 h0
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let K := e.symm '' Metric.closedBall (0 : Euclidean n) r
  have hK : IsCompact K := (isCompact_closedBall _ _).image e.symm.continuous
  have hKt : K ⊆ c.target := by
    rintro _ ⟨v, hv, rfl⟩
    have hball : v ∈ Metric.ball (0 : Euclidean n) ε := by
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hv) (by dsimp [r]; linarith)
    obtain ⟨x, hx, hxs⟩ := hsub hball
    rwa [← hxs, e.symm_apply_apply]
  have hKm (x : ModelSpace n .euclidean) (hx : ∀ i, |x.val i| ≤ r) : x ∈ K := by
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr.le]
    exact fun i => hx i
  let A := c.symm '' K
  have hA : IsCompact A := hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  have hAs : A ⊆ c.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact c.map_target (hKt hx)
  obtain ⟨χ, hχ, hχcompact⟩ :=
    Geo06.SmoothCutoffs.exists_compactly_supported_smooth_cutoff T A c.source hA c.open_source hAs
  obtain ⟨V, _, hAV, hχone⟩ := hχ.2.2.1
  let X (i : Fin n) (q : B) : TangentSpace T q :=
    if hq : q ∈ c.source then
      (VB.fiberCoordinates.equiv c hc q hq).symm (χ q • Pi.single i 1)
    else 0
  have hXsupp (i : Fin n) : sectionSupport (X i) ⊆ sectionSupport χ := by
    apply closure_minimal _ isClosed_closure
    intro q hq
    apply subset_closure
    intro hz
    apply hq
    by_cases hqs : q ∈ c.source
    · simp [X, hqs, show χ q = 0 from hz]
    · simp [X, hqs]
  have hCoords (i : Fin n) (q : B) (hq : q ∈ c.source) :
      VB.fiberCoordinates.equiv c hc q hq (X i q) = χ q • Pi.single i 1 := by
    simp only [X, dite_eq_left hq, LinearEquiv.apply_symm_apply]
  refine ⟨r, hr, fun x hx => hKt (hKm x hx), X, ?_, ?_, ?_⟩
  · intro i q
    by_cases hq : q ∈ c.source
    · let j : TangentIndex T := ⟨c, hc⟩
      apply SmoothManifolds.SectionExtension.smoothAt_of_coordinates RB.space.bundle j
        ((RB.baseSet j).symm ▸ hq)
      have hs : VectorSmoothAt T.smoothStructure.val (fun y => χ y • Pi.single i 1) q := by
        obtain ⟨hcont, hχext⟩ := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hχ.1 q)
        refine ⟨hcont.smul continuousAt_const, fun e he hqe => ?_⟩
        obtain ⟨O, hO, hqeO, G, hG, hRep⟩ := hχext e he hqe
        exact ⟨O, hO, hqeO, fun z => G z • Pi.single i 1, hG.smul contDiffOn_const,
          hRep.mono (fun y hy => by simp only [hy])⟩
      apply hs.congr
      filter_upwards [c.open_source.mem_nhds hq] with y hy
      exact ((RB.coordinates j y hy (X i y)).trans (hCoords i y hy)).symm
    · have hnot : q ∉ sectionSupport (X i) := fun h => hq (hχ.2.2.2 (hXsupp i h))
      apply SmoothManifolds.SectionExtension.section_smoothAt_congr RB.space.bundle
        (RB.space.bundle.zero_smooth q)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
      by_contra hne
      exact hy (subset_closure (Ne.symm hne))
  · intro i
    exact hχcompact.of_isClosed_subset isClosed_closure (hXsupp i)
  · intro i q hq
    have hqA : q ∈ A := ⟨c q, hKm (c q) (fun i => (hq.2 i).le), c.left_inv hq.1⟩
    rw [hCoords, hχone (hAV hqA), one_smul]

private theorem smoothField_of_section
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {TB : TangentBundleStructure S}
    (R : TangentRealization TB) :
    letI := R.space.topology
    ∀ (X : (p : M) → TangentSpace S p), SmoothSection R.space.bundle X →
      ∃ Y : SmoothField TB, Y.val = X := by
  letI := R.space.topology
  letI := TB.topology
  intro X hX
  exact ⟨⟨X, smooth_comp hX R.smooth_to_original⟩, rfl⟩

private theorem euclidean_local_trivialization
    {m n : ℕ} {a : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (S : SmoothManifold m a E) (T : SmoothManifold n .euclidean B)
    (p : E → B) (hp : IsSmoothMap S T p) (hT : intrinsicBoundary T = ∅)
    (hproper : IsProper p) (hsub : IsSubmersion S T p)
    (D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S))
    (hD : IsNaturalBoundaryStructure S D) (hsubD : IsSubmersion D T (fun x => p x.val))
    (b : B) (R : SmoothManifold (m - n) a (fiber p b))
    (hR : FiberMapProperty S p b R)
    (hface : intrinsicBoundary R = Subtype.val ⁻¹' intrinsicBoundary S) :
    HasLocalTrivialization S T p b R := by
  classical
  obtain ⟨V⟩ := Geo06.VerticalBundle.exists_verticalBundle S T p hT hp hsub
  obtain ⟨H, hH⟩ := Geo06.BoundaryHorizontalLifts.exists_boundary_horizontal
    S T p hT hp hsub D hD hsubD V
  letI := V.target.realization.space.topology
  letI := V.pullback.space.topology
  letI := V.source.realization.space.topology
  obtain ⟨c, hc, hb, hcb⟩ := centered_chart T b
  obtain ⟨r, hr, hTarget, X, hXs, hXc, hXcoord⟩ :=
    cutoff_coordinate_fields V.target.realization hc hb hcb
  have hfields (i : Fin n) : ∃ (Xi : SmoothField V.target.tangent)
      (Yi : SmoothField V.source.tangent) (Fi : CurveFamily E),
      Xi.val = X i ∧ IsMaximalFamily Yi Fi ∧
      (∀ q, (Fi.interval q).carrier = univ) ∧
      ∀ q, IsIntegralCurveOnValue Xi univ (p ∘ Fi.curve q) := by
    obtain ⟨Xi, hXi⟩ := smoothField_of_section V.target.realization (X i) (hXs i)
    let Y := fun x => H.linearMap x (X i (p x))
    obtain ⟨hYs, hproj, htangent, hsupp⟩ := Geo06.BoundaryHorizontalLifts.lift_smooth_field
      S T p hp V D hD H hH (X i) (hXs i)
    obtain ⟨Yi, hYi⟩ := smoothField_of_section V.source.realization Y hYs
    have hYiT : IsTangentToBoundary Yi := tangent_of_boundary_range Yi hD (by
      rw [hYi]
      exact htangent)
    have hYiK : IsCompact (sectionSupport Yi.val) := by
      rw [hYi]
      exact (hproper _ (hXc i)).of_isClosed_subset isClosed_closure hsupp
    obtain ⟨Fi, hFi⟩ :=
      Geo06.BoundaryTangentFlow.maximal_family_exists S V.source.tangent Yi hYiT
    have hComplete := compact_support_complete Yi hYiT hYiK Fi hFi
    refine ⟨Xi, Yi, Fi, hXi, hFi, hComplete, fun q => ?_⟩
    apply integral_curve_map p hp (X := Yi)
      (hrel := by rw [hYi, hXi]; exact hproj) isOpen_univ
    rw [← hComplete q]
    exact (hFi q).2.2.1
  choose baseField liftField F hBase hMax hComplete hProjects using hfields
  let L : CoordinateLifts p c hc r V.source.tangent V.target.tangent F := {
    baseField := baseField
    liftField := liftField
    compactSupport := fun i => hBase i ▸ hXc i
    coordinateField := fun i q hq => hBase i ▸ hXcoord i q hq
    maximal := hMax
    complete := hComplete
    projects := hProjects }
  have hsurj (x : E) : Function.Surjective (differentialValue S T p hp x) :=
    (Geo06.ManifoldMapClasses.smooth_tangent_invariants S T p hp x).2.2.mp (hsub x)
  obtain ⟨U₀, W₀, ⟨hU, hU₀⟩, ⟨hW, hW₀⟩, C, P, _, hP, Φ, hΦ, hcenter, _, _, hΦface⟩ :=
    Geo06.SubmersionCoordinateTransport.coordinate_transport S T p hp hsurj b R hR
      c hc hb hcb r hr hTarget V.source.tangent V.target.tangent F L
  refine ⟨coordinateCube c r, hU, ⟨hb, by simp [hcb, hr]⟩, hW, U₀, W₀,
    hU₀, hW₀, _, P, hP, Φ, hΦ, hcenter, hΦface ?_⟩
  intro z
  change (show fiber p b from z) ∈ intrinsicBoundary R ↔ z.val ∈ intrinsicBoundary S
  exact Set.ext_iff.mp hface (show fiber p b from z)


private theorem change_target_submersion
    {m n : ℕ} {a b c : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {T' : SmoothManifold n c B}
    (p : E → B) (hp : IsSmoothMap S T p) (hsub : IsSubmersion S T p)
    (hf : IsSmoothMap T T' id) (hg : IsSmoothMap T' T id) :
    IsSubmersion S T' p := by
  intro q
  have hsurj := (Geo06.ManifoldMapClasses.smooth_tangent_invariants S T p hp q).2.2.mp (hsub q)
  have hnew : IsSmoothMap S T' p := smooth_comp (g := id) hp hf
  apply (Geo06.ManifoldMapClasses.smooth_tangent_invariants S T' p hnew q).2.2.mpr
  obtain ⟨_, hchain⟩ := Geo06.TangentDifferential.differential_comp_eq S T T' p id hp hf q
  have hchain' : differentialValue S T' p hnew q =
      (differentialValue T T' id hf (p q)).comp (differentialValue S T p hp q) := hchain
  rw [hchain']
  change Function.Surjective
    ((differentialValue T T' id hf (p q)) ∘ (differentialValue S T p hp q))
  apply Function.Surjective.comp _ hsurj
  obtain ⟨_, hEq⟩ := Geo06.TangentDifferential.differential_comp_eq T' T T' id id hg hf (p q)
  obtain ⟨hi, hId⟩ := Geo06.TangentDifferential.differential_id_eq T' (p q)
  have hidentity : differentialValue T' T' id hi (p q) =
      (differentialValue T T' id hf (p q)).comp (differentialValue T' T id hg (p q)) := hEq
  rw [hId] at hidentity
  intro v
  exact ⟨differentialValue T' T id hg (p q) v, DFunLike.congr_fun hidentity.symm v⟩

private theorem smooth_open_inclusion
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {U : Set M} {hU : IsOpen U} {R : SmoothManifold n a U}
    (hR : R.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val U hU)) :
    IsSmoothMap R S Subtype.val := by
  obtain ⟨R', _, hR', hInc, _⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold S U hU
  intro x
  rw [hR, ← hR']
  exact hInc x

private theorem local_trivialization
    {m n : ℕ} {a k : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (S : SmoothManifold m a E) (T : SmoothManifold n k B)
    (p : E → B) (hp : IsSmoothMap S T p) (hT : intrinsicBoundary T = ∅)
    (hproper : IsProper p) (hsub : IsSubmersion S T p)
    (D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S))
    (hD : IsNaturalBoundaryStructure S D) (hsubD : IsSubmersion D T (fun x => p x.val))
    (b : B) (R : SmoothManifold (m - n) a (fiber p b))
    (hR : FiberMapProperty S p b R)
    (hface : intrinsicBoundary R = Subtype.val ⁻¹' intrinsicBoundary S) :
    HasLocalTrivialization S T p b R := by
  obtain ⟨T', hTT', hT'T⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_boundaryless_euclidean_smoothManifold T hT
  have hT' := Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean T'
  have hsub' := change_target_submersion p hp hsub hTT' hT'T
  have hsubD' := change_target_submersion (fun x : intrinsicBoundary S => p x.val)
    (smooth_comp hD.1 hp) hsubD hTT' hT'T
  obtain ⟨U, hU, hb, hW, U', W₀, hU', hW₀, l, P, hP, Φ, hpΦ, hcenter, hfaceΦ⟩ :=
    euclidean_local_trivialization S T' p (smooth_comp (g := id) hp hTT') hT' hproper hsub'
      D hD hsubD' b R hR hface
  obtain ⟨U₀, _, hU₀, hinc, _⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold T U hU
  have hinc' : IsSmoothMap U' T' Subtype.val := smooth_open_inclusion hU'
  have hi : IsSmoothMap U₀ U' id :=
    smooth_into_open hU' id (smooth_comp (g := id) hinc hTT')
  have hi' : IsSmoothMap U' U₀ id :=
    smooth_into_open hU₀ id (smooth_comp (g := id) hinc' hT'T)
  have hId : IsSmoothMap R R id :=
    SmoothManifolds.manifoldContDiff_id _ _ R.smoothStructure.property.1
  exact ⟨U, hU, hb, hW, U₀, W₀, hU₀, hW₀, l, P,
    productMapProperty_changeFactors hi hi' hId hId hP, Φ, hpΦ, hcenter, hfaceΦ⟩

private theorem smooth_const
    {m n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (p : N) :
    IsSmoothMap S T (fun _ => p) :=
  fun _x => ⟨continuousAt_const, fun _e _ d _ _ _ =>
    ⟨univ, isOpen_univ, mem_univ _, fun _ => (d p).val, contDiffOn_const, EventuallyEq.rfl⟩⟩

/-- A trivialization restricts to a diffeomorphism of its center fiber with
any other fiber over the same trivializing neighborhood. -/
private theorem nearby_fibers_diffeomorphic
    {m n : ℕ} {a k : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n k B} {p : E → B}
    {R : (b : B) → SmoothManifold (m - n) a (fiber p b)}
    (hR : ∀ b, HasFiberSmoothnessTest.{u,u,u} S p b (R b))
    (hj : ∀ b, IsSmoothMap (R b) S Subtype.val)
    (b : B) (h : HasLocalTrivialization S T p b (R b)) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∀ c ∈ U,
      Nonempty (Diffeomorph (R b).smoothStructure.val (R c).smoothStructure.val) := by
  obtain ⟨U, hU, hb, hW, U₀, W₀, _, hW₀, l, P, hP, Φ, hΦ, _, _⟩ := h
  refine ⟨U, hU, hb, fun c hc => ?_⟩
  let y : U := ⟨c, hc⟩
  let embed : fiber p c → p ⁻¹' U := fun z => ⟨z.val, by
    change p z.val ∈ U
    rw [z.property]
    exact hc⟩
  have hWinc : IsSmoothMap W₀ S Subtype.val := smooth_open_inclusion hW₀
  have hEmbed : IsSmoothMap (R c) W₀ embed := smooth_into_open hW₀ embed (hj c)
  have hx (z : fiber p c) : (Φ.toEquiv.symm (embed z)).1 = y := by
    apply Subtype.ext
    have he := hΦ (Φ.toEquiv.symm (embed z))
    rw [Equiv.apply_symm_apply] at he
    exact he.symm.trans z.property
  let d : fiber p b ≃ fiber p c := {
    toFun := fun z => ⟨(Φ.toEquiv (y, z)).val, hΦ (y, z)⟩
    invFun := fun z => (Φ.toEquiv.symm (embed z)).2
    left_inv := fun z => by
      have he : embed ⟨(Φ.toEquiv (y, z)).val, hΦ (y, z)⟩ = Φ.toEquiv (y, z) := rfl
      simp [he]
    right_inv := fun z => by
      have he : Φ.toEquiv.symm (embed z) = (y, (Φ.toEquiv.symm (embed z)).2) :=
        Prod.ext (hx z) rfl
      have hval := congrArg (fun w => (Φ.toEquiv w).val) he
      rw [Equiv.apply_symm_apply] at hval
      exact Subtype.ext hval.symm }
  have hpair : IsSmoothMap (R b) P (fun z => (y, z)) :=
    (hP.2.2 (R b) _).mpr ⟨smooth_const (R b) U₀ y,
      SmoothManifolds.manifoldContDiff_id _ _ (R b).smoothStructure.property.1⟩
  have hForward := smooth_comp (f := fun z : fiber p b => (y, z))
    (g := Φ.toEquiv) hpair Φ.contDiff_toFun
  have hBackward := smooth_comp (f := embed) (g := Φ.toEquiv.symm)
    hEmbed Φ.contDiff_invFun
  refine ⟨⟨d, (hR c (R b) d).mpr ?_, ?_⟩⟩
  · exact smooth_comp (f := Φ.toEquiv ∘ fun z => (y, z)) (g := Subtype.val) hForward hWinc
  · exact smooth_comp (f := Φ.toEquiv.symm ∘ embed) (g := Prod.snd) hBackward hP.2.1

private theorem diffeomorphic_on_connected_component
    {B : Type u} [TopologicalSpace B] {E : Type u} [TopologicalSpace E]
    {p : E → B} {m : ℕ} {a : ModelKind}
    (R : (b : B) → SmoothManifold m a (fiber p b))
    (hlocal : ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∀ c ∈ U,
      Nonempty (Diffeomorph (R b).smoothStructure.val (R c).smoothStructure.val))
    (b c : B) (hc : c ∈ connectedComponent b) :
    Nonempty (Diffeomorph (R b).smoothStructure.val (R c).smoothStructure.val) := by
  let C : Set B := {x | Nonempty (Diffeomorph (R b).smoothStructure.val (R x).smoothStructure.val)}
  have htrans {x y z : B}
      (hxy : Nonempty (Diffeomorph (R x).smoothStructure.val (R y).smoothStructure.val))
      (hyz : Nonempty (Diffeomorph (R y).smoothStructure.val (R z).smoothStructure.val)) :
      Nonempty (Diffeomorph (R x).smoothStructure.val (R z).smoothStructure.val) := by
    obtain ⟨f⟩ := hxy
    obtain ⟨g⟩ := hyz
    exact ⟨⟨f.toEquiv.trans g.toEquiv,
      smooth_comp (f := f.toEquiv) (g := g.toEquiv) f.contDiff_toFun g.contDiff_toFun,
      smooth_comp (f := g.toEquiv.symm) (g := f.toEquiv.symm) g.contDiff_invFun f.contDiff_invFun⟩⟩
  have hOpen : IsOpen C := isOpen_iff_mem_nhds.mpr fun x hx => by
    obtain ⟨U, hU, hUx, h⟩ := hlocal x
    exact mem_of_superset (hU.mem_nhds hUx) (fun y hy => htrans hx (h y hy))
  have hClosed : IsClosed C := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => by
    obtain ⟨U, hU, hUx, h⟩ := hlocal x
    apply mem_of_superset (hU.mem_nhds hUx)
    intro y hy hyC
    obtain ⟨f⟩ := h y hy
    exact hx (htrans hyC ⟨⟨f.toEquiv.symm, f.contDiff_invFun, f.contDiff_toFun⟩⟩))
  obtain ⟨U, _, hb, h⟩ := hlocal b
  exact (show IsClopen C from ⟨hClosed, hOpen⟩).connectedComponent_subset (h b hb) hc

theorem ehresmann_with_boundary : ehresmann_with_boundaryType.{u} := by
  classical
  intro m n a k E B _ _ S T p hp hT _hsurj hproper hsub hboundary
  obtain ⟨D, hD⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists S
  have hsubD := hboundary D hD
  obtain ⟨V⟩ := Geo06.VerticalBundle.exists_verticalBundle S T p hT hp hsub
  have hFibers (b : B) := (Geo06.BoundarySubmersionFibers.boundary_fibers.{u,u}
    S T p hT hp hsub D hD hsubD V b).2.2.2
  choose R hEmbed hface hzero htest hIdent using hFibers
  have hLocal (b : B) : HasLocalTrivialization S T p b (R b) := by
    apply local_trivialization S T p hp hT hproper hsub D hD hsubD b (R b) _ (hface b)
    refine ⟨⟨(hEmbed b).1, fun z => ?_⟩, fun Q f hf => (htest b Q f).mpr hf⟩
    exact (Geo06.ManifoldMapClasses.smooth_tangent_invariants (R b) S Subtype.val
      (hEmbed b).1 z).2.1.mp ((hEmbed b).2.2.1 z)
  refine ⟨V, R, fun b => ?_, hLocal, ?_⟩
  · exact ⟨hproper {b} isCompact_singleton, hEmbed b, hface b, hIdent b, htest b⟩
  · exact diffeomorphic_on_connected_component R (fun b =>
      nearby_fibers_diffeomorphic htest (fun c => (hEmbed c).1) b (hLocal b))

end Geo06.EhresmannWithBoundary
