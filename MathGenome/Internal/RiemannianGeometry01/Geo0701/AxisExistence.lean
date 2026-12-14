import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.AxisExistence
import MathGenome.Internal.RiemannianGeometry01.Geo0701.UniversalDeck
import MathGenome.Internal.RiemannianGeometry01.Geo0701.DeckGeometry
import MathGenome.Internal.RiemannianGeometry01.Geo0701.D0314
import MathGenome.Internal.RiemannianGeometry01.Geo0701.DeckLoopLift
import MathGenome.Internal.RiemannianGeometry01.Geo0701.HadamardConnectors
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteLocalIsometry

set_option autoImplicit false

namespace Geo0701.AxisExistence

open SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.MaximalFlowData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.HopfRinowData P202.NonpositiveJacobiData
open P202Specs.Topology P202.Topology
open P202.Geometry.CompleteLocalIsometry
open Geo0701.Specs.UniversalDeck (Total projection distinguished)
open Geo0701.FreeLoops.Specs (Loop nontrivial)
open Set unitInterval

universe u

/-- The loop class for a nonidentity deck map has a lift from the distinguished
point to its image under that map. -/
private theorem based_loop_for_deck
    {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (b : M) (A : DeckGroup (projection b)) :
    ∃ (α : Loop M) (J : C(I, Total b)),
      (∀ t : I, projection b (J t) = α.2 t) ∧
      J 0 = (distinguished b).val ∧ J 1 = A.val (distinguished b).val := by
  let : LocallyPathConnectedSpace M :=
    SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  have hs := P202.Geometry.BonnetMyers.manifold_semilocallySimplyConnected S
  obtain ⟨Φ, _, hΦ⟩ := UniversalDeck.deckEquivalence S b
  obtain ⟨a, ha⟩ := loopClass_surjective (Φ.symm A)
  have hA : Φ (loopClass a) = A := (congrArg Φ ha).trans (Φ.apply_symm_apply A)
  obtain ⟨hcont, hstart, hend, hproj⟩ :=
    SubgroupCoverConstruction.prefixLift M hs b b ⊥ a
  refine ⟨⟨b, a⟩, ⟨SubgroupCover.prefixClasses ⊥ a, hcont⟩, hproj, hstart, ?_⟩
  rw [← hA]
  exact hend.trans (hΦ a).symm

/-- The tangent map of a local isometry is surjective on phases over
each point in a fiber. -/
private theorem lift_phase
    {n : ℕ} {E M : Type u} [TopologicalSpace E] [TopologicalSpace M]
    {T : SmoothManifold n .euclidean E} {S : SmoothManifold n .euclidean M}
    {h : RiemannianMetric T} {g : RiemannianMetric S}
    {p : E → M} (hi : IsLocalIsometry h g p) (y : E) (z : Phase S)
    (hy : p y = z.1) :
    ∃ v : TangentSpace T y,
      (⟨p y, SmoothManifolds.differential T S p hi.1.1 y v⟩ : Phase S) = z := by
  rcases z with ⟨x, w⟩
  change p y = x at hy
  subst x
  let e := SmoothManifolds.Tensors.localDiffeomorphismDifferential T S p hi.1 y
  refine ⟨e.symm w, congrArg (fun v => (⟨p y, v⟩ : Phase S)) ?_⟩
  change e (e.symm w) = w
  exact e.apply_symm_apply w

/-- Lifting the parametrized closed geodesic through the chosen initial point
gives a unit geodesic whose shift by one period is the chosen deck map. -/
private theorem lift_closed_geodesic
    {n : ℕ} {E M : Type u} [TopologicalSpace E] [TopologicalSpace M]
    {T : SmoothManifold n .euclidean E} {S : SmoothManifold n .euclidean M}
    (h : RiemannianMetric T) (g : RiemannianMetric S)
    (D : Connection (tangentBundle T)) (C : Connection (tangentBundle S))
    (hD : IsLeviCivita h D) (hC : IsLeviCivita g C)
    {p : E → M} (hp : IsCoveringMap p) (hi : IsLocalIsometry h g p)
    (hpair : ∀ x v w, pairing h x v w = pairing g (p x)
      (SmoothManifolds.differential T S p hi.1.1 x v)
      (SmoothManifolds.differential T S p hi.1.1 x w))
    (F : CurveFamily (Phase T)) (hF : IsMaximalFamily T D F)
    (hcomplete : GeodesicallyComplete T D)
    (A : DeckGroup p) {L : ℝ} {q : ℝ → Phase S} {β : Loop M}
    (hq : Geo0701.Specs.ClosedGeodesics.isUnitClosedGeodesic g C L q)
    (hβ : ∀ t : I, β.2 t = (q (L * (t : ℝ))).1)
    (y : E) (K : C(I, E)) (hK : ∀ t : I, p (K t) = β.2 t)
    (hK₀ : K 0 = y) (hK₁ : K 1 = A.val y) :
    ∃ r : ℝ → Phase T, IsGeodesicOn T D univ r ∧
      (∀ t : ℝ, tangentNorm h (r t).1 (r t).2 = 1) ∧
      ∀ t : ℝ, A.val ((r t).1) = (r (t + L)).1 := by
  have hy : p y = (q 0).1 := by
    rw [← hK₀, hK, hβ]
    simp
  obtain ⟨v, hv⟩ := lift_phase hi y (q 0) hy
  let w : Phase T := ⟨y, v⟩
  let r : ℝ → Phase T := F.curve w
  have hfull (z : Phase T) : (F.interval z).carrier = univ :=
    hcomplete z _ _ (hF z)
  have hr : IsGeodesicOn T D univ r := by
    rw [← hfull w]
    exact (hF w).2.2.1
  have hproj (t : ℝ) : mapPhase h g p hi r t = q t :=
    project_family_agrees h g p hi D C hD hC F hF hfull w
      D13Unified.OpenTimeInterval.whole q (mem_univ 0) hq.1.2.1 hv (mem_univ t)
  have hpos (t : ℝ) : p (r t).1 = (q t).1 := congrArg Sigma.fst (hproj t)
  have hspeed (t : ℝ) : tangentNorm h (r t).1 (r t).2 = 1 := by
    calc
      tangentNorm h (r t).1 (r t).2 =
          tangentNorm g (mapPhase h g p hi r t).1 (mapPhase h g p hi r t).2 := by
            unfold tangentNorm mapPhase
            exact congrArg Real.sqrt (hpair _ _ _)
      _ = 1 := (congrArg (fun z : Phase S => tangentNorm g z.1 z.2) (hproj t)).trans (hq.2 t)
  have hcont : Continuous (fun t => (r t).1) :=
    (completeFamilyPosition D F hF hfull w).continuous
  have hstart : (r 0).1 = y := congrArg Sigma.fst (hF w).2.1
  have hlift : (fun t : I => (r (L * (t : ℝ))).1) = K := by
    refine hp.eq_of_comp_eq
      (hcont.comp (continuous_const.mul continuous_subtype_val)) K.continuous ?_ (0 : I) ?_
    · funext t
      exact (hpos _).trans ((hK t).trans (hβ t)).symm
    · change (r (L * 0)).1 = K 0
      rwa [mul_zero, hK₀]
  have hend : (r L).1 = A.val y := by
    have hEnd := congrFun hlift (1 : I)
    change (r (L * 1)).1 = K 1 at hEnd
    rwa [mul_one, hK₁] at hEnd
  have hshift : (fun t : ℝ => A.val (r t).1) = fun t => (r (t + L)).1 := by
    refine hp.eq_of_comp_eq (A.val.continuous.comp hcont)
      (hcont.comp (continuous_id.add continuous_const)) ?_ (0 : ℝ) ?_
    · funext s
      exact ((congrFun A.property (r s).1).trans (hpos s)).trans
        ((congrArg Sigma.fst (hq.1.2.2.1 s)).symm.trans (hpos (s + L)).symm)
    · rw [hstart, zero_add, hend]
  exact ⟨r, hr, hspeed, congrFun hshift⟩

theorem exists_positive_axis : Specs.Geo0701.AxisExistence.exists_positive_axisType.{u} := by
  intro n M _ _ _ hn S g C hC R hR hneg b
  obtain ⟨hcover, hsc⟩ := UniversalDeck.universalCover S b
  let : SimplyConnectedSpace (Total b) := hsc
  obtain ⟨T, hAtlas, _, hp, h, hi, hpair, hcomplete, hIso,
    D, hD, hgeoComplete, Q, hQ, hnegQ, F, hF⟩ :=
    DeckGeometry.liftedGeometry hn S g C hC R hR hneg (projection b) hcover
  refine ⟨hcover, hsc, T, hAtlas, hp, h, hi, hpair, hcomplete, D, hD,
    hgeoComplete, Q, hQ, hnegQ, F, hF, ?_⟩
  intro A hA
  have hp' := covering_to_library hcover
  obtain ⟨α, J, hJ, hJ₀, hJ₁⟩ := based_loop_for_deck S b A
  have hα : nontrivial α :=
    DeckLoopLift.nontrivial_of_lift_endpoints_ne hp' J hJ (by
      rw [hJ₀, hJ₁]
      exact fun he => hA (UniversalDeck.deckFree S b A _ he.symm))
  obtain ⟨C', L, q, β, hC', hq, _, hβ, hclass, _⟩ :=
    D0314.exists_minimizing_closed_geodesic hn g α hα
  obtain ⟨y, K, hK, hK₀, hK₁⟩ :=
    DeckLoopLift.exists_lift_to_deck_of_freelyHomotopic hp' A hclass J hJ hJ₀ hJ₁
  obtain ⟨r, hr, hspeed, hshift⟩ :=
    lift_closed_geodesic h g D C' hD hC' hp' hi hpair F hF hgeoComplete
      A hq hβ y K hK hK₀ hK₁
  have hnonpos : NonpositiveSectionalCurvature h Q :=
    fun x v w hv => (hnegQ x v w hv).le
  exact ⟨r, hIso A,
    HadamardConnectors.unit_geodesic_is_line T h D hD Q hQ hnonpos hcomplete r hr hspeed,
    L, hq.1.1, hshift⟩

end Geo0701.AxisExistence
