import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.MaximalIntegralCurves
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleStructure
import MathGenome.Internal.ODEDynamics.D13Unified.Ch03.LocalExistenceUniqueness
import MathGenome.Internal.ODEDynamics.D13Unified.Ch03.DerivativeCriterion
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Batteries.Tactic.OpenPrivate

namespace Geo06.MaximalIntegralCurves

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.MapData SmoothManifolds.BoundaryData SmoothManifolds.TangentBundleData
  SmoothManifolds.VectorFieldData
open Specs.Geo06.MaximalIntegralCurves
open Set Filter TopologicalSpace
open scoped Topology ContDiff

universe u

abbrev IsIntegralCurveOn : IsIntegralCurveOnType.{u} := @IsIntegralCurveOnValue
abbrev IsMaximalThrough : IsMaximalThroughType.{u} := @IsMaximalThroughValue

open private mem_modelFace_iff_not_mem_interior from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleStructure

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {B : TangentBundleStructure S} {X : SmoothField B}

/-- Agreement on an open time set preserves the intrinsic equation. -/
theorem integral_congr {I : Set ℝ} (hI : IsOpen I) {γ η : ℝ → M}
    (hγ : IsIntegralCurveOn X I γ) (heq : EqOn η γ I) :
    IsIntegralCurveOn X I η := by
  refine ⟨hγ.1.congr heq, ?_⟩
  intro t ht e he hη
  have hev : η =ᶠ[𝓝 t] γ := mem_of_superset (hI.mem_nhds ht) (fun s hs => heq hs)
  have hγt : γ t ∈ e.source := by rwa [← heq ht]
  have h := hγ.2 t ht e he hγt
  have hc := hev.fun_comp (fun q => (e q).val)
  refine ⟨h.1.congr_of_eventuallyEq hc, ?_⟩
  have hv := congrArg
    (fun q => TangentBundleStructure.chartFiber B e he ⟨q, X.val q⟩) (heq ht)
  rw [TangentBundleStructure.chartFiber_eq S B e he _ hη,
    TangentBundleStructure.chartFiber_eq S B e he _ hγt] at hv
  exact hv.symm ▸ h.2.congr_of_eventuallyEq hc

theorem integral_mono {I J : Set ℝ} {γ : ℝ → M}
    (hγ : IsIntegralCurveOn X I γ) (hJI : J ⊆ I) : IsIntegralCurveOn X J γ :=
  ⟨hγ.1.mono hJI, fun t ht => hγ.2 t (hJI ht)⟩

/-- A solution written in one chart satisfies the intrinsic equation in every
chart it meets. The transition differentiates by the intrinsic fiber map. -/
theorem integral_of_chart {I : Set ℝ} (hI : IsOpen I) {γ : ℝ → M}
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (hc : ContinuousOn γ I) (hr : MapsTo γ I e.source)
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => (e (γ t)).val) I)
    (hd : ∀ t (ht : t ∈ I), HasDerivAt (fun s => (e (γ s)).val)
      (B.fiberCoordinates.equiv e he (γ t) (hr ht) (X.val (γ t))) t) :
    IsIntegralCurveOn X I γ := by
  refine ⟨hc, ?_⟩
  intro t ht d hdm hdt
  have hp := hr ht
  obtain ⟨F, ⟨U, hU, hpU, hF⟩, hrep⟩ :=
    TangentDerivations.exists_chartChangeExtension S (γ t) e d he hdm hp hdt
  have heq := hrep.comp_tendsto (hc.continuousAt (hI.mem_nhds ht))
  have hFt := hF.contDiffAt (hU.mem_nhds hpU)
  have hsF := hFt.comp t (hs.contDiffAt (hI.mem_nhds ht))
  have hdF := (hFt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have hvel := TangentBundleStructure.transition_jacobian S B.fiberCoordinates e d he hdm
    (γ t) hp hdt U F hU hpU hF hrep (X.val (γ t))
  exact ⟨hsF.congr_of_eventuallyEq heq.symm,
    hvel ▸ hdF.congr_of_eventuallyEq heq.symm⟩

/-- The smooth bundle section gives an ambient representative of the actual
coefficient germ, even when the chart is modeled on a half-space. -/
theorem coefficient_extension (X : SmoothField B) (e : ModelChart n a M)
    (he : e ∈ S.smoothStructure.val) (p : M) (hp : p ∈ e.source) :
    LocalCoordinateExtension (⊤ : ℕ∞) (fun q => (e q).val)
      (fun q => TangentBundleStructure.chartFiber B e he ⟨q, X.val q⟩) p := by
  have h := TangentBundleStructure.chartFiber_smoothAt S B S
    (fun q => ⟨q, X.val q⟩) p e he hp (X.smooth p)
  exact h.2 e he hp

private noncomputable def coordinateODE (U : Set (Euclidean n)) (hU : IsOpen U)
    (F : Euclidean n → Euclidean n) (hc : ContinuousOn F U) :
    D13Unified.AutonomousODE (Euclidean n) where
  domain := U
  isOpen_domain := hU
  field := fun z => F z.val
  continuous_field := hc.domRestrict

private theorem coordinateODE_eval {U : Set (Euclidean n)} {hU : IsOpen U}
    {F : Euclidean n → Euclidean n} {hc : ContinuousOn F U}
    (t : ℝ) (z : Euclidean n) (hz : z ∈ U) :
    (coordinateODE U hU F hc).toODE.eval t z = F z := by
  rw [D13Unified.ODE.eval_of_mem (coordinateODE U hU F hc).toODE
    (show (t, z) ∈ (coordinateODE U hU F hc).toODE.domain from hz)]
  rfl

private theorem coordinateODE_lipschitz {U : Set (Euclidean n)} (hU : IsOpen U)
    {F : Euclidean n → Euclidean n} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) :
    (coordinateODE U hU F hF.continuousOn).toODE.LocallyLipschitzInState := by
  apply D13Unified.AutonomousODE.locallyLipschitzInState_of_contDiffOn
  refine (hF.of_le (by simp)).congr ?_
  intro z hz
  exact coordinateODE_eval (hU := hU) (hc := hF.continuousOn) 0 z hz

/-- Smoothness in time follows by iterating the equation for the derivative. -/
private theorem smooth_of_autonomous {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Euclidean n)} {F : Euclidean n → Euclidean n}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) {x : ℝ → Euclidean n}
    (hx : ContinuousOn x I) (hrange : MapsTo x I U)
    (hd : ∀ t ∈ I, HasDerivAt x (F (x t)) t) :
    ContDiffOn ℝ (⊤ : ℕ∞) x I := by
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr hx
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by simp]
    apply (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr
    refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((hF.of_le (by simp)).comp ih hrange).congr (fun t ht => (hd t ht).deriv)

/-- Around an interior point the coefficient germ can be restricted to an
ambient open set that lies entirely in the chart image. -/
private theorem interior_coefficients (X : SmoothField B)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) (p : M) (hp : p ∈ e.source)
    (hint : (e p).val ∈ interior (modelSet n a)) :
    ∃ (U : Set (Euclidean n)) (F : Euclidean n → Euclidean n) (hmodel : U ⊆ modelSet n a),
      IsOpen U ∧ (e p).val ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U ∧
      ∀ z (hz : z ∈ U), let w : ModelSpace n a := ⟨z, hmodel hz⟩
        w ∈ e.target ∧
        F z = TangentBundleStructure.chartFiber B e he
          ⟨e.symm w, X.val (e.symm w)⟩ := by
  obtain ⟨W, hW, hpW, F, hF, hEq⟩ := coefficient_extension X e he p hp
  obtain ⟨V, hVEq, hV, hpV⟩ := eventually_nhds_iff.mp hEq
  let T := e.target ∩ e.symm ⁻¹' V
  have hT : IsOpen T := e.symm.isOpen_inter_preimage hV
  obtain ⟨O, hO, hOT⟩ := isOpen_induced_iff.mp hT
  have hpO : (e p).val ∈ O := by
    change e p ∈ Subtype.val ⁻¹' O
    rw [hOT]
    exact ⟨e.map_source hp, by simpa only [mem_preimage, e.left_inv hp] using hpV⟩
  let U := (W ∩ O) ∩ interior (modelSet n a)
  refine ⟨U, F, fun _ hz => interior_subset hz.2, (hW.inter hO).inter isOpen_interior,
    ⟨⟨hpW, hpO⟩, hint⟩, hF.mono (fun _ hz => hz.1.1), ?_⟩
  intro z hz w
  have hw : w ∈ T := by
    rw [← hOT]
    exact hz.1.2
  refine ⟨hw.1, ?_⟩
  have h := hVEq (e.symm w) hw.2
  change F (e (e.symm w)).val = _ at h
  rwa [e.right_inv hw.1] at h

/-- A solution exists on an open interval about time zero through every point
of a manifold whose intrinsic boundary is empty. -/
theorem local_solution (X : SmoothField B) (hboundary : intrinsicBoundary S = ∅) (p : M) :
    ∃ (I : D13Unified.OpenTimeInterval) (γ : ℝ → M),
      0 ∈ I.carrier ∧ γ 0 = p ∧ IsIntegralCurveOn X I.carrier γ := by
  classical
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  have hint : (e p).val ∈ interior (modelSet n a) := by
    by_contra h
    have hb : p ∈ intrinsicBoundary S :=
      ⟨e, he, hp, (mem_modelFace_iff_not_mem_interior (e p)).mpr h⟩
    rw [hboundary] at hb
    exact hb
  obtain ⟨U, F, hmodel, hU, hpU, hF, hcoeff⟩ := interior_coefficients X e he p hp hint
  let A := coordinateODE U hU F hF.continuousOn
  obtain ⟨I, x, hx, _⟩ :=
    D13Unified.Ch03.LocalExistenceUniqueness.local_existence_uniqueness
      A.toODE (coordinateODE_lipschitz hU hF) 0 (e p).val hpU
  have hrange : MapsTo x I.carrier U := hx.1.2.1
  have hxd (t : ℝ) (ht : t ∈ I.carrier) : HasDerivAt x (F (x t)) t := by
    have hd := hx.1.2.2 t ht
    rwa [coordinateODE_eval (hU := hU) (hc := hF.continuousOn) t (x t) (hrange ht)] at hd
  have hxs := smooth_of_autonomous I.isOpen hF hx.1.1.continuousOn hrange hxd
  let z : ℝ → ModelSpace n a := fun t =>
    if ht : t ∈ I.carrier then ⟨x t, hmodel (hrange ht)⟩ else e p
  let γ : ℝ → M := e.symm ∘ z
  have hz (t : ℝ) (ht : t ∈ I.carrier) : z t = ⟨x t, hmodel (hrange ht)⟩ := by
    simp [z, ht]
  have htarget (t : ℝ) (ht : t ∈ I.carrier) : z t ∈ e.target := by
    rw [hz t ht]
    exact (hcoeff _ (hrange ht)).1
  have hsource : MapsTo γ I.carrier e.source := fun t ht => e.map_target (htarget t ht)
  have hcoords (t : ℝ) (ht : t ∈ I.carrier) : (e (γ t)).val = x t := by
    change (e (e.symm (z t))).val = x t
    rw [e.right_inv (htarget t ht), hz t ht]
  have hzc : ContinuousOn z I.carrier := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact hx.1.1.continuousOn.congr (fun t ht => congrArg Subtype.val (hz t ht))
  refine ⟨I, γ, hx.2.1, ?_, integral_of_chart I.isOpen e he
    (e.symm.continuousOn.comp hzc htarget) hsource (hxs.congr hcoords) ?_⟩
  · have hz0 : z 0 = e p := Subtype.ext ((congrArg Subtype.val (hz 0 hx.2.1)).trans hx.2.2)
    change e.symm (z 0) = p
    rw [hz0, e.left_inv hp]
  · intro t ht
    have hev : (fun s => (e (γ s)).val) =ᶠ[𝓝 t] x :=
      mem_of_superset (I.isOpen.mem_nhds ht) (fun s hs => hcoords s hs)
    have hv : F (x t) = TangentBundleStructure.chartFiber B e he ⟨γ t, X.val (γ t)⟩ := by
      change F (x t) = TangentBundleStructure.chartFiber B e he
        ⟨e.symm (z t), X.val (e.symm (z t))⟩
      rw [hz t ht]
      exact (hcoeff _ (hrange ht)).2
    rw [TangentBundleStructure.chartFiber_eq S B e he _ (hsource ht)] at hv
    exact hv ▸ (hxd t ht).congr_of_eventuallyEq hev

private theorem chart_classical_solution {I : Set ℝ} {γ : ℝ → M}
    (hγ : IsIntegralCurveOn X I γ)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    {U : Set (Euclidean n)} (hU : IsOpen U) {F : Euclidean n → Euclidean n}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (K : D13Unified.OpenTimeInterval) (hKI : K.carrier ⊆ I)
    (hr : ∀ t ∈ K.carrier, γ t ∈ e.source ∧ (e (γ t)).val ∈ U ∧
      F (e (γ t)).val = TangentBundleStructure.chartFiber B e he ⟨γ t, X.val (γ t)⟩) :
    Specs.D13Unified.Ch01.SolutionConcepts.classicalSolutionOnValue
      (coordinateODE U hU F hF.continuousOn).toODE K (fun t => (e (γ t)).val) := by
  refine ⟨fun t ht => ((hγ.2 t (hKI ht) e he (hr t ht).1).1.of_le
    (by simp)).contDiffWithinAt, fun t ht => (hr t ht).2.1, ?_⟩
  intro t ht
  rw [coordinateODE_eval _ _ (hr t ht).2.1, (hr t ht).2.2,
    TangentBundleStructure.chartFiber_eq S B e he _ (hr t ht).1]
  exact (hγ.2 t (hKI ht) e he (hr t ht).1).2

/-- Two solutions that meet at a common time agree near that time. An ambient
extension of the field gives a single Euclidean ODE for both curves. -/
theorem local_unique (I J : D13Unified.OpenTimeInterval) (γ η : ℝ → M)
    (hγ : IsIntegralCurveOn X I.carrier γ) (hη : IsIntegralCurveOn X J.carrier η)
    (s : ℝ) (hs : s ∈ I.carrier ∩ J.carrier) (hmeet : γ s = η s) :
    γ =ᶠ[𝓝 s] η := by
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (γ s)
  obtain ⟨U, hU, hpU, F, hF, hrep⟩ := coefficient_extension X e he (γ s) hp
  let P (q : M) : Prop := q ∈ e.source ∧ (e q).val ∈ U ∧
    F (e q).val = TangentBundleStructure.chartFiber B e he ⟨q, X.val q⟩
  have hnear : ∀ᶠ q in 𝓝 (γ s), P q := by
    filter_upwards [e.open_source.mem_nhds hp,
      (continuous_subtype_val.continuousAt.comp (e.continuousAt hp)).preimage_mem_nhds
        (hU.mem_nhds hpU), hrep] with q hq hqU hqF
    exact ⟨hq, hqU, hqF⟩
  have hnearη : ∀ᶠ q in 𝓝 (η s), P q := hmeet ▸ hnear
  have hγnear := (hγ.1.continuousAt (I.isOpen.mem_nhds hs.1)).eventually hnear
  have hηnear := (hη.1.continuousAt (J.isOpen.mem_nhds hs.2)).eventually hnearη
  have htime : ∀ᶠ t in 𝓝 s, (t ∈ I.carrier ∩ J.carrier) ∧ P (γ t) ∧ P (η t) := by
    filter_upwards [(I.isOpen.inter J.isOpen).mem_nhds hs, hγnear, hηnear]
      with t ht htγ htη
    exact ⟨ht, htγ, htη⟩
  obtain ⟨l, r, hls, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp htime
  let K := D13Unified.OpenTimeInterval.bounded l r (hls.1.trans hls.2)
  have hKγ := chart_classical_solution hγ e he hU hF K
    (fun t ht => (hsub ht).1.1) (fun t ht => (hsub ht).2.1)
  have hKη := chart_classical_solution hη e he hU hF K
    (fun t ht => (hsub ht).1.2) (fun t ht => (hsub ht).2.2)
  have heq := D13Unified.Ch03.LocalExistenceUniqueness.no_crossing
    (coordinateODE U hU F hF.continuousOn).toODE (coordinateODE_lipschitz hU hF)
    K K (fun t => (e (γ t)).val) (fun t => (e (η t)).val) s hKγ hKη
    ⟨hls, hls⟩ (congrArg (fun q => (e q).val) hmeet)
  filter_upwards [isOpen_Ioo.mem_nhds hls] with t ht
  exact e.injOn (hsub ht).2.1.1 (hsub ht).2.2.1 (Subtype.ext (heq ⟨ht, ht⟩))

/-- The meeting set in the common time interval is open and closed. -/
theorem eqOn_overlap (I J : D13Unified.OpenTimeInterval) (γ η : ℝ → M)
    (hγ : IsIntegralCurveOn X I.carrier γ) (hη : IsIntegralCurveOn X J.carrier η)
    (s : ℝ) (hs : s ∈ I.carrier ∩ J.carrier) (hmeet : γ s = η s) :
    EqOn γ η (I.carrier ∩ J.carrier) := by
  let : T2Space M := S.topologicalManifold.hausdorff
  let A := I.carrier ∩ J.carrier
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp
    (I.ordConnected.inter J.ordConnected).isPreconnected
  have hclosed : IsClosed {t : A | γ t = η t} :=
    isClosed_eq (hγ.1.mono inter_subset_left).domRestrict
      (hη.1.mono inter_subset_right).domRestrict
  have hopen : IsOpen {t : A | γ t = η t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (local_unique I J γ η hγ hη t t.property ht).comp_tendsto
      (continuous_subtype_val.tendsto t)
  have hall : {t : A | γ t = η t} = univ :=
    (show IsClopen {t : A | γ t = η t} from ⟨hclosed, hopen⟩).eq_univ
      ⟨⟨s, hs⟩, hmeet⟩
  intro t ht
  exact (show (⟨t, ht⟩ : A) ∈ {t : A | γ t = η t} from hall ▸ mem_univ _)

theorem overlap_unique : overlap_uniqueType.{u} := by
  intro n a M _ S B _ X I J γ η hγ hη s hs hmeet
  exact eqOn_overlap I J γ η hγ hη s hs hmeet

theorem maximal_exists : maximal_existsType.{u} := by
  intro n a M _ S B hboundary X p
  classical
  let Solutions := {a : D13Unified.OpenTimeInterval × (ℝ → M) //
    0 ∈ a.1.carrier ∧ a.2 0 = p ∧ IsIntegralCurveOn X a.1.carrier a.2}
  obtain ⟨I₀, γ₀, hI₀, hγ₀, hsol₀⟩ := local_solution X hboundary p
  let initial : Solutions := ⟨(I₀, γ₀), hI₀, hγ₀, hsol₀⟩
  let D : Set ℝ := ⋃ sol : Solutions, sol.val.1.carrier
  have hD0 : 0 ∈ D := mem_iUnion.mpr ⟨initial, hI₀⟩
  have hDo : IsOpen D := isOpen_iUnion (fun sol : Solutions => sol.val.1.isOpen)
  have hDc : OrdConnected D := by
    constructor
    intro l hl r hr t ht
    obtain ⟨x, hx⟩ := mem_iUnion.mp hl
    obtain ⟨y, hy⟩ := mem_iUnion.mp hr
    by_cases ht0 : t ≤ 0
    · exact mem_iUnion.mpr ⟨x, x.val.1.ordConnected.out hx x.property.1 ⟨ht.1, ht0⟩⟩
    · exact mem_iUnion.mpr ⟨y, y.val.1.ordConnected.out y.property.1 hy
        ⟨le_of_not_ge ht0, ht.2⟩⟩
  let I : D13Unified.OpenTimeInterval := ⟨⟨D, ⟨0, hD0⟩, hDc⟩, hDo⟩
  let z : ℝ → M := fun t =>
    if h : ∃ sol : Solutions, t ∈ sol.val.1.carrier then
      (Classical.choose h).val.2 t else p
  have hz (sol : Solutions) : EqOn z sol.val.2 sol.val.1.carrier := by
    intro t ht
    have hex : ∃ other : Solutions, t ∈ other.val.1.carrier := ⟨sol, ht⟩
    let other := Classical.choose hex
    change (if h : ∃ other : Solutions, t ∈ other.val.1.carrier then
      (Classical.choose h).val.2 t else p) = sol.val.2 t
    rw [dite_eq_left hex]
    exact eqOn_overlap other.val.1 sol.val.1 other.val.2 sol.val.2
      other.property.2.2 sol.property.2.2 0
      ⟨other.property.1, sol.property.1⟩
      (other.property.2.1.trans sol.property.2.1.symm) ⟨Classical.choose_spec hex, ht⟩
  have hlocal (sol : Solutions) : IsIntegralCurveOn X sol.val.1.carrier z :=
    integral_congr sol.val.1.isOpen sol.property.2.2 (hz sol)
  have hsol : IsIntegralCurveOn X D z := by
    constructor
    · intro t ht
      obtain ⟨sol, hmem⟩ := mem_iUnion.mp ht
      exact ((hlocal sol).1.continuousAt (sol.val.1.isOpen.mem_nhds hmem)).continuousWithinAt
    · intro t ht e he hpt
      obtain ⟨sol, hmem⟩ := mem_iUnion.mp ht
      exact (hlocal sol).2 t hmem e he hpt
  refine ⟨I, z, hD0, (hz initial hI₀).trans hγ₀, hsol, ?_⟩
  intro J η hJ hη hηsol
  let sol : Solutions := ⟨(J, η), hJ, hη, hηsol⟩
  exact ⟨fun t ht => mem_iUnion.mpr ⟨sol, ht⟩, hz sol⟩

theorem maximal_unique : maximal_uniqueType.{u} := by
  intro n a M _ S B _ X p I J γ η hγ hη
  have hJI := hγ.2.2.2 J η hη.1 hη.2.1 hη.2.2.1
  have hIJ := hη.2.2.2 I γ hγ.1 hγ.2.1 hγ.2.2.1
  exact ⟨Subset.antisymm hIJ.1 hJI.1, fun _ ht => (hIJ.2 ht).symm⟩

end Geo06.MaximalIntegralCurves
