import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Flow
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Transport

set_option autoImplicit false

namespace Geo0702

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
open SmoothManifolds.BundleMetricData
open Specs.Geo0702.Core.Transport

universe u v w z

private def onePieceNodes (l h : ℝ) : Fin 2 → ℝ :=
  Fin.cases l (fun _ => h)

private theorem onePieceNodes_monotone {l h : ℝ} (hlh : l ≤ h) :
    Monotone (onePieceNodes l h) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact hlh
  · exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) |>.elim hij
  · exact le_rfl

section Frames
variable {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

private theorem fiberCast_symm_cancel {M : Type u} {E : M → Type w} {p q : M}
    (h : p = q) (x : E q) : fiberCast h (fiberCast h.symm x) = x := by
  cases h
  rfl

@[simp] theorem parallelTransportAt_self (C : BundleConnection B) {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) (s : Icc a b) (x : E (γ s)) :
    parallelTransportAt C γ s s x = x := by
  obtain ⟨f, _, hf, ht, _⟩ := parallelTransportAt_realizesParallelField C γ s x
  rw [ht s, hf]
  exact fiberCast_symm_cancel _ _

private theorem transportAtValue_eq (C : BundleConnection B) {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) (s t : Icc a b) (x : E (γ s)) :
    Specs.Geo0702.Core.TransportData.transportAtValue C γ s t x =
      parallelTransportAt C γ s t x := by
  rfl

/-- Transporting a basis gives a basis in each of the original path fibers. -/
noncomputable def transportedFrame (C : BundleConnection B) {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) (s : Icc a b)
    (e : Module.Basis (Fin r) ℝ (E (γ s))) (t : Icc a b) :
    Module.Basis (Fin r) ℝ (E (γ t)) :=
  e.map (parallelTransportAt_linearEquiv C γ s t).choose

@[simp] theorem transportedFrame_apply (C : BundleConnection B) {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) (s : Icc a b)
    (e : Module.Basis (Fin r) ℝ (E (γ s))) (t : Icc a b) (j : Fin r) :
    transportedFrame C γ s e t j = parallelTransportAt C γ s t (e j) := by
  rw [transportedFrame, Module.Basis.map_apply]
  exact (parallelTransportAt_linearEquiv C γ s t).choose_spec.1 (e j)

/-- Each column is the restriction of the parallel solution on the
canonical C¹ representative, with the original path fibers identified. -/
theorem transportedFrame_parallel (C : BundleConnection B) {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) (s : Icc a b)
    (e : Module.Basis (Fin r) ℝ (E (γ s))) (j : Fin r) :
    ∃ f : (t : ℝ) → E (γ.toPiecewiseC1Curve t),
      P202.ParallelData.ParallelField C γ.toPiecewiseC1Curve f ∧
      ∀ t : Icc a b, transportedFrame C γ s e t j =
        fiberCast (γ.toPiecewiseC1Curve_apply t) (f t) := by
  obtain ⟨f, hf, _, ht, _⟩ := parallelTransportAt_realizesParallelField C γ s (e j)
  exact ⟨f, hf, fun t => (transportedFrame_apply C γ s e t j).trans (ht t)⟩

theorem parallelTransportAt_orthonormalFrame :
    OrthonormalFramePreservedStatement.{u,v,w} := by
  intro n r kind M _ S ι E _ _ _ B a b C g hc γ s t e he i j
  exact (parallelTransportAt_pairing C g.form g.smooth hc γ s t (e i) (e j)).trans (he i j)

open SmoothManifolds.PathIntegrationData SmoothManifolds.PathIntegration
open SmoothManifolds.TangentData (curveParameterSet)

private theorem constantFamily_smoothPiece {a b : ℝ} (γ : PiecewiseSmoothPath S a b)
    (hγ : SmoothManifolds.PathIntegrationData.SmoothOnInterval S (IccExtend γ.ordered γ.toFun) a b) :
    SmoothFamilyPiece (fun _ : ℝ => γ) univ a b := by
  intro p _ t ht c hc hp
  rcases lt_or_eq_of_le γ.ordered with hab | hab
  · obtain ⟨W, hW, h0, F, hF, heq⟩ := (hγ.2.2 t ht hab).2.2 c hc hp
    let shift : ℝ × ℝ → ℝ := fun q => q.2 - t
    have hshift : ContDiff ℝ ∞ shift := contDiff_snd.sub contDiff_const
    have hshift0 : shift (p, t) = 0 := sub_self t
    have hlim : Tendsto shift (𝓝[(univ : Set ℝ) ×ˢ Icc a b] (p, t))
        (𝓝[curveParameterSet (SmoothManifolds.PathIntegrationData.sideAt a b t)] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · rw [← hshift0]
        exact hshift.continuous.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact sub_mapsTo_side ht hq.2
    refine ⟨shift ⁻¹' W, hW.preimage hshift.continuous, ?_, F ∘ shift,
      hF.comp hshift.contDiffOn (fun _ h => h), ?_⟩
    · change shift (p, t) ∈ W
      rw [hshift0]
      exact h0
    · simpa only [Function.comp_def, shift, add_sub_cancel] using (heq.comp_tendsto hlim).symm
  · refine ⟨univ, isOpen_univ, mem_univ _,
      fun _ => (c (IccExtend γ.ordered γ.toFun t)).val, contDiffOn_const, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hqt : q.2 = t := le_antisymm (hq.2.2.trans (hab.ge.trans ht.1))
      (ht.2.trans (hab.ge.trans hq.2.1))
    rw [hqt]

/-- The frame assertion follows from smooth dependence by keeping the
parameter and each initial coordinate vector fixed. -/
private theorem smooth_parallelFrame_of_smoothTransport
    (hTransport : SmoothTransportStatement.{u,v,w,0}) : ParallelFrameStatement.{u,v,w} := by
  intro n r kind M _ S ι E _ _ _ B a b C γ hγ s e
  let f := transportedFrame C γ s e
  refine ⟨f, ?_, ?_, fun t j => transportedFrame_apply C γ s e t j⟩
  · ext j
    change transportedFrame C γ s e s j = e j
    rw [transportedFrame_apply, parallelTransportAt_self]
  intro t k hkt j
  obtain ⟨i, his⟩ := B.covers (γ s)
  let node := onePieceNodes a b
  have hmono : Monotone node := onePieceNodes_monotone γ.ordered
  have hpiece : ∀ i : Fin 1, SmoothFamilyPiece (fun _ : ℝ => γ) univ
      (node i.castSucc) (node i.succ) := by
    intro i
    fin_cases i
    exact constantFamily_smoothPiece γ hγ
  let x : Euclidean r := B.fiberCoordinates i (γ s) his (e j)
  have hx : (B.trivialization i).symm (γ s) x = e j := by
    rw [← B.fiberCoordinates_symm_apply i (γ s) his x]
    exact (B.fiberCoordinates i (γ s) his).symm_apply_apply _
  obtain ⟨W, hW, htW, F, hF, heq⟩ := hTransport C (fun _ : ℝ => γ) univ isOpen_univ
    (γ.continuous.comp continuous_snd).continuousOn node hmono rfl rfl hpiece
    s 0 i k 0 (mem_univ 0) t t.property his hkt x
  let embed : ℝ → (ℝ × ℝ) × Euclidean r := fun v => ((0, v), x)
  have hEmbed : ContDiff ℝ ∞ embed :=
    (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hmaps : Tendsto embed (𝓝[Icc a b] (t : ℝ))
      (𝓝[(univ ×ˢ Icc a b) ×ˢ univ] (embed t)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact hEmbed.continuous.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact ⟨⟨mem_univ _, hv⟩, mem_univ _⟩
  refine ⟨embed ⁻¹' W, hW.preimage hEmbed.continuous, htW, F ∘ embed,
    hF.comp hEmbed.contDiffOn (fun _ h => h), ?_⟩
  have hEq := heq.comp_tendsto hmaps
  filter_upwards [hEq] with v hv
  simpa only [Function.comp_apply, embed, hx, f, transportedFrame_apply, transportAtValue_eq] using hv

end Frames

section ODE
open D13Unified D13Unified.Ch06.C1Dependence
open Specs.D13Unified.Ch01.AutonomousParameters
open Specs.D13Unified.Ch04.MaximalSolutionMap

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A smooth coefficient extension yields a smooth local solution with
variable initial time, initial vector, terminal time, and parameter. -/
theorem smoothLinearIVP_local
    (A : P × ℝ → F →L[ℝ] F) (D : Set (P × ℝ)) (hD : IsOpen D)
    (hA : ContDiffOn ℝ ∞ A D) {p₀ : P} {t₀ : ℝ} (h₀ : (p₀, t₀) ∈ D) (x₀ : F) :
    ∃ (T : Set ℝ) (V : Set ((ℝ × F) × P)),
      IsOpen T ∧ t₀ ∈ T ∧ OrdConnected T ∧
      IsOpen V ∧ ((t₀, x₀), p₀) ∈ V ∧
      ∃ y : ℝ × ((ℝ × F) × P) → F,
        ContDiffOn ℝ ∞ y (T ×ˢ V) ∧
        ∀ q ∈ V, q.1.1 ∈ T ∧ y (q.1.1, q) = q.1.2 ∧
          ∀ t ∈ T, (q.2, t) ∈ D ∧
            HasDerivAt (fun z => y (z, q)) (A (q.2, t) (y (t, q))) t := by
  classical
  let base : ((ℝ × F) × P) → P × ℝ := fun q => (q.2, q.1.1)
  have hbase : ContDiff ℝ ∞ base := contDiff_snd.prodMk contDiff_fst.fst
  let Ω := base ⁻¹' D
  have hΩ : IsOpen Ω := hD.preimage hbase.continuous
  let rhs : ((ℝ × F) × P) → F := fun q => A (base q) q.1.2
  have hrhs : ContDiffOn ℝ ∞ rhs Ω :=
    (hA.comp hbase.contDiffOn (fun _ h => h)).clm_apply (contDiff_fst.snd.contDiffOn)
  let sys : ParameterODE F P := ⟨Ω, hΩ, fun q => rhs q, hrhs.continuousOn.domRestrict⟩
  have heval (q : (ℝ × F) × P) (hq : q ∈ sys.domain) : field sys q = rhs q :=
    by
      change (if h : q ∈ sys.domain then sys.field ⟨q, h⟩ else 0) = rhs q
      rw [dite_eq_left hq]
  have hs : ContDiffOn ℝ ∞ (field sys) sys.domain := hrhs.congr heval
  have hs₁ : ContDiffOn ℝ 1 (field sys) sys.domain := hs.of_le (by simp)
  have hlip := sys.locallyLipschitzInState_of_contDiffOn hs₁
  let q₀ : (ℝ × F) × P := ((t₀, x₀), p₀)
  have hq₀ : q₀ ∈ sys.domain := h₀
  have hdiag : (t₀, q₀) ∈ parameterSolutionDomainValue sys :=
    ⟨hq₀, (ParameterODE.solutionValue_ivp sys hlip t₀ x₀ p₀ hq₀).2.1⟩
  obtain ⟨ho, hcd⟩ := Ch06.CkDependence.joint_smooth sys hs
  obtain ⟨J, W, hJ, htJ, hW, hqW, hJW⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds hdiag)
  obtain ⟨l, h, ht, hT⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds htJ)
  let T := Ioo l h
  let V := W ∩ (fun q : (ℝ × F) × P => q.1.1) ⁻¹' T
  have hTV : T ×ˢ V ⊆ parameterSolutionDomainValue sys :=
    fun _ hq => hJW ⟨hT hq.1, hq.2.1⟩
  refine ⟨T, V, isOpen_Ioo, ht, ordConnected_Ioo,
    hW.inter (isOpen_Ioo.preimage continuous_fst.fst), ⟨hqW, ht⟩,
    solution sys, hcd.mono hTV, ?_⟩
  intro q hq
  have hqsys : q ∈ sys.domain := (hTV (show (q.1.1, q) ∈ T ×ˢ V from ⟨hq.2, hq⟩)).1
  refine ⟨hq.2, (ParameterODE.solutionValue_ivp sys hlip q.1.1 q.1.2 q.2 hqsys).2.2, ?_⟩
  intro t ht
  have hsol : (t, q) ∈ parameterSolutionDomainValue sys := hTV ⟨ht, hq⟩
  have hgraph := (ParameterODE.solutionValue_on_domain sys hlip t q.1.1 q.1.2 q.2 hsol).2
  change ((t, solution sys (t, q)), q.2) ∈ sys.domain at hgraph
  refine ⟨hgraph, ?_⟩
  have hd := Ch06.C1Dependence.terminal_derivative sys hs₁ t q.1.1 q.1.2 q.2 hsol
  change HasDerivAt (fun z => solution sys (z, q))
    (field sys ((t, solution sys (t, q)), q.2)) t at hd
  rw [heval _ hgraph] at hd
  exact hd

end ODE

section ChartEquation

open P202.CurveData P202.CurveConnectionData P202.ParallelData
open P202.Geometry P202.Geometry.ParallelTransport
open D13Unified.Ch07.LinearSystemExistence (vectorAction)

variable {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

private def onePieceCurve {l h : ℝ} (hlh : l ≤ h) (c : ℝ → M)
    (hc : ContinuousOn c (Icc l h)) (hc₁ : CoordinateC1On S c (Icc l h)) :
    PiecewiseC1Curve S l h where
  ordered := hlh
  toFun := c
  continuousOn := hc
  pieces := 1
  node := onePieceNodes l h
  monotone_node := onePieceNodes_monotone hlh
  first_node := rfl
  last_node := rfl
  regular := by
    intro i
    fin_cases i
    exact hc₁

/-- On any positive-length subinterval lying in a smooth local frame, a
solution of the coefficient equation evaluates to the actual transport.
The subinterval may cross nodes of the input C¹ subdivision. -/
theorem transport_eq_frameIVP (C : BundleConnection B)
    {a b l h : ℝ} (c : PiecewiseC1Curve S a b) (hlh : l < h)
    (hsub : Icc l h ⊆ Icc a b) (hc₁ : CoordinateC1On S c (Icc l h))
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU) (hcover : MapsTo c (Icc l h) U)
    (s t : Icc l h) (x : E (c s)) (Y : ℝ → Euclidean r)
    (hY : ContinuousOn Y (Icc l h))
    (hinit : Y s = (e.basis ⟨c s, hcover s.property⟩).equivFun x)
    (hderiv : ∀ z ∈ Icc l h, HasDerivWithinAt Y
      ((-vectorAction (matrixAlong C e c (Icc l h) z)) (Y z)) (Icc l h) z) :
    transport C c ⟨s, hsub s.property⟩ ⟨t, hsub t.property⟩ x =
      (e.basis ⟨c t, hcover t.property⟩).equivFun.symm (Y t) := by
  let d := onePieceCurve hlh.le c (c.continuousOn.mono hsub) hc₁
  have hid : Specs.Geo0702.Core.TransportLaws.PiecewiseDifferentiable id l h :=
    ⟨continuous_id.continuousOn, 1, fun _ => l, fun _ => h, fun _ => subset_rfl,
      fun _ hz => ⟨0, hz⟩, fun _ => differentiable_id.differentiableOn⟩
  have ht := transport_reparam C c d id Subset.rfl hsub (fun _ _ => rfl) hid
    (Or.inl (monotone_id.monotoneOn _)) s t x
  change transport C d s t x = transport C c ⟨s, hsub s.property⟩ ⟨t, hsub t.property⟩ x at ht
  rw [← ht]
  let f := selectedField C d s x
  have hf := Geo0701.C0104.selectedField_parallel.{u,v,w} C d s x
  have hfderiv (z : ℝ) (hz : z ∈ Icc l h) :
      HasCovariantDerivativeWithinAt C c f (Icc l h) z 0 :=
    hf.1.2.2 (0 : Fin 1) hlh z hz
  let A : ℝ → Euclidean r →L[ℝ] Euclidean r :=
    fun z => -vectorAction (matrixAlong C e c (Icc l h) z)
  have hA : ContinuousOn A (Icc l h) :=
    (D13Unified.Ch07.LinearSystemExistence.continuous_vectorAction.comp_continuousOn
      (matrixAlong_continuousOn C e hc₁ (c.continuousOn.mono hsub)
        (uniqueDiffOn_Icc hlh) hcover)).neg
  obtain ⟨G, _, _, _, _, hu⟩ := linear_ode_on_compact hlh.le A hA s.property (Y s)
  let coeff := coefficientsAlong e c f
  have hcoeff : ContinuousOn coeff (Icc l h) :=
    coefficients_continuousOn e hf.1.1 hcover
  have hcoeff_s : coeff s = Y s := by
    rw [hinit, ← hf.2]
    exact CurveCovariantDerivative.coefficientsAlong_of_mem e c f s (hcover s.property)
  have hcoeff_d (z : ℝ) (hz : z ∈ Icc l h) :
      HasDerivWithinAt coeff (A z (coeff z)) (Icc l h) z :=
    parallel_coefficients_derivative C e hc₁ (c.continuousOn.mono hsub)
      (uniqueDiffOn_Icc hlh) hcover hz (hfderiv z hz)
  have heq : coeff t = Y t :=
    (hu coeff hcoeff hcoeff_s hcoeff_d t.property).trans (hu Y hY rfl hderiv t.property).symm
  apply (e.basis ⟨c t, hcover t.property⟩).equivFun.injective
  change (e.basis ⟨c t, hcover t.property⟩).equivFun (f t) = _
  rw [← CurveCovariantDerivative.coefficientsAlong_of_mem e c f t (hcover t.property)]
  exact heq.trans (LinearEquiv.apply_symm_apply _ _).symm

open SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
open P202.ConnectionData P202.MetricData

private noncomputable def connectionFormCoordinates (C : BundleConnection B)
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU)
    (d : ModelChart n kind M) (hd : d ∈ S.smoothStructure.val) (i j : Fin r)
    (p : M) : Euclidean n :=
  let form : (x : M) → Module.Dual ℝ (TangentSpace S x) :=
    SmoothManifolds.SectionExtension.totalSection (fun q : U => connectionForm C e q i j)
  ((cotangentBundle S).trivialization ⟨d, hd⟩ ⟨p, form p⟩).2

private theorem connectionFormCoordinates_smooth (C : BundleConnection B)
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU)
    {d : ModelChart n kind M} (hd : d ∈ S.smoothStructure.val) (i j : Fin r)
    {p : M} (hp : p ∈ U) (hdp : p ∈ d.source) :
    SmoothManifolds.FrameData.VectorSmoothAt S.smoothStructure.val
      (connectionFormCoordinates C e d hd i j) p := by
  have hk : p ∈ (tangentBundle S).baseSet ⟨d, hd⟩ := by
    rw [(P202.MetricData.tangentRealization S).baseSet]
    exact hdp
  exact SmoothManifolds.SectionExtension.coordinates_smoothAt (cotangentBundle S) ⟨d, hd⟩
    (by rw [(cotangentDual S).baseSet]; exact hk)
    (ConnectionForms.connectionForm_smooth B C hU e i j p hp)

private theorem matrixAlong_chart (C : BundleConnection B)
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU) {c : ℝ → M} {J : Set ℝ}
    (hc₁ : CoordinateC1On S c J) (hc : ContinuousOn c J) (hJ : UniqueDiffOn ℝ J)
    {d : ModelChart n kind M} (hd : d ∈ S.smoothStructure.val) {t : ℝ} (ht : t ∈ J)
    (hp : c t ∈ U) (hdp : c t ∈ d.source) (i j : Fin r) :
    matrixAlong C e c J t i j =
      ∑ k : Fin n, connectionFormCoordinates C e d hd i j (c t) k *
        derivWithin (fun z => (d (c z)).val) J t k := by
  let k : SmoothManifolds.BundleOperationsData.TangentIndex S := ⟨d, hd⟩
  have hk : c t ∈ (tangentBundle S).baseSet k := by
    rw [(P202.MetricData.tangentRealization S).baseSet]
    exact hdp
  have hv := PiecewiseCurves.withinVelocity_coordinates hc₁ hc hJ ht d hd hdp
  rw [matrixAlong, dite_eq_left hp]
  change connectionForm C e ⟨c t, hp⟩ i j (PiecewiseCurves.withinVelocity S c J t) = _
  rw [linear_coordinates ((tangentBundle S).fiberCoordinates k (c t) hk)]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  · let form : (p : M) → Module.Dual ℝ (TangentSpace S p) :=
      SmoothManifolds.SectionExtension.totalSection (fun p : U => connectionForm C e p i j)
    change _ = (((cotangentBundle S).trivialization k) ⟨c t, form (c t)⟩).2 l
    rw [(cotangentDual S).coordinates k (c t) hk (form (c t)) l]
    dsimp only [form]
    rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hp,
      SmoothVectorBundle.fiberCoordinates_symm_apply]
  · rw [SmoothVectorBundle.fiberCoordinates_apply,
      (P202.MetricData.tangentRealization S).coordinates k (c t) hdp]
    exact congrFun hv l

private theorem contDiffOn_vectorAction {P : Type z} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → Matrix (Fin r) (Fin r) ℝ} {V : Set P} (hG : ContDiffOn ℝ ∞ G V) :
    ContDiffOn ℝ ∞ (fun q => vectorAction (G q)) V := by
  let L : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] (Euclidean r →L[ℝ] Euclidean r) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ)
  have heq (q : P) : L (G q) = vectorAction (G q) := by
    ext x j
    rfl
  exact (L.toContinuousLinearMap.contDiff.comp_contDiffOn hG).congr (fun q _ => (heq q).symm)

/-- A local smooth extension of the coordinate path gives the smooth linear
ODE coefficient extension, also for the relative germ at a piece endpoint. -/
private theorem smooth_matrixAlong {P : Type z} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (C : BundleConnection B) {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU)
    (c : P → ℝ → M) (V : Set P) {l h : ℝ} (hlh : l < h)
    (hc : ContinuousOn (fun q : P × ℝ => c q.1 q.2) (V ×ˢ Icc l h))
    (hc₁ : ∀ p ∈ V, CoordinateC1On S (c p) (Icc l h))
    {d : ModelChart n kind M} (hd : d ∈ S.smoothStructure.val)
    {p : P} (hp : p ∈ V) {t : ℝ} (ht : t ∈ Icc l h)
    (hUat : c p t ∈ U) (hdat : c p t ∈ d.source)
    (hF : HasSmoothExtensionAt (fun q : P × ℝ => (d (c q.1 q.2)).val)
      (V ×ˢ Icc l h) (p, t)) :
    HasSmoothExtensionAt (fun q : P × ℝ => -vectorAction (matrixAlong C e (c q.1) (Icc l h) q.2))
      (V ×ˢ Icc l h) (p, t) := by
  let K := V ×ˢ Icc l h
  have hpt : (p, t) ∈ K := ⟨hp, ht⟩
  obtain ⟨W, hW, hptW, F, hFcd, hFagree⟩ := hF
  have hcAt := hc (p, t) hpt
  have hn : ∀ᶠ q in 𝓝[(K)] (p, t), F q = (d (c q.1 q.2)).val ∧ q ∈ W :=
    hFagree.and (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hptW))
  obtain ⟨R, T, hR, hpR, hT, htT, hRT⟩ :=
    mem_nhds_prod_iff'.mp (eventually_nhdsWithin_iff.mp hn)
  have hloc (q : P × ℝ) (hq : q ∈ K) (hqR : q.1 ∈ R) (hqT : q.2 ∈ T) :
      F q = (d (c q.1 q.2)).val ∧ q ∈ W :=
    hRT (show q ∈ R ×ˢ T from ⟨hqR, hqT⟩) hq
  let D : P × ℝ → Euclidean n := fun q => fderiv ℝ F q (0, 1)
  have hD : ContDiffOn ℝ ∞ D W :=
    (hFcd.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
  have hDer (q : P × ℝ) (hq : q ∈ K) (hqR : q.1 ∈ R) (hqT : q.2 ∈ T) :
      derivWithin (fun z => (d (c q.1 z)).val) (Icc l h) q.2 = D q := by
    have hWF := (hloc q hq hqR hqT).2
    have hFD := (hFcd.contDiffAt (hW.mem_nhds hWF)).differentiableAt (by simp)
    have hFD' : HasDerivAt (fun z : ℝ => F (q.1, z)) (D q) q.2 := by
      have hline : HasDerivAt (fun z : ℝ => (q.1, z)) (0, 1) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact hFD.hasFDerivAt.comp_hasDerivAt q.2 hline
    apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Icc hlh q.2 hq.2)
    apply hFD'.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ hq.2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hT.mem_nhds hqT), self_mem_nhdsWithin]
      with z hzT hz
    exact ((hloc (q.1, z) ⟨hq.1, hz⟩ hqR hzT).1).symm
  have hforms (i j : Fin r) := (connectionFormCoordinates_smooth C e hd i j hUat hdat).2 d hd hdat
  choose Wf hWf hcenter G hG hrep using hforms
  have hFc : F (p, t) = (d (c p t)).val := (hloc (p, t) hpt hpR htT).1
  let Q := ⋂ i : Fin r, ⋂ j : Fin r, Wf i j
  let L := W ∩ F ⁻¹' Q
  have hL : IsOpen L :=
    hFcd.continuousOn.isOpen_inter_preimage hW
      (isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (hWf i)))
  have hptL : (p, t) ∈ L := by
    refine ⟨hptW, ?_⟩
    simp only [Q, mem_iInter, mem_preimage, hFc]
    exact hcenter
  let A : P × ℝ → Matrix (Fin r) (Fin r) ℝ :=
    fun q i j => ∑ k : Fin n, G i j (F q) k * D q k
  have hA : ContDiffOn ℝ ∞ A L := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    apply ContDiffOn.sum
    intro k _
    have hmaps : MapsTo F L (Wf i j) :=
      fun q hq => mem_iInter.mp (mem_iInter.mp hq.2 i) j
    have hcomp := (hG i j).comp (hFcd.mono (inter_subset_left : L ⊆ W)) hmaps
    let ev : Euclidean n →L[ℝ] ℝ := ContinuousLinearMap.proj k
    exact (ev.contDiff.comp_contDiffOn hcomp).mul
      (ev.contDiff.comp_contDiffOn (hD.mono (inter_subset_left : L ⊆ W)))
  refine ⟨L, hL, hptL, fun q => -vectorAction (A q), (contDiffOn_vectorAction hA).neg, ?_⟩
  have hRTmem : R ×ˢ T ∈ 𝓝 (p, t) := (hR.prod hT).mem_nhds ⟨hpR, htT⟩
  have hgerm : ∀ᶠ q in 𝓝[K] (p, t), ∀ i j, G i j (d (c q.1 q.2)).val =
      connectionFormCoordinates C e d hd i j (c q.1 q.2) := by
    apply (Filter.eventually_all).mpr
    intro i
    apply (Filter.eventually_all).mpr
    intro j
    exact (hrep i j).comp_tendsto hcAt
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hRTmem,
    hcAt.eventually (hU.mem_nhds hUat), hcAt.eventually (d.open_source.mem_nhds hdat), hgerm]
    with q hq hqRT hqU hqd hqgerm
  congr 2
  ext i j
  have hcp : ContinuousOn (c q.1) (Icc l h) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hq.1, hz⟩)
  rw [matrixAlong_chart C e (hc₁ q.1 hq.1) hcp (uniqueDiffOn_Icc hlh) hd hq.2 hqU hqd,
    hDer q hq hqRT.1 hqRT.2]
  simp only [A, (hloc q hq hqRT.1 hqRT.2).1, hqgerm]

private theorem matrixAlong_mono (C : BundleConnection B)
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU) {c : ℝ → M}
    {J K : Set ℝ} (hK : UniqueDiffOn ℝ K) (hKJ : K ⊆ J)
    (hc₁ : CoordinateC1On S c J) (hc : ContinuousOn c J) {t : ℝ} (ht : t ∈ K) :
    matrixAlong C e c K t = matrixAlong C e c J t := by
  have hbig := PiecewiseCurves.withinVelocity_spec hc₁ hc (hKJ ht)
  have hsmall := PiecewiseCurves.withinVelocity_spec (PiecewiseCurves.CoordinateC1On.mono hc₁ hKJ) (hc.mono hKJ) ht
  have hv := CurveCovariantDerivative.velocity_unique ht (hK t ht) hsmall
    (hasVelocityWithinAt_mono hbig hKJ)
  simp only [matrixAlong, hv]

/-- Compare a joint chart solution to intrinsic transport whenever the entire
short interval between its two marked times belongs to the chart patch. -/
private theorem transport_eq_localSolution
    {P : Type z} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (C : BundleConnection B) {a b : ℝ} (c : P → PiecewiseC1Curve S a b)
    {l h : ℝ} (hsub : Icc l h ⊆ Icc a b) (p : P)
    (hc₁ : CoordinateC1On S (c p) (Icc l h))
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU)
    {T : Set ℝ} (hT : OrdConnected T)
    (hcover : MapsTo (c p) (T ∩ Icc l h) U)
    (s t : Icc l h) (hs : (s : ℝ) ∈ T) (ht : (t : ℝ) ∈ T)
    (x : Euclidean r) (Y : ℝ → Euclidean r)
    (hY : ContinuousOn Y T) (hinit : Y s = x)
    (hderiv : ∀ z ∈ T ∩ Icc l h, HasDerivAt Y
      ((-vectorAction (matrixAlong C e (c p) (Icc l h) z)) (Y z)) z) :
    transport C (c p) ⟨s, hsub s.property⟩ ⟨t, hsub t.property⟩
      ((e.basis ⟨c p s, hcover ⟨hs, s.property⟩⟩).equivFun.symm x) =
      (e.basis ⟨c p t, hcover ⟨ht, t.property⟩⟩).equivFun.symm (Y t) := by
  by_cases hst : s = t
  · subst t
    rw [hinit, transport_refl.{u,v,w}]
  have hs' : (s : ℝ) ∈ uIcc (s : ℝ) t := left_mem_uIcc
  have ht' : (t : ℝ) ∈ uIcc (s : ℝ) t := right_mem_uIcc
  have hJ : uIcc (s : ℝ) t ⊆ Icc l h :=
    ordConnected_Icc.uIcc_subset s.property t.property
  have hJT : uIcc (s : ℝ) t ⊆ T := hT.uIcc_subset hs ht
  have hpos : min (s : ℝ) t < max (s : ℝ) t := by
    rcases lt_or_gt_of_ne (fun h => hst (Subtype.ext h)) with hh | hh
    · rwa [min_eq_left hh.le, max_eq_right hh.le]
    · rwa [min_eq_right hh.le, max_eq_left hh.le]
  have hmaps : MapsTo (c p) (uIcc (s : ℝ) t) U :=
    fun _ hz => hcover ⟨hJT hz, hJ hz⟩
  let s₁ : uIcc (s : ℝ) t := ⟨s, hs'⟩
  let t₁ : uIcc (s : ℝ) t := ⟨t, ht'⟩
  apply transport_eq_frameIVP C (c p) hpos (hJ.trans hsub) (PiecewiseCurves.CoordinateC1On.mono hc₁ hJ) e hmaps s₁ t₁
  · exact hY.mono hJT
  · rw [LinearEquiv.apply_symm_apply]
    exact hinit
  · intro z hz
    rw [matrixAlong_mono C e (uniqueDiffOn_Icc hpos) hJ hc₁ ((c p).continuousOn.mono hsub) hz]
    exact (hderiv z ⟨hJT hz, hJ hz⟩).hasDerivWithinAt


open SmoothManifolds.FrameData

private noncomputable def frameChange (B : SmoothVectorBundle S r ι E) (i j : ι) :
    M → Euclidean r →L[ℝ] Euclidean r :=
  totalize (SmoothManifolds.Frames.frameMatrix B (B.baseSet i) _ (SmoothManifolds.ConstantRankBundles.trivializationFrame B i) j)

private theorem frameChange_smooth (i j : ι) {p : M}
    (hi : p ∈ B.baseSet i) (hj : p ∈ B.baseSet j) :
    VectorSmoothAt S.smoothStructure.val (frameChange B i j) p := by
  exact (SmoothManifolds.Frames.frameMatrix_smoothAt B (B.baseSet i) _
    (SmoothManifolds.ConstantRankBundles.trivializationFrame B i) j ⟨p, hi⟩ hj).totalize _

private theorem frameChange_apply (i j : ι) {p : M}
    (hi : p ∈ B.baseSet i) (hj : p ∈ B.baseSet j) (x : Euclidean r) :
    frameChange B i j p x = ((B.trivialization j) ⟨p, (B.trivialization i).symm p x⟩).2 := by
  unfold frameChange
  rw [totalize_of_mem _ _ hi, SmoothManifolds.Frames.frameMatrix_eq _ _ _ _ _ _ hj]
  change B.fiberCoordinates j p hj
      (frameLinearEquiv (SmoothManifolds.ConstantRankBundles.trivializationFrame B i) ⟨p, hi⟩ x) = _
  change B.fiberCoordinates j p hj ((B.fiberCoordinates i p hi).symm x) = _
  rw [SmoothVectorBundle.fiberCoordinates_apply, SmoothVectorBundle.fiberCoordinates_symm_apply]

private theorem frameChange_hasSmoothExtension {P : Type z}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (c : P → M) (V : Set P) {p : P} (hp : p ∈ V)
    (hc : ContinuousWithinAt c V p) (i j : ι) (hi : c p ∈ B.baseSet i) (hj : c p ∈ B.baseSet j)
    {d : ModelChart n kind M} (hd : d ∈ S.smoothStructure.val) (hdp : c p ∈ d.source)
    (hcoord : HasSmoothExtensionAt (fun q => (d (c q)).val) V p) :
    HasSmoothExtensionAt (frameChange B i j ∘ c) V p := by
  obtain ⟨W, hW, hWc, G, hG, heqG⟩ := (frameChange_smooth i j hi hj).2 d hd hdp
  obtain ⟨L, hL, hpL, F, hF, heqF⟩ := hcoord
  have hFc := heqF.eq_of_nhdsWithin hp
  have ho := hF.continuousOn.isOpen_inter_preimage hL hW
  have hFp : F p ∈ W := hFc.symm ▸ hWc
  refine ⟨L ∩ F ⁻¹' W, ho, ⟨hpL, hFp⟩, G ∘ F,
    hG.comp (hF.mono inter_subset_left) (fun _ hq => hq.2), ?_⟩
  filter_upwards [heqF, heqG.comp_tendsto hc] with q hq hq'
  exact (congrArg G hq).trans hq'

private theorem smoothFrameODE {P : Type z}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (C : BundleConnection B) {a b : ℝ} (c : P → PiecewiseC1Curve S a b)
    (V : Set P) {l h : ℝ} (hsub : Icc l h ⊆ Icc a b)
    (hc₁ : ∀ p ∈ V, CoordinateC1On S (c p) (Icc l h))
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU)
    {p₀ : P} {t₀ : ℝ}
    (hcover : ∀ᶠ q : P × ℝ in 𝓝[V ×ˢ Icc l h] (p₀, t₀), c q.1 q.2 ∈ U)
    (hA : HasSmoothExtensionAt
      (fun q : P × ℝ => -vectorAction (matrixAlong C e (c q.1) (Icc l h) q.2))
      (V ×ˢ Icc l h) (p₀, t₀)) :
    ∃ (R : Set P) (T : Set ℝ) (Y : P × (ℝ × ℝ) → Euclidean r →L[ℝ] Euclidean r),
      IsOpen R ∧ p₀ ∈ R ∧ IsOpen T ∧ t₀ ∈ T ∧
      ContDiffOn ℝ ∞ Y (R ×ˢ (T ×ˢ T)) ∧
      ∃ hU' : ∀ p ∈ V ∩ R, MapsTo (c p) (T ∩ Icc l h) U,
        ∀ p (hp : p ∈ V ∩ R) (s t : Icc l h) (hs : (s : ℝ) ∈ T) (ht : (t : ℝ) ∈ T)
          (x : Euclidean r),
        transport C (c p) ⟨s, hsub s.property⟩ ⟨t, hsub t.property⟩
          ((e.basis ⟨c p s, hU' p hp ⟨hs, s.property⟩⟩).equivFun.symm x) =
        (e.basis ⟨c p t, hU' p hp ⟨ht, t.property⟩⟩).equivFun.symm (Y (p, s, t) x) := by
  obtain ⟨D, hD, hptD, A, hAcd, hAeq⟩ := hA
  have hlive := (hcover.and hAeq)
  obtain ⟨R₀, T₀, hR₀, hpR₀, hT₀, htT₀, hrect⟩ :=
    mem_nhds_prod_iff'.mp (eventually_nhdsWithin_iff.mp hlive)
  let basis : Module.Basis (Fin r) ℝ (Euclidean r) := Pi.basisFun ℝ (Fin r)
  have hIVP (j : Fin r) := smoothLinearIVP_local A D hD hAcd hptD (basis j)
  choose Tj Vj hTj htTj hconnj hVj hqVj Yj hYj heqj using hIVP
  let lift (j : Fin r) (q : P × (ℝ × ℝ)) : ℝ × ((ℝ × Euclidean r) × P) :=
    (q.2.2, ((q.2.1, basis j), q.1))
  have hLift (j : Fin r) : ContDiff ℝ ∞ (lift j) := by
    exact contDiff_snd.snd.prodMk ((contDiff_snd.fst.prodMk contDiff_const).prodMk contDiff_fst)
  let N := ⋂ j, lift j ⁻¹' (Tj j ×ˢ Vj j)
  have hN : IsOpen N :=
    isOpen_iInter_of_finite fun j => ((hTj j).prod (hVj j)).preimage (hLift j).continuous
  have hptN : (p₀, t₀, t₀) ∈ N :=
    mem_iInter.mpr fun j => ⟨htTj j, hqVj j⟩
  obtain ⟨R₁, T₁, hR₁, hpR₁, hT₁, htT₁, hsub₁⟩ :=
    mem_nhds_prod_iff'.mp (hN.mem_nhds hptN)
  obtain ⟨Ts, Tt, hTs, htTs, hTt, htTt, hsub₂⟩ :=
    mem_nhds_prod_iff'.mp (hT₁.mem_nhds htT₁)
  have hInt : T₀ ∩ Ts ∩ Tt ∈ 𝓝 t₀ :=
    ((hT₀.inter hTs).inter hTt).mem_nhds ⟨⟨htT₀, htTs⟩, htTt⟩
  obtain ⟨lo, hi, ht, hsubT⟩ := mem_nhds_iff_exists_Ioo_subset.mp hInt
  let R := R₀ ∩ R₁
  let T := Ioo lo hi
  have htoN : R ×ˢ (T ×ˢ T) ⊆ N := by
    intro q hq
    exact hsub₁ ⟨hq.1.2, hsub₂ ⟨(hsubT hq.2.1).1.2, (hsubT hq.2.2).2⟩⟩
  let Z : P × (ℝ × ℝ) → Matrix (Fin r) (Fin r) ℝ :=
    fun q i j => Yj j (lift j q) i
  have hZ : ContDiffOn ℝ ∞ Z (R ×ˢ (T ×ˢ T)) := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    let ev : Euclidean r →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact ev.contDiff.comp_contDiffOn
      ((hYj j).comp (hLift j).contDiffOn (fun q hq => mem_iInter.mp (htoN hq) j))
  refine ⟨R, T, fun q => vectorAction (Z q), hR₀.inter hR₁, ⟨hpR₀, hpR₁⟩,
    isOpen_Ioo, ht, contDiffOn_vectorAction hZ, ?_⟩
  have hU' (p : P) (hp : p ∈ V ∩ R) : MapsTo (c p) (T ∩ Icc l h) U :=
    fun z hz => (hrect (show (p, z) ∈ R₀ ×ˢ T₀ from ⟨hp.2.1, (hsubT hz.1).1.1⟩)
      (show (p, z) ∈ V ×ˢ Icc l h from ⟨hp.1, hz.2⟩)).1
  refine ⟨hU', ?_⟩
  intro p hp s t hs htT x
  let q : P × (ℝ × ℝ) := (p, s, t)
  have hqj (j : Fin r) (z : ℝ) (hz : z ∈ T) :
      lift j (p, s, z) ∈ Tj j ×ˢ Vj j :=
    mem_iInter.mp (htoN (show (p, (s : ℝ), z) ∈ R ×ˢ (T ×ˢ T) from ⟨hp.2, hs, hz⟩)) j
  have heach (j : Fin r) :
      transport C (c p) ⟨s, hsub s.property⟩ ⟨t, hsub t.property⟩
        ((e.basis ⟨c p s, hU' p hp ⟨hs, s.property⟩⟩).equivFun.symm (basis j)) =
      (e.basis ⟨c p t, hU' p hp ⟨htT, t.property⟩⟩).equivFun.symm (Yj j (lift j q)) := by
    let data := ((s.val, basis j), p)
    have hdata : data ∈ Vj j := (hqj j t htT).2
    have he := heqj j data hdata
    apply transport_eq_localSolution C c hsub p (hc₁ p hp.1) e ordConnected_Ioo
      (hU' p hp) s t hs htT (basis j) (fun z => Yj j (z, data))
    · exact (hYj j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun z hz => ⟨(hqj j z hz).1, hdata⟩)
    · exact he.2.1
    · intro z hz
      have hAz := (hrect (show (p, z) ∈ R₀ ×ˢ T₀ from ⟨hp.2.1, (hsubT hz.1).1.1⟩)
        (show (p, z) ∈ V ×ˢ Icc l h from ⟨hp.1, hz.2⟩)).2
      simpa only [data, hAz] using (he.2.2 z (hqj j z hz.1).1).2
  obtain ⟨L, hLeq, _⟩ := transport_equiv.{u,v,w} C (c p)
    ⟨s, hsub s.property⟩ ⟨t, hsub t.property⟩
  let sourceBasis := (e.basis ⟨c p s, hU' p hp ⟨hs, s.property⟩⟩).equivFun
  let targetBasis := (e.basis ⟨c p t, hU' p hp ⟨htT, t.property⟩⟩).equivFun
  let lhs := L.toLinearMap.comp sourceBasis.symm.toLinearMap
  let rhs := targetBasis.symm.toLinearMap.comp (vectorAction (Z q)).toLinearMap
  have hmaps : lhs = rhs := by
    apply basis.ext
    intro j
    change L (sourceBasis.symm (basis j)) = targetBasis.symm (vectorAction (Z q) (basis j))
    rw [hLeq, heach j]
    congr 1
    ext i
    change Yj j (lift j q) i = (Z q).mulVec (basis j) i
    rw [show basis j = Pi.single j 1 from Pi.basisFun_apply ℝ (Fin r) j]
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [Z]
    · intro k _ hkj
      rw [Pi.single_eq_of_ne hkj, mul_zero]
    · simp
  exact (hLeq _).symm.trans (LinearMap.congr_fun hmaps x)

section LinearFormula

variable {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness of a family of linear maps specified by its action. -/
private def HasSmoothLinearFormulaAt (f : X → F → F) (D : Set X) (x : X) : Prop :=
  ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ L : X → F →L[ℝ] F,
    ContDiffOn ℝ ∞ L W ∧ ∀ᶠ q in 𝓝[D] x, ∀ v, f q v = L q v

private theorem HasSmoothLinearFormulaAt.congr {f g : X → F → F} {D : Set X} {x : X}
    (hf : HasSmoothLinearFormulaAt f D x) (he : ∀ᶠ q in 𝓝[D] x, ∀ v, g q v = f q v) :
    HasSmoothLinearFormulaAt g D x := by
  obtain ⟨W, ho, hx, L, hs, hL⟩ := hf
  refine ⟨W, ho, hx, L, hs, ?_⟩
  filter_upwards [hL, he] with q hq hq' v
  exact (hq' v).trans (hq v)

private theorem HasSmoothLinearFormulaAt.comp {f g : X → F → F} {D : Set X} {x : X}
    (hf : HasSmoothLinearFormulaAt f D x) (hg : HasSmoothLinearFormulaAt g D x) :
    HasSmoothLinearFormulaAt (fun q v => f q (g q v)) D x := by
  obtain ⟨Wf, hWf, hxf, Lf, hLf, heqf⟩ := hf
  obtain ⟨Wg, hWg, hxg, Lg, hLg, heqg⟩ := hg
  refine ⟨Wf ∩ Wg, hWf.inter hWg, ⟨hxf, hxg⟩, fun q => (Lf q).comp (Lg q),
    (hLf.mono inter_subset_left).clm_comp (hLg.mono inter_subset_right), ?_⟩
  filter_upwards [heqf, heqg] with q hq hq' v
  rw [hq, hq']
  rfl

private theorem HasSmoothLinearFormulaAt.pullback {f : X → F → F} {D : Set X} {K : Set Y}
    {y : Y} {g : Y → X} (hf : HasSmoothLinearFormulaAt f D (g y))
    (hg : ContDiff ℝ ∞ g) (hlim : Tendsto g (𝓝[K] y) (𝓝[D] (g y))) :
    HasSmoothLinearFormulaAt (f ∘ g) K y := by
  obtain ⟨W, ho, hx, L, hs, hL⟩ := hf
  exact ⟨g ⁻¹' W, ho.preimage hg.continuous, hx, L ∘ g,
    hs.comp hg.contDiffOn (fun _ hq => hq), hlim.eventually hL⟩

private theorem HasSmoothLinearFormulaAt.apply_vector {f : X → F → F} {D : Set X} {x : X}
    (hf : HasSmoothLinearFormulaAt f D x) (v : F) :
    HasSmoothExtensionAt (fun q : X × F => f q.1 q.2) (D ×ˢ univ) (x, v) := by
  obtain ⟨W, hW, hxW, L, hL, heq⟩ := hf
  refine ⟨W ×ˢ univ, hW.prod isOpen_univ, ⟨hxW, mem_univ _⟩, fun q => L q.1 q.2,
    (hL.comp contDiff_fst.contDiffOn (fun _ hq => hq.1)).clm_apply contDiff_snd.contDiffOn, ?_⟩
  have hlim : Tendsto (Prod.fst : X × F → X) (𝓝[D ×ˢ univ] (x, v)) (𝓝[D] x) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hq => hq.1)
  filter_upwards [hlim.eventually heq] with q hq
  exact (hq q.2).symm

end LinearFormula

section FamilyCharts
variable {P : Type z} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a b : ℝ} (γ : P → PiecewiseSmoothPath S a b) (V : Set P)

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private theorem contOn_representatives
    (hγ : ContinuousOn (fun q : P × Icc a b => γ q.1 q.2) (V ×ˢ univ)) {l h : ℝ} :
    ContinuousOn (fun q : P × ℝ => (γ q.1).toPiecewiseC1Curve q.2) (V ×ˢ Icc l h) := by
  let ab := (γ 0).ordered
  let lift : P × ℝ → P × Icc a b := fun q => (q.1, projIcc a b ab q.2)
  exact hγ.comp (continuous_fst.prodMk ((continuous_projIcc (h := ab)).comp continuous_snd)).continuousOn
    (fun q hq => ⟨hq.1, mem_univ _⟩)

omit [FiniteDimensional ℝ P] in
private theorem smoothFamilyPiece_coordinateC1 {l h : ℝ} (hγ : SmoothFamilyPiece γ V l h)
    (p : P) (hp : p ∈ V) : CoordinateC1On S (γ p).toPiecewiseC1Curve (Icc l h) := by
  intro t ht
  obtain ⟨d, hd, hdt⟩ := S.smoothStructure.property.1.1 ((γ p).toPiecewiseC1Curve t)
  obtain ⟨W, hW, hpt, F, hF, heq⟩ := hγ p hp t ht d hd hdt
  let f : ℝ → P × ℝ := fun z => (p, z)
  have hlim : Tendsto f (𝓝[Icc l h] t) (𝓝[V ×ˢ Icc l h] (p, t)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (continuous_const.prodMk continuous_id).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ⟨hp, hz⟩
  have hf := heq.comp_tendsto hlim
  refine ⟨d, hd, hdt, F ∘ f, ?_, hf.eq_of_nhdsWithin ht, hf.symm⟩
  exact ((hF.contDiffAt (hW.mem_nhds hpt)).of_le (by simp)).comp t
    (contDiffAt_const.prodMk contDiffAt_id)

private theorem frame_basis_coordinates (i : ι) (p : M) (hp : p ∈ B.baseSet i) :
    ((SmoothManifolds.ConstantRankBundles.trivializationFrame B i).basis ⟨p, hp⟩).equivFun =
      B.fiberCoordinates i p hp := by
  ext x j
  rfl

private theorem fiberCast_trivialization_symm (i : ι) {p q : M} (h : p = q)
    (x : Euclidean r) :
    fiberCast h ((B.trivialization i).symm p x) = (B.trivialization i).symm q x := by
  cases h
  rfl

private theorem trivialization_fiberCast (i : ι) {p q : M} (h : p = q) (x : E p) :
    ((B.trivialization i) ⟨q, fiberCast h x⟩).2 = ((B.trivialization i) ⟨p, x⟩).2 := by
  cases h
  rfl

private noncomputable def coordinateTransport (C : BundleConnection B)
    (γ : P → PiecewiseSmoothPath S a b) (i j : ι) (p : P) (s t : Icc a b) (x : Euclidean r) :
    Euclidean r :=
  ((B.trivialization j) ⟨γ p t, parallelTransportAt C (γ p) s t
    ((B.trivialization i).symm (γ p s) x)⟩).2

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private theorem coordinateTransport_representative (C : BundleConnection B)
    (γ : P → PiecewiseSmoothPath S a b) (i j : ι) (p : P) (s t : Icc a b) (x : Euclidean r) :
    coordinateTransport C γ i j p s t x =
      ((B.trivialization j) ⟨(γ p).toPiecewiseC1Curve t,
        transport C (γ p).toPiecewiseC1Curve s t
          ((B.trivialization i).symm ((γ p).toPiecewiseC1Curve s) x)⟩).2 := by
  simp only [coordinateTransport, parallelTransportAt, fiberCast_trivialization_symm,
    trivialization_fiberCast]

private theorem sameFrameLocal (C : BundleConnection B)
    (hγ : ContinuousOn (fun q : P × Icc a b => γ q.1 q.2) (V ×ˢ univ))
    {l h : ℝ} (hsub : Icc l h ⊆ Icc a b) (hhl : l ≤ h)
    (hpiece : SmoothFamilyPiece γ V l h)
    {p₀ : P} (hp₀ : p₀ ∈ V) {t₀ : Icc a b} (ht₀ : (t₀ : ℝ) ∈ Icc l h)
    (i : ι) (hi : γ p₀ t₀ ∈ B.baseSet i) :
    ∃ (R : Set P) (T : Set ℝ) (Y : P × (ℝ × ℝ) → Euclidean r →L[ℝ] Euclidean r),
      IsOpen R ∧ p₀ ∈ R ∧ IsOpen T ∧ (t₀ : ℝ) ∈ T ∧
      ContDiffOn ℝ ∞ Y (R ×ˢ (T ×ˢ T)) ∧
      (∀ p ∈ V ∩ R, ∀ t : Icc a b, (t : ℝ) ∈ T ∩ Icc l h → γ p t ∈ B.baseSet i) ∧
      ∀ p ∈ V ∩ R, ∀ s t : Icc a b, (s : ℝ) ∈ T ∩ Icc l h → (t : ℝ) ∈ T ∩ Icc l h →
        ∀ x, coordinateTransport C γ i i p s t x = Y (p, s, t) x := by
  let c : P → PiecewiseC1Curve S a b := fun p => (γ p).toPiecewiseC1Curve
  have hc := contOn_representatives γ V hγ (l := l) (h := h)
  have hslot : c p₀ t₀ ∈ B.baseSet i := by
    dsimp only [c]
    rwa [PiecewiseSmoothPath.toPiecewiseC1Curve_apply]
  have hopen : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸
    (B.trivialization i).open_baseSet
  have hgc : ∀ᶠ q : P × ℝ in 𝓝[V ×ˢ Icc l h] (p₀, (t₀ : ℝ)), c q.1 q.2 ∈ B.baseSet i :=
    (hc (p₀, (t₀ : ℝ)) ⟨hp₀, ht₀⟩).eventually (hopen.mem_nhds hslot)
  rcases lt_or_eq_of_le hhl with hlt | heq
  · obtain ⟨d, hd, hdt⟩ := S.smoothStructure.property.1.1 (c p₀ t₀)
    let e := SmoothManifolds.ConstantRankBundles.trivializationFrame B i
    have hc₁ (p : P) (hp : p ∈ V) : CoordinateC1On S (c p) (Icc l h) :=
      smoothFamilyPiece_coordinateC1 γ V hpiece p hp
    have hA := smooth_matrixAlong C e (fun p => c p) V hlt hc hc₁ hd hp₀ ht₀ hslot hdt
      (hpiece p₀ hp₀ t₀ ht₀ d hd hdt)
    obtain ⟨R, T, Y, hR, hpR, hT, htT, hY, hcov, hy⟩ :=
      smoothFrameODE C c V hsub hc₁ e hgc hA
    refine ⟨R, T, Y, hR, hpR, hT, htT, hY, ?_, ?_⟩
    · intro p hp t ht
      have hh := hcov p hp ht
      simpa only [c, PiecewiseSmoothPath.toPiecewiseC1Curve_apply] using hh
    · intro p hp s t hs ht x
      have hh := hy p hp ⟨s, hs.2⟩ ⟨t, ht.2⟩ hs.1 ht.1 x
      have hsi : c p s ∈ B.baseSet i := hcov p hp hs
      have hti : c p t ∈ B.baseSet i := hcov p hp ht
      change transport C (c p) s t ((e.basis ⟨c p s, hsi⟩).equivFun.symm x) =
        (e.basis ⟨c p t, hti⟩).equivFun.symm (Y (p, s, t) x) at hh
      simp only [e, frame_basis_coordinates, SmoothVectorBundle.fiberCoordinates_symm_apply] at hh
      rw [coordinateTransport_representative, hh, ← SmoothVectorBundle.fiberCoordinates_symm_apply B i _ hti,
        ← SmoothVectorBundle.fiberCoordinates_apply B i _ hti, LinearEquiv.apply_symm_apply]
  · obtain ⟨R, T, hR, hpR, hT, htT, hprod⟩ :=
      mem_nhds_prod_iff'.mp (eventually_nhdsWithin_iff.mp hgc)
    have hpw (p : P) (hp : p ∈ V ∩ R) (t : Icc a b) (ht : (t : ℝ) ∈ T ∩ Icc l h) :
        γ p t ∈ B.baseSet i := by
      have hprev := hprod (show (p, (t : ℝ)) ∈ R ×ˢ T from ⟨hp.2, ht.1⟩)
        (show (p, (t : ℝ)) ∈ V ×ˢ Icc l h from ⟨hp.1, ht.2⟩)
      simpa only [c, PiecewiseSmoothPath.toPiecewiseC1Curve_apply] using hprev
    refine ⟨R, T, fun _ => ContinuousLinearMap.id ℝ _, hR, hpR, hT, htT, contDiffOn_const, hpw, ?_⟩
    intro p hp s t hs ht x
    have hst : s = t := Subtype.ext (le_antisymm
      (hs.2.2.trans (heq.ge.trans ht.2.1)) (ht.2.2.trans (heq.ge.trans hs.2.1)))
    subst t
    simp only [coordinateTransport, parallelTransportAt_self, ContinuousLinearMap.id_apply]
    rw [← SmoothVectorBundle.fiberCoordinates_symm_apply B i _ (hpw p hp s hs),
      ← SmoothVectorBundle.fiberCoordinates_apply B i _ (hpw p hp s hs),
      LinearEquiv.apply_symm_apply]

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private theorem fixedTime_tendsto {V : Set P} {J : Set ℝ} {p : P} {t : ℝ} (ht : t ∈ J) :
    Tendsto (fun q : P => (q, t)) (𝓝[V] p) (𝓝[V ×ˢ J] (p, t)) :=
  (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin
    (fun _ hq => ⟨hq, ht⟩)

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private theorem chart_mem_of_param (hγ : ContinuousOn (fun q : P × Icc a b => γ q.1 q.2) (V ×ˢ univ))
    {p : P} (hp : p ∈ V) (t : Icc a b) (i : ι) (hi : γ p t ∈ B.baseSet i) :
    ∀ᶠ q in 𝓝[V] p, γ q t ∈ B.baseSet i := by
  have ho : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  exact ((hγ.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hq => ⟨hq, mem_univ t⟩)) p hp).eventually (ho.mem_nhds hi)

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private theorem chart_mem_of_piece (hγ : ContinuousOn (fun q : P × Icc a b => γ q.1 q.2) (V ×ˢ univ))
    {l h : ℝ} {p : P} (hp : p ∈ V) {t : Icc a b}
    (ht : (t : ℝ) ∈ Icc l h) (i : ι) (hi : γ p t ∈ B.baseSet i) :
    ∀ᶠ q : P × ℝ in 𝓝[V ×ˢ Icc l h] (p, (t : ℝ)),
      γ q.1 (projIcc a b (γ q.1).ordered q.2) ∈ B.baseSet i := by
  have ho : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  have hcont := contOn_representatives γ V hγ (l := l) (h := h)
  have hic : (γ p).toPiecewiseC1Curve t ∈ B.baseSet i := by simpa using hi
  exact (hcont (p, (t : ℝ)) ⟨hp, ht⟩).eventually (ho.mem_nhds hic)

omit [FiniteDimensional ℝ P] in
private theorem coordinateFrameChange_smooth
    (hγ : ContinuousOn (fun q : P × Icc a b => γ q.1 q.2) (V ×ˢ univ))
    {l h : ℝ} (hpiece : SmoothFamilyPiece γ V l h)
    {p : P} (hp : p ∈ V) {t : Icc a b} (ht : (t : ℝ) ∈ Icc l h)
    (i j : ι) (hi : γ p t ∈ B.baseSet i) (hj : γ p t ∈ B.baseSet j) :
    HasSmoothLinearFormulaAt (fun q : P × ℝ => frameChange B i j
      (γ q.1 (projIcc a b (γ q.1).ordered q.2))) (V ×ˢ Icc l h) (p, (t : ℝ)) := by
  let c : P × ℝ → M := fun q => (γ q.1).toPiecewiseC1Curve q.2
  have hct : c (p, (t : ℝ)) = γ p t := (γ p).toPiecewiseC1Curve_apply t
  obtain ⟨d, hd, hdt⟩ := S.smoothStructure.property.1.1 (c (p, (t : ℝ)))
  obtain ⟨W, hW, htW, F, hF, heq⟩ := frameChange_hasSmoothExtension c (V ×ˢ Icc l h)
    ⟨hp, ht⟩ (contOn_representatives γ V hγ _ ⟨hp, ht⟩) i j
    (hct.symm ▸ hi) (hct.symm ▸ hj) hd hdt (hpiece p hp t ht d hd hdt)
  refine ⟨W, hW, htW, F, hF, ?_⟩
  filter_upwards [heq] with q hq x
  exact congrArg (fun f : Euclidean r →L[ℝ] Euclidean r => f x) hq.symm

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private theorem coordinateTransport_self_change (C : BundleConnection B)
    (p : P) (t : Icc a b) (i j : ι) (hi : γ p t ∈ B.baseSet i) (hj : γ p t ∈ B.baseSet j)
    (x : Euclidean r) :
    coordinateTransport C γ i j p t t x = frameChange B i j (γ p t) x := by
  rw [frameChange_apply i j hi hj, coordinateTransport, parallelTransportAt_self]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private theorem coordinateTransport_comp_change (C : BundleConnection B)
    (p : P) (s u t : Icc a b) (j i k : ι) (hiu : γ p u ∈ B.baseSet i)
    (hit : γ p t ∈ B.baseSet i) (hkt : γ p t ∈ B.baseSet k) (x : Euclidean r) :
    coordinateTransport C γ j k p s t x =
      frameChange B i k (γ p t)
        (coordinateTransport C γ i i p u t (coordinateTransport C γ j i p s u x)) := by
  rw [frameChange_apply i k hit hkt]
  let toFrame := B.trivialization i
  have hu : γ p u ∈ toFrame.baseSet := B.trivialization_baseSet i |>.symm ▸ hiu
  have ht : γ p t ∈ toFrame.baseSet := B.trivialization_baseSet i |>.symm ▸ hit
  simp only [coordinateTransport]
  rw [toFrame.symm_apply_apply_mk hu, toFrame.symm_apply_apply_mk ht, parallelTransportAt_comp]

omit [FiniteDimensional ℝ P] in
private theorem extendTerminalTime (C : BundleConnection B)
    (hγ : ContinuousOn (fun q : P × Icc a b => γ q.1 q.2) (V ×ˢ univ))
    {l h : ℝ} (hsub : Icc l h ⊆ Icc a b) (hpiece : SmoothFamilyPiece γ V l h)
    {p : P} (hp : p ∈ V) (s u t : Icc a b) (j i k : ι) (hkt : γ p t ∈ B.baseSet k)
    {R : Set P} {T : Set ℝ} (hR : IsOpen R) (hpR : p ∈ R) (hT : IsOpen T)
    (hu : (u : ℝ) ∈ T ∩ Icc l h) (ht : (t : ℝ) ∈ T ∩ Icc l h)
    (Y : P × (ℝ × ℝ) → Euclidean r →L[ℝ] Euclidean r)
    (hY : ContDiffOn ℝ ∞ Y (R ×ˢ (T ×ˢ T)))
    (hchart : ∀ p ∈ V ∩ R, ∀ t : Icc a b, (t : ℝ) ∈ T ∩ Icc l h → γ p t ∈ B.baseSet i)
    (hflow : ∀ p ∈ V ∩ R, ∀ s t : Icc a b, (s : ℝ) ∈ T ∩ Icc l h → (t : ℝ) ∈ T ∩ Icc l h →
        ∀ x, coordinateTransport C γ i i p s t x = Y (p, s, t) x)
    (hin : HasSmoothLinearFormulaAt (fun q => coordinateTransport C γ j i q s u) V p) :
    HasSmoothLinearFormulaAt (fun q : P × ℝ => coordinateTransport C γ j k q.1 s
      (projIcc a b (γ q.1).ordered q.2)) (V ×ˢ Icc l h) (p, (t : ℝ)) := by
  let D := V ×ˢ Icc l h
  have hit := hchart p ⟨hp, hpR⟩ t ht
  have htrans := coordinateFrameChange_smooth γ V hγ hpiece hp ht.2 i k hit hkt
  have hlim : Tendsto (Prod.fst : P × ℝ → P) (𝓝[D] (p, (t : ℝ))) (𝓝[V] p) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hq => hq.1)
  have hin' := hin.pullback contDiff_fst hlim
  let F : P × ℝ → Euclidean r →L[ℝ] Euclidean r := fun q => Y (q.1, u, q.2)
  have hF : ContDiffOn ℝ ∞ F (R ×ˢ T) :=
    hY.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
      (fun _ hq => ⟨hq.1, hu.1, hq.2⟩)
  have hform : HasSmoothLinearFormulaAt (fun q x => F q x) D (p, (t : ℝ)) :=
    ⟨R ×ˢ T, hR.prod hT, ⟨hpR, ht.1⟩, F, hF, Eventually.of_forall (fun _ _ => rfl)⟩
  apply (htrans.comp (hform.comp hin')).congr
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((hR.prod hT).mem_nhds ⟨hpR, ht.1⟩),
    chart_mem_of_piece γ V hγ hp ht.2 k hkt] with q hq hqRT hk x
  let τ := projIcc a b (γ q.1).ordered q.2
  have hτ : (τ : ℝ) = q.2 := congrArg Subtype.val (projIcc_of_mem _ (hsub hq.2))
  have htq : (τ : ℝ) ∈ T ∩ Icc l h := hτ.symm ▸ ⟨hqRT.2, hq.2⟩
  have hqiU := hchart q.1 ⟨hq.1, hqRT.1⟩ u hu
  have hqiT := hchart q.1 ⟨hq.1, hqRT.1⟩ τ htq
  rw [coordinateTransport_comp_change γ C q.1 s u τ j i k hqiU hqiT hk,
    hflow q.1 ⟨hq.1, hqRT.1⟩ u τ hu htq]
  simp only [Function.comp_apply, F, hτ]
  rfl

end FamilyCharts

end ChartEquation

/-- Local equivalence along a compact interval propagates a property to
the entire interval by connectedness in the relative topology. -/
private theorem propagate_in_piece {l h : ℝ} (Q : ℝ → Prop)
    (hlocal : ∀ t ∈ Icc l h, ∃ T : Set ℝ, IsOpen T ∧ t ∈ T ∧
      ∀ u ∈ T ∩ Icc l h, (Q u ↔ Q t))
    {s : ℝ} (hs : s ∈ Icc l h) (hQs : Q s) :
    ∀ t ∈ Icc l h, Q t := by
  let J := Icc l h
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let L : Set J := {t | Q t}
  have hclopen : IsClopen L := by
    constructor
    · rw [← isOpen_compl_iff]
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      obtain ⟨T, hT, htT, hh⟩ := hlocal t t.property
      apply Filter.mem_of_superset ((hT.preimage continuous_subtype_val).mem_nhds htT)
      intro u hu
      exact fun hQu => ht ((hh u ⟨hu, u.property⟩).mp hQu)
    · apply isOpen_iff_mem_nhds.mpr
      intro t ht
      obtain ⟨T, hT, htT, hh⟩ := hlocal t t.property
      apply Filter.mem_of_superset ((hT.preimage continuous_subtype_val).mem_nhds htT)
      intro u hu
      exact (hh u ⟨hu, u.property⟩).mpr ht
  have hall := hclopen.eq_univ ⟨⟨s, hs⟩, hQs⟩
  exact fun t ht => show (⟨t, ht⟩ : J) ∈ L from hall.symm ▸ mem_univ _

/-- Smooth dependence on the external parameter, initial vector, and
terminal time on each of finitely many common smooth path pieces. -/
theorem parallelTransportAt_smooth : SmoothTransportStatement.{u,v,w,z} := by
  classical
  intro n r kind M _ S ι E _ _ _ B P _ _ _ a b C γ V hV hγ m node hmono ha hb
    hpce s piece j k p hp t ht hjs hkt x
  let J := fun i : Fin (m + 1) => Icc (node i.castSucc) (node i.succ)
  have hJsub (i : Fin (m + 1)) : J i ⊆ Icc a b := by
    intro z hz
    exact ⟨ha ▸ (hmono (Fin.zero_le i.castSucc)).trans hz.1,
      hb ▸ hz.2.trans (hmono (Fin.le_last i.succ))⟩
  have hJcover : ∀ z ∈ Icc a b, ∃ i, z ∈ J i := by
    intro z hz
    apply P202.Geometry.ParallelTransport.propagate_on_partition node hmono (fun q => ∃ i, q ∈ J i)
    · exact fun i _ _ _ _ hh => ⟨i, hh⟩
    · exact left_mem_Icc.mpr (hmono (Fin.zero_le _))
    · exact ⟨0, le_rfl, hmono (Fin.castSucc_le_succ (0 : Fin (m + 1)))⟩
    · simpa only [ha, hb] using hz
  let ab := (γ p).ordered
  let mkTime := projIcc a b ab
  have htime (v : Icc a b) : mkTime v = v := projIcc_of_mem ab v.property
  let Good : ℝ → Prop := fun z => ∀ i : ι, γ p (mkTime z) ∈ B.baseSet i →
    HasSmoothLinearFormulaAt (fun q => coordinateTransport C γ j i q s (mkTime z)) V p
  have hgoodS : Good s := by
    intro i hi
    rw [htime s] at hi ⊢
    obtain ⟨l, hl⟩ := hJcover s s.property
    have hframe := coordinateFrameChange_smooth γ V hγ (hpce l) hp hl j i hjs hi
    have hfix := hframe.pullback (g := fun q : P => (q, (s : ℝ)))
      (contDiff_id.prodMk contDiff_const) (fixedTime_tendsto hl)
    apply hfix.congr
    filter_upwards [chart_mem_of_param γ V hγ hp s j hjs, chart_mem_of_param γ V hγ hp s i hi]
      with q hqj hqi y
    simpa only [Function.comp_apply, projIcc_of_mem (γ q).ordered s.property] using
      coordinateTransport_self_change γ C q s j i hqj hqi y
  have hgoodPiece (l : Fin (m + 1)) : ∀ u ∈ J l, Good u → ∀ v ∈ J l, Good v := by
    apply propagate_in_piece Good
    intro v hv
    let vt := mkTime v
    have hvt : (vt : ℝ) = v := congrArg Subtype.val (projIcc_of_mem ab (hJsub l hv))
    have hvtJ : (vt : ℝ) ∈ J l := hvt.symm ▸ hv
    obtain ⟨i, hi⟩ := B.covers (γ p vt)
    obtain ⟨R, T, Y, hR, hpR, hT, hvT, hY, hc, hflow⟩ :=
      sameFrameLocal γ V C hγ (hJsub l) (hmono (Fin.castSucc_le_succ l))
        (hpce l) hp hvtJ i hi
    refine ⟨T, hT, hvt ▸ hvT, ?_⟩
    have hspread (u₁ u₂ : ℝ) (hu₁ : u₁ ∈ T ∩ J l) (hu₂ : u₂ ∈ T ∩ J l) :
        Good u₁ → Good u₂ := by
      intro hg out hout
      let t₁ := mkTime u₁
      let t₂ := mkTime u₂
      have h₁ : (t₁ : ℝ) = u₁ := congrArg Subtype.val (projIcc_of_mem ab (hJsub l hu₁.2))
      have h₂ : (t₂ : ℝ) = u₂ := congrArg Subtype.val (projIcc_of_mem ab (hJsub l hu₂.2))
      have h₁' : (t₁ : ℝ) ∈ T ∩ J l := h₁.symm ▸ hu₁
      have h₂' : (t₂ : ℝ) ∈ T ∩ J l := h₂.symm ▸ hu₂
      have h₁i := hc p ⟨hp, hpR⟩ t₁ h₁'
      have hmid := extendTerminalTime γ V C hγ (hJsub l) (hpce l) hp s t₁ t₂
        j i out hout hR hpR hT h₁' h₂' Y hY hc hflow (hg i h₁i)
      have hfix := hmid.pullback (g := fun q : P => (q, (t₂ : ℝ)))
        (contDiff_id.prodMk contDiff_const) (fixedTime_tendsto h₂'.2)
      apply hfix.congr
      exact Eventually.of_forall fun q y => by
        change coordinateTransport C γ j out q s t₂ y =
          coordinateTransport C γ j out q s (projIcc a b (γ q).ordered (t₂ : ℝ)) y
        rw [projIcc_of_mem (γ q).ordered t₂.property]
    intro u hu
    have hv' : v ∈ T ∩ J l := ⟨hvt ▸ hvT, hv⟩
    exact ⟨hspread u v hu hv', hspread v u hv' hu⟩
  have hgood : ∀ z ∈ Icc a b, Good z := by
    have hh := P202.Geometry.ParallelTransport.propagate_on_partition node hmono Good
      hgoodPiece (show (s : ℝ) ∈ Icc (node 0) (node (Fin.last (m + 1))) by
        rw [ha, hb]; exact s.property) hgoodS
    simpa only [ha, hb] using hh
  obtain ⟨i, hi⟩ := B.covers (γ p t)
  obtain ⟨R, T, Y, hR, hpR, hT, htT, hY, hchart, hflow⟩ :=
    sameFrameLocal γ V C hγ (hJsub piece) (hmono (Fin.castSucc_le_succ piece))
      (hpce piece) hp ht i hi
  have hinput := hgood t t.property i (show γ p (mkTime t) ∈ B.baseSet i by simpa only [htime t] using hi)
  rw [htime t] at hinput
  have hf := extendTerminalTime γ V C hγ (hJsub piece) (hpce piece) hp s t t
    j i k hkt hR hpR hT ⟨htT, ht⟩ ⟨htT, ht⟩ Y hY hchart hflow hinput
  simpa only [coordinateTransport, transportAtValue_eq] using hf.apply_vector x

theorem exists_smooth_parallelFrame : ParallelFrameStatement.{u,v,w} :=
  smooth_parallelFrame_of_smoothTransport parallelTransportAt_smooth.{u,v,w,0}

end Geo0702
