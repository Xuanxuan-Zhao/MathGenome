import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PointedFlows
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_A03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_A04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.VolumeLower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciBounds
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GreenDivergenceCore

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Manifold
namespace IndexGeometry.GEO12.PointedFlows
open _root_.IndexGeometry.GEO12.Geometry RicciFlow FixedAtlas ReferenceSlice VolumeLower _root_.IndexGeometry.GEO12.Pointed
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold}

theorem eqJet (g : RiemannianMetric M) (k : ℕ) :
    jet g (curvatureForm g) k = RicciBounds.jet g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [jet, ih]; funext x v; rw [RicciBounds.jet]; rfl

theorem opBound (g : RiemannianMetric M) (k : ℕ) {C : ℝ}
    (hc : ∀ x, RicciBounds.jetNorm g k x ≤ C) :
    Bound g (jet g (curvatureForm g) k) ((M.dim : ℝ)^(4+k) * C) := by
  classical
  rw [eqJet]
  intro x v
  obtain ⟨b,hb⟩ := frame_dual g x
  have res : RicciBounds.Resolves g x b := by
    intro F h h'
    let B : TensorCalculus.BilinearField M :=
      Function.update 0 x (RicciBounds.bilinearize (x := x) F h h')
    have e := frame_trace g x B b hb
    simp only [B, Function.update_self] at e
    exact e
  let T := (RicciBounds.jets g k).val x
  have ev : v = fun i => ∑ j, b.repr (v i) j • b j := funext fun i => (b.sum_repr _).symm
  rw [← RicciBounds.jets_apply]
  change |T v| ≤ _
  conv_lhs => rw [ev, T.map_sum (α := fun _ => Fin M.dim)
    (fun i j => b.repr (v i) j • b j)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _I : Fin (4+k) → Fin M.dim, C * ∏ i, size g x (v i))
  · refine Finset.sum_le_sum fun I _ => ?_
    rw [T.map_smul_univ (fun i => b.repr (v i) (I i)) (fun i => b (I i)), smul_eq_mul,
      abs_mul, Finset.abs_prod, mul_comm]
    have h := (RicciBounds.jet_component g res k I).trans (hc x)
    refine mul_le_mul (by simpa only [T, RicciBounds.jets_apply, Function.comp_def] using h) ?_
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans h)
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    change |b.coord (I i) (v i)| ≤ _
    rw [hb]
    refine (metric_pair g x _ _).trans ?_
    simp [size, ← hb]
  · simp [mul_assoc]

theorem controls (n : ℕ) (K δ : ℝ) (hd : 0 < δ) :
    ∃ A : ℕ → ℝ, ∀ {X : Manifold}, X.dim = n → Closed X →
    ∀ (g : ℝ → RiemannianMetric X) (U D : Set ℝ) (s : ℝ), Convex ℝ U →
    s ∈ U → D ⊆ U → (∀ t ∈ D, s + δ ≤ t) → IsFlow g U →
    (∀ t ∈ U, ∀ x, rmNorm (g t) x ≤ K) → Controls g D A := by
  choose C hC using fun k => RicciBounds.delayed n k K δ hd
  refine ⟨fun k => (n : ℝ)^(4+k) * C k, ?_⟩
  intro X hn hx g U D s cv hs sub delay flow bd t ht k
  simpa only [hn] using opBound (g t) k (hC k hn hx g U cv flow bd s hs t (sub ht) (delay t ht))

theorem extract {n : ℕ} {A : ℕ → Manifold} (p : ∀ i, A i)
    {J : ℕ → Set ℝ} {g : ∀ i, ℝ → RiemannianMetric (A i)} {a : ℝ} {I : Set ℝ}
    (d : FlowData (A := A) (fun i => g i a) a I J g)
    (hm : ∀ i, (A i).dim = n ∧ (A i).kind = .euclidean ∧ Closed (A i) ∧ ConnectedSpace (A i))
    {ρ : ℝ} (hr : 0 < ρ) (hi : ∀ᶠ i in atTop, Injectivity (g i a) ρ) :
    ∃ (φ : ℕ → ℕ) (N : Manifold) (q : N) (h : ℝ → RiemannianMetric N),
      StrictMono φ ∧ N.dim = n ∧ N.kind = .euclidean ∧ ConnectedSpace N ∧ IsFlow h I ∧
      completePointedFlowConvergence (A := fun i => A (φ i)) (fun i => p (φ i))
        (fun i => J (φ i)) (fun i => g (φ i)) q I h := by
  obtain ⟨K,hK⟩ := d.2.2.2 {a} isCompact_singleton (convex_singleton a)
    (mem_singleton _) (singleton_subset_iff.mpr d.2.1)
  obtain ⟨m,h⟩ := eventually_atTop.1 (hi.and hK)
  let f := fun i : ℕ => m + i
  have hf : StrictMono f := fun i j hij => Nat.add_lt_add_left hij _
  have ref : ReferenceData n ρ K (A := fun i => A (f i)) (fun i => g (f i) a) := by
    intro i
    obtain ⟨hinj,_,_,hk⟩ := h (f i) (Nat.le_add_right _ _)
    exact ⟨(hm _).1,(hm _).2.2.1,(hm _).2.2.2,hinj,hk a rfl⟩
  obtain ⟨φ,N,q,b,E,hφ,lim,exts⟩ := resultD04_A04 n ρ hr K
    (fun i => A (f i)) (fun i => p (f i)) _ ref
  obtain ⟨ψ,hψ,H,_,flow,comp,along⟩ := exts a I _ _ ((d.subseq hf).subseq hφ)
  exact ⟨f ∘ φ ∘ ψ,N,q,H,hf.comp (hφ.comp hψ),lim.1,lim.2.1,lim.2.2.1,flow,comp,_,along⟩

local instance meas (N : Manifold) : MeasurableSpace N := borel N
local instance borelSpace (N : Manifold) : BorelSpace N := ⟨rfl⟩

theorem dilate {g : RiemannianMetric M} (V : Volume g) {c : ℝ} (hc : 0 < c) :
    ∃ h : RiemannianMetric M, Nonempty (Volume h) ∧
      ∀ x v w, h.g x v w = c^2 * g.g x v w := by
  let h : RiemannianMetric M := {
    g := fun x => c^2 • g.g x
    symm := fun x v w => congrArg (c^2 * ·) (g.symm x v w)
    positive := fun x v hv => mul_pos (by positivity) (g.positive x v hv)
    smooth := fun U ho X Y hx hy => contMDiffOn_const.mul (g.smooth U ho X Y hx hy) }
  let d : PositiveDensity M := {
    value := fun x b => c^M.dim * V.density.value x b
    positive := fun x b => mul_pos (by positivity) (V.density.positive x b)
    change := by
      intro x b e
      rw [V.density.change x b e, mul_left_comm]
    smooth := fun U ho b hb => contMDiffOn_const.mul (V.density.smooth U ho b hb) }
  refine ⟨h,⟨d,?_,⟨ENNReal.ofReal (c^M.dim) • V.measure.μ,?_⟩⟩,fun _ _ _ => rfl⟩
  · funext x b
    have he : gram h x b = c^2 • gram g x b := rfl
    change c^M.dim * V.density.value x b = _
    rw [V.metric]
    unfold volumeDensity
    rw [he, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm 2, pow_mul,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hc.le _)]
  · intro a
    have ho : MeasurableSet (Sobolev.chart a).source := (isOpen_extChartAt_source a).measurableSet
    rw [Measure.restrict_smul, Measure.map_smul _
      ((continuousOn_extChartAt a).aemeasurable ho), V.measure.formula,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext y
    simp only [Pi.smul_apply,smul_eq_mul,Sobolev.rho,d,mul_div_assoc,
      ENNReal.ofReal_mul (pow_nonneg hc.le _)]

open Transport Atlas P202.LeviCivitaData P202.ConnectionData
open SmoothManifolds.MaximalFlowData P202.GeodesicData
variable {g h : RiemannianMetric M} {c : ℝ}

theorem sameConnection (H : ∀ x v w, h.g x v w = c^2 * g.g x v w) :
    IsLeviCivita (metric h) (connection g) := by
  refine ⟨(isLeviCivita g).1,?_⟩
  intro X Y Z p
  have e : ∀ x u v, P202.MetricData.pairing (metric h) x u v =
      c^2 * P202.MetricData.pairing (metric g) x u v := fun x u v => H x _ _
  simp_rw [e]
  rw [P202.Geometry.GreenDivergenceCore.scalarDerivative_const_mul _,
    (isLeviCivita g).2 X Y Z p, mul_add]
  exact P202.Geometry.SmoothMetrics.metric_pairing_smoothAt M.presentation
    (tangentBundle M.presentation) (metric g) id Y.val Z.val p
    (SmoothManifolds.manifoldContDiff_id _ _ M.presentation.smoothStructure.property.1 p)
    (Y.property p) (Z.property p)

open private volume_transport distance_transport from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.VolumeLower

variable {n : ℕ}
open NativeReference
theorem volumeEq (P : Presented n) (hm : Closed P.native) [ConnectedSpace P.native]
    (b : RiemannianMetric P.native) (V : Volume b)
    (C : Connection (tangentBundle P.S)) (hc : IsLeviCivita (metric b) C)
    (F : CurveFamily (Phase P.S)) (hf : IsMaximalFamily P.S C F)
    (x : P.native) {r : ℝ} (hr : 0 < r) :
    ballVol V x r = (P202.CutNullData.volume (metric b)
      {y | P202.CompleteExponentialData.lengthDistance (metric b) x y < r}).toReal := by
  let e := fun y : P.native => LinearEquiv.refl ℝ (SmoothManifolds.TangentData.TangentSpace P.S y)
  have hid : SmoothManifolds.MapData.IsSmoothMap P.S P.S id :=
    SmoothManifolds.manifoldContDiff_id _ _ P.S.smoothStructure.property.1
  have he := fun y => SmoothManifolds.differential_id P.S y
  have hp : ∀ y u v, P202.MetricData.pairing (metric b) y u v =
      b.g y ((tangentEquiv P.native y).symm (e y u)) ((tangentEquiv P.native y).symm (e y v)) :=
    fun _ _ _ => rfl
  have hs : {y | distance b x y < ENNReal.ofReal r} =
      {y | P202.CompleteExponentialData.lengthDistance (metric b) x y < r} := by
    ext y
    change distance b x y < ENNReal.ofReal r ↔ P202.CompleteExponentialData.lengthDistance (metric b) x y < r
    rw [distance_transport (M := P.native) (g := b) (S := P.S) hm (metric b) e hid hid he hp C hc F hf x y, ENNReal.ofReal_lt_ofReal_iff hr]
  unfold ballVol
  rw [hs, volume_transport (M := P.native) (g := b) (S := P.S) hm (metric b) V e hid hid he hp]

theorem recover (P : Presented n) (b u : RiemannianMetric P.native)
    (hc : 0 < c) (H : ∀ x v w, u.g x v w = c^2 * b.g x v w)
    (F : CurveFamily (Phase P.S)) (hf : IsMaximalFamily P.S (connection b) F)
    {d : ℝ} (hd : 0 < d)
    (hi : ENNReal.ofReal d ≤ Geo0701Specs.InjectivityRadius.injValue (metric u) F) :
    Injectivity b (d / 2 / c / 2) := by
  apply injectivity_of_lower_bound P b hf (by positivity)
  apply le_iInf
  intro x
  have hlt : ENNReal.ofReal (d/2) < Geo0701Specs.InjectivityRadius.injAtValue (metric u) F x :=
    ((ENNReal.ofReal_lt_ofReal_iff hd).mpr (half_lt_self hd)).trans_le
      (hi.trans (iInf_le _ x))
  have reg := (Geo0701.RegularExp.diffeo_ball_iff P.S (metric u) (connection b) F
    (sameConnection H) hf x _ (half_pos hd)).mp
      (Geo0701.RegularExp.diffeo_ball_of_lt_inj_at (metric u) F x _ (half_pos hd) hlt)
  have eq : Specs.Geo0701.RegularExp.fiberBall (metric u) x (d/2) =
      Specs.Geo0701.RegularExp.fiberBall (metric b) x (d/2/c) := by
    ext v
    have e : P202.MetricData.pairing (metric u) x v v =
        c^2 * P202.MetricData.pairing (metric b) x v v := H x _ _
    simp only [Specs.Geo0701.RegularExp.fiberBall, mem_ofPred_eq, P202.MetricData.tangentNorm,
      e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le, lt_div_iff₀ hc, mul_comm c]
  unfold Specs.Geo0701.RegularExp.RegularOnBall at reg
  rw [eq] at reg
  have hp : 0 < d/2/c := by positivity
  exact le_sSup ⟨_,⟨hp,(Geo0701.RegularExp.diffeo_ball_iff P.S (metric b) (connection b)
    F (isLeviCivita b) hf x _ hp).mpr reg⟩,rfl⟩

/-- A dimension-dependent dilation suffices, using the operator estimate
for each of the n^4 orthonormal components. -/
theorem normalized (P : Presented n) (b u : RiemannianMetric P.native)
    (hc : 0 < c) (H : ∀ x v w, u.g x v w = c^2 * b.g x v w)
    {B : ℝ} (hb : ∀ x, rmNorm b x ≤ B)
    (large : (n : ℝ)^2 * ((n : ℝ)^4 * B) ≤ c^2)
    (R : P202.CurvatureData.CurvatureTensor P.S)
    (hr : P202.CurvatureData.RepresentsCurvature (connection b) R) :
    Tube.curvatureBound (metric u) R := by
  intro x e he
  let v := fun i => (tangentEquiv P.native x).symm (e i)
  have hv (i) : size b x (v i) = 1/c := by
    have h : u.g x (v i) (v i) = 1 := (he i i).trans (by simp)
    rw [H] at h
    apply (eq_div_iff hc.ne').mpr
    rw [mul_comm]
    unfold size
    have h1 := congrArg Real.sqrt h
    rwa [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, Real.sqrt_one] at h1
  have hop : Bound b (curvatureForm b) ((n : ℝ)^4 * B) :=
    opBound b 0 (C := B) (fun y => by rw [RicciBounds.jetNorm_zero]; exact hb y)
  let A := ((n : ℝ)^4 * B) / c^2
  have comp (i j k l) :
      P202.CurvatureData.curvatureForm (metric u) R x (e i) (e j) (e k) (e l) ^ 2 ≤ A^2 := by
    have h := hop x ![v i,v j,v k,v l]
    rw [Fin.prod_univ_four] at h
    change |rm b x (v i) (v j) (v k) (v l)| ≤ (n : ℝ)^4 * B *
      (size b x (v i) * size b x (v j) * size b x (v k) * size b x (v l)) at h
    simp only [hv] at h
    have ht := Transport.rm_eq b (metric b) (connection b) (pairing_eq b) (isLeviCivita b)
      R hr x (v i) (v j) (v k) (v l)
    simp only [v,LinearEquiv.apply_symm_apply] at ht
    have hscale : P202.CurvatureData.curvatureForm (metric u) R x (e i) (e j) (e k) (e l) =
        c^2 * rm b x (v i) (v j) (v k) (v l) := by
      unfold v
      rw [← ht]
      exact H x _ _
    rw [hscale]
    apply sq_le_sq.mpr
    rw [abs_mul,abs_of_nonneg (sq_nonneg c)]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg c)).trans (le_trans (le_of_eq ?_) (le_abs_self A))
    unfold A
    field_simp
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => comp i j k l).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hA : (n : ℝ)^2 * A ≤ 1 := by
    unfold A
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < c^2), one_mul]
    exact large
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans (hb x)
  have h0 : 0 ≤ (n : ℝ)^2 * A := by unfold A; positivity
  convert pow_le_pow_left₀ h0 hA 2 using 1 <;> ring

theorem sliceBound (n : ℕ) (B : ℝ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r κ : ℝ, 0 < r → r ≤ r₀ → 0 < κ →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (M : Manifold), M.dim = n → M.kind = .euclidean →
      Closed M → ConnectedSpace M → ∀ (g : RiemannianMetric M) (V : Volume g),
      (∀ x, rmNorm g x ≤ B) → (∀ x, κ ≤ ballVol V x r / r^n) → Injectivity g ρ := by
  obtain ⟨R,K,hR,hK,inj⟩ := minimumInjectivityFromVolumes n
  let c := Real.sqrt (max 1 ((n : ℝ)^2 * ((n : ℝ)^4 * B)))
  have hc : 0 < c := Real.sqrt_pos.mpr (lt_max_of_lt_left zero_lt_one)
  have large : (n : ℝ)^2 * ((n : ℝ)^4 * B) ≤ c^2 := by
    unfold c
    rw [Real.sq_sqrt (le_max_of_le_left zero_le_one)]
    exact le_max_right _ _
  refine ⟨R/c, by positivity, ?_⟩
  intro r κ hr hr' hk
  have hrR := (le_div_iff₀ hc).mp hr'
  rw [mul_comm] at hrR
  let v := κ * (c*r)^n
  have hv : 0 < v := by unfold v; positivity
  let d := min Real.pi (v / (K * (c*r)^(n-1)))
  have hd : 0 < d := lt_min Real.pi_pos (by positivity)
  refine ⟨d/2/c/2,by positivity,?_⟩
  intro M hn he hm conn
  obtain ⟨P,rfl⟩ : ∃ P : Presented n, P.native = M := by
    rcases M with @⟨m,k,X,t,S,I,inc,ch,hch,reg⟩
    change m = n at hn
    change k = .euclidean at he
    subst m k
    exact ⟨@Presented.mk n X t S I inc ch hch reg,rfl⟩
  intro b V hb vol
  let : CompactSpace P.native := hm.1
  obtain ⟨u,⟨U⟩,H⟩ := dilate V hc
  obtain ⟨T,ht,_⟩ := canonical_representative b
  obtain ⟨F,hf⟩ := Geo0701.C0105.family_exists P.S (connection b)
  have hu := sameConnection H
  have curv := normalized P b u hc H hb large T ht
  apply recover P b u hc H F hf hd
  have h := (inj (ι := Unit) (fun _ => P.native.carrier) (fun _ => P.S)
    (fun _ => metric u) (fun _ => connection b) (fun _ => T) (fun _ => F)
    (fun _ => hu) (fun _ => ht) (fun _ => hf) (fun _ => curv)).2
  have hcr := mul_pos hc hr
  refine (h (c*r) v hcr hrR hv ?_).2.trans (iInf_le _ ())
  intro _ x
  have low := (vol x).trans_eq (scaling P.native hm b u V U c hc H x r hr).symm
  have hl : v ≤ ballVol U x (c*r) := (le_div_iff₀ (pow_pos hcr n)).mp low
  rw [volumeEq P hm u U _ hu F hf x hcr] at hl
  exact (ENNReal.ofReal_le_ofReal hl).trans ENNReal.ofReal_toReal_le

theorem compactness : Specs.IndexGeometry.GEO12.PointedFlows.compactness := by
  intro n B
  obtain ⟨r₀,h0,slice⟩ := sliceBound n B
  refine ⟨r₀,h0,?_⟩
  intro r L hr hr0
  obtain ⟨κ,hk,hvol⟩ := VolumeLower.lower n (r^2 * B) L
  obtain ⟨ρ,hρ,hinj⟩ := slice r κ hr hr0 hk
  refine ⟨κ,ρ,hk,hρ,?_⟩
  intro A p J g a I V cv ha hm ent slabs
  have ref : ∀ᶠ i in atTop, (∀ x, κ ≤ ballVol (V i) x r / r^n) ∧ Injectivity (g i a) ρ := by
    filter_upwards [ent] with i hi
    obtain ⟨hn,he,hc,conn⟩ := hm i
    have vol := hvol (A i) hn hc conn (g i a) (V i) r hr
      (fun x => mul_le_mul_of_nonneg_left (hi.1 x) (sq_nonneg _)) hi.2
    exact ⟨vol,hinj _ hn he hc conn _ _ hi.1 vol⟩
  have data : FlowData (A := A) (fun i => g i a) a I J g := by
    refine ⟨cv,ha,fun _ => rfl,?_⟩
    intro D hd cd ad sub
    obtain ⟨s,δ,K,hδ,delay,long⟩ := slabs D hd cd ad sub
    obtain ⟨C,hC⟩ := controls n K δ hδ
    refine ⟨C,?_⟩
    filter_upwards [long] with i hi
    obtain ⟨U,cu,hs,hdu,hu,hf,bd⟩ := hi
    refine ⟨hdu.trans hu,⟨?_,?_⟩,hC (hm i).1 (hm i).2.2.1 _ _ _ s cu hs hdu delay hf bd⟩
    · intro W hw X Y hx hy
      exact (hf.1 W hw X Y hx hy).mono (prod_mono hdu Subset.rfl)
    · intro t ht x v w
      exact (hf.2 t (hdu ht) x v w).mono hdu
  exact ⟨ref,data,extract p data hm hρ (ref.mono fun _ hi => hi.2)⟩

open scoped ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open Support.AtlasComparison
open private rechart_mem rechart_source from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.VolumeLower
open private euclideanInteriorChart euclideanInteriorChart_source from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

set_option maxHeartbeats 1600000

/-- Keep the carrier and the numerical coordinates of every preferred chart. -/
structure Rechart (M : Manifold) where
  closed : Closed M
  S : SmoothManifold M.dim .euclidean M
  toNew : IsSmoothMap M.presentation S id
  toOld : IsSmoothMap S M.presentation id

namespace Rechart
variable (R : Rechart M)
theorem exists_chart (g : RiemannianMetric M) (hm : Closed M) : Nonempty (Rechart M) := by
  obtain ⟨S,_,_,_,_,_,h,k,_⟩ := Support.Geodesics.boundaryless M g hm.2
  exact ⟨hm,S,h,k⟩

@[instance_reducible] def charts (R : Rechart M) : ChartedSpace (ModelSpace M.dim .euclidean) M where
  atlas := range fun x => euclideanInteriorChart (chart M x)
  chartAt x := euclideanInteriorChart (chart M x)
  mem_chart_source x := by rw [rechart_source R.closed]; exact mem_chart_source _ x
  chart_mem_atlas x := mem_range_self x

def presentation (R : Rechart M) : Presented M.dim where
  X := M
  S := R.S
  I := fullModel M.dim
  inc _ := rfl
  charts := R.charts
  compatible := by rintro _ ⟨x,rfl⟩; exact rechart_mem R.toNew R.toOld x
  regular := by
    let := R.charts
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ x hx
    obtain ⟨U,ho,hu,g,hd,he⟩ := (R.S.smoothStructure.property.1.2 _
      (rechart_mem R.toNew R.toOld i) _ (rechart_mem R.toNew R.toOld j)).1 (pt x) hx.1
    apply (hd.contDiffAt (ho.mem_nhds hu)).contDiffWithinAt.congr_of_eventuallyEq_of_mem
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu)]
        with z hz hzU
      exact (he (pt z) hz.1 hzU).symm
    · exact hx

abbrev N (R : Rechart M) := R.presentation.native

theorem closedN : Closed R.N := by
  refine ⟨R.closed.1,eq_empty_of_forall_notMem fun x hx => ?_⟩
  apply (R.N.model.isInteriorPoint_iff_not_isBoundaryPoint x).mp _ hx
  have he : range R.N.model = univ := eq_univ_of_forall fun z => ⟨pt z,rfl⟩
  change extChartAt R.N.model x x ∈ interior (range R.N.model)
  rw [he, interior_univ]
  exact mem_univ _

def old (R : Rechart M) : R.N → M := fun x => x
def newMap (R : Rechart M) : M → R.N := fun x => x

theorem forward : ContMDiff R.N.model M.model ∞ R.old :=
  smoothOfGenome (M := R.N) (N := M) R.toOld
theorem backward : ContMDiff M.model R.N.model ∞ R.newMap :=
  smoothOfGenome (M := M) (N := R.N) R.toNew

theorem deriv (x : R.N) (v : Tangent R.N x) :
    mfderiv R.N.model M.model R.old x v = v := by
  have ge := writtenGerm (M := R.N) (N := M) (f := R.old) x id EventuallyEq.rfl
  have eq := ((hasFDerivAt_id (extChartAt R.N.model x x)).hasFDerivWithinAt.congr_of_eventuallyEq
    ge (ge.self_of_nhdsWithin (mem_range_self _))).fderivWithin
      R.N.model.uniqueDiffWithinAt_image
  rw [mfderiv, ite_eq_left ((R.forward x).mdifferentiableAt (by simp)), eq]
  rfl

theorem field {U : Set R.N} {X : TangentField R.N} (h : VectorFieldOn R.N U X) :
    VectorFieldOn M U X := by
  have h1 := (R.forward.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn h
  have h2 := h1.comp R.backward.contMDiffOn (show MapsTo R.newMap U U from mapsTo_id _)
  apply h2.congr
  intro x _
  exact congrArg (fun v : Tangent M x => (⟨x,v⟩ : TangentBundle M.model M)) (R.deriv x (X x)).symm

def pull (R : Rechart M) (g : RiemannianMetric M) : RiemannianMetric R.N where
  g := g.g
  symm := g.symm
  positive := g.positive
  smooth U ho X Y hx hy :=
    (g.smooth U ho X Y (R.field hx) (R.field hy)).comp R.forward.contMDiffOn (show MapsTo R.old U U from fun _ h => h)


def E (R : Rechart M) (x : M) :
    SmoothManifolds.TangentData.TangentSpace R.S x ≃ₗ[ℝ]
      SmoothManifolds.TangentData.TangentSpace M.presentation x :=
  (tangentEquiv R.N x).symm.trans (tangentEquiv M x)

theorem dE (x : M) :
    SmoothManifolds.DifferentialData.IsDifferential R.S M.presentation id x
      (R.E x).toLinearMap := by
  have e : (R.E x).toLinearMap = SmoothManifolds.differential R.S M.presentation id R.toOld x := by
    ext1 v
    obtain ⟨w,rfl⟩ := (tangentEquiv R.N x).surjective v
    have h := differentialComparison R.N M R.old R.toOld x w
    rw [R.deriv] at h
    exact (show R.E x (tangentEquiv R.N x w) = tangentEquiv M x w from by
      exact congrArg (tangentEquiv M x) ((tangentEquiv R.N x).symm_apply_apply w)).trans h
  rw [e]
  exact SmoothManifolds.differential_spec _ _ _ _ _

theorem pairing (g : RiemannianMetric M) (x : M) (v w : SmoothManifolds.TangentData.TangentSpace R.S x) :
    P202.MetricData.pairing (metric (R.pull g)) x v w =
      g.g x ((tangentEquiv M x).symm (R.E x v)) ((tangentEquiv M x).symm (R.E x w)) := by
  simp only [E, LinearEquiv.trans_apply]
  erw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rfl

theorem rm_pull (g : RiemannianMetric M) (x : M) (a b c d : Tangent R.N x) :
    rm (R.pull g) x a b c d = rm g x a b c d := by
  obtain ⟨T,ht,_⟩ := canonical_representative (R.pull g)
  obtain ⟨U,hu,_⟩ := canonical_representative g
  have hf : SmoothManifolds.TensorData.IsLocalDiffeomorphism R.S M.presentation id :=
    ⟨R.toOld,fun y => ⟨id,R.toNew y,rfl,EventuallyEq.rfl,EventuallyEq.rfl⟩⟩
  have h := P202.GlobalGaussBonnet.localIsometry_curvatureTensor id hf
    (fun p => (R.E p).toLinearMap) R.dE (metric (R.pull g)) (metric g)
    (fun p v w => (R.pairing g p v w).symm) _ _ (isLeviCivita _) (isLeviCivita _) T U ht hu x
    (tangentEquiv R.N x a) (tangentEquiv R.N x b) (tangentEquiv R.N x c)
  rw [← Transport.rm_eq _ _ _ (pairing_eq _) (isLeviCivita _) T ht,
      ← Transport.rm_eq g _ _ (pairing_eq _) (isLeviCivita _) U hu]
  unfold P202.CurvatureData.curvatureForm
  refine (R.pairing g _ _ _).trans ?_
  simp only [LinearEquiv.coe_coe, id_eq] at h
  erw [h]
  have e (v : Tangent R.N x) : R.E x (tangentEquiv R.N x v) = tangentEquiv M x v := by
    exact congrArg (tangentEquiv M x) ((tangentEquiv R.N x).symm_apply_apply v)
  erw [e a, e b, e c, e d]
  rfl

theorem norm_pull (g : RiemannianMetric M) (x : M) :
    rmNorm (R.pull g) x = rmNorm g x := by
  simp only [rmNorm, traceMetric, R.rm_pull]
  rfl

theorem flow_pull {g : ℝ → RiemannianMetric M} {I : Set ℝ} (hf : IsFlow g I) :
    IsFlow (fun t => R.pull (g t)) I := by
  constructor
  · intro U ho X Y hx hy
    have h := hf.1 U ho X Y (R.field hx) (R.field hy)
    have e : ContMDiff (𝓘(ℝ,ℝ).prod R.N.model) (𝓘(ℝ,ℝ).prod M.model) ∞
        (Prod.map id R.old : ℝ × R.N → ℝ × M) := contMDiff_id.prodMap R.forward
    exact h.comp e.contMDiffOn (fun _ hx => hx)
  · intro t ht x v w
    have e : ricci (R.pull (g t)) x v w = ricci (g t) x v w := by
      simp only [ricci,traceMetric,R.rm_pull]
      rfl
    rw [e]
    exact hf.2 t ht x v w

theorem map_deriv {Y : Manifold} (f : Y → R.N) (x : Y) (v : Tangent Y x) :
    mfderiv Y.model M.model (R.old ∘ f) x v = mfderiv Y.model R.N.model f x v := by
  by_cases h : MDifferentiableAt Y.model R.N.model f x
  · exact (mfderiv_comp_apply x ((R.forward _).mdifferentiableAt (by simp)) h v).trans
      (R.deriv _ _)
  have h' : ¬MDifferentiableAt Y.model M.model (R.old ∘ f) x :=
    fun H => h (((R.backward _).mdifferentiableAt (by simp)).comp x H)
  rw [mfderiv_zero_of_not_mdifferentiableAt h',mfderiv_zero_of_not_mdifferentiableAt h]
  rfl

theorem coeff {Y : Manifold} (f : Y → R.N) (g : RiemannianMetric M)
    (a : Y) (i j : Fin Y.dim) :
    pulledCoefficient (N := M) (R.old ∘ f) g a i j =
      pulledCoefficient (N := R.N) f (R.pull g) a i j := by
  funext z
  unfold pulledCoefficient
  dsimp only
  rw [R.map_deriv, R.map_deriv]
  rfl

section Sequence
variable {A : ℕ → Manifold} (D : ∀ i, Rechart (A i)) {p : ∀ i, A i}
    {Y : Manifold} {q : Y}
    (C : Comparison (A := fun i => (D i).N) q (fun i => (D i).newMap (p i)))

def original : Comparison (A := A) q p where
  domain := C.domain
  map i := (D i).old ∘ C.map i
  opened := C.opened
  nested := C.nested
  exhausts := C.exhausts
  openImage := C.openImage
  pointedEmbedding := by
    filter_upwards [C.pointedEmbedding] with i hi
    obtain ⟨hn,hq,hp,hs,hd,he⟩ := hi
    refine ⟨hn,hq,hp,(D i).forward.comp_contMDiffOn hs,?_,he⟩
    intro x hx v w h
    apply hd x hx
    exact ((D i).map_deriv (C.map i) x v).symm.trans
      (h.trans ((D i).map_deriv (C.map i) x w))

include C in
theorem restore {J : ℕ → Set ℝ} {g : ∀ i, ℝ → RiemannianMetric (A i)}
    {I : Set ℝ} {h : ℝ → RiemannianMetric Y}
    (H : flowAlong C J (fun i t => (D i).pull (g i t)) I h) :
    pointedFlowConvergence (A := A) p J g q I h := by
  refine ⟨original D C,H.1,?_,?_⟩
  · intro t ht a i j
    convert H.2.1 t ht a i j using 1
    funext k
    exact (D k).coeff (C.map k) (g k t) a i j
  · intro hi a i j
    convert H.2.2 hi a i j using 1
    funext k z
    exact congrFun ((D k).coeff (C.map k) (g k z.2) a i j) z.1
end Sequence

theorem volume (g : RiemannianMetric M) [ConnectedSpace M] (V : Volume g)
    (C : Connection (tangentBundle R.S)) (hc : IsLeviCivita (metric (R.pull g)) C)
    (F : CurveFamily (Phase R.S)) (hf : IsMaximalFamily R.S C F)
    (x : M) {r : ℝ} (hr : 0 < r) :
    ballVol V x r = (P202.CutNullData.volume (metric (R.pull g))
      {y | P202.CompleteExponentialData.lengthDistance (metric (R.pull g)) x y < r}).toReal := by
  have hs : {y | distance g x y < ENNReal.ofReal r} =
      {y | P202.CompleteExponentialData.lengthDistance (metric (R.pull g)) x y < r} := by
    ext y
    change distance g x y < ENNReal.ofReal r ↔
      P202.CompleteExponentialData.lengthDistance (metric (R.pull g)) x y < r
    rw [distance_transport (M := M) (g := g) (S := R.S) R.closed (metric (R.pull g))
      R.E R.toNew R.toOld R.dE (R.pairing g) C hc F hf x y, ENNReal.ofReal_lt_ofReal_iff hr]
  unfold ballVol
  rw [hs, volume_transport (M := M) (g := g) (S := R.S) R.closed (metric (R.pull g))
    V R.E R.toNew R.toOld R.dE (R.pairing g)]
  rfl

end Rechart

theorem closedSliceBound (n : ℕ) (B : ℝ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r κ : ℝ, 0 < r → r ≤ r₀ → 0 < κ →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (M : Manifold), M.dim = n → ∀ R : Rechart M, ConnectedSpace M → ∀ (g : RiemannianMetric M) (V : Volume g),
      (∀ x, rmNorm g x ≤ B) → (∀ x, κ ≤ ballVol V x r / r^n) → Injectivity (R.pull g) ρ := by
  obtain ⟨R,K,hR,hK,inj⟩ := minimumInjectivityFromVolumes n
  let c := Real.sqrt (max 1 ((n : ℝ)^2 * ((n : ℝ)^4 * B)))
  have hc : 0 < c := Real.sqrt_pos.mpr (lt_max_of_lt_left zero_lt_one)
  have large : (n : ℝ)^2 * ((n : ℝ)^4 * B) ≤ c^2 := by
    unfold c
    rw [Real.sq_sqrt (le_max_of_le_left zero_le_one)]
    exact le_max_right _ _
  refine ⟨R/c, by positivity, ?_⟩
  intro r κ hr hr' hk
  have hrR := (le_div_iff₀ hc).mp hr'
  rw [mul_comm] at hrR
  let v := κ * (c*r)^n
  have hv : 0 < v := by unfold v; positivity
  let d := min Real.pi (v / (K * (c*r)^(n-1)))
  have hd : 0 < d := lt_min Real.pi_pos (by positivity)
  refine ⟨d/2/c/2,by positivity,?_⟩
  intro M hn R conn b V hb vol
  subst n
  let P := R.presentation
  let : CompactSpace M := R.closed.1
  obtain ⟨u,⟨U⟩,H⟩ := dilate V hc
  have H' : ∀ x v w, (R.pull u).g x v w = c^2 * (R.pull b).g x v w := H
  obtain ⟨T,ht,_⟩ := canonical_representative (R.pull b)
  obtain ⟨F,hf⟩ := Geo0701.C0105.family_exists R.S (connection (R.pull b))
  have hu := sameConnection H'
  have curv := normalized P (R.pull b) (R.pull u) hc H'
    (fun x => (R.norm_pull b x).trans_le (hb x)) large T ht
  apply recover P (R.pull b) (R.pull u) hc H' F hf hd
  have h := (inj (ι := Unit) (fun _ => M.carrier) (fun _ => R.S)
    (fun _ => metric (R.pull u)) (fun _ => connection (R.pull b)) (fun _ => T) (fun _ => F)
    (fun _ => hu) (fun _ => ht) (fun _ => hf) (fun _ => curv)).2
  have hcr := mul_pos hc hr
  refine (h (c*r) v hcr hrR hv ?_).2.trans (iInf_le _ ())
  intro _ x
  have low := (vol x).trans_eq (scaling M R.closed b u V U c hc H x r hr).symm
  have hl : v ≤ ballVol U x (c*r) := (le_div_iff₀ (pow_pos hcr M.dim)).mp low
  rw [R.volume u U _ hu F hf x hcr] at hl
  exact (ENNReal.ofReal_le_ofReal hl).trans ENNReal.ofReal_toReal_le

theorem closedCompactness : Specs.IndexGeometry.GEO12.PointedFlows.closedCompactness := by
  intro n B
  obtain ⟨r₀,h0,slice⟩ := closedSliceBound n B
  refine ⟨r₀,h0,?_⟩
  intro r L hr hr0
  obtain ⟨κ,hk,hvol⟩ := VolumeLower.lower n (r^2 * B) L
  obtain ⟨ρ,hρ,hinj⟩ := slice r κ hr hr0 hk
  refine ⟨κ,ρ,hk,hρ,?_⟩
  intro A p J g a I V cv ha hm ent slabs
  let R := fun i => Classical.choice (Rechart.exists_chart (g i a) (hm i).2.1)
  let G := fun i t => (R i).pull (g i t)
  have ref : ∀ᶠ i in atTop, (∀ x, κ ≤ ballVol (V i) x r / r^n) ∧ Injectivity (G i a) ρ := by
    filter_upwards [ent] with i hi
    obtain ⟨hn,hc,conn⟩ := hm i
    have vol := hvol (A i) hn hc conn (g i a) (V i) r hr
      (fun x => mul_le_mul_of_nonneg_left (hi.1 x) (sq_nonneg _)) hi.2
    exact ⟨vol,hinj _ hn (R i) conn _ _ hi.1 vol⟩
  constructor
  · filter_upwards [ref] with i hi
    refine ⟨hi.1,(R i).N,⟨(R i).old,(R i).newMap,fun _ => rfl,fun _ => rfl⟩,
      G i a,rfl,rfl,(R i).forward,(R i).backward,?_,hi.2⟩
    intro x v w
    exact congrArg₂ (fun y z => (g i a).g x y z) ((R i).deriv x v).symm ((R i).deriv x w).symm
  have data : FlowData (A := A) (fun i => g i a) a I J g ∧
      FlowData (A := fun i => (R i).N) (fun i => G i a) a I J G := by
    constructor <;> refine ⟨cv,ha,fun _ => rfl,?_⟩ <;> intro D hd cd ad sub
    all_goals
      obtain ⟨s,δ,K,hδ,delay,long⟩ := slabs D hd cd ad sub
      obtain ⟨C,hC⟩ := controls n K δ hδ
      refine ⟨C,?_⟩
      filter_upwards [long] with i hi
      obtain ⟨U,cu,hs,hdu,hu,hf,bd⟩ := hi
      have short : IsFlow (g i) D := by
        constructor
        · intro W hw X Y hx hy
          exact (hf.1 W hw X Y hx hy).mono (prod_mono hdu Subset.rfl)
        · intro t ht x v w
          exact (hf.2 t (hdu ht) x v w).mono hdu
    · exact ⟨hdu.trans hu,short,hC (hm i).1 (hm i).2.1 _ _ _ s cu hs hdu delay hf bd⟩
    · exact ⟨hdu.trans hu,(R i).flow_pull short,
        hC (X := (R i).N) (hm i).1 (R i).closedN (G i) U D s cu hs hdu delay
          ((R i).flow_pull hf) (fun t ht x => ((R i).norm_pull _ x).trans_le (bd t ht x))⟩
  obtain ⟨φ,N,q,h,hφ,hn,he,hconn,hf,comp,C,along⟩ :=
    extract (A := fun i => (R i).N) (fun i => (R i).newMap (p i)) data.2
      (n := n) (fun i => ⟨(hm i).1,rfl,(R i).closedN,(hm i).2.2⟩) hρ
      (ref.mono fun _ hi => hi.2)
  exact ⟨data.1,φ,N,q,h,hφ,hn,he,hconn,hf,comp,
    Rechart.restore (A := fun i => A (φ i)) (p := fun i => p (φ i))
      (fun i => R (φ i)) C (g := fun i => g (φ i)) along⟩

end IndexGeometry.GEO12.PointedFlows
