import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ParallelCriterion
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.LocalPrimitiveHomotopy
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Geo0702.Holonomy.ParallelCriterion

open Set Filter
open scoped Topology
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData SmoothManifolds.FrameData
open SmoothManifolds.PathIntegration
open P202.CurveData P202.CurveConnectionData P202.ParallelData P202.ConnectionData
open P202.Geometry P202.Geometry.ParallelTransport
open Specs.Geo0702.Core
open Specs.Geo0702.Holonomy.ParallelCriterion

universe u v w

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

open private singleSubdivision from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Base
open private exists_piece_mem piece_subset fiberCast_cancel from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws

private theorem representative_node_lt {a b : ℝ} (γ : PiecewiseSmoothPath S a b)
    (i : Fin (TransportData.representative γ).pieces) :
    (TransportData.representative γ).node i.castSucc <
      (TransportData.representative γ).node i.succ :=
  Subdivision.start_lt_end γ.piecewiseSmooth.2.2.choose i.isLt

/-- Short coordinate lines test all tangent vectors, including the zero vector. -/
private theorem exists_path_withinVelocity (p : M) (V : TangentSpace S p)
    (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ (a b : ℝ) (γ : PiecewiseSmoothPath S a b)
      (i : Fin (TransportData.representative γ).pieces),
      let c := TransportData.representative γ
      ∃ (hp : c 0 = p),
        0 ∈ Icc (c.node i.castSucc) (c.node i.succ) ∧ MapsTo c (Icc a b) U ∧
        HasVelocityWithinAt S c (Icc (c.node i.castSucc) (c.node i.succ)) 0
          (cast (congrArg (TangentSpace S) hp.symm) V) := by
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 p
  let L : Euclidean n ≃ₜ ModelSpace n .euclidean := (Homeomorph.Set.univ _).symm
  let v := (P202.MetricData.tangentStructure S).fiberCoordinates.equiv e he p hpe V
  let line : ℝ → Euclidean n := fun t => (e p).val + t • v
  have hline : ContDiff ℝ (⊤ : ℕ∞) line := contDiff_const.add (contDiff_id.smul contDiff_const)
  let m : ℝ → ModelSpace n .euclidean := L ∘ line
  have hm : Continuous m := L.continuous.comp hline.continuous
  have hmzero : m 0 = e p := by
    apply Subtype.ext
    change (e p).val + (0 : ℝ) • v = (e p).val
    simp
  let f := e.symm ∘ m
  have hfzero : f 0 = p := by
    change e.symm (m 0) = p
    rw [hmzero, e.left_inv hpe]
  have hmt : {t | m t ∈ e.target} ∈ 𝓝 0 :=
    hm.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (hmzero.symm ▸ e.map_source hpe))
  have hf : ContinuousAt f 0 := (e.symm.continuousAt (hmzero.symm ▸ e.map_source hpe)).comp hm.continuousAt
  have hfu : {t | f t ∈ U} ∈ 𝓝 0 :=
    hf.preimage_mem_nhds (hU.mem_nhds (hfzero.symm ▸ hpU))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hmt hfu)
  let a := -(ε / 2)
  let b := ε / 2
  have ha : a < 0 := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hab := ha.trans hb
  have htarget : MapsTo m (Icc a b) e.target := by
    intro t ht
    apply (hball ?_).1
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> dsimp [a, b] at ht <;> linarith [ht.1, ht.2]
  have hmaps : MapsTo f (Icc a b) U := by
    intro t ht
    apply (hball ?_).2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> dsimp [a, b] at ht <;> linarith [ht.1, ht.2]
  have hfc (t : ℝ) (ht : t ∈ Icc a b) : ContinuousAt f t :=
    (e.symm.continuousAt (htarget ht)).comp hm.continuousAt
  have hcoords (t : ℝ) (ht : t ∈ Icc a b) : (e (f t)).val = line t := by
    change (e (e.symm (m t))).val = _
    rw [e.right_inv (htarget ht)]
    rfl
  have hfs : SmoothOnInterval S f a b := by
    refine ⟨hab.le, fun t ht => (hfc t ht).continuousWithinAt, ?_⟩
    intro t ht _
    let shift : ℝ → ℝ := fun h => t + h
    have hshift : ContDiff ℝ (⊤ : ℕ∞) shift := contDiff_const.add contDiff_id
    have hshift0 : shift 0 = t := add_zero t
    have hfc' : ContinuousAt (f ∘ shift) 0 :=
      (show ContinuousAt f (shift 0) by rw [hshift0]; exact hfc t ht).comp hshift.continuous.continuousAt
    have hpe' : f t ∈ e.source := e.map_target (htarget ht)
    refine ⟨congrArg f hshift0, hfc'.continuousWithinAt, ?_⟩
    intro d hd hpd
    obtain ⟨W, hW, htW, F, hF, hrep⟩ := SmoothManifolds.chartContDiffAt_of_compatible
      (S.smoothStructure.property.1.2 e he d hd) hpe' hpd
    have hline' : ContDiff ℝ (⊤ : ℕ∞) (line ∘ shift) := hline.comp hshift
    have hzero : (line ∘ shift) 0 ∈ W := by
      simpa only [Function.comp_apply, hshift0, ← hcoords t ht] using htW
    let N := (line ∘ shift) ⁻¹' W
    have hN : IsOpen N := hW.preimage hline'.continuous
    refine ⟨N, hN, hzero, F ∘ line ∘ shift, hF.comp hline'.contDiffOn (fun _ h => h), ?_⟩
    apply Filter.EventuallyEq.filter_mono _ nhdsWithin_le_nhds
    have hft : Tendsto (f ∘ shift) (𝓝 0) (𝓝 (f t)) := by
      simpa only [ContinuousAt, Function.comp_apply, hshift0] using hfc'
    have hmt' : Tendsto (m ∘ shift) (𝓝 0) (𝓝 (m t)) := by
      simpa only [ContinuousAt, Function.comp_apply, hshift0] using
        (hm.comp hshift.continuous).continuousAt (x := (0 : ℝ))
    filter_upwards [hrep.symm.comp_tendsto hft,
      hmt' (e.open_target.mem_nhds (htarget ht))] with h hrep' hm'
    change (d (f (shift h))).val = F ((e (f (shift h))).val) at hrep'
    change (d (f (shift h))).val = F (line (shift h))
    rw [hrep']
    change F (e (e.symm (m (shift h)))).val = F (line (shift h))
    change m (shift h) ∈ e.target at hm'
    rw [e.right_inv hm']
    rfl
  have hfPiece : PiecewiseSmoothOn S f a b := by
    apply piecewiseSmoothOn_of_smoothPieces S f (singleSubdivision hab)
    intro i hi
    have : i = 0 := by change i < 1 at hi; omega
    subst i
    simpa [singleSubdivision] using hfs
  let γ : PiecewiseSmoothPath S a b :=
    ⟨hab.le, fun t => f t, piecewiseSmoothOn_congr hfPiece (fun t ht => IccExtend_of_mem hab.le _ ht)⟩
  let c := TransportData.representative γ
  have hagree : EqOn c f (Icc a b) :=
    fun t ht => TransportData.representative_apply γ ⟨t, ht⟩
  have ht : (0 : ℝ) ∈ Icc a b := ⟨ha.le, hb.le⟩
  obtain ⟨i, hi⟩ := exists_piece_mem c hab ht
  have hz : c 0 = p := (hagree ht).trans hfzero
  refine ⟨a, b, γ, i, hz, hi, fun t ht' => (hagree ht').symm ▸ hmaps ht', ?_⟩
  have hpc : c 0 ∈ e.source := hz.symm ▸ hpe
  refine ⟨(c.continuousOn.mono (piece_subset c i)) 0 hi, e, he, hpc, ?_⟩
  rw [PiecewiseCurves.fiberCoordinates_cast e he p (c 0) hpe hpc hz.symm V]
  have hd : HasDerivAt line v 0 := by
    simpa only [line, Pi.add_def, id_eq, one_smul, zero_add] using
      (hasDerivAt_const (0 : ℝ) (e p).val).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  apply hd.hasDerivWithinAt.congr
  · intro t ht'
    rw [hagree (piece_subset c i ht'), hcoords t (piece_subset c i ht')]
  · rw [hagree ht, hcoords 0 ht]

omit [TopologicalSpace M] [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] in
private theorem cast_section {p q : M} (h : p = q) (s : (x : M) → E x) :
    fiberCast h (s p) = s q := by cases h; rfl

omit [TopologicalSpace M] [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] in
private theorem fiberCast_eq_cast {p q : M} (h : p = q) (x : E p) :
    fiberCast h x = cast (congrArg E h) x := by cases h; rfl

theorem parallelSection_iff_transport : ParallelSectionCriterion.{u,v,w} := by
  intro n r M _ S ι E _ _ _ B C g hmetric σ
  constructor
  · intro h a b γ s t
    exact parallelTransportAt_parallelSection C σ h γ s t
  · intro h X
    apply Subtype.ext
    funext p
    obtain ⟨a, b, γ, i, hp, ht, _, hvel⟩ :=
      exists_path_withinVelocity p (X.val p) univ isOpen_univ (mem_univ p)
    let c := TransportData.representative γ
    let s : Icc a b := ⟨0, piece_subset c i ht⟩
    have hpar : ParallelField C c (fun t => σ.val (c t)) := by
      apply (parallelField_iff_transport C γ s _).mpr
      intro t
      have hh := h γ s t
      change fiberCast (TransportData.representative_apply γ t) (transport C c s t
        (fiberCast (TransportData.representative_apply γ s).symm (σ.val (γ s)))) = _ at hh
      rw [cast_section] at hh
      have hh' := congrArg (fiberCast (TransportData.representative_apply γ t).symm) hh
      rw [cast_section] at hh'
      change fiberCast (TransportData.representative_apply γ t).symm (fiberCast _ _) = _ at hh'
      rw [fiberCast_cancel] at hh'
      exact hh'.symm
    have hV : HasVelocityWithinAt S c (Icc (c.node i.castSucc) (c.node i.succ)) 0
        (X.val (c 0)) := by
      convert hvel using 1
      cases hp
      rfl
    have hlt := representative_node_lt γ i
    have hz := CurveCovariantDerivative.covariantDerivative_unique C ht
      (uniqueDiffOn_Icc hlt 0 ht)
      (CurveCovariantDerivative.derivative_section_field C σ X ht hV)
      (hpar.2.2 i hlt 0 ht)
    exact Eq.mp (congrArg (fun q => (C.cov X σ).val q = 0) hp) hz


private theorem adapted_connectionMatrix (C : BundleConnection B)
    {d : ℕ} (D : SmoothSubbundle B d) (hD : IsParallelSubbundle C D)
    {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU)
    (hadapt : ∀ (p : U) (x : E p.val),
      x ∈ D.fiber p.val ↔ ∀ j : Fin r, d ≤ j.val → (b.basis p).equivFun x j = 0)
    (p : U) (V : TangentSpace S p.val) (i j : Fin r) (hi : d ≤ i.val) (hj : j.val < d) :
    connectionMatrix C b p V i j = 0 := by
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p.val V
  let Z := restrictGlobalSection X U hU
  let z : LocalSection B U hU := ⟨b.section_ j, b.smooth j⟩
  have hz (q : U) : z.val q ∈ D.fiber q.val := by
    apply (hadapt q _).2
    intro k hk
    change (b.basis q).equivFun (b.section_ j q) k = 0
    have he : b.section_ j q = b.basis q j := (b.basis_eq q j).symm
    rw [he, Module.Basis.equivFun_self]
    have hne : j ≠ k := fun h => (Nat.not_lt_of_ge hk) (h ▸ hj)
    simp [hne]
  change connectionForm C b p i j V = 0
  rw [← hX]
  exact (ConnectionForms.connectionForm_characterization B C b Z p i j).trans
    ((hadapt p _).1 (hD U hU Z z hz p) i hi)

open D13Unified.Ch07.LinearSystemExistence (vectorAction vectorAction_apply continuous_vectorAction)

private theorem coordinate_tail_zero {d : ℕ} {l q s : ℝ} (hlq : l ≤ q)
    (A : ℝ → Matrix (Fin r) (Fin r) ℝ) (hA : ContinuousOn A (Icc l q))
    (hzero : ∀ t ∈ Icc l q, ∀ i j : Fin r, d ≤ i.val → j.val < d → A t i j = 0)
    (x : ℝ → Euclidean r)
    (hd : ∀ t ∈ Icc l q, HasDerivWithinAt x (-(A t).mulVec (x t)) (Icc l q) t)
    (hs : s ∈ Icc l q) (hx : ∀ i : Fin r, d ≤ i.val → x s i = 0) :
    ∀ t ∈ Icc l q, ∀ i : Fin r, d ≤ i.val → x t i = 0 := by
  classical
  let y : ℝ → Euclidean r := fun t i => if d ≤ i.val then x t i else 0
  let A' : ℝ → Matrix (Fin r) (Fin r) ℝ :=
    fun t i j => if d ≤ i.val then A t i j else 0
  let L : ℝ → Euclidean r →L[ℝ] Euclidean r := fun t => -vectorAction (A' t)
  have hA' : ContinuousOn A' (Icc l q) := by
    apply continuousOn_pi.mpr
    intro i
    by_cases hi : d ≤ i.val
    · simpa only [A', ite_eq_left hi] using (continuousOn_pi.mp hA i)
    · simpa only [A', ite_eq_right hi] using
        (continuousOn_const : ContinuousOn (fun (_ : ℝ) (_ : Fin r) => (0 : ℝ)) (Icc l q))
  have hL : ContinuousOn L (Icc l q) := (continuous_vectorAction.comp_continuousOn hA').neg
  have hder (t : ℝ) (ht : t ∈ Icc l q) :
      HasDerivWithinAt y (L t (y t)) (Icc l q) t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    have he : L t (y t) i = if d ≤ i.val then (-(A t).mulVec (x t)) i else 0 := by
      simp only [L, neg_apply, vectorAction_apply, Pi.neg_apply,
        Matrix.mulVec, dotProduct]
      by_cases hi : d ≤ i.val
      · simp only [A', ite_eq_left hi]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : d ≤ j.val
        · simp [y, hj]
        · simp [hzero t ht i j hi (Nat.lt_of_not_ge hj)]
      · simp [A', hi]
    rw [he]
    by_cases hi : d ≤ i.val
    · simpa only [y, ite_eq_left hi] using hasDerivWithinAt_pi.mp (hd t ht) i
    · simpa only [y, ite_eq_right hi] using hasDerivWithinAt_const t (Icc l q) (0 : ℝ)
  have hys : y s = 0 := by
    funext i
    by_cases hi : d ≤ i.val <;> simp [y, hi, hx]
  obtain ⟨w, _, _, _, _, hu⟩ := linear_ode_on_compact hlq L hL hs 0
  have hy := hu y (fun t ht => (hder t ht).continuousWithinAt) hys hder
  have hw := hu (fun _ => 0) continuousOn_const rfl (fun t _ => by
    simpa only [map_zero] using hasDerivWithinAt_const t (Icc l q) (0 : Euclidean r))
  intro t ht i hi
  have he := congrFun ((hy ht).trans (hw ht).symm) i
  simpa [y, hi] using he


private theorem parallel_mem_on_segment (C : BundleConnection B)
    {d : ℕ} (D : SmoothSubbundle B d) (hD : IsParallelSubbundle C D)
    {c : ℝ → M} {l q : ℝ} (hlq : l ≤ q)
    (hc : ContinuousOn c (Icc l q)) (hc1 : CoordinateC1On S c (Icc l q))
    (f : (t : ℝ) → E (c t))
    (hd : ∀ t ∈ Icc l q, HasCovariantDerivativeWithinAt C c f (Icc l q) t 0)
    {s : ℝ} (hs : s ∈ Icc l q) (hfs : f s ∈ D.fiber (c s)) :
    ∀ t ∈ Icc l q, f t ∈ D.fiber (c t) := by
  classical
  choose U hU hp b hadapt using fun t : Icc l q => (D.smooth (c t)).2
  let cover : Icc l q → Set (Icc l q) := fun j => (fun t : Icc l q => c t) ⁻¹' U j
  have hopen (j : Icc l q) : IsOpen (cover j) := (hU j).preimage hc.domRestrict
  have hcover : univ ⊆ ⋃ j, cover j := fun t _ => mem_iUnion.mpr ⟨t, hp t⟩
  obtain ⟨times, hfirst, hmono, ⟨m, hlast⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hlq hopen hcover
  let node : Fin (m + 1) → ℝ := fun i => times i.val
  have hfirst' : node 0 = l := hfirst
  have hlast' : node (Fin.last m) = q := hlast m le_rfl
  suffices H : ∀ i : Fin m, ∀ s ∈ Icc (node i.castSucc) (node i.succ),
      f s ∈ D.fiber (c s) → ∀ t ∈ Icc (node i.castSucc) (node i.succ),
        f t ∈ D.fiber (c t) by
    simpa only [hfirst', hlast'] using
      propagate_on_partition node (fun i j hij => hmono hij) (fun t => f t ∈ D.fiber (c t))
        H (show s ∈ Icc (node 0) (node (Fin.last m)) by rwa [hfirst', hlast']) hfs
  intro i s' hs' hf' t ht
  let J := Icc (node i.castSucc) (node i.succ)
  have hJi : J ⊆ Icc l q := fun z hz =>
    ⟨(times i.val).property.1.trans hz.1, hz.2.trans (times (i.val + 1)).property.2⟩
  obtain ⟨j, hj⟩ := hsub i.val
  have hmap : MapsTo c J (U j) := fun z hz =>
    hj (show (⟨z, hJi hz⟩ : Icc l q) ∈ Icc (times i.val) (times (i.val + 1)) from hz)
  rcases lt_or_eq_of_le (hmono (show i.val ≤ i.val + 1 by omega)) with hlt | heq
  · have hlt' : node i.castSucc < node i.succ := hlt
    have hdiff : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hlt'
    let A := matrixAlong C (b j) c J
    let x := coefficientsAlong (b j) c f
    have hA := matrixAlong_continuousOn C (b j) (PiecewiseCurves.CoordinateC1On.mono hc1 hJi) (hc.mono hJi) hdiff hmap
    have hx (z : ℝ) (hz : z ∈ J) : HasDerivWithinAt x (-(A z).mulVec (x z)) J z :=
      parallel_coefficients_derivative C (b j) (PiecewiseCurves.CoordinateC1On.mono hc1 hJi) (hc.mono hJi) hdiff hmap hz
        (covariantDerivative_mono (hd z (hJi hz)) hJi)
    have hz (z : ℝ) (hz : z ∈ J) (i k : Fin r) (hi : d ≤ i.val) (hk : k.val < d) :
        A z i k = 0 := by
      simp only [A, matrixAlong, dite_eq_left (hmap hz)]
      exact adapted_connectionMatrix C D hD (b j) (hadapt j) ⟨c z, hmap hz⟩ _ i k hi hk
    have hc' (z : ℝ) (hz : z ∈ J) :
        x z = ( (b j).basis ⟨c z, hmap hz⟩).equivFun (f z) :=
      CurveCovariantDerivative.coefficientsAlong_of_mem (b j) c f z (hmap hz)
    have hout := coordinate_tail_zero hlt'.le A hA hz x hx hs' (by
      rw [hc' s' hs']
      exact (hadapt j ⟨c s', hmap hs'⟩ (f s')).1 hf') t ht
    exact (hadapt j ⟨c t, hmap ht⟩ (f t)).2 (hc' t ht ▸ hout)
  · have heq' : node i.castSucc = node i.succ := congrArg Subtype.val heq
    have hts : t = s' := by rw [← heq', Icc_self] at ht hs'; exact ht.trans hs'.symm
    exact hts.symm ▸ hf'

private theorem cast_fiber_mem {d : ℕ} (D : SmoothSubbundle B d)
    {p q : M} (h : p = q) (x : E p) :
    fiberCast h x ∈ D.fiber q ↔ x ∈ D.fiber p := by cases h; rfl

private theorem transport_preserves_parallelSubbundle (C : BundleConnection B)
    {d : ℕ} (D : SmoothSubbundle B d) (hD : IsParallelSubbundle C D)
    {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b)
    (x : E (γ s)) (hx : x ∈ D.fiber (γ s)) :
    parallelTransportAt C γ s t x ∈ D.fiber (γ t) := by
  let c := TransportData.representative γ
  obtain ⟨f, hf, hfs, hvalue, _⟩ := parallelTransportAt_realizesParallelField C γ s x
  rw [hvalue t, cast_fiber_mem]
  have hfstart : f s ∈ D.fiber (c s) := by
    rw [hfs]
    exact (cast_fiber_mem D (TransportData.representative_apply γ s).symm x).mpr hx
  have H (i : Fin c.pieces) :
      ∀ z ∈ Icc (c.node i.castSucc) (c.node i.succ), f z ∈ D.fiber (c z) →
      ∀ w ∈ Icc (c.node i.castSucc) (c.node i.succ), f w ∈ D.fiber (c w) :=
    fun z hz hm => parallel_mem_on_segment C D hD (representative_node_lt γ i).le
      (c.continuousOn.mono (piece_subset c i)) (c.regular i)
      f (hf.2.2 i (representative_node_lt γ i)) (s := z) hz hm
  have hs : (s : ℝ) ∈ Icc (c.node 0) (c.node (Fin.last c.pieces)) := by
    simpa only [c.first_node, c.last_node] using s.property
  have ht : (t : ℝ) ∈ Icc (c.node 0) (c.node (Fin.last c.pieces)) := by
    simpa only [c.first_node, c.last_node] using t.property
  exact propagate_on_partition c.node c.monotone_node (fun z => f z ∈ D.fiber (c z)) H hs hfstart t ht


/-- In an adapted frame, two subbundle-valued fields with equal values have
covariant derivatives with equal components transverse to the subbundle. -/
private theorem derivative_mem_of_parallel_comparison (C : BundleConnection B)
    {d : ℕ} (D : SmoothSubbundle B d)
    {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU)
    (hadapt : ∀ (p : U) (x : E p.val),
      x ∈ D.fiber p.val ↔ ∀ j : Fin r, d ≤ j.val → (b.basis p).equivFun x j = 0)
    {c : ℝ → M} {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t)
    (hc : MapsTo c J U) {V : TangentSpace S (c t)} (hV : HasVelocityWithinAt S c J t V)
    {f z : (s : ℝ) → E (c s)} (hf : ∀ s ∈ J, f s ∈ D.fiber (c s))
    (hz : ∀ s ∈ J, z s ∈ D.fiber (c s)) (he : f t = z t)
    {W : E (c t)} (hfd : HasCovariantDerivativeWithinAt C c f J t 0)
    (hzd : HasCovariantDerivativeWithinAt C c z J t W) : W ∈ D.fiber (c t) := by
  obtain ⟨f', hdf⟩ := CurveCovariantDerivative.exists_coefficients_deriv C ht hfd b (hc ht)
  obtain ⟨z', hdz⟩ := CurveCovariantDerivative.exists_coefficients_deriv C ht hzd b (hc ht)
  have zero_tail (g : (s : ℝ) → E (c s)) (hg : ∀ s ∈ J, g s ∈ D.fiber (c s))
      (v : Euclidean r) (hv : HasDerivWithinAt (coefficientsAlong b c g) v J t)
      (i : Fin r) (hi : d ≤ i.val) : v i = 0 := by
    apply hJ.eq_deriv J (hasDerivWithinAt_pi.mp hv i)
    apply (hasDerivWithinAt_const t J (0 : ℝ)).congr
    · intro s hs
      rw [CurveCovariantDerivative.coefficientsAlong_of_mem b c g s (hc hs)]
      exact (hadapt ⟨c s, hc hs⟩ (g s)).1 (hg s hs) i hi
    · rw [CurveCovariantDerivative.coefficientsAlong_of_mem b c g t (hc ht)]
      exact (hadapt ⟨c t, hc ht⟩ (g t)).1 (hg t ht) i hi
  have hf0 := CurveCovariantDerivative.local_formula C ht hJ hfd b (hc ht) hV hdf
  have hz0 := CurveCovariantDerivative.local_formula C ht hJ hzd b (hc ht) hV hdz
  have hcoeff : coefficientsAlong b c f t = coefficientsAlong b c z t := by
    rw [CurveCovariantDerivative.coefficientsAlong_of_mem b c f t (hc ht),
      CurveCovariantDerivative.coefficientsAlong_of_mem b c z t (hc ht), he]
  apply (hadapt ⟨c t, hc ht⟩ W).2
  intro i hi
  have hf0' := congrArg (fun x => (b.basis ⟨c t, hc ht⟩).equivFun x i) hf0
  simp only [map_zero, Pi.zero_apply, frameDerivative, LinearEquiv.apply_symm_apply,
    Pi.add_apply, zero_tail f hf f' hdf i hi, zero_add, hcoeff] at hf0'
  rw [hz0]
  simpa only [frameDerivative, LinearEquiv.apply_symm_apply, Pi.add_apply,
    zero_tail z hz z' hdz i hi, zero_add] using hf0'.symm

theorem parallelSubbundle_iff_transport : ParallelSubbundleCriterion.{u,v,w} := by
  intro n r M _ S ι E _ _ _ B C g hmetric d D
  constructor
  · intro h a b γ s t
    change parallelTransportAt C γ s t '' (D.fiber (γ s) : Set (E (γ s))) = _
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact transport_preserves_parallelSubbundle C D h γ s t x hx
    · intro y hy
      obtain ⟨L, hL, hInv⟩ := parallelTransportAt_linearEquiv C γ s t
      have hx := transport_preserves_parallelSubbundle C D h γ t s y hy
      exact ⟨L.symm y, hInv y ▸ hx, (hL _).symm.trans (L.apply_symm_apply _)⟩
  · intro h U hU X z hz p
    obtain ⟨_, W, hW, hpW, b, hb⟩ := D.smooth p.val
    let O := W ∩ U
    have hO : IsOpen O := hW.inter hU
    let b' := restrictFrame (hU := hO) b (show O ⊆ W from inter_subset_left)
    let X' := restrictLocalSection (hU := hO) X (show O ⊆ U from inter_subset_right)
    let z' := restrictLocalSection (hU := hO) z (show O ⊆ U from inter_subset_right)
    let p' : O := ⟨p.val, hpW, p.property⟩
    have hadapt (q : O) (x : E q.val) :
        x ∈ D.fiber q.val ↔ ∀ j : Fin r, d ≤ j.val → (b'.basis q).equivFun x j = 0 :=
      hb ⟨q.val, q.property.1⟩ x
    obtain ⟨a, b₁, γ, i, hp, ht, hmaps, hV⟩ :=
      exists_path_withinVelocity p.val (X.val p) O hO p'.property
    let c := TransportData.representative γ
    let J := Icc (c.node i.castSucc) (c.node i.succ)
    let s : Icc a b₁ := ⟨0, piece_subset c i ht⟩
    have hpc : c 0 ∈ O := hmaps s.property
    let v := cast (congrArg (TangentSpace S) hp.symm) (X.val p)
    let zc := fun t => SmoothManifolds.SectionExtension.totalSection z'.val (c t)
    let y := fiberCast (TransportData.representative_apply γ s) (zc 0)
    have hzc (t : ℝ) (ht' : t ∈ Icc a b₁) : zc t ∈ D.fiber (c t) := by
      rw [show zc t = z'.val ⟨c t, hmaps ht'⟩ from
        SmoothManifolds.SectionExtension.totalSection_of_mem z'.val (c t) (hmaps ht')]
      exact hz ⟨c t, (hmaps ht').2⟩
    have hy : y ∈ D.fiber (γ s) :=
      (cast_fiber_mem D (TransportData.representative_apply γ s) (zc 0)).2 (hzc 0 s.property)
    obtain ⟨f, hf, hfs, hval, _⟩ := parallelTransportAt_realizesParallelField C γ s y
    have hfe : f 0 = zc 0 := by
      change f s = zc 0
      rw [hfs]
      exact fiberCast_cancel _ _
    have hfmem (t : ℝ) (ht' : t ∈ J) : f t ∈ D.fiber (c t) := by
      let t' : Icc a b₁ := ⟨t, piece_subset c i ht'⟩
      have hh : parallelTransportAt C γ s t' y ∈ D.fiber (γ t') := by
        have hm : TransportData.transportAtValue C γ s t' y ∈
            TransportData.transportAtValue C γ s t' '' (D.fiber (γ s) : Set (E (γ s))) :=
          ⟨y, hy, rfl⟩
        rwa [h γ s t'] at hm
      rw [hval t', cast_fiber_mem] at hh
      exact hh
    have hlt := representative_node_lt γ i
    have hmem := derivative_mem_of_parallel_comparison C D b' hadapt ht
      (uniqueDiffOn_Icc hlt 0 ht) (fun _ ht' => hmaps (piece_subset c i ht'))
      hV hfmem (fun t ht' => hzc t (piece_subset c i ht')) hfe (hf.2.2 i hlt 0 ht)
      (CurveCovariantDerivative.derivative_local_section C b' z' ht hpc hV)
    have hv' : v = X'.val ⟨c 0, hpc⟩ := by
      have hcompare := cast_section (E := TangentSpace S) hp.symm
        (SmoothManifolds.SectionExtension.totalSection X'.val)
      change fiberCast hp.symm
        (SmoothManifolds.SectionExtension.totalSection X'.val p.val) =
        SmoothManifolds.SectionExtension.totalSection X'.val (c 0) at hcompare
      rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ _ p'.property,
        SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hpc] at hcompare
      rw [fiberCast_eq_cast] at hcompare
      change v = X'.val ⟨c 0, hpc⟩ at hcompare
      exact hcompare
    change pointDerivative C (SmoothManifolds.SectionExtension.totalSection z'.val) (c 0) v ∈
      D.fiber (c 0) at hmem
    rw [hv'] at hmem
    have heval := ConnectionForms.covOn_pointDerivative B C X' z' (⟨c 0, hpc⟩ : O)
    have hlocal : covOn C O hO X' z' ⟨c 0, hpc⟩ ∈ D.fiber (c 0) :=
      Eq.mp (congrArg (fun x => x ∈ D.fiber (c 0)) heval.symm) hmem
    have hp' : (⟨c 0, hpc⟩ : O) = p' := Subtype.ext hp
    have hresult : covOn C O hO X' z' p' ∈ D.fiber p'.val :=
      Eq.mp (congrArg (fun q : O => covOn C O hO X' z' q ∈ D.fiber q.val) hp') hlocal
    have heval' := ConnectionForms.covOn_restriction B C
      (hU := hO) (show O ⊆ U from inter_subset_right) X z p'
    exact Eq.mp (congrArg (fun x => x ∈ D.fiber p.val) heval') hresult

/-- Testing transport on all endpoint pairs is equivalent to testing transport
between any two times. The subset may vary arbitrarily with the base point. -/
theorem transport_image_iff_endpoints (C : BundleConnection B) (K : (p : M) → Set (E p)) :
    (∀ {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b),
      parallelTransportAt C γ s t '' K (γ s) = K (γ t)) ↔
    (∀ {a b : ℝ} (γ : PiecewiseSmoothPath S a b),
      parallelTransport C γ '' K γ.start = K γ.finish) := by
  constructor
  · intro h a b γ
    exact h γ _ _
  · intro h a b γ
    have increasing (s t : Icc a b) (hst : (s : ℝ) < t) :
        parallelTransportAt C γ s t '' K (γ s) = K (γ t) := by
      let J := Icc (s : ℝ) (t : ℝ)
      have hsub : J ⊆ Icc a b := Icc_subset_Icc s.property.1 t.property.2
      let η : PiecewiseSmoothPath S s t :=
        ⟨hst.le, fun u => γ ⟨u, hsub u.property⟩, by
          have hr := SmoothManifolds.LocalPrimitiveHomotopy.piecewiseSmoothOn_mono
            S (IccExtend γ.ordered γ.toFun) γ.piecewiseSmooth hst.le s.property.1 t.property.2
          apply piecewiseSmoothOn_congr hr
          intro u hu
          rw [IccExtend_of_mem hst.le _ hu, IccExtend_of_mem γ.ordered _ (hsub hu)]⟩
      let s' : J := ⟨s, left_mem_Icc.mpr hst.le⟩
      let t' : J := ⟨t, right_mem_Icc.mpr hst.le⟩
      have heq (u : ℝ) (hu : u ∈ J) : γ ⟨id u, hsub hu⟩ = η ⟨u, hu⟩ := rfl
      have hid := SmoothManifolds.PeriodCriterion.scalarPiecewiseSmoothOn_of_contDiff
        id contDiff_id s t hst
      have hres (x : E (γ s)) : parallelTransport C η x = parallelTransportAt C γ s t x :=
        parallelTransportAt_reparam C γ η id Subset.rfl (fun _ hu => hsub hu) heq hid
          (Or.inl (monotone_id.monotoneOn _)) s' t' x
      exact (Set.image_congr' hres).symm.trans (h η)
    intro s t
    rcases lt_trichotomy (s : ℝ) t with hst | hst | hts
    · exact increasing s t hst
    · have he : s = t := Subtype.ext hst
      subst t
      have hself (x : E (γ s)) : parallelTransportAt C γ s s x = x := by
        simp only [parallelTransportAt, transport_refl.{u,v,w}, fiberCast_cancel]
      rw [Set.image_congr' hself, Set.image_id']
    · obtain ⟨L, hL, hInv⟩ := parallelTransportAt_linearEquiv C γ t s
      have he : L '' K (γ t) = K (γ s) :=
        (Set.image_congr' hL).trans (increasing t s hts)
      calc
        parallelTransportAt C γ s t '' K (γ s) = L.symm '' K (γ s) :=
          Set.image_congr' (fun x => (hInv x).symm)
        _ = L.symm '' (L '' K (γ t)) := congrArg (fun A => L.symm '' A) he.symm
        _ = K (γ t) := Set.LeftInvOn.image_image (fun x _ => L.symm_apply_apply x)

theorem parallelSection_iff_endpoint_transport (C : BundleConnection B)
    (g : SmoothManifolds.BundleMetricData.SmoothFiberMetric B)
    (hg : IsMetricCompatible C g.form) (σ : Section B) :
    IsParallelSection C σ ↔
      ∀ {a b : ℝ} (γ : PiecewiseSmoothPath S a b),
        parallelTransport C γ (σ.val γ.start) = σ.val γ.finish := by
  have h := transport_image_iff_endpoints C (fun p => {σ.val p})
  simp only [Set.image_singleton, Set.singleton_eq_singleton_iff] at h
  exact (parallelSection_iff_transport C g hg σ).trans h

theorem parallelSubbundle_iff_endpoint_transport (C : BundleConnection B)
    (g : SmoothManifolds.BundleMetricData.SmoothFiberMetric B)
    (hg : IsMetricCompatible C g.form) {d : ℕ} (D : SmoothSubbundle B d) :
    IsParallelSubbundle C D ↔
      ∀ {a b : ℝ} (γ : PiecewiseSmoothPath S a b),
        parallelTransport C γ '' (D.fiber γ.start : Set (E γ.start)) =
          (D.fiber γ.finish : Set (E γ.finish)) :=
  (parallelSubbundle_iff_transport C g hg D).trans
    (transport_image_iff_endpoints C (fun p => D.fiber p))

end Geo0702.Holonomy.ParallelCriterion
