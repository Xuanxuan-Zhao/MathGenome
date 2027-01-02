import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ShortGeodesic
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0210
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RauchComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
open P202.GeodesicData P202.Geometry Geo0701Specs.InjectivityRadius
open Specs.IndexGeometry.GEO12.ShortGeodesic
open Set Filter Real
open scoped Topology ENNReal
namespace IndexGeometry.GEO12.Support.ShortGeodesic
set_option maxHeartbeats 1200000

private theorem increasing {f : ℝ → ℝ} {b : ℝ}
    (h : ∀ x ∈ Icc 0 b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) :
    MonotoneOn f (Icc 0 b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x hx => (h x hx).choose_spec.1.continuousAt.continuousWithinAt
  · exact fun x hx => (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨d,hd,hd'⟩ := h x (interior_subset hx)
    rwa [hd.deriv]

/-- Complete the index square with a positive sine on the entire segment.
Only the left endpoint is needed to control the logarithmic derivative. -/
private theorem indexBound {b : ℝ} (hb : b < π) (f m : ℝ → ℝ)
    (h0 : f 0 = 0) (hm : m 0 = 0) (hend : f b = 0)
    (hf : ∀ x ∈ Icc 0 b, HasDerivAt f (2 * m x) x)
    (hd : ∀ x ∈ Icc 0 b, ∃ d, HasDerivAt m d x ∧
      ∀ c : ℝ, 0 ≤ d + (1 + c^2) * f x - 2*c*m x) :
    ∀ x ∈ Icc 0 b, f x ≤ 0 := by
  let a := (π - b)/2
  let s := fun x => sin (x + a)
  let k := fun x => cos (x + a) / s x
  have pos (x) (hx : x ∈ Icc 0 b) : 0 < s x := by
    apply sin_pos_of_pos_of_lt_pi <;> unfold a <;> linarith [hx.1,hx.2]
  have ds (x : ℝ) : HasDerivAt s (cos (x+a)) x := by
    simpa [s] using ((hasDerivAt_id' x).add_const a).sin
  have dk (x) (hx : x ∈ Icc 0 b) : HasDerivAt k (-(1 + k x ^ 2)) x := by
    have dc : HasDerivAt (fun y => cos (y+a)) (-sin (x+a)) x := by
      simpa using ((hasDerivAt_id' x).add_const a).cos
    have hs := (pos x hx).ne'
    convert dc.div (ds x) hs using 1
    unfold k s at *
    field_simp
    ring
  have mono : MonotoneOn (fun x => m x - k x * f x) (Icc 0 b) := by
    apply increasing
    intro x hx
    obtain ⟨d,hder,hle⟩ := hd x hx
    refine ⟨_, hder.sub ((dk x hx).mul (hf x hx)), ?_⟩
    linarith [hle (k x)]
  have ratio : MonotoneOn (fun x => f x / (s x)^2) (Icc 0 b) := by
    apply increasing
    intro x hx
    have h := mono (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
    simp only [hm,h0,mul_zero,sub_zero,k] at h
    have hs := pos x hx
    refine ⟨_, (hf x hx).div ((ds x).pow 2) (pow_ne_zero _ hs.ne'), ?_⟩
    apply div_nonneg _ (sq_nonneg _)
    field_simp at h
    rw [zero_mul] at h
    norm_num
    nlinarith [mul_nonneg hs.le h]
  intro x hx
  have h := ratio hx (right_mem_Icc.mpr (hx.1.trans hx.2)) hx.2
  dsimp only at h
  rw [hend, zero_div, div_le_iff₀ (pow_pos (pos x hx) 2), zero_mul] at h
  exact h

variable {n : ℕ} {M : Type} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

theorem radial (g : RiemannianMetric S) (R : CurvatureTensor S) (hr : RmBound g R)
    (p : M) (x y : TangentSpace S p) (hy : tangentNorm g p y = 1) :
    pairing g p (R.val p x y y) x ≤ pairing g p x x := by
  obtain ⟨e,A,he,ha,hA⟩ := hr p
  let B := fun i : Slots n => e x i.1 * e y i.2.1 * e y i.2.2.1 * e x i.2.2.2
  have hB : ∑ i, B i ^ 2 = (pairing g p x x)^2 := by
    calc
      _ = (∑ i, e x i ^ 2) * (∑ j, e y j ^ 2) * (∑ k, e y k ^ 2) * (∑ l, e x l ^ 2) := by
        simp only [B, Slots, Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = _ := by rw [he,he, ← SmoothMetrics.tangentNorm_sq g p y, hy]; ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B
  rw [hB] at h
  rw [ha]
  change ∑ i, A i * B i ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hA (sq_nonneg (pairing g p x x)),
    SmoothMetrics.pairing_self_nonneg g p x]

theorem zeroDim : Specs.IndexGeometry.GEO12.ShortGeodesic.zeroDim := by
  intro X t T g C hC F hF
  apply top_unique
  apply le_iInf
  intro p
  obtain ⟨E,hE⟩ := ExponentialNormalCoordinates.orthonormal_coordinates_exist g p
  obtain ⟨r,c,hr,hc,hp,hz,ht,hi⟩ :=
    ExponentialNormalCoordinates.normal_chart_exists T g C hC F hF p E hE
  by_contra! h
  obtain ⟨s,hs,hl,_⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hs' := ENNReal.ofReal_pos.mp (bot_le.trans_lt hl)
  apply hl.not_ge
  apply le_sSup
  refine ⟨s,⟨hs',E,c,hE,hs',hc,hp,hz,?_,?_⟩,rfl⟩
  · rw [ht]
    ext x
    have hx : x.val = 0 := funext fun i => Fin.elim0 i
    simp only [mem_ofPred_eq, hx, map_zero, SmoothMetrics.tangentNorm_zero, hr, hs']
  · intro x _
    apply hi
    have hx : x.val = 0 := funext fun i => Fin.elim0 i
    simpa only [hx, map_zero, SmoothMetrics.tangentNorm_zero] using hr

open P202.JacobiData P202.ExponentialJacobiData
set_option backward.isDefEq.respectTransparency false

private theorem completeSquare {E : Type} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (J V W : E) (c : ℝ)
    (hs : 0 ≤ B (V - c • J) (V - c • J)) (sym : B J V = B V J)
    (hc : B W J ≤ B J J) :
    0 ≤ B (-W) J + B V V + (1 + c^2) * B J J - 2*c*B V J := by
  simp only [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, sym] at hs
  rw [LinearMap.BilinForm.neg_left]
  linarith

private theorem noConj (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R) (hr : RmBound g R)
    (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C I.carrier q) (h0 : 0 ∈ I.carrier)
    (hu : tangentNorm g (q 0).1 (q 0).2 = 1)
    (b : ℝ) (ht : b ∈ I.carrier) (hb : 0 < b) (hpi : b < π) :
    ¬ ConjugateAlong S C R I q ⟨0,h0⟩ ⟨b,ht⟩ := by
  rintro ⟨j, ⟨⟨J, ⟨V,hV⟩, hj⟩, hj0, hjb⟩, hjne⟩
  have hJ0 : J 0 = 0 := (hj ⟨0,h0⟩).trans hj0
  have hJb : J b = 0 := (hj ⟨b,ht⟩).trans hjb
  have sub := I.ordConnected.out h0 ht
  let f := fun t => tangentNorm g (q t).1 (J t) ^ 2
  let m := fun t => pairing g (q t).1 (V t) (J t)
  have df (x) (hx : x ∈ Icc 0 b) : HasDerivAt f (2 * m x) x :=
    RauchComparison.square_norm_hasDerivAt g C hC q J x (V x) (hV x (sub hx)).1
  have dm (x) (hx : x ∈ Icc 0 b) : ∃ d, HasDerivAt m d x ∧
      ∀ c : ℝ, 0 ≤ d + (1 + c^2) * f x - 2*c*m x := by
    obtain ⟨h1,h2⟩ := hV x (sub hx)
    have hd := ParallelTransport.metric_pairing_deriv C g hC.2
      (mem_univ x) uniqueDiffWithinAt_univ h2 h1
    refine ⟨_,hasDerivWithinAt_univ.mp hd,?_⟩
    intro c
    have hunit := (GeodesicIVP.constant_speed S g C hC I q hq x (sub hx) 0 h0).trans hu
    have hcur := radial g R hr (q x).1 (J x) (q x).2 hunit
    have hs := SmoothMetrics.pairing_self_nonneg g (q x).1 (V x - c • J x)
    have sym : pairing g (q x).1 (J x) (V x) = pairing g (q x).1 (V x) (J x) :=
      g.symmetric _ _ _
    dsimp only [f,m]
    rw [SmoothMetrics.tangentNorm_sq]
    exact completeSquare (pairing g (q x).1) (J x) (V x)
      (R.val (q x).1 (J x) (q x).2 (q x).2) c hs sym hcur
  have hle := indexBound hpi f m (by simp [f,hJ0,SmoothMetrics.tangentNorm_zero])
    (by simp [m,hJ0]) (by simp [f,hJb,SmoothMetrics.tangentNorm_zero]) df dm
  have lim := RauchComparison.tangentNorm_div_time_tendsto g C hC I q hq h0 J hJ0
    (V 0) (hV 0 h0).1
  have hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), tangentNorm g (q t).1 (J t) / t = 0 := by
    filter_upwards [Icc_mem_nhdsGT hb] with t ht'
    have he := hle t ht'
    unfold f at he
    rw [show tangentNorm g (q t).1 (J t) = 0 by nlinarith, zero_div]
  have hv := (SmoothMetrics.tangentNorm_eq_zero_iff g (q 0).1 (V 0)).mp
    (tendsto_nhds_unique lim (tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm)))
  have hd := (hV 0 h0).1
  rw [hv] at hd
  have hjz := RauchComparison.jacobi_zero_of_zero_initial g C hC R hR I q hq h0
    J ⟨V,hV⟩ hJ0 hd
  apply hjne
  funext x
  exact (hj x).symm.trans (hjz x.val x.property)

theorem conjugate : Specs.IndexGeometry.GEO12.ShortGeodesic.conjugate := by
  intro n X t T g C hC R hR F hF hr
  apply le_sInf
  rintro r ⟨p,v,b,hu,hb,ht,hj,rfl⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra! h
  have init : tangentNorm g (F.curve ⟨p,v⟩ 0).1 (F.curve ⟨p,v⟩ 0).2 = 1 := by
    rw [(hF ⟨p,v⟩).2.1]
    exact hu
  exact noConj g C hC R hR hr _ _ (hF ⟨p,v⟩).2.2.1 (hF ⟨p,v⟩).1 init b ht hb h hj

theorem realization : Specs.IndexGeometry.GEO12.ShortGeodesic.realization := by
  intro n ι hfin M t conn comp S g C R F hC hR hF hr i hi
  classical
  have hne : Nonempty ι := by
    by_contra! he
    have ht : i = ⊤ := by simp [i]
    exact hi.ne_top ht
  let := Fintype.ofFinite ι
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_min_image
    (fun a => injValue (g a) (F a)) Finset.univ_nonempty
  have he : injValue (g a) (F a) = i :=
    le_antisymm (le_iInf fun b => ha b (Finset.mem_univ b)) (iInf_le _ a)
  have hn : 0 < n := by
    cases n with
    | zero =>
      exact (hi.ne_top (he.symm.trans (zeroDim (S a) (g a) (C a) (hC a) (F a) (hF a)))).elim
    | succ => exact Nat.succ_pos _
  have bound := conjugate (S a) (g a) (C a) (hC a) (R a) (hR a) (F a) (hF a) (hr a)
  obtain ⟨hl,P,q,hq,hs,hlen⟩ := Geo0701.C0210.strict_realization (S a) (g a) hn
    (C a) (hC a) (R a) (hR a) (F a) (hF a) (he.trans_lt (hi.trans_le bound))
  have pos := (Geo0701.C0210.compact_formula (S a) (g a) hn
    (C a) (hC a) (R a) (hR a) (F a) (hF a)).1
  exact ⟨hn, pos.trans_eq he, a, he, P, q, hq, hs,
    hlen.trans (hl.trans (congrArg (2 * ·) he))⟩

end IndexGeometry.GEO12.Support.ShortGeodesic
