import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FullPoleRays
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0301

set_option autoImplicit false

namespace Geo0701.FullPoleRays

open Set
open scoped ENNReal
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.ExponentialData P202.CompletenessData
  P202.CompleteExponentialData P202.CutTimeData P202.CutPolarData
open P202.Geometry.CompleteExponentialMinimizers
open Specs.Geo0701.FullPoleRays

universe u

private theorem pole_rays {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S) (hn : 0 < n)
    (hc : LengthMetricComplete g)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p q : M) (b : ℝ) (hb : 0 < b) (hpq : lengthDistance g p q = b)
    (hsum : ∀ x : M, lengthDistance g p x + lengthDistance g q x = b) :
    PoleRays g F p q b := by
  have hbound (x : M) : lengthDistance g p x ≤ b := by
    have hnq := lengthDistance_nonneg g q x
    linarith [hsum x]
  have hrays (v : UnitDirection g p) :
      fiberExponential F p (b • v.val) = q ∧
      minimizingTimes g F p v = Icc 0 b ∧ cutTime g F p v = ENNReal.ofReal b := by
    have hinterval := C0210Fixed.minimizing_interval S g hn hc C hC F hF p v
    have hupper : cutTime g F p v ≤ ENNReal.ofReal b := by
      apply sSup_le
      rintro _ ⟨t, ht, rfl⟩
      exact ENNReal.ofReal_le_ofReal (ht.2 ▸ hbound (fiberExponential F p (t • v.val)))
    have hfinite : cutTime g F p v ≠ ⊤ :=
      ne_of_lt (hupper.trans_lt ENNReal.ofReal_lt_top)
    obtain ⟨hclosed, hpos, _⟩ := hinterval.2.2.2.2.1 hfinite
    have hreal : (cutTime g F p v).toReal ≤ b := by
      simpa only [ENNReal.toReal_ofReal hb.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
    let ε := (cutTime g F p v).toReal / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hεb : ε ≤ b := by dsimp [ε]; linarith
    have hstart : ε ∈ minimizingTimes g F p v := by
      rw [hclosed]
      exact ⟨hε.le, by dsimp [ε]; linarith⟩
    let f := fun t : ℝ => lengthDistance g (fiberExponential F p (t • v.val)) q
    have hcont : Continuous f :=
      (lengthDistance_continuous g).comp
        ((radial_position_continuous C F hF p hinterval.1 v.val).prodMk continuous_const)
    have heq : f ε = b - ε := by
      dsimp [f]
      rw [lengthDistance_comm]
      linarith [hsum (fiberExponential F p (ε • v.val)), hstart.2]
    have hzero : f b = 0 := by
      apply distance_equality_reaches_endpoint hεb hcont heq
      intro t ht htb htEq
      have hstep := ray_distance_equality_extension g C hC F hF p hinterval.1 q v.val
        v.property t (hε.trans_le ht.1) (hpq.symm ▸ htb) (hpq.symm ▸ htEq)
      simpa only [hpq] using hstep
    have hend : fiberExponential F p (b • v.val) = q :=
      (lengthDistance_eq_zero_iff g _ _).mp hzero
    have hbmin : b ∈ minimizingTimes g F p v := ⟨hb.le, by rw [hend, hpq]⟩
    have hcut : cutTime g F p v = ENNReal.ofReal b :=
      le_antisymm hupper ((hinterval.2.2.2.1 b).mp hbmin).2
    exact ⟨hend, by rwa [hcut, ENNReal.toReal_ofReal hb.le] at hclosed, hcut⟩
  have hball : {x | lengthDistance g p x < b} = ({q} : Set M)ᶜ := by
    ext x
    change lengthDistance g p x < b ↔ x ≠ q
    constructor
    · intro hx hxq
      rw [hxq, hpq] at hx
      exact (lt_irrefl _ hx)
    · intro hx
      have hne : lengthDistance g q x ≠ 0 := by
        intro hz
        exact hx ((lengthDistance_eq_zero_iff g q x).mp hz).symm
      have hpos := lt_of_le_of_ne (lengthDistance_nonneg g q x) hne.symm
      linarith [hsum x]
  have hcutLocus : cutLocus g F p = {q} := by
    obtain ⟨w, _, hw⟩ := C0301.minimizingInitialVectorExists g C hC hc F hF p q
    have hw' : tangentNorm g p w = b := hw.trans hpq
    let v : UnitDirection g p := ⟨b⁻¹ • w, by
      rw [P202.Geometry.SmoothMetrics.tangentNorm_smul, hw', abs_of_pos (inv_pos.mpr hb)]
      exact inv_mul_cancel₀ hb.ne'⟩
    have hpoint (u : UnitDirection g p) (hu : cutTime g F p u ≠ ⊤) :
        cutPoint g F p u hu = q := by
      unfold cutPoint
      rw [(hrays u).2.2, ENNReal.toReal_ofReal hb.le]
      exact (hrays u).1
    ext x
    change (∃ (u : UnitDirection g p) (hu : cutTime g F p u ≠ ⊤),
      cutPoint g F p u hu = x) ↔ x = q
    constructor
    · rintro ⟨u, hu, hx⟩
      exact hx.symm.trans (hpoint u hu)
    · rintro rfl
      have hv : cutTime g F p v ≠ ⊤ := by rw [(hrays v).2.2]; exact ENNReal.ofReal_ne_top
      exact ⟨v, hv, hpoint v hv⟩
  have hpolar : polarDomain g F p = Ioo 0 b ×ˢ (univ : Set (UnitDirection g p)) := by
    ext tv
    change (0 < tv.1 ∧ ENNReal.ofReal tv.1 < cutTime g F p tv.2) ↔
      (tv.1 ∈ Ioo 0 b ∧ tv.2 ∈ univ)
    rw [(hrays tv.2).2.2, ENNReal.ofReal_lt_ofReal_iff hb]
    simp
  have hregular : regularDomain g F p = (({p} : Set M) ∪ {q})ᶜ := by
    rw [regularDomain, hcutLocus]
  refine ⟨hrays, hball, hcutLocus, hpolar, hregular, ?_, ?_⟩
  · rw [← hpolar, ← hregular]
    exact (C0210Fixed.polar_diffeomorphism S g hn hc C hC R hR F hF p).1
  · intro x hx
    exact (C0210Fixed.distance_regular S g hn hc C hC R hR F hF p x
      (hregular.symm ▸ hx)).1

theorem full_pole_rays : full_pole_raysType.{u} := by
  intro n M _ _ S g hn hc C hC R hR F hF p q b hb hpq hsum
  exact ⟨pole_rays S g hn hc C hC R hR F hF p q b hb hpq hsum,
    pole_rays S g hn hc C hC R hR F hF q p b hb
      ((lengthDistance_comm g q p).trans hpq) (fun x => (add_comm _ _).trans (hsum x))⟩

end Geo0701.FullPoleRays
