import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.DoubleMinimum
import MathGenome.Internal.RiemannianGeometry01.Geo0701.CompactMinimum
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ConjugateBounds
import MathGenome.Internal.RiemannianGeometry01.Geo0701.OppositeVelocities
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PeriodicFlow
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0210Fixed
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GaussLemma

set_option autoImplicit false

namespace Geo0701.DoubleMinimum

open Set
open scoped ENNReal
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
  P202.GeodesicData P202.ExponentialData P202.ExponentialJacobiData
  P202.CutTimeData P202.CutCriterionData P202.CompleteExponentialData
open Geo0701Specs.InjectivityRadius Specs.Geo0701.ConjugateRadius
open Geo0701.Specs.ClosedGeodesics
open P202.Geometry

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private def reversePhase (a : Phase S) : Phase S :=
  ⟨a.1, -a.2⟩

private theorem reversePhase_reversePhase (a : Phase S) :
    reversePhase (reversePhase a) = a := by
  rcases a with ⟨p, v⟩
  exact congrArg (fun w : TangentSpace S p => (⟨p, w⟩ : Phase S)) (neg_neg v)

private theorem reversePhase_injective : Function.Injective (reversePhase (S := S)) :=
  Function.LeftInverse.injective reversePhase_reversePhase

private theorem phase_eq_at_base (a : Phase S) {q : M} (h : a.1 = q) :
    a = ⟨q, cast (congrArg (TangentSpace S) h) a.2⟩ := by
  cases a
  cases h
  rfl

private theorem opposite_of_scaled_velocities (a b : Phase S) (q : M)
    (ha : a.1 = q) (hb : b.1 = q) (r : ℝ) (hr : 0 < r)
    (h : cast (congrArg (TangentSpace S) ha) (r⁻¹ • a.2) +
      cast (congrArg (TangentSpace S) hb) (r⁻¹ • b.2) = 0) :
    a = reversePhase b := by
  rcases a with ⟨x, v⟩
  rcases b with ⟨y, w⟩
  change x = q at ha
  change y = q at hb
  subst x
  subst y
  change r⁻¹ • v + r⁻¹ • w = 0 at h
  have hv : v = -w := by
    have hs := congrArg (fun z : TangentSpace S q => r • z) h
    have hadd : v + w = 0 := by
      simpa only [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, smul_zero] using hs
    let E := selectedCoordinates S q
    have he : E v + E w = 0 := by
      rw [← map_add, hadd, map_zero]
    apply E.injective
    have hneg : E (-w) = -E w := map_neg E w
    exact (add_eq_zero_iff_eq_neg.mp he).trans hneg.symm
  change (⟨q, v⟩ : Phase S) = ⟨q, -w⟩
  rw [hv]

private theorem radial_velocity (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (v : TangentSpace S p)
    (hv : (⟨p, v⟩ : Phase S) ∈ exponentialDomain F) :
    fiberDifferential S F p v v = (F.curve ⟨p, v⟩ 1).2 := by
  let e := selectedChart S p
  let d := selectedChart S (fiberExponential F p v)
  rw [C0106.differential_eq_gauss S C F hF p v hv e.val d.val
    e.property.1 d.property.1 e.property.2 d.property.2]
  exact GaussLemma.fiberDifferential_radial C F hF p v hv e.val e.property.1
    e.property.2 d.val d.property.1 d.property.2

private theorem terminal_phases (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)) (hC : IsLeviCivita g C) (hF : IsMaximalFamily S C F)
    (p q : M) (r : ℝ) (hr : 0 < r) (hball : DiffeoBallValue g F p r)
    (a b : TangentSpace S p) (hab : a ≠ b)
    (ha : tangentNorm g p a = r) (hb : tangentNorm g p b = r)
    (hda : (⟨p, a⟩ : Phase S) ∈ exponentialDomain F)
    (hdb : (⟨p, b⟩ : Phase S) ∈ exponentialDomain F)
    (hba : Function.Bijective (fiberDifferential S F p a))
    (hbb : Function.Bijective (fiberDifferential S F p b))
    (hea : fiberExponential F p a = q) (heb : fiberExponential F p b = q) :
    F.curve ⟨p, a⟩ 1 = reversePhase (F.curve ⟨p, b⟩ 1) := by
  have h := OppositeVelocities.opposite_velocities S g C F hC hF p q r hr hball
    a b hab ha hb hda hdb hba hbb hea heb
  dsimp only at h
  rw [ha, hb, radial_velocity C F hF p a hda, radial_velocity C F hF p b hdb] at h
  exact opposite_of_scaled_velocities _ _ q hea heb r hr h

theorem closed_geodesic : Specs.Geo0701.DoubleMinimum.closedGeodesicType.{u} := by
  intro n M _ _ _ S g hn C hC R hR F hF hlt
  have hc := CompactMinimum.length_complete S g
  obtain ⟨hpos, hfin, ⟨p, v, hcut, hp⟩, hball⟩ := CompactMinimum.minimum S g hn C hC F hF
  let r := (injValue g F).toReal
  have hr : 0 < r := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hcut' : cutTime g F p v = injValue g F := hcut.trans hp
  have htfin : cutTime g F p v ≠ ⊤ := hcut' ▸ hfin.ne
  have htr : (cutTime g F p v).toReal = r := congrArg ENNReal.toReal hcut'
  have hrlt : ENNReal.ofReal r < conjValue S g C hC R hR F hF := by
    simpa only [r, ENNReal.ofReal_toReal hfin.ne] using hlt
  let q := cutPoint g F p v htfin
  let a := r • v.val
  have ha : tangentNorm g p a = r := by
    dsimp [a]
    rw [MetricFoundation.tangentNorm_smul, abs_of_pos hr, v.property, mul_one]
  -- The conjugate alternative would put this cut time in the defining infimum.
  obtain ⟨hmin, hcase⟩ := C0210Fixed.finite_cut S g hn hc C hC R hR F hF p v htfin
  change MinimizingInitialVector g F p q ((cutTime g F p v).toReal • v.val) at hmin
  rw [htr] at hmin
  have hea : fiberExponential F p a = q := hmin.1
  obtain ⟨b, hba, hmb⟩ : ∃ b : TangentSpace S p, b ≠ a ∧
      MinimizingInitialVector g F p q b := by
    rcases hcase with ⟨ht, hconj⟩ | hm
    · exfalso
      have hmem : ENNReal.ofReal (cutTime g F p v).toReal ∈
          conjugateTimesValue S g C hC R hR F hF :=
        ⟨p, v.val, _, v.property, htr.symm ▸ hr, ht, hconj, rfl⟩
      exact (not_lt_of_ge (sInf_le hmem)) (htr.symm ▸ hrlt)
    · simpa only [htr] using hm
  have hb : tangentNorm g p b = r := hmb.2.trans (hmin.2.symm.trans ha)
  have heb : fiberExponential F p b = q := hmb.1

  have regular (x : M) (w : TangentSpace S x) (hw : tangentNorm g x w = r) :=
    ConjugateBounds.nonsingular_of_lt_conj hn S g C hC hc R hR F hF x w (hw.symm ▸ hrlt)
  obtain ⟨hda, hra⟩ := regular p a ha
  obtain ⟨hdb, hrb⟩ := regular p b hb
  let A : Phase S := ⟨p, a⟩
  let B : Phase S := ⟨p, b⟩
  have hterminal : F.curve A 1 = reversePhase (F.curve B 1) :=
    terminal_phases g C F hC hF p q r hr (hball p) a b hba.symm ha hb hda hdb hra hrb hea heb

  let I := D13Unified.OpenTimeInterval.whole
  have htime (w : Phase S) : (F.interval w).carrier = univ :=
    (C0301.hopfRinow S g C hC).1.mp hc w (F.interval w) (F.curve w) (hF w)
  have hgeo (w : Phase S) : IsGeodesicOn S C univ (F.curve w) := by
    rw [← htime w]
    exact (hF w).2.2.1
  have affine_geo (w : Phase S) (s t : ℝ) :
      IsGeodesicOn S C univ (affineCurve S (F.curve w) s t) :=
    C0105.affine_geodesic S C univ (F.curve w) s t (hgeo w)
  have at_zero (w : Phase S) : F.curve w 0 = w := (hF w).2.1
  have affine_reverse (w : Phase S) (t : ℝ) :
      affineCurve S (F.curve w) (-1) 1 t = reversePhase (F.curve w (-1 * t + 1)) := by
    let z := F.curve w (-1 * t + 1)
    exact congrArg (fun v : TangentSpace S z.1 => (⟨z.1, v⟩ : Phase S))
      (neg_one_smul ℝ z.2)
  have reverse_curve (w : Phase S) :
      EqOn (F.curve (reversePhase (F.curve w 1))) (affineCurve S (F.curve w) (-1) 1) univ :=
    ((hF _).2.2.2 I _ (mem_univ _) (by
      rw [affine_reverse]
      congr 2
      ring) (affine_geo w (-1) 1)).2
  have reverse_end (w : Phase S) : F.curve (reversePhase (F.curve w 1)) 1 = reversePhase w := by
    calc
      _ = affineCurve S (F.curve w) (-1) 1 1 := reverse_curve w (mem_univ (1 : ℝ))
      _ = reversePhase (F.curve w 0) := by
        rw [affine_reverse]
        congr 2
        ring
      _ = reversePhase w := congrArg reversePhase (at_zero w)
  have norm_end (w : Phase S) :
      tangentNorm g (F.curve w 1).1 (F.curve w 1).2 = tangentNorm g w.1 w.2 := by
    exact (C0105.constant_speed S g C hC I (F.curve w) (hgeo w)
      1 (mem_univ _) 0 (mem_univ _)).trans
        (congrArg (fun z : Phase S => tangentNorm g z.1 z.2) (at_zero w))
  -- Reverse both paths and use the exponential ball at the second center.
  let a' : TangentSpace S q := cast (congrArg (TangentSpace S) hea) (reversePhase (F.curve A 1)).2
  let b' : TangentSpace S q := cast (congrArg (TangentSpace S) heb) (reversePhase (F.curve B 1)).2
  have hA' : (⟨q, a'⟩ : Phase S) = reversePhase (F.curve A 1) :=
    (phase_eq_at_base (reversePhase (F.curve A 1)) hea).symm
  have hB' : (⟨q, b'⟩ : Phase S) = reversePhase (F.curve B 1) :=
    (phase_eq_at_base (reversePhase (F.curve B 1)) heb).symm
  have norm_reverse (w : Phase S) : tangentNorm g (reversePhase w).1 (reversePhase w).2 =
      tangentNorm g w.1 w.2 := by
    change tangentNorm g w.1 (-w.2) = _
    rw [← neg_one_smul ℝ w.2, MetricFoundation.tangentNorm_smul]
    simp
  have ha' : tangentNorm g q a' = r :=
    (congrArg (fun w : Phase S => tangentNorm g w.1 w.2) hA').trans
      ((norm_reverse _).trans ((norm_end A).trans ha))
  have hb' : tangentNorm g q b' = r :=
    (congrArg (fun w : Phase S => tangentNorm g w.1 w.2) hB').trans
      ((norm_reverse _).trans ((norm_end B).trans hb))
  have hra' : F.curve ⟨q, a'⟩ 1 = reversePhase A := by
    rw [hA']
    exact reverse_end A
  have hrb' : F.curve ⟨q, b'⟩ 1 = reversePhase B := by
    rw [hB']
    exact reverse_end B
  have hab' : a' ≠ b' := by
    intro he
    have hflip : reversePhase A = reversePhase B := by
      rw [← hra', ← hrb', he]
    exact hba (eq_of_heq (Sigma.mk.inj_iff.mp (reversePhase_injective hflip)).2).symm
  obtain ⟨hda', hregA'⟩ := regular q a' ha'
  obtain ⟨hdb', hregB'⟩ := regular q b' hb'
  have hopposite := terminal_phases g C F hC hF q p r hr (hball q) a' b' hab' ha' hb'
    hda' hdb' hregA' hregB'
    (congrArg (fun w : Phase S => w.1) hra') (congrArg (fun w : Phase S => w.1) hrb')
  rw [hra', hrb', reversePhase_reversePhase] at hopposite

  -- Shifting the first flow curve to its endpoint gives the reversed second curve.
  have hshift := (hF (reversePhase (F.curve B 1))).2.2.2 I
    (affineCurve S (F.curve A) 1 1) (mem_univ _)
    (by simpa [affineCurve] using hterminal) (affine_geo A 1 1)
  have hreturn : F.curve A 2 = A := by
    have hstep : F.curve (reversePhase (F.curve B 1)) 1 = F.curve A 2 := by
      simpa [affineCurve, one_add_one_eq_two] using hshift.2 (mem_univ (1 : ℝ))
    exact hstep.symm.trans ((reverse_end B).trans
      (by rw [← hopposite, reversePhase_reversePhase]))
  have hper := (PeriodicFlow.periodic_iff_return C (F.curve A) 2 (hgeo A)).2.mpr
    (hreturn.trans (at_zero A).symm)
  have hnconst : ∃ s t : ℝ, (F.curve A s).1 ≠ (F.curve A t).1 := by
    refine ⟨1, 0, ?_⟩
    rw [at_zero A]
    change fiberExponential F p a ≠ p
    rw [hea]
    intro hqp
    have hdist : lengthDistance g p q = r := hmin.2.symm.trans ha
    rw [hqp, CompleteExponentialMinimizers.lengthDistance_self] at hdist
    exact hr.ne' hdist.symm
  have hclosed : isClosedGeodesic C 2 (F.curve A) := ⟨by norm_num, hgeo A, hper, hnconst⟩
  have hspeed : tangentNorm g (F.curve A 0).1 (F.curve A 0).2 = r := by
    rw [at_zero A]
    exact ha
  have hu := (PeriodicFlow.unit_reparametrization g C hC 2 (F.curve A) hclosed).1
  rw [hspeed, mul_comm r 2] at hu
  refine ⟨_, hu, ?_⟩
  rw [(PeriodicFlow.length_eq_speed_mul g C hC _ hu.1.2.1 _ hu.1.1).1, hu.2 0, one_mul]

end Geo0701.DoubleMinimum
