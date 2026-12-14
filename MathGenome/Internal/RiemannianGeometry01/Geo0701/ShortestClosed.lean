import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ShortestClosed
import MathGenome.Internal.RiemannianGeometry01.Geo0701.CompactMinimum
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ClosedLengthBound
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PeriodicFlow
import MathGenome.Internal.RiemannianGeometry01.Geo0701.BoundedPhases

set_option autoImplicit false

namespace Geo0701.ShortestClosed

open Set
open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open Geo0701.Specs.ClosedGeodesics
open Geo0701Specs.InjectivityRadius (injValue)
open scoped ENNReal

universe u

theorem exists_shortest : _root_.Specs.Geo0701.ShortestClosed.existsShortestType.{u} := by
  intro n M _ _ _ S g hn C hC hell
  let : T2Space (Phase S) := (phaseManifold S).topologicalManifold.hausdorff
  obtain ⟨F, hF⟩ := C0105.family_exists S C
  have hcomplete := CompactMinimum.length_complete S g
  have htime (w : Phase S) : (F.interval w).carrier = univ :=
    (C0301.hopfRinow S g C hC).1.mp hcomplete w (F.interval w) (F.curve w) (hF w)
  have hflow : Continuous (flow F) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hz : z ∈ flowDomain F := by
      change z.1 ∈ (F.interval z.2).carrier
      rw [htime]
      exact mem_univ _
    exact ((C0105.domain_open_smooth S C F hF).2 z hz).1.1

  have hlengths := PeriodicFlow.lengths_eq_unit_periods g C hC
  have hreturn (P : ℝ) := PeriodicFlow.unit_period_iff_flow_return g C hC hcomplete F hF P
  have hnonempty : (closedGeodesicLengths g C).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro hempty
    exact hell.ne (by simp [ell, hempty])
  obtain ⟨L, hL⟩ := hnonempty
  rw [hlengths] at hL
  obtain ⟨P₀, q₀, hq₀, _⟩ := hL
  obtain ⟨_, w₀, hw₀, hret₀⟩ := (hreturn P₀).mp ⟨q₀, hq₀⟩

  let b : ℝ≥0∞ := 2 * injValue g F
  let a : ℝ := b.toReal
  have hb : b ≤ ell g C := ClosedLengthBound.two_mul_inj_le_ell g C hC hcomplete hn F hF
  have hbpos : 0 < b :=
    ENNReal.mul_pos (by norm_num) (CompactMinimum.minimum S g hn C hC F hF).1.ne'
  have hapos : 0 < a := ENNReal.toReal_pos hbpos.ne' (hb.trans_lt hell).ne
  have hlower (P : ℝ) (q : ℝ → Phase S) (hq : isUnitClosedGeodesic g C P q) : a ≤ P := by
    have hmem : ENNReal.ofReal P ∈ closedGeodesicLengths g C := by
      rw [hlengths]
      exact ⟨P, q, hq, rfl⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hb.trans (sInf_le hmem))).trans_eq (ENNReal.toReal_ofReal hq.1.1.le)

  -- Restrict to times up to one known return, keeping the full unit phase.
  let U := (univ : Set (UnitTangent g))
  let := unitTangent_compactSpace g
  have hU : IsCompact U := isCompact_univ
  let R : Set (ℝ × UnitTangent g) :=
    {z | flow F (z.1, z.2.val) = z.2.val}
  have hR : IsClosed R :=
    isClosed_eq (hflow.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      (continuous_subtype_val.comp continuous_snd)
  have hcompact : IsCompact ((Icc a P₀ ×ˢ U) ∩ R) :=
    (isCompact_Icc.prod hU).inter_right hR
  have hmem₀ : (P₀, ⟨w₀, hw₀⟩) ∈ (Icc a P₀ ×ˢ U) ∩ R :=
    ⟨⟨⟨hlower P₀ q₀ hq₀, le_rfl⟩, mem_univ _⟩, hret₀⟩
  obtain ⟨z, hz, hmin⟩ :=
    hcompact.exists_isMinOn ⟨_, hmem₀⟩ continuous_fst.continuousOn
  have hzpos : 0 < z.1 := hapos.trans_le hz.1.1.1
  have hle (P : ℝ) (q : ℝ → Phase S) (hq : isUnitClosedGeodesic g C P q) : z.1 ≤ P := by
    obtain ⟨_, w, hw, hret⟩ := (hreturn P).mp ⟨q, hq⟩
    by_cases hP : P ≤ P₀
    · exact hmin (show (P, ⟨w, hw⟩) ∈ (Icc a P₀ ×ˢ U) ∩ R from
        ⟨⟨⟨hlower P q hq, hP⟩, mem_univ _⟩, hret⟩)
    · exact hz.1.1.2.trans (le_of_not_ge hP)

  obtain ⟨q, hq⟩ := (hreturn z.1).mpr ⟨hzpos, z.2.val, z.2.property, hz.2⟩
  have hlength : closedGeodesicLength g z.1 q = z.1 := by
    rw [(PeriodicFlow.length_eq_speed_mul g C hC q hq.1.2.1 z.1 hzpos).1, hq.2 0, one_mul]
  refine ⟨z.1, q, hq, (PeriodicFlow.smooth C q hq.1.2.1).1, ?_, ?_⟩
  · rw [hlength]
    change ENNReal.ofReal z.1 = sInf (closedGeodesicLengths g C)
    rw [hlengths]
    apply le_antisymm
    · refine le_sInf ?_
      rintro _ ⟨P, r, hr, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hle P r hr)
    · exact sInf_le ⟨z.1, q, hq, rfl⟩
  · intro P r hr
    obtain ⟨hunit, hlen⟩ := PeriodicFlow.unit_reparametrization g C hC P r hr
    rw [hlength, hlen]
    exact hle _ _ hunit

end Geo0701.ShortestClosed
