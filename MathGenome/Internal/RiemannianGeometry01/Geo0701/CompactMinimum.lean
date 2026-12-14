import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.CompactMinimum
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0101
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Geo0701.InjectivityContinuous
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PointwiseInjectivity

set_option autoImplicit false

namespace Geo0701.CompactMinimum

open Set
open scoped ENNReal
open P202.CompleteExponentialData P202.CutTimeData P202.ExponentialData P202.MyersData
open Geo0701Specs.CompactMinimum Geo0701Specs.InjectivityRadius

universe u

theorem length_complete : lengthCompleteType.{u} := by
  intro n M _ _ _ S g
  obtain ⟨d, htop, hdist⟩ := C0101.lengthDistance_metric g
  have hcompact : @CompactSpace M d.toUniformSpace.toTopologicalSpace := by
    rw [htop]
    infer_instance
  exact ⟨d, htop, hdist, @complete_of_compact M d.toUniformSpace hcompact⟩

theorem diameter_bound : diameterBoundType.{u} := by
  intro n M _ _ _ S g
  have hbounded : BddAbove (range (fun z : M × M => lengthDistance g z.1 z.2)) :=
    (isCompact_range (C0101.lengthDistance_continuous g)).bddAbove
  refine ⟨hbounded, fun p q => ?_⟩
  exact le_csSup hbounded ⟨(p, q), rfl⟩

theorem cut_time_bound : cutTimeBoundType.{u} := by
  intro n M _ _ _ S g hn C hC F hF p v
  obtain ⟨_, _, _, hinterval, hfinite, _⟩ :=
    C0210Fixed.minimizing_interval S g hn (length_complete S g) C hC F hF p v
  have hdist := (diameter_bound S g).2 p
  have hfin : cutTime g F p v ≠ ⊤ := by
    intro hinf
    let t := max (lengthDiameter g) 0 + 1
    have htmax : max (lengthDiameter g) 0 < t :=
      lt_add_of_pos_right _ zero_lt_one
    have ht0 : 0 ≤ t := (le_max_right (lengthDiameter g) 0).trans htmax.le
    have hDt : lengthDiameter g < t := (le_max_left (lengthDiameter g) 0).trans_lt htmax
    have ht : t ∈ minimizingTimes g F p v :=
      (hinterval t).mpr ⟨ht0, hinf ▸ le_top⟩
    have heq : lengthDistance g p (fiberExponential F p (t • v.val)) = t := ht.2
    exact hDt.not_ge (heq ▸ hdist (fiberExponential F p (t • v.val)))
  have hend := (hfinite hfin).2.2
  have hle : (cutTime g F p v).toReal ≤ lengthDiameter g :=
    hend ▸ hdist (cutPoint g F p v hfin)
  exact ⟨hfin, ENNReal.ofReal_toReal hfin ▸ ENNReal.ofReal_le_ofReal hle⟩

theorem minimum : minimumType.{u} := by
  intro n M _ _ _ S g hn C hC F hF
  have hc := length_complete S g
  have hcontinuous := InjectivityRadius.injAt_continuous S g hn hc C hC F hF
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcontinuous.continuousOn
  have hp_le (x : M) : injAtValue g F p ≤ injAtValue g F x := hp (mem_univ x)
  have hinj : injAtValue g F p = injValue g F :=
    le_antisymm (le_iInf hp_le) (iInf_le (injAtValue g F) p)
  obtain ⟨hpos, v, hv, _⟩ := PointwiseInjectivity.inj_at_minimum S g hn hc C hC F hF p
  have hinj_pos : 0 < injValue g F := hinj ▸ hpos
  have hinj_finite : injValue g F < ⊤ := by
    rw [← hinj, hv]
    exact lt_top_iff_ne_top.mpr (cut_time_bound S g hn C hC F hF p v).1
  refine ⟨hinj_pos, hinj_finite, ⟨p, v, hv.symm, hinj⟩, fun x => ?_⟩
  apply (PointwiseInjectivity.diffeo_ball_iff_le_cut_time S g hn hc C hC F hF x _
    (ENNReal.toReal_pos hinj_pos.ne' hinj_finite.ne)).mpr
  intro w
  rw [ENNReal.ofReal_toReal hinj_finite.ne]
  obtain ⟨_, u, hu, hu_le⟩ := PointwiseInjectivity.inj_at_minimum S g hn hc C hC F hF x
  calc
    injValue g F ≤ injAtValue g F x := iInf_le (injAtValue g F) x
    _ = cutTime g F x u := hu
    _ ≤ cutTime g F x w := hu_le w

end Geo0701.CompactMinimum
