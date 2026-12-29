import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTTwistContact
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RademacherPart
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open MeasureTheory Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction
namespace A056.OT

private theorem minimum_locallyLipschitz {d : ℕ} {Y : Type} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {U : Set (E d)} (hU : IsOpen U)
    {c : E d × Y → ℝ} {D : E d × Y → E d →L[ℝ] ℝ}
    (hD : ContinuousOn D (U ×ˢ univ))
    (hd : ∀ x ∈ U, ∀ y : Y, HasFDerivAt (fun z => c (z,y)) (D (x,y)) x)
    {F : E d → ℝ} {g : Y → ℝ}
    (hF : ∀ x ∈ U, IsLeast (range fun y => c (x,y) - g y) (F x)) :
    LocallyLipschitzOn U F := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hK := (isCompact_closedBall x r).prod (isCompact_univ (X := Y))
  obtain ⟨L, hL⟩ := (hK.image_of_continuousOn
    (hD.nnnorm.mono (prod_mono hsub (Subset.refl _)))).bddAbove
  refine ⟨L, closedBall x r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  refine CompactDual.dist_min (hF a (hsub ha)) (hF b (hsub hb)) fun y => ?_
  have hLip : LipschitzOnWith L (fun z => c (z,y)) (closedBall x r) :=
    (convex_closedBall x r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun z => D (z,y)) (fun z hz => (hd z (hsub hz) y).hasFDerivWithinAt)
      (fun z hz => hL ⟨(z,y), ⟨hz, trivial⟩, rfl⟩)
  rw [dist_sub_right]
  exact hLip.dist_le_mul a ha b hb

private theorem scalar_rademacher {d : ℕ} {U : Set (E d)} (hU : IsOpen U)
    {F : E d → ℝ} (hF : LocallyLipschitzOn U F) :
    ∀ᵐ x ∂volume.restrict U, DifferentiableAt ℝ F x := by
  apply ExpandedFA.Sobolev.Lines.ae_on_set_of_locally_ae
  intro x hx
  obtain ⟨L, s, hs, hL⟩ := hF hx
  rw [hU.nhdsWithin_eq hx] at hs
  obtain ⟨v, hvs, hv, hxv⟩ := _root_.mem_nhds_iff.mp hs
  refine ⟨⟨v,hv⟩, hxv, ?_⟩
  filter_upwards [(hL.mono hvs).ae_differentiableWithinAt hv.measurableSet,
    ae_restrict_mem hv.measurableSet] with z hz hzv
  exact hz.differentiableAt (hv.mem_nhds hzv)

theorem twistContact : Spec.twistContact := by
  intro d m U X Y _ _ _ hU hX c D hc hD hd ht μ ν hac
  let _ : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  let k : X × Y → ℝ := fun z => c (z.1.val,z.2)
  have hk : Continuous k := hc.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z => ⟨hX z.1.property, trivial⟩)
  obtain ⟨⟨f,g,hfg,he,hmin⟩, hcontact⟩ := compactDualAttainment μ ν k hk
  obtain ⟨hclosed, hopt⟩ := hcontact f g hfg he
  let F : E d → ℝ := fun x => sInf (range fun y => c (x,y) - g y)
  have hF : ∀ x ∈ U, IsLeast (range fun y => c (x,y) - g y) (F x) := by
    intro x hx
    have h : Continuous fun y : Y => c (x,y) :=
      hc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hx, trivial⟩)
    exact (isCompact_range (h.sub g.continuous)).isLeast_sInf (range_nonempty _)
  have hext : ∀ x : X, F x.val = f x :=
    fun x => (hF _ (hX x.property)).unique (hmin x)
  have hlip := minimum_locallyLipschitz hU hD hd (g := g) hF
  refine ⟨f,g,F,hfg,he,hext,hF,hlip,hclosed,?_,?_⟩
  · intro π hπ
    exact mem_of_superset Measure.support_mem_ae ((hopt π hπ.1).mp hπ)
  · have ha := (ae_restrict_iff' hU.measurableSet).mp (scalar_rademacher hU hlip)
    filter_upwards [ae_of_ae_map measurable_subtype_coe.aemeasurable (hac.ae_le ha)] with x hx
    have hxu := hX x.property
    have hdiff := hx hxu
    refine ⟨hdiff, ?_⟩
    have grad (y : Y) (hy : f x + g y = c (x.val,y)) :
        D (x.val,y) = fderiv ℝ F x.val := by
      have hloc : IsLocalMin (fun z => c (z,y) - g y - F z) x.val := by
        filter_upwards [hU.mem_nhds hxu] with z hz
        change c (x.val,y) - g y - F x.val ≤ c (z,y) - g y - F z
        rw [← hy, hext, add_sub_cancel_right, sub_self]
        exact sub_nonneg.mpr ((hF z hz).2 (mem_range_self y))
      exact sub_eq_zero.mp (hloc.hasFDerivAt_eq_zero
        (((hd _ hxu y).sub_const (g y)).sub hdiff.hasFDerivAt))
    intro y hy w hw
    exact ht x ((grad y hy).trans (grad w hw).symm)

end A056.OT
