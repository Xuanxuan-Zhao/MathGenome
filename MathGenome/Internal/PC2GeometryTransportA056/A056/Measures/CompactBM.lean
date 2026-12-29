import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CompactBM
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BoxBM
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

open MeasureTheory Set Filter Topology Metric
open scoped Pointwise
namespace A056.CompactBM
open BoxQuantiles BoxBM
variable {d : ℕ}

private theorem boxes {K U : Set (E d)} (hk : IsCompact K) (hu : IsOpen U)
    (h : K ⊆ U) : ∃ A, IsBoxUnion A ∧ K ⊆ A ∧ A ⊆ U := by
  classical
  have localBox (x : K) : ∃ b : Box d, b.base ∈ 𝓝 x.val ∧ b.base ⊆ U := by
    have hn : WithLp.toLp 2 ⁻¹' U ∈ 𝓝 (WithLp.ofLp x.val) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).continuousAt
        (hu.mem_nhds (h x.property))
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
    let b : Box d := ⟨0,0,WithLp.toLp 2 (fun i => x.val i - r/2),
      WithLp.toLp 2 (fun i => x.val i + r/2)⟩
    have he : b.base = WithLp.ofLp ⁻¹' closedBall (WithLp.ofLp x.val) (r/2) := by
      ext y
      simp [Box.base, b, closedBall_pi _ (half_pos hr).le, Real.closedBall_eq_Icc, Pi.le_def, forall_and]
    refine ⟨b, ?_, ?_⟩ <;> rw [he]
    · exact (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).continuousAt
        (closedBall_mem_nhds _ (half_pos hr))
    · intro y hy
      exact hs (closedBall_subset_ball (half_lt_self hr) hy)
  choose b hb hu' using localBox
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun x => interior (b x).base)
    (fun _ => isOpen_interior) fun y hy =>
      mem_iUnion.mpr ⟨⟨y,hy⟩, mem_interior_iff_mem_nhds.mpr (hb ⟨y,hy⟩)⟩
  refine ⟨_, ⟨s.image b,rfl⟩, hs.trans ?_, ?_⟩
  · exact iUnion₂_subset fun x hx => interior_subset.trans
      (subset_biUnion_of_mem (Finset.mem_image_of_mem b hx))
  · refine iUnion₂_subset fun a ha => ?_
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    exact hu' x

theorem inequality : inequalitySpec := by
  intro d hd K L hk hl hK hL t ht
  let M := (1-t) • K + t • L
  have hm : IsCompact M := (hk.smul (1-t)).add (hl.smul t)
  have hp : 0 ≤ 1 / (d : ℝ) := by positivity
  have lim : Tendsto (fun r => volume.real (cthickening r M) ^ (1/(d:ℝ)))
      (𝓝[>] 0) (𝓝 (volume.real M ^ (1/(d:ℝ)))) :=
    ((ENNReal.tendsto_toReal (hm.measure_ne_top (μ := volume))).comp
      ((tendsto_measure_cthickening_of_isCompact hm).mono_left nhdsWithin_le_nhds)).rpow_const
        (Or.inr hp)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with r hr
  let f : E d × E d → E d := fun z => (1-t) • z.1 + t • z.2
  have hf : Continuous f := by unfold f; fun_prop
  have hprod : K ×ˢ L ⊆ f ⁻¹' thickening r M := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact self_subset_thickening hr M ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
  obtain ⟨U,V,hu,hv,ku,lv,hs⟩ := generalized_tube_lemma hk hl
    (isOpen_thickening.preimage hf) hprod
  obtain ⟨A,ha,ka,au⟩ := boxes hk hu ku
  obtain ⟨B,hb,lb,bv⟩ := boxes hl hv lv
  have sub : (1-t) • A + t • B ⊆ cthickening r M := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact thickening_subset_cthickening r M (hs (a := (x,y)) ⟨au hx,bv hy⟩)
  refine le_trans ?_ (le_trans (BoxBM.inequality hd A B ha hb (hK.mono ka)
    (hL.mono lb) t ht) ?_)
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg
        (measureReal_mono ka ha.compact.measure_ne_top) hp) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg
        (measureReal_mono lb hb.compact.measure_ne_top) hp) ht.1)
  · exact Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono sub hm.isBounded.cthickening.measure_lt_top.ne) hp

end A056.CompactBM
