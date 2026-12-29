import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_LINEAR_HOELDER
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.EllipticGradientDecay
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.HolderGradient

open MeasureTheory Metric Set Filter
open scoped InnerProductSpace NNReal MeasureTheory Topology
namespace A056
open Disk
variable {m : ℕ} {D : Disk m}

private lemma mean_min {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {μ : Measure (E m)} [IsFiniteMeasure μ]
    {f : E m → V} (hf : MemLp f 2 μ) (b : V) :
    (∫ x, ‖f x - ⨍ z, f z ∂μ‖ ^ 2 ∂μ) ≤ ∫ x, ‖f x - b‖ ^ 2 ∂μ := by
  let a := ⨍ z, f z ∂μ
  have h : MemLp (fun x => f x - a) 2 μ := hf.sub (memLp_const a)
  have i := h.integrable (by norm_num)
  have j := (i.const_inner (𝕜 := ℝ) (a - b)).const_mul (2 : ℝ)
  have e : (∫ x, 2 * ⟪a - b, f x - a⟫_ℝ ∂μ) = 0 := by
    rw [integral_const_mul, integral_inner i, integral_sub_average, inner_zero_right, mul_zero]
  refine le_trans (le_of_eq (add_zero _).symm) ?_
  rw [← e, ← integral_add h.norm.integrable_sq j]
  apply integral_mono (h.norm.integrable_sq.add j) (hf.sub (memLp_const b)).norm.integrable_sq
  intro x
  change ‖f x - a‖ ^ 2 + 2 * ⟪a - b, f x - a⟫_ℝ ≤ ‖f x - b‖ ^ 2
  rw [← sub_add_sub_cancel (f x) a b, norm_add_sq_real, real_inner_comm]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma mean_le_osc (w : D.Pair 1) (y : E m) (r : ℝ)
    (hs : ball y r ⊆ D.domain) :
    (∫ x in ball y r, ‖w.snd x - (⨍ z in ball y r, w.snd z)‖ ^ 2) ≤
      GradientDecay.osc w y r := by
  have : IsFiniteMeasure (volume.restrict (ball y r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h := (Lp.memLp w.snd).mono_measure
    (show volume.restrict (ball y r) ≤ D.measure from Measure.restrict_mono hs le_rfl)
  apply le_ciInf
  intro b
  let c : Jacobian m 1 := WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun _ => b i))
  refine (mean_min h c).trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with x
  simp [PiLp.norm_sq_eq_of_L2, Frozen.grad, c]

/-- Continuous representatives of the same a.e. data coincide on overlaps. -/
lemma Disk.agreeOnOverlap {B : Disk m} {u v f : E m → E 1}
    (hu : ContinuousOn u D.domain) (hv : ContinuousOn v B.domain)
    (eu : u =ᵐ[D.measure] f) (ev : v =ᵐ[B.measure] f) :
    EqOn u v (D.domain ∩ B.domain) := by
  have e : u =ᵐ[volume.restrict (D.domain ∩ B.domain)] v :=
    EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left eu)
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right ev.symm)
  exact Measure.eqOn_of_ae_eq e (hu.mono inter_subset_left) (hv.mono inter_subset_right)
    (by rw [(show IsOpen (D.domain ∩ B.domain) from isOpen_ball.inter isOpen_ball).interior_eq]
        exact subset_closure)

theorem linearHolder : LinearHolderSpec.linearHolder := by
  intro m D A F w a B H σ ha hB hH hσ hσ1 symm lower upper hA hF hw
  have each (β : ℝ≥0) (hb : 0 < β) (hbs : (β : ℝ) < σ) :
      ∃ u : E m → E 1, u =ᵐ[D.measure] w.fst ∧
        jacobian u =ᵐ[D.measure] w.snd ∧ D.LocalHolder 1 β u := by
    obtain ⟨δ,hd,hd'⟩ := exists_between (lt_min (sub_pos.mpr hbs)
      (show (0 : ℝ) < (m : ℝ) / 4 by have := D.dim_pos; positivity))
    have dec := GradientDecay.estimates D A F w a B H σ β δ ha hB hH hσ hσ1
      hb hbs hd (lt_min_iff.mp hd').1 (lt_min_iff.mp hd').2 symm lower upper hA hF hw
    have hb1 : β < 1 := by exact_mod_cast hbs.trans hσ1
    refine Exists.imp (fun _ h => ⟨h.1,h.2.2.1,h.2.1⟩)
      (holderGradient D w.fst w.snd β hb hb1 ?_ ?_ hw.1 ?_)
    · exact fun _ _ hs => (Lp.memLp w.fst).mono_measure (Measure.restrict_mono hs le_rfl)
    · exact fun _ _ hs => (Lp.memLp w.snd).mono_measure (Measure.restrict_mono hs le_rfl)
    · intro S hS
      obtain ⟨R,hR,hsub⟩ := (Campanato.compactDisk S).exists_cthickening_subset_open
        (show IsOpen D.domain from isOpen_ball) hS
      obtain ⟨C,hC,hdec⟩ := dec R hR
      refine ⟨C,R,hC.le,hR,?_⟩
      intro y hy r hr hrR hs
      have sub : ball y R ⊆ D.domain := ball_subset_closedBall.trans
        ((closedBall_subset_cthickening (subset_closure hy) R).trans hsub)
      exact (mean_le_osc w y r hs).trans (hdec y sub r hr hrR.le).2
  obtain ⟨t,ht,hts⟩ := exists_between hσ
  obtain ⟨u,eu,ju,hu⟩ := each ⟨t,ht.le⟩ ht hts
  refine ⟨u,eu,ju,?_⟩
  intro β hb hbs
  obtain ⟨v,ev,_,hv⟩ := each β hb hbs
  have eq : EqOn u v D.domain := fun _ hx =>
    Disk.agreeOnOverlap hu.1.continuousOn hv.1.continuousOn eu ev ⟨hx,hx⟩
  refine ⟨hu.1,?_⟩
  intro S hS
  obtain ⟨C,hC⟩ := hv.2 S hS
  have der (x) (hx : x ∈ S.domain) : iteratedFDeriv ℝ 1 u x = iteratedFDeriv ℝ 1 v x := by
    have e : u =ᶠ[𝓝 x] v := eventually_of_mem
      ((show IsOpen D.domain from isOpen_ball).mem_nhds (hS (subset_closure hx))) fun _ h => eq h
    exact (e.iteratedFDeriv ℝ 1).eq_of_nhds
  refine ⟨C,?_⟩
  intro x hx y hy
  rw [der x hx, der y hy]
  exact hC x hx y hy

end A056
