import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_6_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCancelFill
import Mathlib.Geometry.Manifold.SmoothApprox

noncomputable section
namespace JointTopology.Differential.DCancelFill
open JointTopology.Homotopy.C1_1.Spec C5_6_A1.Spec Set Filter
open scoped ContDiff Topology
variable {d : ℕ}

private def scale (r : ℝ) (x : V d) := (max r ‖x‖)⁻¹ • x

private theorem scale_cont {r : ℝ} (hr : 0 < r) : Continuous (scale (d := d) r) := by
  exact ((continuous_const.max continuous_norm).inv₀
    (fun x => (hr.trans_le (le_max_left r ‖x‖)).ne')).smul continuous_id

private theorem scale_norm {r : ℝ} (hr : 0 < r) (x : V d) :
    ‖scale r x‖ = ‖x‖ / max r ‖x‖ := by
  rw [scale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr
    (hr.trans_le (le_max_left _ _))), div_eq_inv_mul]

private theorem scale_le {r : ℝ} (hr : 0 < r) (x : V d) : ‖scale r x‖ ≤ 1 := by
  rw [scale_norm hr, div_le_iff₀ (hr.trans_le (le_max_left _ _)), one_mul]
  exact le_max_right _ _

private theorem scale_one {x : V d} (hx : ‖x‖ ≤ 1) : scale 1 x = x := by
  simp [scale, max_eq_left hx]

private theorem continuousFill (g : V d → V d) (ρ : ℝ) (hp : 0 < ρ) (hr : ρ < 1)
    (hs : ∀ x, ‖x‖ ≤ 1 → ContDiffAt ℝ ∞ g x)
    (hn : ∀ x, ρ ≤ ‖x‖ → ‖x‖ ≤ 1 → g x ≠ 0)
    (F : C(Ball d, Sphere d))
    (he : ∀ z : Sphere d, (F (inclusion z)).val = ‖g (ρ • z.val)‖⁻¹ • g (ρ • z.val)) :
    ∃ u : V d → V d, Continuous u ∧ (∀ x, u x ≠ 0) ∧
      ∀ x, ρ < ‖x‖ → ‖x‖ ≤ 1 → u x = g x := by
  let p : V d → Ball d := fun x => ⟨scale ρ x, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact scale_le hp x⟩
  have pc : Continuous p := (scale_cont hp).subtype_mk _
  let v := fun x : V d => g (scale 1 x)
  have vc : Continuous v := continuous_iff_continuousAt.mpr fun x =>
    (hs _ (scale_le one_pos x)).continuousAt.comp (scale_cont one_pos).continuousAt
  have vn : ∀ x, ρ ≤ ‖x‖ → v x ≠ 0 := by
    intro x hx
    apply hn _ _ (scale_le one_pos x)
    rcases le_total ‖x‖ 1 with h|h
    · rwa [scale_one h]
    · rw [scale_norm one_pos, max_eq_right h, div_self (hp.trans_le hx).ne']
      exact hr.le
  let w := fun x => (‖v x‖ + (ρ - ‖x‖)) • (F (p x)).val
  have wc : Continuous w := (vc.norm.add (continuous_const.sub continuous_norm)).smul
    (F.continuous.comp pc).subtype_val
  refine ⟨fun x => if ‖x‖ ≤ ρ then w x else v x, ?_, ?_, ?_⟩
  · apply continuous_if_le continuous_norm continuous_const wc.continuousOn vc.continuousOn
    intro x hx
    change ‖x‖ = ρ at hx
    let z : Sphere d := ⟨scale ρ x, by
      rw [Metric.mem_sphere, dist_zero_right, scale_norm hp, hx, max_self, div_self hp.ne']⟩
    have ez : ρ • z.val = x := by
      change ρ • scale ρ x = x
      rw [scale, hx, max_self, smul_inv_smul₀ hp.ne']
    have e := he z
    rw [ez] at e
    change (‖v x‖ + (ρ - ‖x‖)) • (F (inclusion z)).val = v x
    have ev : v x = g x := congrArg g (scale_one (hx.le.trans hr.le))
    rw [e, ev, hx, sub_self, add_zero, smul_inv_smul₀ (norm_ne_zero_iff.mpr
      (hn x hx.ge (hx.le.trans hr.le)))]
  · intro x
    dsimp only
    split_ifs with h
    · have pos : 0 < ‖v x‖ + (ρ - ‖x‖) := by
        rcases h.lt_or_eq with h|h
        · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (sub_pos.mpr h)
        · rw [h, sub_self, add_zero]
          exact norm_pos_iff.mpr (vn x h.ge)
      apply smul_ne_zero pos.ne'
      exact norm_pos_iff.mp (by rw [norm_eq_of_mem_sphere (F (p x))]; exact one_pos)
    · exact vn x (le_of_not_ge h)
  · intro x hx h
    dsimp only
    rw [ite_eq_right hx.not_ge]
    exact congrArg g (scale_one h)

private theorem smoothFill (g u : V d → V d) (ρ : ℝ) (hp : 0 < ρ) (hr : ρ < 1)
    (hs : ∀ x, ‖x‖ ≤ 1 → ContDiffAt ℝ ∞ g x)
    (hc : Continuous u) (hn : ∀ x, u x ≠ 0)
    (he : ∀ x, ρ < ‖x‖ → ‖x‖ ≤ 1 → u x = g x) :
    ∃ (G : V d → V d) (r : ℝ), 0 < r ∧ r < 1 ∧
      (∀ x, ‖x‖ < 1 → ContDiffAt ℝ ∞ G x ∧ G x ≠ 0) ∧
      ∀ x, r < ‖x‖ → ‖x‖ < 1 → G x = g x := by
  obtain ⟨a, ha, ha'⟩ := exists_between hr
  obtain ⟨b, hb, hb'⟩ := exists_between ha'
  let S := {x : V d | a ≤ ‖x‖} ∩ {x | ‖x‖ ≤ b}
  let U := {x : V d | ρ < ‖x‖} ∩ {x | ‖x‖ < 1}
  have hS : IsClosed S := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have ho : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hU : U ∈ 𝓝ˢ S := ho.mem_nhdsSet.mpr fun _ hx =>
    ⟨ha.trans_le hx.1, lt_of_le_of_lt hx.2 hb'⟩
  have hg : ContDiffOn ℝ ∞ g U := fun x hx =>
    (hs x (le_of_lt hx.2)).contDiffWithinAt
  have hu : ContDiffOn ℝ ∞ u U := hg.congr fun x hx => he x hx.1 (le_of_lt hx.2)
  obtain ⟨k, hk, hdist, hfix, _⟩ :=
    hc.exists_contDiff_approx_and_eqOn ⊤ hc.norm (fun x => norm_pos_iff.mpr (hn x)) hS hU hu
  have kn : ∀ x, k x ≠ 0 := by
    intro x e
    have h := hdist x
    rw [e, dist_zero_left] at h
    exact lt_irrefl _ h
  let G := fun x => if ‖x‖ ≤ a then k x else g x
  have eg : ∀ x, a < ‖x‖ → G x = g x := fun x hx => ite_eq_right hx.not_ge
  refine ⟨G, a, hp.trans ha, ha', ?_, fun x hx _ => eg x hx⟩
  intro x hx
  by_cases h : ‖x‖ ≤ a
  · have e : G =ᶠ[𝓝 x] k := by
      filter_upwards [(isOpen_lt continuous_norm (continuous_const (y := b))).mem_nhds
        (show ‖x‖ < b from h.trans_lt hb)] with y hy
      dsimp only [G]
      split_ifs with hya
      · rfl
      · have ay := lt_of_not_ge hya
        have yb : ‖y‖ < b := hy
        exact ((hfix (show y ∈ S from ⟨ay.le, yb.le⟩)).trans
          (he y (ha.trans ay) (yb.trans hb').le)).symm
    exact ⟨hk.contDiffAt.congr_of_eventuallyEq e, e.eq_of_nhds.symm ▸ kn x⟩
  · have ax := lt_of_not_ge h
    have e : G =ᶠ[𝓝 x] g := by
      filter_upwards [(isOpen_lt (continuous_const (y := a)) continuous_norm).mem_nhds ax]
        with y hy using eg y hy
    refine ⟨(hs x hx.le).congr_of_eventuallyEq e, ?_⟩
    rw [eg x ax, ← he x (ha.trans ax) hx.le]
    exact hn x

theorem fill : fillType := by
  intro d hd g ρ hp hr hs hn f hf c hc hz
  obtain ⟨F, hF⟩ := C5_6_A1.extension d hd f c hc hz
  obtain ⟨u, hu, hnu, heu⟩ := continuousFill g ρ hp hr hs hn F (fun z => by
    rw [hF z, hf z])
  exact smoothFill g u ρ hp hr hs hu hnu heu

end JointTopology.Differential.DCancelFill
