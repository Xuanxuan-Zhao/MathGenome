import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Green
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Harmonic
import Mathlib.Analysis.Complex.RemovableSingularity
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Metric D12Complex
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.Green
open private zero_mem_unitDisk isOpen_unitDisk holomorphic_comp pair_symm pair_comp
  pair_norm_deriv_mul from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open D12Complex.HarmonicRemovable (harmonicOn_congr)
open InnerProductSpace

abbrev planeGreen : planeGreen_type := Specs.YeChenExp.Green.planeGreen
abbrev planeGreenExtended : planeGreenExtended_type := Specs.YeChenExp.Green.planeGreenExtended

local notation "G" => Specs.YeChenExp.Green.planeGreen
local notation "G∞" => Specs.YeChenExp.Green.planeGreenExtended

theorem planeGreenExtended_pole : planeGreenExtended_pole_type := by
  classical
  intro U x hx
  simp [Specs.YeChenExp.Green.planeGreenExtended, Specs.YeChenExp.Geometry.green, hx]

private theorem green_finite_of_ne {U : Set ℂ} {x y : ℂ} (hne : y ≠ x) :
    G∞ U x y ≠ ⊤ := by
  classical
  unfold Specs.YeChenExp.Green.planeGreenExtended Specs.YeChenExp.Geometry.green
  simp only [ite_eq_right hne]
  split_ifs <;> simp

theorem planeGreenExtended_of_ne : planeGreenExtended_of_ne_type := by
  intro U x y hne
  exact (ENNReal.ofReal_toReal (green_finite_of_ne hne)).symm

theorem planeGreenExtended_zero : planeGreenExtended_zero_type := by
  classical
  intro U x y hy
  by_cases hx : x ∈ U
  · have hne : y ≠ x := fun h => hy (h.symm ▸ mem_connectedComponentIn hx)
    simp [Specs.YeChenExp.Green.planeGreenExtended, Specs.YeChenExp.Geometry.green,
      hx, hne, hy]
  · simp [Specs.YeChenExp.Green.planeGreenExtended, Specs.YeChenExp.Geometry.green, hx]

theorem planeGreen_zero : planeGreen_zero_type := by
  intro U x y hy
  change (G∞ U x y).toReal = 0
  rw [planeGreenExtended_zero hy, ENNReal.toReal_zero]

private theorem planeGreen_at_pole (U : Set ℂ) (x : ℂ) : G U x x = 0 := by
  classical
  change (G∞ U x x).toReal = 0
  by_cases hx : x ∈ U <;>
    simp [Specs.YeChenExp.Green.planeGreenExtended, Specs.YeChenExp.Geometry.green, hx]

private theorem inverse_at_center {C : Set ℂ} {ψ φ : ℂ → ℂ} {x : ℂ}
    (hp : BiholomorphicPair unitDisk C ψ φ) (h0 : ψ 0 = x) : φ x = 0 := by
  rw [← h0]
  exact hp.2.2.2.2.1 zero_mem_unitDisk

private theorem inverse_ne_zero {C : Set ℂ} {ψ φ : ℂ → ℂ} {x y : ℂ}
    (hp : BiholomorphicPair unitDisk C ψ φ) (h0 : ψ 0 = x)
    (hy : y ∈ C) (hne : y ≠ x) : φ y ≠ 0 := by
  intro he
  exact hne ((hp.2.2.2.2.2 hy).symm.trans ((congrArg ψ he).trans h0))

private theorem biholomorphic_injective {C D : Set ℂ} {f g : ℂ → ℂ}
    (hp : BiholomorphicPair C D f g) : InjOn f C :=
  hp.2.2.2.2.1.injOn

theorem planeGreenExtended_eq_riemann : planeGreenExtended_eq_riemann_type := by
  classical
  intro U x y ψ φ hU hp h0 hy hne
  obtain ⟨_, hq, hq0, _⟩ := normalized_riemann_pair hU
  obtain ⟨c, hc, _, he⟩ := riemann_pair_rotation hq hp hq0 h0
  change G∞ U x y = _
  unfold Specs.YeChenExp.Green.planeGreenExtended Specs.YeChenExp.Geometry.green
  rw [ite_eq_right (not_not.mpr hU.2.1), ite_eq_right hne, ite_eq_left ⟨hU, hy⟩,
    he hy, norm_mul, hc, one_mul]

private theorem inverse_log_pos {C : Set ℂ} {ψ φ : ℂ → ℂ} {x y : ℂ}
    (hp : BiholomorphicPair unitDisk C ψ φ) (h0 : ψ 0 = x)
    (hy : y ∈ C) (hne : y ≠ x) : 0 < -Real.log ‖φ y‖ :=
  neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (inverse_ne_zero hp h0 hy hne))
    (mem_ball_zero_iff.mp (hp.2.2.2.1 hy)))

theorem planeGreen_eq_riemann : planeGreen_eq_riemann_type := by
  intro U x y ψ φ hU hp h0 hy hne
  change (G∞ U x y).toReal = _
  rw [show G∞ U x y = _ from planeGreenExtended_eq_riemann hU hp h0 hy hne,
    ENNReal.toReal_ofReal (inverse_log_pos hp h0 hy hne).le]

private theorem green_eq_log {U : Set ℂ} {x y : ℂ} (hU : IsRiemannComponent U x)
    (hy : y ∈ connectedComponentIn U x) (hne : y ≠ x) :
    G U x y = -Real.log ‖(normalizedRiemannPair U x).2 y‖ := by
  obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair hU
  exact planeGreen_eq_riemann hU hp h0 hy hne

theorem planeGreen_pos : planeGreen_pos_type := by
  intro U x y hU hy hne
  obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair hU
  rw [green_eq_log hU hy hne]
  exact inverse_log_pos hp h0 hy hne

theorem planeGreen_biholomorphic : planeGreen_biholomorphic_type := by
  intro U V x y f hU hV hf hy
  by_cases hne : y = x
  · subst y
    rw [planeGreen_at_pole, planeGreen_at_pole]
  obtain ⟨g, hfg⟩ := hf
  obtain ⟨_, hp, hp0, _⟩ := normalized_riemann_pair hU
  have hx := mem_connectedComponentIn hU.2.1
  have hfy : f y ≠ f x := fun he => hne (biholomorphic_injective hfg hy hx he)
  rw [planeGreen_eq_riemann hV (pair_comp hfg hp) (congrArg f hp0)
    (hfg.2.2.1 hy) hfy, green_eq_log hU hy hne]
  rw [Function.comp_apply, hfg.2.2.2.2.1 hy]

theorem planeGreenExtended_biholomorphic : planeGreenExtended_biholomorphic_type := by
  intro U V x y f hU hV hf hy
  by_cases hne : y = x
  · subst y
    rw [planeGreenExtended_pole hU.2.1, planeGreenExtended_pole hV.2.1]
  have hfy : f y ≠ f x := by
    obtain ⟨g, hfg⟩ := hf
    exact fun he => hne (biholomorphic_injective hfg hy (mem_connectedComponentIn hU.2.1) he)
  rw [planeGreenExtended_of_ne hne, planeGreenExtended_of_ne hfy,
    planeGreen_biholomorphic hU hV hf hy]

private theorem ball_simplyConnected (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (ball c r) := by
  let : ContractibleSpace (↥(ball c r)) := Metric.contractibleSpace_ball hr
  exact inferInstanceAs (SimplyConnectedSpace (↥(ball c r)))

private theorem ball_proper (c : ℂ) (r : ℝ) : ball c r ≠ univ :=
  by
  intro h
  exact NormedSpace.unbounded_univ ℂ ℂ (h ▸ isBounded_ball)

private theorem ball_component {c a : ℂ} {r : ℝ} (ha : a ∈ ball c r) :
    connectedComponentIn (ball c r) a = ball c r := by
  have h := (ball_simplyConnected c (nonempty_ball.mp ⟨a, ha⟩)).isPathConnected
  exact h.isConnected.isPreconnected.connectedComponentIn ha

private theorem ball_riemann {c a : ℂ} {r : ℝ} (hr : 0 < r) (ha : a ∈ ball c r) :
    IsRiemannComponent (ball c r) a :=
  isRiemannComponent_of_domain isOpen_ball (ball_simplyConnected c hr) (ball_proper c r) ha

theorem planeGreen_unitDisk : planeGreen_unitDisk_type := by
  intro a z ha hz
  by_cases h : z = a
  · subst z
    rw [planeGreen_at_pole]
    simp
  have hc : connectedComponentIn unitDisk a = unitDisk := ball_component ha
  have hp : BiholomorphicPair unitDisk (connectedComponentIn unitDisk a)
      (DiskPhiInv a) (DiskPhi a) := by
    rw [hc]
    exact pair_symm (DiskAutomorphisms.phi_biholomorphicPair a ha)
  exact planeGreen_eq_riemann (ball_riemann zero_lt_one ha) hp (by simp [DiskPhiInv])
    (hc.symm ▸ hz) h

private theorem disk_green_symm {a z : ℂ} (ha : a ∈ unitDisk) (hz : z ∈ unitDisk) :
    G unitDisk a z = G unitDisk z a := by
  rw [planeGreen_unitDisk ha hz, planeGreen_unitDisk hz ha, norm_div, norm_div,
    norm_sub_rev z a]
  have h : star (1 - star a * z) = (1 - star z * a : ℂ) := by simp [mul_comm]
  rw [← h, norm_star]

theorem planeGreen_symm : planeGreen_symm_type := by
  intro U x y hU hy
  obtain ⟨_, hp, hp0, _⟩ := normalized_riemann_pair hU
  let ψ := (normalizedRiemannPair U x).1
  let φ := (normalizedRiemannPair U x).2
  have hxy : connectedComponentIn U y = connectedComponentIn U x :=
    (connectedComponentIn_eq hy).symm
  have hUy : IsRiemannComponent U y := by
    refine ⟨hU.1, connectedComponentIn_subset U x hy, ?_⟩
    rw [hxy]
    exact hU.2.2
  have hb (a : ℂ) (ha : a ∈ connectedComponentIn U x)
      (he : connectedComponentIn U a = connectedComponentIn U x) :
      IsBiholomorphism (connectedComponentIn U a) (connectedComponentIn unitDisk (φ a)) φ := by
    refine ⟨ψ, ?_⟩
    rw [he, show connectedComponentIn unitDisk (φ a) = unitDisk from
      ball_component (hp.2.2.2.1 ha)]
    exact pair_symm hp
  have hx := mem_connectedComponentIn hU.2.1
  rw [← planeGreen_biholomorphic hU (ball_riemann zero_lt_one (hp.2.2.2.1 hx))
      (hb x hx rfl) hy,
    ← planeGreen_biholomorphic hUy (ball_riemann zero_lt_one (hp.2.2.2.1 hy))
      (hb y hy hxy) (hxy.symm ▸ hx)]
  exact disk_green_symm (hp.2.2.2.1 hx) (hp.2.2.2.1 hy)

theorem planeGreenExtended_symm : planeGreenExtended_symm_type := by
  intro U x y hU hy
  change G∞ U x y = G∞ U y x
  by_cases hne : y = x
  · subst y
    rfl
  rw [planeGreenExtended_of_ne hne, planeGreenExtended_of_ne (Ne.symm hne),
    planeGreen_symm hU hy]

theorem planeGreen_disk : planeGreen_disk_type := by
  intro c a z r hr ha hz
  dsimp only
  let f : ℂ → ℂ := fun w => (w - c) / (r : ℂ)
  let g : ℂ → ℂ := fun w => c + (r : ℂ) * w
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hfg : BiholomorphicPair (ball c r) unitDisk f g := by
    refine ⟨⟨isOpen_ball, fun w _ => (differentiableAt_id.sub_const c).div_const _⟩,
      ⟨isOpen_unitDisk, fun w _ => ((differentiableAt_id.const_mul (r : ℂ)).const_add c)⟩,
      ?_, ?_, ?_, ?_⟩
    · intro w hw
      change f w ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff]
      rw [show ‖f w‖ = ‖w - c‖ / r by
        simp [f, Complex.norm_real, abs_of_pos hr]]
      exact (div_lt_one hr).mpr (mem_ball_iff_norm.mp hw)
    · intro w hw
      rw [mem_ball_iff_norm]
      change ‖c + (r : ℂ) * w - c‖ < r
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hr
    · intro w _
      change c + (r : ℂ) * ((w - c) / (r : ℂ)) = w
      field_simp
      ring
    · intro w _
      change (c + (r : ℂ) * w - c) / (r : ℂ) = w
      field_simp
      ring
  have ha' := hfg.2.2.1 ha
  have hz' := hfg.2.2.1 hz
  have hp : IsBiholomorphism (connectedComponentIn (disk c r) a)
      (connectedComponentIn unitDisk (f a)) f := by
    refine ⟨g, ?_⟩
    rw [show connectedComponentIn (disk c r) a = ball c r from ball_component ha,
      show connectedComponentIn unitDisk (f a) = unitDisk from ball_component ha']
    exact hfg
  change G (ball c r) a z = -Real.log ‖(f z - f a) / (1 - star (f a) * f z)‖
  rw [← planeGreen_biholomorphic (ball_riemann hr ha) (ball_riemann zero_lt_one ha') hp
    (show z ∈ connectedComponentIn (disk c r) a from (ball_component ha).symm ▸ hz)]
  exact planeGreen_unitDisk ha' hz'

theorem planeGreen_mono : planeGreen_mono_type := by
  intro U V x y hU hV hUV
  by_cases hyx : y = x
  · subst y
    rw [planeGreen_at_pole, planeGreen_at_pole]
  have hsub := connectedComponentIn_mono x hUV
  by_cases hy : y ∈ connectedComponentIn U x
  · obtain ⟨_, hp, hp0, _⟩ := normalized_riemann_pair hU
    obtain ⟨_, hq, hq0, _⟩ := normalized_riemann_pair hV
    let p := normalizedRiemannPair U x
    let q := normalizedRiemannPair V x
    let F := q.2 ∘ p.1
    have hmap : MapsTo p.1 unitDisk (connectedComponentIn V x) :=
      fun _ hz => hsub (hp.2.2.1 hz)
    have hF : HolomorphicOn unitDisk F := holomorphic_comp hq.2.1 hp.1 hmap
    have mF : MapsTo F unitDisk unitDisk := hq.2.2.2.1.comp hmap
    have hF0 : F 0 = 0 := by
      change q.2 (p.1 0) = 0
      rw [show p.1 0 = x from hp0]
      exact inverse_at_center hq hq0
    have hh := Schwarz.norm_le_norm F hF mF hF0 (p.2 y) (hp.2.2.2.1 hy)
    change ‖q.2 (p.1 (p.2 y))‖ ≤ ‖p.2 y‖ at hh
    rw [show p.1 (p.2 y) = y from hp.2.2.2.2.2 hy] at hh
    rw [green_eq_log hU hy hyx, green_eq_log hV (hsub hy) hyx]
    exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr (inverse_ne_zero hq hq0 (hsub hy) hyx)) hh)
  · rw [planeGreen_zero hy]
    by_cases hv : y ∈ connectedComponentIn V x
    · exact (planeGreen_pos hV hv hyx).le
    · rw [planeGreen_zero hv]

theorem planeGreenExtended_mono : planeGreenExtended_mono_type := by
  intro U V x y hU hV hUV
  by_cases h : y = x
  · subst y
    rw [planeGreenExtended_pole hU.2.1, planeGreenExtended_pole hV.2.1]
  rw [planeGreenExtended_of_ne h, planeGreenExtended_of_ne h]
  exact ENNReal.ofReal_le_ofReal (planeGreen_mono hU hV hUV)

theorem planeGreen_harmonic : planeGreen_harmonic_type := by
  intro U x hU
  obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair hU
  let C := connectedComponentIn U x
  let φ := (normalizedRiemannPair U x).2
  have hset : C ∩ {y | φ y ≠ 0} = C \ {x} := by
    ext y
    refine and_congr_right fun hy => ⟨?_, inverse_ne_zero hp h0 hy⟩
    rintro hne rfl
    exact hne (inverse_at_center hp h0)
  have hh := log_norm_harmonic C φ hp.2.1
  rw [hset] at hh
  have hn := (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hh.1).mp hh
  have hneg : HarmonicOn (C \ {x}) (fun y => -Real.log ‖φ y‖) :=
    (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hh.1).mpr hn.neg
  exact harmonicOn_congr hneg (fun _ hy => (green_eq_log hU hy.1 hy.2).symm)

theorem planeGreen_regular_part : planeGreen_regular_part_type := by
  classical
  intro U x hU
  obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair hU
  let C := connectedComponentIn U x
  let φ := (normalizedRiemannPair U x).2
  have hx : x ∈ C := mem_connectedComponentIn hU.2.1
  have hopen : IsOpen C := hU.1.connectedComponentIn
  have hd : DifferentiableOn ℂ φ C := fun y hy => (hp.2.1.2 y hy).differentiableWithinAt
  have hds := (Complex.differentiableOn_dslope (hopen.mem_nhds hx)).mpr hd
  have hprod : ‖deriv φ x‖ * conformalRadius U x = 1 := by
    have hh := pair_norm_deriv_mul hp zero_mem_unitDisk
    rw [h0] at hh
    exact hh
  have hφ0 : φ x = 0 := inverse_at_center hp h0
  have hslope (y : ℂ) (hne : y ≠ x) : dslope φ x y = (y - x)⁻¹ * φ y := by
    rw [dslope_of_ne φ hne, slope_def_module, smul_eq_mul, hφ0, sub_zero]
  have hnonzero (y : ℂ) (hy : y ∈ C) : dslope φ x y ≠ 0 := by
    by_cases he : y = x
    · subst y
      rw [dslope_same]
      intro hz
      rw [hz, norm_zero, zero_mul] at hprod
      exact zero_ne_one hprod
    · rw [hslope y he]
      exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr he)) (inverse_ne_zero hp h0 hy he)
  have hset : C ∩ {y | dslope φ x y ≠ 0} = C := inter_eq_left.mpr hnonzero
  have hh := log_norm_harmonic C (dslope φ x)
    ⟨hopen, fun y hy => (hds y hy).differentiableAt (hopen.mem_nhds hy)⟩
  rw [hset] at hh
  have hn := (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hopen).mp hh
  have hneg : HarmonicOn C (fun y => -Real.log ‖dslope φ x y‖) :=
    (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hopen).mpr hn.neg
  apply harmonicOn_congr hneg
  intro y hy
  by_cases he : y = x
  · subst y
    simp only [dslope_same]
    have hr : ‖deriv φ x‖ = (conformalRadius U x)⁻¹ := eq_inv_of_mul_eq_one_left hprod
    rw [hr, Real.log_inv, neg_neg]
    rfl
  · simp only [ite_eq_right he]
    rw [green_eq_log hU hy he, hslope y he, norm_mul, norm_inv,
      Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)))
        (norm_ne_zero_iff.mpr (inverse_ne_zero hp h0 hy he)), Real.log_inv]
    ring

theorem planeGreen_regular_limit : planeGreen_regular_limit_type := by
  classical
  intro U x hU
  let v : ℂ → ℝ := fun y => if y = x then Real.log (conformalRadius U x)
    else G U x y + Real.log ‖y - x‖
  have hh : HarmonicOn (connectedComponentIn U x) v := planeGreen_regular_part hU
  have hx := mem_connectedComponentIn hU.2.1
  have hc := (hh.2.1.continuousOn x hx).continuousAt (hh.1.mem_nhds hx)
  have hv : v x = Real.log (conformalRadius U x) := by simp [v]
  have ht := hc.tendsto
  rw [hv] at ht
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (s := ({x}ᶜ : Set ℂ))] with y hy
  exact ite_eq_right (show y ≠ x from hy)

/-- Every positive superlevel set lies in the image of a compact subdisk. -/
private theorem green_compact_bound {U : Set ℂ} {x : ℂ} (hU : IsRiemannComponent U x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ connectedComponentIn U x ∧
      ∀ y ∉ K, dist (G U x y) 0 < ε := by
  obtain ⟨_, hp, _, _⟩ := normalized_riemann_pair hU
  let ψ := (normalizedRiemannPair U x).1
  let φ := (normalizedRiemannPair U x).2
  let t := Real.exp (-ε)
  have ht : t < 1 := by simpa [t] using Real.exp_lt_exp.mpr (neg_neg_of_pos hε)
  have hsub : closedBall (0 : ℂ) t ⊆ unitDisk := closedBall_subset_ball ht
  refine ⟨ψ '' closedBall 0 t, (isCompact_closedBall 0 t).image_of_continuousOn ?_,
    image_subset_iff.mpr (hp.2.2.1.mono_left hsub), ?_⟩
  · exact fun w hw => (hp.1.2 w (hsub hw)).continuousAt.continuousWithinAt
  · intro y hy
    rw [Real.dist_eq, sub_zero]
    by_cases hC : y ∈ connectedComponentIn U x
    · by_cases he : y = x
      · subst y
        simpa [planeGreen_at_pole] using hε
      have hlt : t < ‖φ y‖ := by
        apply lt_of_not_ge
        intro hle
        exact hy ⟨φ y, mem_closedBall_zero_iff.mpr hle, hp.2.2.2.2.2 hC⟩
      have hlog : -ε < Real.log ‖φ y‖ := by
        simpa [t, Real.log_exp] using Real.log_lt_log (Real.exp_pos (-ε)) hlt
      rw [abs_of_pos (planeGreen_pos hU hC he), green_eq_log hU hC he]
      linarith
    · simpa [planeGreen_zero hC] using hε

theorem planeGreen_boundary : planeGreen_boundary_type := by
  intro U x b hU hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K, hK, hsub, hbound⟩ := green_compact_bound hU hε
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (show b ∉ K from fun h => hb (hsub h))]
    with y hy
  exact hbound y hy

theorem planeGreen_infinity : planeGreen_infinity_type := by
  intro U x hU
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K, hK, _, hbound⟩ := green_compact_bound hU hε
  filter_upwards [hK.compl_mem_cocompact] with y hy
  exact hbound y hy

end YeChenExp
