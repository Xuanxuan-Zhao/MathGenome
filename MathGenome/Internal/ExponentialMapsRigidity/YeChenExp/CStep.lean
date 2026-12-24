import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CStep
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLoss
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Harmonic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PuncturedModel
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function D12Complex
open scoped ENNReal

namespace YeChenExp

open Specs.YeChenExp.CStep
open private zero_mem_unitDisk deriv_eq_of_eqOn_open pair_norm_deriv_mul pair_symm
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private density_disk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private plane_cover_holomorphic plane_cover_mapsTo disk_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private iterate_lagPoint iterate_exponential_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
open D12Complex.HarmonicRemovable (harmonicOn_congr)

private theorem component_eq {U : Set ℂ} (hs : IsSimplyConnected U) {x : ℂ}
    (hx : x ∈ U) : connectedComponentIn U x = U :=
  hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx

private theorem pair_radius {V U : Set ℂ} {F g : ℂ → ℂ} {x : ℂ}
    (h : BiholomorphicPair V U F g) (hV : IsSimplyConnected V) (hU : IsSimplyConnected U)
    (hpV : V ≠ univ) (hpU : U ≠ univ) (hx : x ∈ V) :
    conformalRadius U (F x) = ‖deriv F x‖ * conformalRadius V x := by
  have hy := h.2.2.1 hx
  apply conformalRadius_covariance
    (isRiemannComponent_of_domain h.1.1 hV hpV hx)
    (isRiemannComponent_of_domain h.2.1.1 hU hpU hy)
  rw [component_eq hV hx, component_eq hU hy]
  exact ⟨g, h⟩

private theorem derivative_eq_radius_ratio {V U : Set ℂ} {F : ℂ → ℂ} {x : ℂ}
    (hV : IsRiemannComponent V x) (hU : IsRiemannComponent U (F x)) :
    hyperbolicDeriv V U F x =
      ‖deriv F x‖ * conformalRadius V x / conformalRadius U (F x) := by
  unfold hyperbolicDeriv Specs.YeChenExp.CLossDef.hyperbolicDeriv
  rw [(coveringRadius_eq_conformalRadius hV).2, (coveringRadius_eq_conformalRadius hU).2]
  field_simp [(conformalRadius_pos hV).ne', (conformalRadius_pos hU).ne']

theorem conformalStep_factor : conformalStep_factor_type := by
  intro V U F g x hsV hpV hsU hpU hx h0 h
  have hV := isRiemannComponent_of_domain h.1.1 hsV hpV hx
  have hU := isRiemannComponent_of_domain h.2.1.1 hsU hpU (h.2.2.1 hx)
  refine ⟨derivative_eq_radius_ratio hV hU, ?_⟩
  have hgreen : green U 0 (F x) = 0 := by
    simp [green, Specs.YeChenExp.Geometry.green, h0]
  change _ = B (green U 0 (F x)).toReal
  rw [← pair_radius h hsV hsU hpV hpU hx, div_self (conformalRadius_pos hU).ne', hgreen]
  simp [B, Specs.YeChenExp.CLossDef.B]

theorem puncturedStep_factor : puncturedStep_factor_type := by
  intro V U F x hsV hpV hsU hpU hoU hx h0 hF
  have hFH := plane_cover_holomorphic hF
  have hy := plane_cover_mapsTo hF hx
  have hy0 : F x ≠ 0 := by simpa using hy.2
  have hV := isRiemannComponent_of_domain hFH.1 hsV hpV hx
  have hU := isRiemannComponent_of_domain hoU hsU hpU hy.1
  refine ⟨derivative_eq_radius_ratio hV hU, ?_⟩
  obtain ⟨ψ, φ, g, k, hψ, hψ0, hg, he⟩ := universal_cover_model hoU hsU hpU h0 hsV hF
  have hw : g x ∈ rightHalfPlane := hg.2.2.1 hx
  have heval : φ (F x) = exponentialModel (g x) := he hx
  have hg0 := isRiemannComponent_of_domain hoU hsU hpU h0
  have hheight : (green U 0 (F x)).toReal = -Real.log ‖exponentialModel (g x)‖ := by
    have hc := component_eq hsU h0
    change planeGreen U 0 (F x) = _
    rw [← heval]
    exact planeGreen_eq_riemann hg0 (hc.symm ▸ hψ) hψ0 (hc.symm ▸ hy.1) hy0
  have hchain : ‖deriv φ (F x)‖ * ‖deriv F x‖ =
      ‖deriv exponentialModel (g x)‖ * ‖deriv g x‖ := by
    have he' : EqOn (φ ∘ F) (exponentialModel ∘ g) V := he
    have hd := deriv_eq_of_eqOn_open hFH.1 hx he'
    rw [deriv_comp x (hψ.2.1.2 _ hy.1) (hFH.2 x hx),
      deriv_comp x (exponentialModel_on_rightHalfPlane.1.2 _ hw) (hg.1.2 x hx)] at hd
    simpa only [norm_mul] using congrArg norm hd
  have hpD : unitDisk ≠ univ := by
    intro heq
    have h1 : (1 : ℂ) ∈ unitDisk := heq ▸ mem_univ 1
    simp [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk,
      Metric.mem_ball, dist_zero_right] at h1
  have hpH : rightHalfPlane ≠ univ := by
    intro heq
    have h : (0 : ℂ) ∈ rightHalfPlane := heq ▸ mem_univ 0
    change 0 < (0 : ℂ).re at h
    simp at h
  have hsrc := pair_radius hg hsV halfPlane_cover.1 hpV hpH hx
  have htgt := pair_radius (pair_symm hψ) hsU disk_simplyConnected hpU hpD hy.1
  have hHR := isRiemannComponent_of_domain hg.2.1.1 halfPlane_cover.1 hpH hw
  have hDR := isRiemannComponent_of_domain hψ.1.1 disk_simplyConnected hpD
    (exponentialModel_on_rightHalfPlane.2 hw)
  change _ = B (green U 0 (F x)).toReal
  have hmodel : hyperbolicDeriv rightHalfPlane unitDisk exponentialModel (g x) =
      B (-Real.log ‖exponentialModel (g x)‖) := (exponentialModel_loss (g x) hw).2.2.2.1
  have hratio : hyperbolicDeriv rightHalfPlane unitDisk exponentialModel (g x) =
      ‖deriv exponentialModel (g x)‖ * conformalRadius rightHalfPlane (g x) /
        conformalRadius unitDisk (exponentialModel (g x)) :=
    derivative_eq_radius_ratio hHR hDR
  change conformalRadius rightHalfPlane (g x) = _ at hsrc
  rw [hheight, ← hmodel, hratio, ← heval, hsrc, htgt]
  have hφ : ‖deriv φ (F x)‖ ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at htgt
    have hDφ : IsRiemannComponent unitDisk (φ (F x)) := heval.symm ▸ hDR
    exact (conformalRadius_pos hDφ).ne' htgt
  field_simp [hφ, (conformalRadius_pos hU).ne']
  calc
    ‖deriv F x‖ * conformalRadius V x * ‖deriv φ (F x)‖ =
        (‖deriv φ (F x)‖ * ‖deriv F x‖) * conformalRadius V x := by ring
    _ = ‖deriv exponentialModel (g x)‖ * ‖deriv g x‖ * conformalRadius V x := by rw [hchain]
    _ = _ := by ring


private theorem f_differentiable (c : ℂ) : Differentiable ℂ (f c) :=
  fun z => ((Complex.hasDerivAt_exp z).const_mul c).differentiableAt

private theorem lagPiece_mapsTo_iterate {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m j i : ℕ}
    (hadm : PuzzleAdmissible c Γ x q m) (hij : i ≤ j) (hjq : j ≤ q) :
    MapsTo ((f c)^[j - i]) (lagPiece c Γ x q m j) (lagPiece c Γ x q m i) := by
  have hdepth : m + i + (j - i) = m + j := by omega
  have hmaps := puzzlePiece_mapsTo (n := m + i) (k := j - i)
    (z := lagPoint c x q j) (hdepth.symm ▸ hadm j hjq)
  rwa [hdepth, iterate_lagPoint c x hij hjq] at hmaps

private theorem f_lagPoint {c x : ℂ} {q i : ℕ} (hi : i < q) :
    f c (lagPoint c x q (i + 1)) = lagPoint c x q i := by
  have h := iterate_lagPoint c x (j := i + 1) (i := i) (q := q)
    (by omega) (by omega)
  rwa [show i + 1 - i = 1 by omega, iterate_one] at h

private theorem lagPiece_step_factor {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m i : ℕ} {w : ℂ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m) (hi : i < q)
    (hw : w ∈ lagPiece c Γ x q m (i + 1)) :
    let V := lagPiece c Γ x q m (i + 1)
    let U := lagPiece c Γ x q m i
    hyperbolicDeriv V U (f c) w =
      ‖deriv (f c) w‖ * conformalRadius V w / conformalRadius U (f c w) ∧
    ‖deriv (f c) w‖ * conformalRadius V w / conformalRadius U (f c w) =
      B (green U 0 (f c w)).toReal := by
  have hs := hadm (i + 1) (by omega)
  obtain ⟨_, hsV, hpV⟩ := puzzlePiece_domain hΓ hs
  obtain ⟨hdom, hsU, hpU⟩ := puzzlePiece_domain hΓ (hadm i hi.le)
  have hstep := puzzlePiece_step (n := m + i) (z := lagPoint c x q (i + 1)) hΓ
    (by simpa only [Nat.add_assoc] using hs)
  dsimp only at hstep
  rw [Nat.add_assoc] at hstep
  let V := lagPiece c Γ x q m (i + 1)
  let U' := puzzlePiece c Γ (m + i) (f c (lagPoint c x q (i + 1)))
  change (0 ∉ U' → ∃ g, BiholomorphicPair V U' (f c) g) ∧
    (0 ∈ U' → V = f c ⁻¹' U' ∧ IsSimplyConnected V ∧
      PlaneHolomorphicCover V (U' \ {0}) (f c)) at hstep
  have hU' : U' = lagPiece c Γ x q m i := by
    dsimp only [U']
    rw [f_lagPoint hi]
    rfl
  rw [hU'] at hstep
  by_cases h0 : 0 ∈ lagPiece c Γ x q m i
  · exact puncturedStep_factor hsV hpV hsU hpU hdom.2.1 hw h0 (hstep.2 h0).2.2
  · obtain ⟨g, hg⟩ := hstep.1 h0
    exact conformalStep_factor hsV hpV hsU hpU hw h0 hg

theorem lagStep_factor : lagStep_factor_type := by
  intro c Γ x q m i χs φs χt φt hΓ hadm hi hs ht
  change IsLagRiemannPair c Γ x q m (i + 1) χs φs at hs
  change IsLagRiemannPair c Γ x q m i χt φt at ht
  have hx : lagPoint c x q (i + 1) ∈ lagPiece c Γ x q m (i + 1) :=
    hs.2 ▸ hs.1.2.2.1 zero_mem_unitDisk
  have hy : lagPoint c x q i ∈ lagPiece c Γ x q m i :=
    ht.2 ▸ ht.1.2.2.1 zero_mem_unitDisk
  have hstep := (lagPiece_step_factor hΓ hadm hi hx).2
  rw [f_lagPoint hi] at hstep
  refine ⟨?_, hstep⟩
  obtain ⟨_, hsV, hpV⟩ := puzzlePiece_domain hΓ (hadm (i + 1) (by omega))
  obtain ⟨_, hsU, hpU⟩ := puzzlePiece_domain hΓ (hadm i hi.le)
  have hV := isRiemannComponent_of_domain hs.1.2.1.1 hsV hpV hx
  have hU := isRiemannComponent_of_domain ht.1.2.1.1 hsU hpU hy
  change IsSimplyConnected (lagPiece c Γ x q m (i + 1)) at hsV
  change IsSimplyConnected (lagPiece c Γ x q m i) at hsU
  have hrV := conformalRadius_eq_norm_deriv hV (by rw [component_eq hsV hx]; exact hs.1) hs.2
  have hrU := conformalRadius_eq_norm_deriv hU (by rw [component_eq hsU hy]; exact ht.1) ht.2
  have hinv := pair_norm_deriv_mul ht.1 zero_mem_unitDisk
  change conformalRadius _ _ = _ at hrV hrU
  rw [ht.2, ← hrU] at hinv
  have hzero := lagTransition_zero c Γ x q m (i + 1) i χs φs χt φt
    (by omega) (by omega) hs ht
  change hyperbolicDeriv unitDisk unitDisk (lagTransition c (i + 1) i χs φt) 0 =
    ‖deriv (f c) (lagPoint c x q (i + 1))‖ *
      conformalRadius (lagPiece c Γ x q m (i + 1)) (lagPoint c x q (i + 1)) /
      conformalRadius (lagPiece c Γ x q m i) (lagPoint c x q i)
  unfold hyperbolicDeriv Specs.YeChenExp.CLossDef.hyperbolicDeriv
  have hdisk : Specs.YeChenExp.Geometry.hyperbolicDensity unitDisk 0 = (2 : ℝ) := by
    have hd := density_disk zero_mem_unitDisk
    norm_num at hd
    exact hd
  rw [hzero, hdisk]
  have hder : deriv (lagTransition c (i + 1) i χs φt) 0 =
      deriv φt (lagPoint c x q i) * (deriv (f c) (lagPoint c x q (i + 1)) * deriv χs 0) := by
    change deriv (fun z => φt ((f c)^[i + 1 - i] (χs z))) 0 = _
    rw [show i + 1 - i = 1 by omega, iterate_one]
    change deriv (φt ∘ (f c ∘ χs)) 0 = _
    have hχ := hs.1.1.2 0 zero_mem_unitDisk
    have hφ := ht.1.2.1.2 _ hy
    have hf := f_differentiable c (χs 0)
    rw [deriv_comp 0 (by simpa only [Function.comp_apply, hs.2, f_lagPoint hi] using hφ)
      (hf.comp 0 hχ), deriv_comp 0 hf hχ, Function.comp_apply, hs.2, f_lagPoint hi]
  rw [hder, norm_mul, norm_mul, ← hrV]
  rw [mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  apply (eq_div_iff (conformalRadius_pos hU).ne').mpr
  rw [mul_comm ‖deriv φt (lagPoint c x q i)‖, mul_assoc, hinv, mul_one]

theorem movingLagStep_factor : movingLagStep_factor_type := by
  intro c Γ x q m j i χj φj z hΓ hadm hij hjq hχ hz
  change IsLagRiemannPair c Γ x q m j χj φj at hχ
  have hw := lagPiece_mapsTo_iterate hadm (show i + 1 ≤ j by omega) hjq
    (hχ.1.2.2.1 hz)
  have hstep := lagPiece_step_factor hΓ hadm (hij.trans_le hjq) hw
  have he : f c ((f c)^[j - (i + 1)] (χj z)) = (f c)^[j - i] (χj z) := by
    rw [show j - i = j - (i + 1) + 1 by omega, Function.iterate_succ_apply']
  refine ⟨hstep.1, ?_⟩
  change ‖deriv (f c) ((f c)^[j - (i + 1)] (χj z))‖ * _ /
    conformalRadius _ (f c ((f c)^[j - (i + 1)] (χj z))) =
      B (green (lagPiece c Γ x q m i) 0 ((f c)^[j - i] (χj z))).toReal
  rw [← he]
  exact hstep.2

theorem movingLagHeight_harmonic : movingLagHeight_harmonic_type := by
  intro c Γ x q m j i χj φj hΓ hadm hij hjq hχ
  change IsLagRiemannPair c Γ x q m j χj φj at hχ
  let U := lagPiece c Γ x q m i
  let F := (f c)^[j - i] ∘ χj
  change HarmonicOn unitDisk (planeGreen U 0 ∘ F) ∧
    ∀ z ∈ unitDisk, 0 ≤ (green U 0 (F z)).toReal
  refine ⟨?_, fun _ _ => ENNReal.toReal_nonneg⟩
  by_cases h0 : 0 ∈ U
  · obtain ⟨hdom, hs, hp⟩ := puzzlePiece_domain hΓ (hadm i (hij.le.trans hjq))
    have hU := isRiemannComponent_of_domain hdom.2.1 hs hp h0
    refine harmonic_pullback _ _ _ F (planeGreen_harmonic hU) ?_ ?_
    · exact ⟨hχ.1.1.1, fun z hz => ((f_differentiable c).iterate _ _).comp z (hχ.1.1.2 z hz)⟩
    · intro z hz
      rw [component_eq (U := U) hs h0]
      exact ⟨lagPiece_mapsTo_iterate hadm hij.le hjq (hχ.1.2.2.1 hz),
        fun h => iterate_exponential_ne_zero hΓ.1 (Nat.sub_pos_of_lt hij) (χj z) h⟩
  · have hconst : HarmonicOn unitDisk (fun _ => (0 : ℝ)) :=
      (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hχ.1.1.1).mpr
        (InnerProductSpace.harmonicOnNhd_const 0)
    apply harmonicOn_congr hconst
    intro z _
    simp [Function.comp_apply, planeGreen, Specs.YeChenExp.Green.planeGreen,
      Specs.YeChenExp.Green.planeGreenExtended, Specs.YeChenExp.Geometry.green, h0]

end YeChenExp
