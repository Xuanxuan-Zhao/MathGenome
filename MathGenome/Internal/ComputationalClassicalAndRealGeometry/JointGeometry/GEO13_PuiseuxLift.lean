import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ComplexBranches
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PuiseuxLift
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch20.PunctureCompletion

noncomputable section

namespace JointGeometry

open Set Topology D12Complex D12Complex.Surfaces D12Complex.Ch20
open D12Complex.Ch20.PuncturedDiskLoops D12Complex.Ch20.PunctureCompletion
open ComplexBranches

/-- Restrict the completion chart to the original surface and invert it. -/
private theorem completion_parameter {ρ : ℝ} (hρ : 0 < ρ) {E : Type}
    [TopologicalSpace E] (S : RiemannSurface E) (p : E → Disk ρ)
    (hp : IsCovering p) (hhol : ScalarHolomorphic S (fun x => (p x : ℂ)))
    {m : ℕ} (hm : 0 < m) (hcard : ∀ t, Nat.card (p ⁻¹' {t}) = m) :
    ∃ H : Disk (rootRadius ρ m) ≃ₜ E, ∀ s, (p (H s) : ℂ) = (s : ℂ) ^ m := by
  obtain ⟨top, htop⟩ := connected_completion hρ S p hp hhol hm hcard
  let := top
  obtain ⟨C, T, c, _, hsome, _, _, _, hsource, htarget, hzero, hpow, hbound, _, _⟩ := htop
  have hmem (e : E) : 0 < ‖c.val (some e)‖ ∧ ‖c.val (some e)‖ < rootRadius ρ m := by
    have he := c.val.map_source (show some e ∈ c.val.source by rw [hsource]; trivial)
    rw [htarget, Metric.mem_ball, dist_zero_right] at he
    refine ⟨norm_pos_iff.mpr ?_, he⟩
    intro he0
    have h := hpow (some e)
    change (p e : ℂ) = c.val (some e) ^ m at h
    rw [he0, zero_pow hm.ne'] at h
    exact (norm_pos_iff.mp (p e).property.1) h
  let g (e : E) : Disk (rootRadius ρ m) := ⟨c.val (some e), hmem e⟩
  have hg : IsEmbedding g :=
    IsInducing.subtypeVal.isEmbedding.of_comp_iff.mp
      ((c.val.isOpenEmbedding hsource).isEmbedding.comp hsome.isEmbedding)
  have hsurj : Function.Surjective g := by
    intro s
    have hs : (s : ℂ) ∈ c.val.target := by
      rw [htarget, Metric.mem_ball, dist_zero_right]
      exact s.property.2
    have hright := c.val.right_inv hs
    cases h : c.val.symm s with
    | none =>
      rw [h, hzero] at hright
      exact ((norm_pos_iff.mp s.property.1) hright.symm).elim
    | some e =>
      rw [h] at hright
      exact ⟨e, Subtype.ext hright⟩
  let J := hg.toHomeomorphOfSurjective hsurj
  refine ⟨J.symm, fun s => ?_⟩
  have hs : c.val (some (J.symm s)) = (s : ℂ) :=
    congrArg Subtype.val (J.apply_symm_apply s)
  exact (hpow (some (J.symm s))).trans (congrArg (fun z : ℂ => z ^ m) hs)

private def rotateDisk {R : ℝ} (u : ℂ) (hu : ‖u‖ = 1) : Disk R ≃ₜ Disk R where
  toFun s := ⟨u * s, by simpa only [norm_mul, hu, one_mul] using s.property⟩
  invFun s := ⟨u⁻¹ * s, by simpa only [norm_mul, norm_inv, hu, inv_one, one_mul] using s.property⟩
  left_inv s := by
    apply Subtype.ext
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    change u⁻¹ * (u * (s : ℂ)) = s
    rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  right_inv s := by
    apply Subtype.ext
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    change u * (u⁻¹ * (s : ℂ)) = s
    rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- Align the power parameter at one real point, then use uniqueness of lifts
on the whole positive parameter interval. -/
private theorem align_parameter {ρ : ℝ} (hρ : 0 < ρ) {E : Type} [TopologicalSpace E]
    (p : E → Disk ρ) (hp : IsCoveringMap p) {m : ℕ} (hm : 0 < m)
    (H : Disk (rootRadius ρ m) ≃ₜ E) (hH : ∀ s, (p (H s) : ℂ) = (s : ℂ) ^ m)
    (L : Ioo (0 : ℝ) ρ → E) (hL : Continuous L)
    (hproj : ∀ t, (p (L t) : ℂ) = ((t : ℝ) : ℂ)) :
    ∃ (Φ : Disk (rootRadius ρ m) ≃ₜ E),
      (∀ s, (p (Φ s) : ℂ) = (s : ℂ) ^ m) ∧
      ∀ s : Ioo (0 : ℝ) (rootRadius ρ m), ∀ (z : Disk (rootRadius ρ m))
        (t : Ioo (0 : ℝ) ρ), (z : ℂ) = ((s : ℝ) : ℂ) → (t : ℝ) = (s : ℝ) ^ m →
        Φ z = L t := by
  let R := rootRadius ρ m
  have hR : 0 < R := rootRadius_pos hρ m
  let z (s : Ioo (0 : ℝ) R) : Disk R := ⟨(s.val : ℂ), by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos s.property.1, Set.mem_Ioo] using s.property⟩
  let t (s : Ioo (0 : ℝ) R) : Ioo (0 : ℝ) ρ := ⟨s.val ^ m, pow_pos s.property.1 _,
    (pow_lt_pow_left₀ s.property.2 s.property.1.le hm.ne').trans_eq (rootRadius_pow hρ hm)⟩
  let s₀ : Ioo (0 : ℝ) R := ⟨R / 2, half_pos hR, half_lt_self hR⟩
  let e₀ := L (t s₀)
  let w : Disk R := H.symm e₀
  have hz₀ : (z s₀ : ℂ) ≠ 0 := norm_pos_iff.mp (z s₀).property.1
  let u : ℂ := (w : ℂ) / (z s₀ : ℂ)
  have hw : (w : ℂ) ^ m = (z s₀ : ℂ) ^ m := by
    rw [← hH w]
    change (p (H (H.symm e₀)) : ℂ) = _
    rw [H.apply_symm_apply]
    exact (hproj (t s₀)).trans (Complex.ofReal_pow _ _)
  have hu : u ^ m = 1 := by
    rw [div_pow, hw, div_self (pow_ne_zero _ hz₀)]
  have hun : ‖u‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg u) hm.ne').mp
    rw [← norm_pow, hu, norm_one]
  let Φ := (rotateDisk u hun).trans H
  have hΦ (s : Disk R) : (p (Φ s) : ℂ) = (s : ℂ) ^ m := by
    change (p (H (rotateDisk u hun s)) : ℂ) = _
    rw [hH]
    change (u * (s : ℂ)) ^ m = _
    rw [mul_pow, hu, one_mul]
  have he₀ : Φ (z s₀) = e₀ := by
    have hzw : rotateDisk u hun (z s₀) = w := by
      apply Subtype.ext
      exact div_mul_cancel₀ _ hz₀
    change H (rotateDisk u hun (z s₀)) = e₀
    rw [hzw, H.apply_symm_apply]
  have hcz : Continuous z :=
    (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
  have hct : Continuous t := (continuous_subtype_val.pow m).subtype_mk _
  have hcomp : p ∘ (Φ ∘ z) = p ∘ (L ∘ t) := by
    funext s
    apply Subtype.ext
    exact (hΦ (z s)).trans ((hproj (t s)).trans (Complex.ofReal_pow _ _)).symm
  let : ConnectedSpace (Ioo (0 : ℝ) R) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo hR)
  have hsame := hp.eq_of_comp_eq (Φ.continuous.comp hcz) (hL.comp hct) hcomp s₀ he₀
  refine ⟨Φ, hΦ, fun s z' t' hz ht => ?_⟩
  have hze : z' = z s := Subtype.ext hz
  have hte : t' = t s := Subtype.ext ht
  rw [hze, hte]
  exact congrFun hsame s

theorem puiseuxLift : Specs.puiseuxLift := by
  intro ε f P hε hf hP heq
  obtain ⟨ρ, Q, hρ, hρε, hQ, hgood, _, _, _, _, _, lift, hlift, hcoords, a, ha,
    S, m, hm, hp, _, hcard, hhol, hwHol⟩ := complexBranches ε f P hε hf hP heq
  let p : Component a → Disk ρ := fun x => projection x.val
  let L (t : Ioo (0 : ℝ) ρ) : Component a := ⟨lift t, ha t⟩
  have hL : Continuous L := hlift.subtype_mk _
  obtain ⟨H, hH⟩ := completion_parameter hρ S p hp hhol hm hcard
  obtain ⟨Φ, hΦ, hagree⟩ := align_parameter hρ p (CoveringPaths.covering_bridge p hp) hm H hH
    L hL (fun t => (hcoords t).1)
  have hcomm : p ∘ Φ = powerMap hρ hm := by
    funext s
    exact Subtype.ext (hΦ s)
  have hinv := inverse_parameter_holomorphic hρ S p hhol hm Φ hcomm
  let hΩ := disk_isDomain (rootRadius_pos hρ m)
  let c := parameterChart hΩ Φ
  have hmax : c ∈ maximalAtlas S.atlas := parameterChart_mem_maximalAtlas S hΩ Φ hinv
  let W (s : ℂ) : ℂ := (c.val.symm s).val.val.2
  have hW : HolomorphicOn {s : ℂ | 0 < ‖s‖ ∧ ‖s‖ < rootRadius ρ m} W := by
    rw [← parameterChart_target hΩ Φ]
    exact scalarHolomorphic_chart_independent S _ hwHol c hmax
  have hparam (s : Disk (rootRadius ρ m)) : c.val.symm (s : ℂ) = Φ s := by
    have hs : Φ s ∈ c.val.source := by
      rw [parameterChart_source hΩ Φ]; trivial
    have hc : c.val (Φ s) = (s : ℂ) := by
      rw [parameterChart_apply, Φ.symm_apply_apply]
    rw [← hc]
    exact c.val.left_inv hs
  refine ⟨ρ, Q, hρ, hρε, hQ, hgood, a, S, m, hm, hcard, Φ, W, hinv, hW,
    fun s => ⟨hΦ s, (congrArg (fun x : Component a => x.val.val.2) (hparam s)).symm⟩, ?_⟩
  intro s hs
  let z : Disk (rootRadius ρ m) := ⟨(s : ℂ), by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1, Set.mem_Ioo] using hs⟩
  let t : Ioo (0 : ℝ) ρ := ⟨s ^ m, pow_pos hs.1 _,
    (pow_lt_pow_left₀ hs.2 hs.1.le hm.ne').trans_eq (rootRadius_pow hρ hm)⟩
  change (c.val.symm (z : ℂ)).val.val.2 = _
  rw [hparam z, hagree ⟨s, hs⟩ z t rfl rfl]
  exact (hcoords t).2

end JointGeometry
