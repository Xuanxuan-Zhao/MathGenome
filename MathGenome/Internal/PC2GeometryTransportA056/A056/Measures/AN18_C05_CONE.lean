import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C05_CONE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_MAP_HOMOTOPY
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Filter Set
open scoped ContDiff
namespace A056.Cone
open SmoothHomotopySpec
variable {N q : ℕ} {m : ℤ} {C : AmbientCurrent N m} {a : E N} {R : ℝ}

lemma smoothLimit {f : E N → E q} {χ} {S} (hc : CompactNormal C)
    (hf : ContDiff ℝ ∞ f) (hs : IsSmoothPush C f χ S) : IsPushLimit C f S := by
  obtain ⟨V,hv,hi,_⟩ := exists_compact_between hc.1 isOpen_univ (subset_univ _)
  obtain ⟨L,hL⟩ := hv.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  have hu (W : Set (E N)) : TendstoUniformlyOn (fun _ : ℕ => f) f atTop W :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ x _ => by simpa using hε
  have hl (x) (hx : x ∈ V) := (hL x hx).trans (le_max_left L 0)
  apply NormalPush.identify (F := fun _ => f) (S := fun _ => S) (L := max L 0) hc
  · exact ⟨hu _, le_max_right _ _, fun _ x hx => hl x (interior_subset (hi hx)),
      fun _ => ⟨χ,hs⟩⟩
  · exact fun _ => tendsto_const_nhds
  · exact ⟨fun _ => f, fun _ => χ, ⟨V,⟨hv,hi⟩,hu _,max L 0, le_max_right _ _,
      fun _ x hx => ⟨hf.contDiffAt,hl x hx⟩⟩,fun _ => hs.1⟩

lemma idPair {ψ G} (hc : CompactNormal C) (hg : IsSmoothPush C id ψ G)
    (α : AmbientTest N m) : G α = C α := by
  rw [hg.2, smoothPushPairing]
  apply SmoothPush.congr_on hc.2.1
  intro x hx
  rw [(SmoothPush.near hg.1 α hx).eq_of_nhds, formPullback, fderiv_id]
  cases m with
  | ofNat k => rfl
  | negSucc k =>
    exact (covector_outside (N := N) (m := Int.negSucc k) (Or.inl (by omega))).elim _ _

lemma constPair {χ F} (hm : 0 ≤ m) (hc : CompactNormal C)
    (hf : IsSmoothPush C (fun _ => a) χ F)
    (hz : m = 0 → ∀ α : AmbientTest N m,
      (∀ x ∈ currentSupport C, α x (fun _ => 0) = 1) → C α = 0)
    (α : AmbientTest N m) : F α = 0 := by
  rw [hf.2, smoothPushPairing]
  cases m with
  | negSucc k => omega
  | ofNat k =>
    let β := cutoffPullback (fun _ => a) χ α
    have he (x) (hx : x ∈ currentSupport C) (v : Fin k → E N) :
        β x v = α a (fun _ => 0) := by
      unfold β
      erw [(SmoothPush.near hf.1 α hx).eq_of_nhds, formPullback, fderiv_const_apply]
      rfl
    by_cases h : α a (fun _ => 0) = 0
    · change C β = 0
      refine (SmoothPush.congr_on hc.2.1 (β := 0) ?_).trans (map_zero C)
      intro x hx
      exact ContinuousAlternatingMap.ext fun v => (he x hx v).trans h
    cases k with
    | succ k => exact (h ((α a).map_coord_zero (m := fun _ => 0) (0 : Fin (k+1)) rfl)).elim
    | zero =>
      let c := α a (fun _ => 0)
      have hβ := hz rfl (c⁻¹ • β) (by
        intro x hx
        change c⁻¹ * β x (fun _ => 0) = 1
        erw [he x hx]
        exact inv_mul_cancel₀ h)
      rw [map_smul, smul_eq_mul] at hβ
      exact (mul_eq_zero.mp hβ).resolve_left (inv_ne_zero h)

lemma sharp {χ ψ} (hm : 0 ≤ m) (hr : 0 ≤ R) (hc : CompactNormal C)
    (hb : currentSupport C ⊆ Metric.closedBall a R)
    (hf : IsPushCutoff C (fun _ => a) χ) (hg : IsPushCutoff C id ψ) :
    (∫ s in (0 : ℝ)..1, supportDisplacement C (fun _ => a) id *
      spatialSup C (fun _ => a) id s ^ m.toNat) * (currentMass C).toReal ≤
      R * (currentMass C).toReal / ((m : ℝ) + 1) := by
  have hd : supportDisplacement C (fun _ => a) id ≤ R :=
    NormalPush.disp_le hr fun x hx => by
      rw [id_eq,dist_comm]
      exact hb hx
  have hcont := SmoothHomotopy.spatialContinuous hc hf hg
  have hpow : Continuous (fun s : ℝ => R * s ^ m.toNat) := by fun_prop
  refine le_trans (mul_le_mul_of_nonneg_right (intervalIntegral.integral_mono_on
    zero_le_one ((continuous_const.mul (hcont.pow _)).intervalIntegrable _ _)
      (hpow.intervalIntegrable _ _) ?_) ENNReal.toReal_nonneg) ?_
  · intro s hs
    have hn : 0 ≤ spatialSup C (fun _ => a) id s := by
      apply Real.sSup_nonneg
      rintro _ ⟨x,_,rfl⟩
      exact norm_nonneg _
    have hu : spatialSup C (fun _ => a) id s ≤ s := by
      refine Real.sSup_le ?_ hs.1
      rintro _ ⟨x,_,rfl⟩
      dsimp only
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs s, abs_of_nonneg hs.1]
      have h0 : ‖fderiv ℝ (fun _ : E N => a) x‖ = 0 := by simp
      rw [h0, mul_zero, zero_add, fderiv_id]
      exact mul_le_of_le_one_right hs.1 ContinuousLinearMap.norm_id_le
    exact mul_le_mul hd (pow_le_pow_left₀ hn hu _) (pow_nonneg hn _) hr
  · rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by omega),
      sub_zero, ← Int.cast_natCast, Int.toNat_of_nonneg hm]
    exact le_of_eq (by ring)

theorem filling : ConeSpec.filling := by
  intro N m a R C hm hr hc hb hbd hz
  obtain ⟨χ,ψ,F,G,hf,hg,hL,hfL,hgL⟩ := SmoothHomotopy.endpointData hc
    (contDiff_const (c := a)) contDiff_id (LipschitzWith.const a) LipschitzWith.id
  obtain ⟨S,B,hs,hB,he,hmass,_⟩ := SmoothHomotopy.homotopy hc hf hg hL hfL hgL
  obtain ⟨hn,P,θ,hp,hpn,hpush⟩ := hs
  refine ⟨S,hn,?_,?_,hmass.trans (sharp hm hr hc hb hf.1 hg.1),?_⟩
  · obtain ⟨Q,hq,_,hsupp⟩ := SmoothPush.interval hc
    have eq : Q = P := ContinuousLinearMap.ext fun α => (hq α).trans (hp α).symm
    subst Q
    intro y hy
    obtain ⟨z,hz',rfl⟩ := SmoothPush.support hpn hpush hy
    obtain ⟨s,hs,x,hx,rfl⟩ := hsupp hz'
    rw [straightHomotopy_slice]
    exact convex_closedBall a R (Metric.mem_closedBall_self hr) (hb hx)
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)
  · obtain ⟨_,Q,η,hq,_,hb'⟩ := hB
    have hzero (β) : B β = 0 := by
      rw [hb'.2, smoothPushPairing, hq, intervalPairing, hbd]
      simp
    intro α
    have e := he α
    rw [idPair hc hg, constPair hm hc hf hz, sub_zero, hzero, add_zero] at e
    exact e.symm
  · intro hi
    apply IntegerPush.homotopy hc hi (LipschitzWith.const a) LipschitzWith.id
    refine ⟨P,hp,smoothLimit hpn (contDiff_iff_contDiffAt.mpr ?_) hpush⟩
    intro z
    exact SmoothHomotopy.smoothAt contDiffAt_const contDiffAt_id

end A056.Cone
