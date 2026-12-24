import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiSectors
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiDiscreteAffine
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAction
noncomputable section

namespace YeChenII
open Set Filter Metric D12Complex HiSectorsSpec HiActionSpec HiDiscreteAffineSpec
open scoped Topology
open D12Complex.HalfplaneAutomorphisms (pair_comp pair_symm)

local notation "D" => DiskSpec.unitDisk
local notation "H" => upperHalfPlane

private def affinePerm (a : ℝ) (b : ℂ) (ha : a ≠ 0) : Equiv.Perm ℂ where
  toFun z := (a : ℂ) * z + b
  invFun z := (a : ℂ)⁻¹ * (z - b)
  left_inv z := by
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    change (a : ℂ)⁻¹ * ((a : ℂ) * z + b - b) = z
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]
  right_inv z := by
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    change (a : ℂ) * ((a : ℂ)⁻¹ * (z - b)) + b = z
    rw [← mul_assoc, mul_inv_cancel₀ ha', one_mul, sub_add_cancel]

private def coefficientGroup (Γ : Set (ℝ × ℂ))
    (hi : (1, 0) ∈ Γ)
    (hm : ∀ p ∈ Γ, ∀ q ∈ Γ, (p.1 * q.1, (p.1 : ℂ) * q.2 + p.2) ∈ Γ)
    (hv : ∀ p ∈ Γ, (p.1⁻¹, -(p.1 : ℂ)⁻¹ * p.2) ∈ Γ) : AffinePermGroup where
  carrier := {g | ∃ p ∈ Γ, ∀ z, g z = (p.1 : ℂ) * z + p.2}
  one_mem' := ⟨(1, 0), hi, by simp⟩
  mul_mem' := by
    rintro g k ⟨p, hp, hg⟩ ⟨q, hq, hk⟩
    refine ⟨_, hm p hp q hq, fun z => ?_⟩
    change g (k z) = _
    rw [hg, hk, Complex.ofReal_mul]
    ring
  inv_mem' := by
    rintro g ⟨p, hp, hg⟩
    refine ⟨_, hv p hp, fun z => ?_⟩
    have h := hg (g⁻¹ z)
    rw [show g (g⁻¹ z) = z from g.apply_symm_apply z] at h
    have ha : (p.1 : ℂ) ≠ 0 := by
      intro he
      have hz : g 0 = g 1 := by simp [hg, he]
      exact zero_ne_one (g.injective hz)
    rw [Complex.ofReal_inv]
    field_simp
    linear_combination -h

private lemma domain_of_pair {U : Set ℂ} {ψ φ : ℂ → ℂ}
    (h : BiholomorphicPair D U ψ φ) :
    DiskSpec.IsDomain U ∧ IsSimplyConnected U ∧ U ≠ univ := by
  rcases h with ⟨hψ, hφ, hm, hn, hl, hr⟩
  have e : D ≃ₜ U :=
    { toEquiv := ⟨fun z => ⟨ψ z, hm z.property⟩, fun z => ⟨φ z, hn z.property⟩,
        fun z => Subtype.ext (hl z.property), fun z => Subtype.ext (hr z.property)⟩
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
        (fun z hz => (hψ.2 z hz).continuousAt.continuousWithinAt)).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
        (fun z hz => (hφ.2 z hz).continuousAt.continuousWithinAt)).subtype_mk _ }
  have hc : Convex ℝ D := convex_ball _ _
  have : ContractibleSpace D := hc.contractibleSpace ⟨0, by simp [DiskSpec.unitDisk, DiskSpec.disk]⟩
  have hs : IsSimplyConnected U := e.symm.toHomotopyEquiv.simplyConnectedSpace
  refine ⟨⟨hs.nonempty, hφ.1, hs.isPathConnected.isConnected.isPreconnected⟩, hs, ?_⟩
  rintro rfl
  have hd : Differentiable ℂ φ := fun z => hφ.2 z (mem_univ z)
  have hb : Bornology.IsBounded (range φ) :=
    (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset (by rintro _ ⟨z, rfl⟩; exact hn (mem_univ z))
  have he := (show LeftInvOn ψ φ univ from hr).injOn (mem_univ (0 : ℂ)) (mem_univ (1 : ℂ))
    (hd.apply_eq_apply_of_bounded hb 0 1)
  exact zero_ne_one he

private lemma circle_norm {ξ : ℂ} (hξ : ξ ∈ DiskSpec.unitCircle) : ‖ξ‖ = 1 := by
  change ξ ∈ frontier (ball (0 : ℂ) 1) at hξ
  rw [frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] at hξ
  simpa [mem_sphere, dist_zero_right] using hξ

private lemma sector_subset_ball {ξ : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ∃ r δ : ℝ, 0 < r ∧ r < 1 ∧ 0 < δ ∧ δ < 1 ∧
      annularSector ξ r δ ⊆ ball ξ ε := by
  let δ := min (ε / 2) (1 / 2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1 / 2 := min_le_right ..
  refine ⟨1 - δ, δ, by linarith, by linarith, hd, by linarith, ?_⟩
  intro z hz
  rcases hz with ⟨hlo, hhi, hang⟩
  have hzpos : 0 < ‖z‖ := by linarith
  have he : dist z ((‖z‖⁻¹ : ℝ) • z) = 1 - ‖z‖ := by
    have hcoef : 1 ≤ ‖z‖⁻¹ := (le_inv_comm₀ (by norm_num) hzpos).mpr (by simpa using hhi.le)
    have heq : z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹) • z := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hcoef)]
    field_simp
    ring
  apply mem_ball.mpr
  have ht := dist_triangle z ((‖z‖⁻¹ : ℝ) • z) ξ
  have hb : δ ≤ ε / 2 := min_le_left ..
  linarith

open private norm_difference_identity from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms

private lemma disk_fraction_denominator {a z : ℂ} (ha : a ∈ D) (hz : ‖z‖ ≤ 1) :
    1 - star a * z ≠ 0 := by
  intro he
  have he' := congrArg norm (sub_eq_zero.mp he)
  rw [norm_one, norm_mul, norm_star] at he'
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  nlinarith [mul_nonneg (norm_nonneg a) (sub_nonneg.mpr hz)]

private lemma continuous_disk_fraction {a c ξ : ℂ} (ha : a ∈ D) (hξ : ‖ξ‖ ≤ 1) :
    ContinuousAt (fun z => c * DiskPhi a z) ξ := by
  unfold DiskPhi
  exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (disk_fraction_denominator ha hξ))



private lemma disk_fraction_boundary {a z : ℂ} (ha : a ∈ D) (hz : ‖z‖ = 1) :
    ‖DiskPhi a z‖ = 1 := by
  rw [DiskPhi, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr
    (disk_fraction_denominator ha hz.le))]
  have h := norm_difference_identity a z
  rw [hz] at h
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - star a * z)]

private lemma disk_coordinate_extension {P Pi ψ φ : ℂ → ℂ} {U : Set ℂ}
    (hP : BiholomorphicPair U H P Pi) (hψ : BiholomorphicPair D U ψ φ) :
    ∃ q : ℂ → ℂ, EqOn (P ∘ ψ) (cayleyInverse ∘ q) D ∧
      (∀ ξ, ‖ξ‖ = 1 → ‖q ξ‖ = 1 ∧ ContinuousAt q ξ) ∧
      InjOn q {ξ | ‖ξ‖ = 1} := by
  have hc : BiholomorphicPair H D cayley cayleyInverse := by
    have hd : D12Complex.unitDisk = D := by
      ext z
      simp [D12Complex.unitDisk, DiskSpec.unitDisk, DiskSpec.disk]
    rw [← hd]
    exact ElementaryMaps.cayley_biholomorphicPair
  have h := pair_comp (pair_comp hψ hP) hc
  have hclass := DiskAutomorphisms.classification
  change ∀ f, IsBiholomorphism D D f →
    ∃! p : ℂ × ℂ, p.1 ∈ D ∧ ‖p.2‖ = 1 ∧ EqOn f (fun z => p.2 * DiskPhi p.1 z) D at hclass
  obtain ⟨⟨a, c⟩, ⟨ha, hcn, he⟩, _⟩ := hclass _ ⟨_, h⟩
  let q := fun z => c * DiskPhi a z
  refine ⟨q, ?_, ?_, ?_⟩
  · intro z hz
    change P (ψ z) = cayleyInverse (q z)
    have hez : cayley (P (ψ z)) = q z := he hz
    rw [← hez]
    exact (hc.2.2.2.2.1 (hP.2.2.1 (hψ.2.2.1 hz))).symm
  · intro ξ hξ
    exact ⟨by change ‖c * DiskPhi a ξ‖ = 1
              rw [norm_mul, hcn, disk_fraction_boundary ha hξ, one_mul],
      continuous_disk_fraction ha hξ.le⟩
  · intro x hx y hy hxy
    change ‖x‖ = 1 at hx
    change ‖y‖ = 1 at hy
    have hc0 : c ≠ 0 := by rintro rfl; simp at hcn
    have hxy' : DiskPhi a x = DiskPhi a y := mul_left_cancel₀ hc0 hxy
    rw [DiskPhi, DiskPhi, div_eq_div_iff (disk_fraction_denominator ha hx.le)
      (disk_fraction_denominator ha hy.le)] at hxy'
    have hfactor : (x - y) * (1 - star a * a) = 0 := by linear_combination hxy'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right
      (disk_fraction_denominator ha (mem_ball_zero_iff.mp ha).le))

private lemma cayley_boundary {w : ℂ} (hw : ‖w‖ = 1) :
    (cayleyInverse w).im = 0 := by
  have hn : w.re ^ 2 + w.im ^ 2 = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by simp [hw]
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    simpa [pow_two] using hsq
  unfold cayleyInverse
  rw [Complex.div_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  have he : (0 * (0 + w.im) + 1 * (1 + w.re)) * (1 - w.re) -
      (0 * (1 + w.re) - 1 * (0 + w.im)) * (0 - w.im) = 0 := by nlinarith
  rw [← sub_div, he, zero_div]

private lemma cayley_boundary_ne_zero {w : ℂ} (h₁ : w ≠ 1) (h₂ : w ≠ -1) :
    cayleyInverse w ≠ 0 := by
  unfold cayleyInverse
  exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (by
    intro h
    apply h₂
    linear_combination h)) (sub_ne_zero.mpr (Ne.symm h₁))

/-- Omit the preimages of the endpoints of the half-plane model. -/
private lemma halfplane_boundary_extension {P Pi ψ φ : ℂ → ℂ} {U : Set ℂ}
    (hP : BiholomorphicPair U H P Pi) (hψ : BiholomorphicPair D U ψ φ) :
    ∃ e₁ e₂ : ℂ, ∃ Q : ℂ → ℂ, EqOn (P ∘ ψ) Q D ∧
      ∀ ξ ∈ DiskSpec.unitCircle, ξ ≠ e₁ → ξ ≠ e₂ →
        ContinuousAt Q ξ ∧ (Q ξ).re ≠ 0 := by
  classical
  obtain ⟨q, he, hc, hi⟩ := disk_coordinate_extension hP hψ
  have avoid (w : ℂ) : ∃ e : ℂ, ∀ ξ, ‖ξ‖ = 1 → ξ ≠ e → q ξ ≠ w := by
    by_cases hex : ∃ ξ, ‖ξ‖ = 1 ∧ q ξ = w
    · obtain ⟨e, he, heq⟩ := hex
      exact ⟨e, fun ξ hξ hne h => hne (hi hξ he (h.trans heq.symm))⟩
    · exact ⟨0, fun ξ hξ _ h => hex ⟨ξ, hξ, h⟩⟩
  obtain ⟨e₁, h₁⟩ := avoid 1
  obtain ⟨e₂, h₂⟩ := avoid (-1)
  refine ⟨e₁, e₂, cayleyInverse ∘ q, he, fun ξ hξ hn₁ hn₂ => ?_⟩
  have hξn := circle_norm hξ
  have hq₁ := h₁ ξ hξn hn₁
  have hq₂ := h₂ ξ hξn hn₂
  obtain ⟨hn, hcont⟩ := hc ξ hξn
  refine ⟨?_, ?_⟩
  · apply ContinuousAt.comp (f := q) (g := cayleyInverse) _ hcont
    unfold cayleyInverse
    exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hq₁.symm)
  · intro hr
    exact cayley_boundary_ne_zero hq₁ hq₂ (Complex.ext (by simpa using hr)
      (by simpa using cayley_boundary hn))


private def separatesOrbits (Γ : AffinePermGroup) (ψ : ℂ → ℂ)
    (ξ : ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ D ∩ ball ξ ε, ∀ y ∈ D ∩ ball ξ ε,
    ∀ g ∈ Γ, g (ψ x) = ψ y → g = 1

private lemma integer_shift {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) {t : Equiv.Perm ℂ} (ht : t ∈ Γ)
    (L : ℂ → ℝ) (b : ℝ) (hb : ∀ z ∈ U, L (t z) = L z + b)
    (n : ℤ) (z : ℂ) (hz : z ∈ U) :
    L ((t ^ n) z) = L z + (n : ℝ) * b := by
  have hrev (w : ℂ) (hw : w ∈ U) : L (t⁻¹ w) = L w - b := by
    have he := hb _ (h.preserves _ (Γ.inv_mem ht) hw)
    rw [show t (t⁻¹ w) = w from t.apply_symm_apply w] at he
    linarith
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : t ^ ((n : ℤ) + 1) = t * t ^ (n : ℤ) := by
      rw [add_comm, zpow_one_add]
    rw [hstep]
    change L (t ((t ^ (n : ℤ)) z)) = _
    rw [hb _ (h.preserves _ (Γ.zpow_mem ht (n : ℤ)) hz), ih, Int.cast_add, Int.cast_one]
    ring
  | pred n ih =>
    have hstep : t ^ (-(n : ℤ) - 1) = t⁻¹ * t ^ (-(n : ℤ)) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one]
    rw [hstep]
    change L (t⁻¹ ((t ^ (-(n : ℤ))) z)) = _
    rw [hrev _ (h.preserves _ (Γ.zpow_mem ht (-(n : ℤ))) hz), ih, Int.cast_sub, Int.cast_one]
    ring

private lemma narrow_interval {L : ℂ → ℝ} {ξ : ℂ} (hL : ContinuousAt L ξ)
    {b : ℝ} (hb : b ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ ball ξ ε, ∀ y ∈ ball ξ ε, ∀ n : ℤ,
      L y = L x + (n : ℝ) * b → n = 0 := by
  have he : ∀ᶠ z in 𝓝 ξ, |L z - L ξ| < |b| / 2 := by
    exact hL.preimage_mem_nhds (show ball (L ξ) (|b| / 2) ∈ 𝓝 (L ξ) from
      ball_mem_nhds _ (by positivity))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε, hε, fun x hx y hy n hxy => ?_⟩
  have hx' := abs_lt.mp (show |L x - L ξ| < |b| / 2 from hsub hx)
  have hy' := abs_lt.mp (show |L y - L ξ| < |b| / 2 from hsub hy)
  by_contra hn
  have hh : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hlarge : |b| ≤ |(n : ℝ) * b| := by
    rw [abs_mul]
    nlinarith [abs_nonneg b]
  have hsmall : |(n : ℝ) * b| < |b| := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact (not_lt_of_ge hlarge) hsmall

private lemma dilation_log_shift {U : Set ℂ} {P Pi : ℂ → ℂ} {t : Equiv.Perm ℂ}
    (hP : BiholomorphicPair U H P Pi) {a : ℝ} (ha : 0 < a)
    (ht : EqOn (fun z => P (t z)) (fun z => (a : ℂ) * P z) U) :
    ∀ z ∈ U, Real.log ‖P (t z)‖ = Real.log ‖P z‖ + Real.log a := by
  intro z hz
  have hp : P z ≠ 0 := by
    have him : 0 < (P z).im := hP.2.2.1 hz
    rintro h
    simp [h] at him
  have he : P (t z) = (a : ℂ) * P z := ht hz
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
    Real.log_mul ha.ne' (norm_ne_zero_iff.mpr hp), add_comm]

private lemma dilation_sign_shift {U : Set ℂ} {P : ℂ → ℂ} {t : Equiv.Perm ℂ}
    {a : ℝ} (ha : 0 < a)
    (ht : EqOn (fun z => P (t z)) (fun z => (a : ℂ) * P z) U) :
    ∀ z ∈ U, (if 0 < (P (t z)).re then (1 : ℝ) else 0) =
      (if 0 < (P z).re then 1 else 0) + 0 := by
  intro z hz
  have he : P (t z) = (a : ℂ) * P z := ht hz
  rw [he, Complex.mul_re]
  simp [mul_pos_iff_of_pos_left ha]

private lemma cyclic_near {U : Set ℂ} {Γ : AffinePermGroup} {ψ : ℂ → ℂ}
    (h : IsDiscreteRealAffineGroupOn U Γ) (hψ : MapsTo ψ D U)
    {t : Equiv.Perm ℂ} (hΓ : Γ = Subgroup.zpowers t)
    {L J : ℂ → ℝ} (he : EqOn (L ∘ ψ) J D)
    {b : ℝ} (hb : b ≠ 0) (hshift : ∀ z ∈ U, L (t z) = L z + b)
    {ξ : ℂ} (hJ : ContinuousAt J ξ) : separatesOrbits Γ ψ ξ := by
  have ht : t ∈ Γ := by rw [hΓ]; exact Subgroup.mem_zpowers t
  obtain ⟨ε, hε, hsmall⟩ := narrow_interval hJ hb
  refine ⟨ε, hε, fun x hx y hy g hg hxy => ?_⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hΓ ▸ hg)
  have hh := integer_shift h ht L b hshift n (ψ x) (hψ hx.1)
  rw [hxy] at hh
  have hh' : J y = J x + (n : ℝ) * b := by simpa only [← he hx.1, ← he hy.1,
    Function.comp_apply] using hh
  simp [hsmall x hx.2 y hy.2 n hh']

private lemma dihedral_near {U : Set ℂ} {Γ : AffinePermGroup} {ψ P Pi Q : ℂ → ℂ}
    (h : IsDiscreteRealAffineGroupOn U Γ) (hψ : MapsTo ψ D U)
    (hP : BiholomorphicPair U H P Pi) (he : EqOn (P ∘ ψ) Q D)
    {t s : Equiv.Perm ℂ} (ht : t ∈ Γ) (hs : s ∈ Γ)
    (hΓ : ∀ g ∈ Γ, (∃ n : ℤ, g = t ^ n) ∨ ∃ n : ℤ, g = t ^ n * s)
    {a r : ℝ} (ha : 0 < a) (ha₁ : a ≠ 1) (hr : 0 < r)
    (hstep : EqOn (fun z => P (t z)) (fun z => (a : ℂ) * P z) U)
    (hflip : EqOn (fun z => P (s z)) (fun z => -(r : ℂ) / P z) U)
    {ξ : ℂ} (hQ : ContinuousAt Q ξ) (hξ : (Q ξ).re ≠ 0) :
    separatesOrbits Γ ψ ξ := by
  have hL : ContinuousAt (fun z => Real.log ‖Q z‖) ξ :=
    hQ.norm.log (norm_ne_zero_iff.mpr (by intro hh; simp [hh] at hξ))
  obtain ⟨ε₁, hε₁, hsmall⟩ := narrow_interval hL (Real.log_ne_zero_of_pos_of_ne_one ha ha₁)
  have hnear : ∀ᶠ z in 𝓝 ξ, 0 < (Q z).re * (Q ξ).re :=
    (Complex.continuous_re.continuousAt.comp hQ |>.mul continuousAt_const).preimage_mem_nhds
      (Ioi_mem_nhds (mul_self_pos.mpr hξ))
  obtain ⟨ε₂, hε₂, hsign⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun x hx y hy g hg hxy => ?_⟩
  have hx₁ := (ball_subset_ball (min_le_left ε₁ ε₂)) hx.2
  have hy₁ := (ball_subset_ball (min_le_left ε₁ ε₂)) hy.2
  have hx₂ : 0 < (Q x).re * (Q ξ).re := hsign ((ball_subset_ball (min_le_right ε₁ ε₂)) hx.2)
  have hy₂ : 0 < (Q y).re * (Q ξ).re := hsign ((ball_subset_ball (min_le_right ε₁ ε₂)) hy.2)
  have hex : P (ψ x) = Q x := he hx.1
  have hey : P (ψ y) = Q y := he hy.1
  rcases hΓ g hg with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have hh := integer_shift h ht (fun z => Real.log ‖P z‖) (Real.log a)
      (dilation_log_shift hP ha hstep) n (ψ x) (hψ hx.1)
    change Real.log ‖P ((t ^ n) (ψ x))‖ = _ at hh
    rw [hxy, hex, hey] at hh
    simp [hsmall x hx₁ y hy₁ n hh]
  · let sign : ℂ → ℝ := fun z => if 0 < (P z).re then 1 else 0
    have hh := integer_shift h ht sign 0 (dilation_sign_shift ha hstep) n (s (ψ x))
      (h.preserves _ hs (hψ hx.1))
    change (t ^ n) (s (ψ x)) = ψ y at hxy
    rw [hxy, mul_zero, add_zero] at hh
    have hflip' : (P (s (ψ x))).re = -(r * (Q x).re) / Complex.normSq (Q x) := by
      have hf : P (s (ψ x)) = -(r : ℂ) / P (ψ x) := hflip (hψ hx.1)
      rw [hf, hex, Complex.div_re]
      simp [neg_mul]
    have hnorm : 0 < Complex.normSq (Q x) :=
      Complex.normSq_pos.mpr (by intro hh; simp [hh] at hx₂)
    dsimp [sign] at hh
    rw [hey, hflip'] at hh
    rcases mul_pos_iff.mp hx₂ with ⟨hxpos, hξpos⟩ | ⟨hxneg, hξneg⟩
    · have hypos : 0 < (Q y).re := (mul_pos_iff_of_pos_right hξpos).mp hy₂
      have hneg : -(r * (Q x).re) / Complex.normSq (Q x) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) hnorm.le
      simp [hypos, not_lt_of_ge hneg] at hh
    · have hyneg : (Q y).re < 0 := (mul_pos_iff.mp hy₂).resolve_left (fun h => (not_lt_of_gt hξneg) h.2) |>.1
      have hpos : 0 < -(r * (Q x).re) / Complex.normSq (Q x) :=
        div_pos (by nlinarith) hnorm
      simp [not_lt_of_ge hyneg.le, hpos] at hh


private lemma halfturn_near {U : Set ℂ} {Γ : AffinePermGroup} {ψ φ : ℂ → ℂ}
    (h : IsDiscreteRealAffineGroupOn U Γ) (hψ : BiholomorphicPair D U ψ φ)
    {s : Equiv.Perm ℂ} (hs : IsInteriorHalfTurn U s) (hΓ : Γ = Subgroup.zpowers s)
    {ξ : ℂ} (hξ : ξ ∈ DiskSpec.unitCircle) : separatesOrbits Γ ψ ξ := by
  obtain ⟨p, hp, hf⟩ := hs
  have hsΓ : s ∈ Γ := by rw [hΓ]; exact Subgroup.mem_zpowers s
  have hpfix : s p = p := by rw [hf]; ring
  have hs₂ : s * s = 1 := by
    ext z
    change s (s z) = z
    rw [hf, hf]
    ring
  have hsPair : BiholomorphicPair U U s s := by
    have hhol : HolomorphicOn U s := by
      refine ⟨hψ.2.1.1, fun z _ => ?_⟩
      have he : (s : ℂ → ℂ) = fun w => 2 * p - w := funext hf
      rw [he]
      fun_prop
    have hmaps := h.preserves _ hsΓ
    have hi : LeftInvOn s s U := fun z _ => DFunLike.congr_fun hs₂ z
    exact ⟨hhol, hhol, hmaps, hmaps, hi, hi⟩
  let a := φ p
  have ha : a ∈ D := hψ.2.2.2.1 hp
  have hphi : BiholomorphicPair D D (DiskPhi a) (DiskPhiInv a) :=
    DiskAutomorphisms.phi_biholomorphicPair a ha
  let P := DiskPhi a ∘ φ
  let Pi := ψ ∘ DiskPhiInv a
  have hP : BiholomorphicPair U D P Pi := pair_comp (pair_symm hψ) hphi
  have hPp : P p = 0 := by simp [P, a, DiskPhi]
  have hpair := pair_comp (pair_comp (pair_symm hP) hsPair) hP
  have hPi0 : Pi 0 = p := by
    have he := hP.2.2.2.2.1 hp
    rwa [hPp] at he
  have hzero : (P ∘ s ∘ Pi) 0 = 0 := by
    simp only [Function.comp_apply, hPi0, hpfix, hPp]
  obtain ⟨c, hc, he⟩ := DiskAutomorphisms.rotation_of_pair_fix_zero hpair hzero
  have hrot (z : ℂ) (hz : z ∈ U) : P (s z) = c * P z := by
    have hez : P (s (Pi (P z))) = c * P z := he (hP.2.2.1 hz)
    rwa [hP.2.2.2.2.1 hz] at hez
  have hc' : c ≠ 1 := by
    intro hc'
    let z : ℂ := 1 / 2
    have hz : z ∈ D := by
      apply mem_ball_zero_iff.mpr
      change ‖(1 / 2 : ℂ)‖ < 1
      norm_num [norm_div]
    have hPu : Pi z ∈ U := hP.2.2.2.1 hz
    have hPi : P (Pi z) = z := hP.2.2.2.2.2 hz
    have hh := hrot (Pi z) hPu
    rw [hc', one_mul] at hh
    have hfix := hP.2.2.2.2.1.injOn (h.preserves _ hsΓ hPu) hPu hh
    rw [hf] at hfix
    have hp' : Pi z = p := by linear_combination -hfix / 2
    rw [hp', hPp] at hPi
    norm_num [z] at hPi
  let q := DiskPhi a
  have hq : ContinuousAt q ξ := by
    have hh := continuous_disk_fraction (c := 1) ha (circle_norm hξ).le
    simpa [q] using hh
  have hqξ : ‖q ξ‖ = 1 := disk_fraction_boundary ha (circle_norm hξ)
  have hne : c * q ξ ≠ q ξ := by
    intro h
    apply hc'
    exact mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [hqξ]; norm_num))
      (h.trans (one_mul _).symm)
  let η := dist (c * q ξ) (q ξ) / 2
  have hη : 0 < η := half_pos (dist_pos.mpr hne)
  have hn : ∀ᶠ z in 𝓝 ξ, q z ∈ ball (q ξ) η :=
    hq.preimage_mem_nhds (ball_mem_nhds _ hη)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε, hε, fun x hx y hy g hg hxy => ?_⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hΓ ▸ hg)
  have hcases : s ^ n = 1 ∨ s ^ n = s := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      rw [← two_mul, zpow_mul]
      simp [pow_two, hs₂]
    · right
      rw [zpow_add_one, zpow_mul]
      simp [pow_two, hs₂]
  rcases hcases with hg' | hg'
  · exact hg'
  · exfalso
    rw [hg'] at hxy
    have hx' : P (ψ x) = q x := congrArg q (hψ.2.2.2.2.1 hx.1)
    have hy' : P (ψ y) = q y := congrArg q (hψ.2.2.2.2.1 hy.1)
    have hxy' := hrot (ψ x) (hψ.2.2.1 hx.1)
    rw [hxy, hx', hy'] at hxy'
    have hdist : dist (c * q ξ) (q y) = dist (q x) (q ξ) := by
      rw [hxy', dist_eq_norm, ← mul_sub, norm_mul, hc, one_mul, ← dist_eq_norm, dist_comm]
    have htriangle := dist_triangle (c * q ξ) (q y) (q ξ)
    have hxη : dist (q x) (q ξ) < η := hsub hx.2
    have hyη : dist (q y) (q ξ) < η := hsub hy.2
    dsimp [η] at hxη hyη
    linarith

private lemma classification_sectors {U : Set ℂ} {Γ : AffinePermGroup} {ψ φ : ℂ → ℂ}
    (h : IsDiscreteRealAffineGroupOn U Γ) (hψ : BiholomorphicPair D U ψ φ) :
    ∃ e₁ e₂ : ℂ, ∀ ξ ∈ DiskSpec.unitCircle, ξ ≠ e₁ → ξ ≠ e₂ →
      separatesOrbits Γ ψ ξ := by
  obtain ⟨hU, hsc, hproper⟩ := domain_of_pair hψ
  rcases discrete_real_affine_classification U Γ hU hsc hproper h with
    hbot | ⟨s, hs, hΓ⟩ | ⟨t, hΓ, _, P, Pi, hP, hform⟩ |
    ⟨t, ht, s, hs, _, _, _, hΓ, _, P, Pi, hP, a, r, ha, ha₁, hr, hstep, hflip⟩
  · exact ⟨0, 0, fun _ _ _ _ => ⟨1, zero_lt_one,
      fun _ _ _ _ g hg _ => Subgroup.mem_bot.mp (hbot ▸ hg)⟩⟩
  · exact ⟨0, 0, fun _ hξ _ _ => halfturn_near h hψ hs hΓ hξ⟩
  · obtain ⟨e₁, e₂, Q, he, hQ⟩ := halfplane_boundary_extension hP hψ
    refine ⟨e₁, e₂, fun ξ hξ h₁ h₂ => ?_⟩
    obtain ⟨hcont, hne⟩ := hQ ξ hξ h₁ h₂
    rcases hform with ⟨a, ha, ha₁, hstep⟩ | ⟨b, hb, hstep⟩
    · have hL : ContinuousAt (fun z => Real.log ‖Q z‖) ξ :=
        hcont.norm.log (norm_ne_zero_iff.mpr (by intro hh; simp [hh] at hne))
      exact cyclic_near h hψ.2.2.1 hΓ (L := fun z => Real.log ‖P z‖)
        (fun z hz => congrArg (fun w : ℂ => Real.log ‖w‖) (he hz))
        (Real.log_ne_zero_of_pos_of_ne_one ha ha₁) (dilation_log_shift hP ha hstep) hL
    · have hb' (z : ℂ) (hz : z ∈ U) : (P (t z)).re = (P z).re + b := by
        have hh : P (t z) = P z + (b : ℂ) := hstep hz
        rw [hh, Complex.add_re, Complex.ofReal_re]
      exact cyclic_near h hψ.2.2.1 hΓ (L := fun z => (P z).re)
        (fun _ hz => congrArg Complex.re (he hz))
        hb hb' (Complex.continuous_re.continuousAt.comp hcont)
  · obtain ⟨e₁, e₂, Q, he, hQ⟩ := halfplane_boundary_extension hP hψ
    refine ⟨e₁, e₂, fun ξ hξ h₁ h₂ => ?_⟩
    obtain ⟨hcont, hne⟩ := hQ ξ hξ h₁ h₂
    exact dihedral_near h hψ.2.2.1 hP he ht hs hΓ ha ha₁ hr hstep hflip hcont hne


private lemma coefficientGroup_discrete {U : Set ℂ} {F : ℂ → ℂ}
    {Γ : Set (ℝ × ℂ)} (hΓ : Γ = affineFiberGroup_value U F)
    (hi : (1, 0) ∈ Γ)
    (hm : ∀ p ∈ Γ, ∀ q ∈ Γ, (p.1 * q.1, (p.1 : ℂ) * q.2 + p.2) ∈ Γ)
    (hv : ∀ p ∈ Γ, (p.1⁻¹, -(p.1 : ℂ)⁻¹ * p.2) ∈ Γ)
    (hd : IsDiscrete Γ) :
    IsDiscreteRealAffineGroupOn U (coefficientGroup Γ hi hm hv) := by
  have coeff (g : Equiv.Perm ℂ) (hg : g ∈ coefficientGroup Γ hi hm hv) :
      ∃ p ∈ Γ, ∀ z, g z = (p.1 : ℂ) * z + p.2 := hg
  have props (p : ℝ × ℂ) (hp : p ∈ Γ) :
      p.1 ≠ 0 ∧ (fun z : ℂ => (p.1 : ℂ) * z + p.2) '' U = U ∧
      EqOn F (fun z => F ((p.1 : ℂ) * z + p.2)) U := show p ∈ affineFiberGroup_value U F from hΓ ▸ hp
  constructor
  · intro g hg z hz
    obtain ⟨p, hp, he⟩ := coeff g hg
    rw [he, ← (props p hp).2.1]
    exact mem_image_of_mem _ hz
  · intro g hg
    obtain ⟨p, hp, he⟩ := coeff g hg
    exact ⟨p.1, p.2, (props p hp).1, he⟩
  · obtain ⟨W, hW, hWΓ⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd _ hi
    have hmem : ((1, 0) : ℝ × ℂ) ∈ W := by
      have : ((1, 0) : ℝ × ℂ) ∈ W ∩ Γ := hWΓ ▸ mem_singleton _
      exact this.1
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hmem)
    refine ⟨ε, hε, fun g hg a b he hsmall => ?_⟩
    obtain ⟨p, hp, hpEq⟩ := coeff g hg
    have hb : p.2 = b := by simpa using (hpEq 0).symm.trans (he 0)
    have ha : p.1 = a := by
      have heq := (hpEq 1).symm.trans (he 1)
      rw [hb] at heq
      exact_mod_cast add_right_cancel (by simpa only [mul_one] using heq :
        (p.1 : ℂ) + b = (a : ℂ) + b)
    have hp' : (a, b) ∈ Γ := by simpa [← ha, ← hb] using hp
    have hball : (a, b) ∈ ball ((1, 0) : ℝ × ℂ) ε := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right]
      exact ⟨by linarith [norm_nonneg b], by linarith [abs_nonneg (a - 1)]⟩
    have hh : (a, b) = (1, 0) := by
      have hm : (a, b) ∈ W ∩ Γ := ⟨hsub hball, hp'⟩
      rwa [hWΓ, mem_singleton_iff] at hm
    have ha' : a = 1 := congrArg Prod.fst hh
    have hb' : b = 0 := congrArg Prod.snd hh
    ext z
    simp [he, ha', hb']

private lemma affinePerm_ne_one {p : ℝ × ℂ} (ha : p.1 ≠ 0) (hp : p ≠ (1, 0)) :
    affinePerm p.1 p.2 ha ≠ 1 := by
  intro he
  apply hp
  have h (z : ℂ) : (p.1 : ℂ) * z + p.2 = z := DFunLike.congr_fun he z
  have hb : p.2 = 0 := by simpa using h 0
  have ha' : p.1 = 1 := by exact_mod_cast (show (p.1 : ℂ) = 1 by simpa [hb] using h 1)
  exact Prod.ext ha' hb

private lemma sector_open (ξ : ℂ) {r δ : ℝ} (hr : 0 < r) :
    IsOpen (annularSector ξ r δ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  rcases hz with ⟨hlo, hhi, hang⟩
  have hn : ‖z‖ ≠ 0 := (hr.trans hlo).ne'
  have hnorm : ContinuousAt (fun w : ℂ => ‖w‖) z := continuous_norm.continuousAt
  have hangle : ContinuousAt (fun w => dist ((‖w‖⁻¹ : ℝ) • w) ξ) z :=
    ((hnorm.inv₀ hn).smul continuousAt_id).dist continuousAt_const
  have h₁ : ∀ᶠ w : ℂ in 𝓝 z, r < ‖w‖ := hnorm.preimage_mem_nhds (Ioi_mem_nhds hlo)
  have h₂ : ∀ᶠ w : ℂ in 𝓝 z, ‖w‖ < 1 := hnorm.preimage_mem_nhds (Iio_mem_nhds hhi)
  have h₃ : ∀ᶠ w : ℂ in 𝓝 z, dist ((‖w‖⁻¹ : ℝ) • w) ξ < δ :=
    hangle.preimage_mem_nhds (Iio_mem_nhds hang)
  exact h₁.and (h₂.and h₃)

private lemma sector_mapsTo_disk (ξ : ℂ) (r δ : ℝ) : annularSector ξ r δ ⊆ D :=
  fun _ hz => mem_ball_zero_iff.mpr hz.2.1

open HiRescaledSpec

/-- Boundary sectors for the affine fiber action, conditional on its geometry
and transitivity on fibers. -/
theorem rescaledFiberGroup_boundarySectors_conditional
    (geometry : rescaledFiberGroup_geometry_type)
    (fibers : rescaledFiberGroup_fibers_type) :
    rescaledFiberGroup_boundarySectors_type := by
  intro d f u h α hcase hα C Γ ψ φ hψ
  obtain ⟨_, hi, hm, hv, hd, _, _⟩ := geometry (h := h) α hcase hα
  have hgroup := coefficientGroup_discrete (Γ := Γ) rfl hi hm hv hd
  obtain ⟨e₁, e₂, hsep⟩ := classification_sectors hgroup hψ
  refine ⟨e₁, e₂, fun ξ hξ h₁ h₂ => ?_⟩
  obtain ⟨ε, hε, hlocal⟩ := hsep ξ hξ h₁ h₂
  obtain ⟨r, δ, hr, hr', hδ, hδ', hball⟩ := sector_subset_ball (ξ := ξ) hε
  let S₀ := annularSector ξ r δ
  have hS : S₀ ⊆ D := sector_mapsTo_disk ξ r δ
  have hnear : S₀ ⊆ D ∩ ball ξ ε := fun _ hz => ⟨hS hz, hball hz⟩
  have orbit {x y : ℂ} (hx : x ∈ S₀) (hy : y ∈ S₀) (p : ℝ × ℂ) (hp : p ∈ Γ)
      (he : (p.1 : ℂ) * ψ x + p.2 = ψ y) : p = (1, 0) := by
    have ha : p.1 ≠ 0 := hp.1
    let g := affinePerm p.1 p.2 ha
    have hg : g ∈ coefficientGroup Γ hi hm hv := ⟨p, hp, fun _ => rfl⟩
    have hg' := hlocal x (hnear hx) y (hnear hy) g hg he
    by_contra hn
    exact affinePerm_ne_one ha hn hg'
  refine ⟨r, δ, hr, hr', hδ, hδ', ?_, ?_⟩
  · intro p hp hp'
    apply Set.disjoint_left.mpr
    rintro y hy ⟨x, hx, hxy⟩
    have hTx : (p.1 : ℂ) * ψ x + p.2 ∈ C := by
      rw [← hp.2.1]
      exact mem_image_of_mem _ (hψ.2.2.1 (hS hx))
    have he := congrArg ψ hxy
    change ψ (φ ((p.1 : ℂ) * ψ x + p.2)) = ψ y at he
    rw [hψ.2.2.2.2.2 hTx] at he
    exact hp' (orbit hx hy p hp he)
  · have hhist : HasRescaledHistory h := hcase.elim And.left And.left
    obtain ⟨_, _, _, _, _, _, hlim, _, _⟩ := hhist
    have hC : C ⊆ h.kernel := by
      dsimp [C, rescaledFiberDomain_value]
      split
      · exact fun _ hz => (connectedComponentIn_subset _ _ hz).1
      · exact Subset.rfl
    refine ⟨⟨sector_open ξ hr, fun z hz => ?_⟩, ?_⟩
    · exact (hlim.1.2 _ (hC (hψ.2.2.1 (hS hz)))).comp z (hψ.1.2 z (hS hz))
    · intro x hx y hy hxy
      obtain ⟨⟨p, hp, he⟩, _⟩ := (fibers (h := h) α hcase hα).1
        (ψ x) (hψ.2.2.1 (hS hx)) (ψ y) (hψ.2.2.1 (hS hy)) hxy
      have hp' := orbit hx hy p hp he
      apply hψ.2.2.2.2.1.injOn (hS hx) (hS hy)
      simpa [hp'] using he

end YeChenII

theorem _root_.«YeChenII».«rescaledFiberGroup_boundarySectors» : _root_.«YeChenII».«HiSectorsSpec».«rescaledFiberGroup_boundarySectors_type» :=
  @_root_.«YeChenII».«rescaledFiberGroup_boundarySectors_conditional» (@_root_.«YeChenII».«rescaledFiberGroup_geometry») (@_root_.«YeChenII».«rescaledFiberGroup_fibers»)
