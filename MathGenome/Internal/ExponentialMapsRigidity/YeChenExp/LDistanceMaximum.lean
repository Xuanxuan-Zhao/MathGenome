import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LDistanceMaximum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import Mathlib.Analysis.Complex.AbsMax

noncomputable section

open Set D12Complex
open scoped ENNReal

namespace YeChenExp

open Specs.YeChenExp.LDistanceMaximum
open private disk_phi_pair disk_cover_at unitDisk_hyperbolic disk_norm_lt_one from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private norm_difference_identity from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms

private def diskWeight (a : ℂ) : ℝ := 1 - ‖a‖ ^ 2

private theorem diskWeight_pos {a : ℂ} (ha : a ∈ unitDisk) : 0 < diskWeight a := by
  have h : ‖a‖ < 1 := disk_norm_lt_one ha
  unfold diskWeight
  nlinarith [norm_nonneg a]

private theorem diskWeight_mul_le (a b : ℂ) :
    diskWeight a * diskWeight b ≤ ‖1 - star a * b‖ ^ 2 := by
  have h := norm_difference_identity a b
  change _ = diskWeight a * diskWeight b at h
  linarith [sq_nonneg ‖b - a‖]

private theorem disk_denominator_self (a : ℂ) :
    (1 - star a * a : ℂ) = (diskWeight a : ℂ) := by
  rw [Complex.star_def, mul_comm (starRingEnd ℂ a) a, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast [diskWeight]
  rfl

private def diskSeparation (a b : ℂ) : ℝ :=
  ‖b - a‖ ^ 2 / (diskWeight a * diskWeight b)

private theorem diskSeparation_nonneg {a b : ℂ} (ha : a ∈ unitDisk) (hb : b ∈ unitDisk) :
    0 ≤ diskSeparation a b :=
  div_nonneg (sq_nonneg _) (mul_pos (diskWeight_pos ha) (diskWeight_pos hb)).le

private theorem diskPhi_sq_eq {a b : ℂ} (ha : a ∈ unitDisk) (hb : b ∈ unitDisk) :
    ‖DiskPhi a b‖ ^ 2 = diskSeparation a b / (1 + diskSeparation a b) := by
  have hpos := mul_pos (diskWeight_pos ha) (diskWeight_pos hb)
  have h := norm_difference_identity a b
  change _ = diskWeight a * diskWeight b at h
  have he : ‖1 - star a * b‖ ^ 2 = diskWeight a * diskWeight b + ‖b - a‖ ^ 2 := by
    linarith only [h]
  rw [DiskPhi, norm_div, div_pow, he]
  unfold diskSeparation
  have hsum : diskWeight a * diskWeight b + ‖b - a‖ ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg hpos (sq_nonneg _)).ne'
  field_simp [(diskWeight_pos ha).ne', (diskWeight_pos hb).ne', hsum]

private theorem diskDistance_mono {a b c d : ℂ}
    (ha : a ∈ unitDisk) (hb : b ∈ unitDisk) (hc : c ∈ unitDisk) (hd : d ∈ unitDisk)
    (h : diskSeparation a b ≤ diskSeparation c d) :
    hyperbolicDistance unitDisk a b ≤ hyperbolicDistance unitDisk c d := by
  change Specs.YeChenExp.Geometry.hyperbolicDistance unitDisk a b ≤
    Specs.YeChenExp.Geometry.hyperbolicDistance unitDisk c d
  rw [hyperbolicDistance_unitDisk ha hb, hyperbolicDistance_unitDisk hc hd]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hcd : ‖DiskPhi c d‖ < 1 := disk_norm_lt_one ((disk_phi_pair hc).2.2.1 hd)
  apply Real.artanh_le_artanh (by linarith [norm_nonneg (DiskPhi a b)]) hcd
  have hs : ‖DiskPhi a b‖ ^ 2 ≤ ‖DiskPhi c d‖ ^ 2 := by
    rw [diskPhi_sq_eq ha hb, diskPhi_sq_eq hc hd, div_le_div_iff₀]
    · nlinarith only [h]
    · linarith [diskSeparation_nonneg ha hb]
    · linarith [diskSeparation_nonneg hc hd]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp hs

/-- The square of the disk expression for sinh(d/2) has a supporting
holomorphic modulus at each point, including where the maps agree. -/
private theorem diskSeparation_le_on_frontier {D : Set ℂ} {u v : ℂ → ℂ}
    (hD : Bornology.IsBounded D) (hu : DiffContOnCl ℂ u D) (hv : DiffContOnCl ℂ v D)
    (huD : MapsTo u (closure D) unitDisk) (hvD : MapsTo v (closure D) unitDisk)
    {z : ℂ} (hz : z ∈ closure D) :
    ∃ w ∈ frontier D, diskSeparation (u z) (v z) ≤ diskSeparation (u w) (v w) := by
  let a := u z
  let b := v z
  have ha : a ∈ unitDisk := huD hz
  have hb : b ∈ unitDisk := hvD hz
  let P := diskWeight a * diskWeight b
  have hP : 0 < P := mul_pos (diskWeight_pos ha) (diskWeight_pos hb)
  -- The denominator majorizes the weights by the disk automorphism identity.
  let N : ℂ → ℂ := fun w => (P : ℂ) * (v w - u w) ^ 2
  let B : ℂ → ℂ := fun w => (1 - star a * u w) ^ 2 * (1 - star b * v w) ^ 2
  have hB₀ : ∀ w ∈ closure D, B w ≠ 0 := fun w hw =>
    mul_ne_zero
      (pow_ne_zero _ (D12Complex.DiskAutomorphisms.denominator_ne_zero a ha _ (huD hw)))
      (pow_ne_zero _ (D12Complex.DiskAutomorphisms.denominator_ne_zero b hb _ (hvD hw)))
  have hN : DiffContOnCl ℂ N D :=
    ⟨((hv.1.sub hu.1).pow 2).const_mul _, continuousOn_const.mul ((hv.2.sub hu.2).pow 2)⟩
  have hB : DiffContOnCl ℂ B D :=
    ⟨((hu.1.const_mul (star a)).const_sub 1 |>.pow 2).mul
        ((hv.1.const_mul (star b)).const_sub 1 |>.pow 2),
      ((continuousOn_const.sub (continuousOn_const.mul hu.2)).pow 2).mul
        ((continuousOn_const.sub (continuousOn_const.mul hv.2)).pow 2)⟩
  have hF : DiffContOnCl ℂ (fun w => N w / B w) D :=
    ⟨hN.1.div hB.1 (fun w hw => hB₀ w (subset_closure hw)), hN.2.div hB.2 hB₀⟩
  have hnorm (w : ℂ) : ‖N w / B w‖ =
      (P * ‖v w - u w‖ ^ 2) /
        (‖1 - star a * u w‖ ^ 2 * ‖1 - star b * v w‖ ^ 2) := by
    simp only [N, B, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hP]
  have heq : ‖N z / B z‖ = diskSeparation (u z) (v z) := by
    rw [hnorm, show u z = a from rfl, show v z = b from rfl,
      disk_denominator_self, disk_denominator_self]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (diskWeight_pos ha),
      abs_of_pos (diskWeight_pos hb), diskSeparation]
    dsimp only [P]
    field_simp [(diskWeight_pos ha).ne', (diskWeight_pos hb).ne']
  have hbound (w : ℂ) (hw : w ∈ closure D) : ‖N w / B w‖ ≤ diskSeparation (u w) (v w) := by
    have huw := diskWeight_pos (huD hw)
    have hvw := diskWeight_pos (hvD hw)
    rw [hnorm, diskSeparation]
    calc
      _ ≤ (P * ‖v w - u w‖ ^ 2) /
          (P * (diskWeight (u w) * diskWeight (v w))) := by
        apply div_le_div_of_nonneg_left (mul_nonneg hP.le (sq_nonneg _))
          (mul_pos hP (mul_pos huw hvw))
        calc
          _ = (diskWeight a * diskWeight (u w)) * (diskWeight b * diskWeight (v w)) := by
            dsimp [P]
            ring
          _ ≤ _ := mul_le_mul (diskWeight_mul_le a (u w)) (diskWeight_mul_le b (v w))
            (mul_nonneg (diskWeight_pos hb).le hvw.le) (sq_nonneg _)
      _ = _ := mul_div_mul_left _ _ hP.ne'
  have hne : D.Nonempty := closure_nonempty_iff.mp ⟨z, hz⟩
  obtain ⟨w, hw, hwmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm hD hne hF
  exact ⟨w, hw, heq.symm.le.trans ((hwmax hz).trans (hbound w (frontier_subset_closure hw)))⟩

theorem hyperbolicDistance_boundary_maximum : hyperbolicDistance_boundary_maximum_type := by
  intro D V f g C hD hV hsc hp hf hg hfc hgc hfV hgV hbd z hz
  have hconn := hsc.isPathConnected.isConnected
  have hcomp {x : ℂ} (hx : x ∈ V) : connectedComponentIn V x = V :=
    hconn.isPreconnected.connectedComponentIn hx
  obtain ⟨ψ, φ, hpair⟩ : ∃ ψ φ, BiholomorphicPair unitDisk V ψ φ := by
    have hx := hfV hz
    have h := normalized_riemann_pair (isRiemannComponent_of_domain hV hsc hp hx)
    exact ⟨_, _, hcomp hx ▸ h.2.1⟩
  have hall (x : ℂ) (hx : x ∈ V) : IsHyperbolicComponent V x := by
    have h := disk_cover_at (plane_cover_of_pair hpair) (hpair.2.2.2.1 hx)
    rw [hpair.2.2.2.2.2 hx] at h
    exact ⟨hV, _, hcomp hx ▸ h⟩
  have hφ : MapsTo φ V unitDisk := hpair.2.2.2.1
  have hψ : MapsTo ψ unitDisk V := hpair.2.2.1
  have hdist {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V) :
      hyperbolicDistance V x y = hyperbolicDistance unitDisk (φ x) (φ y) := by
    apply le_antisymm
    · simpa only [hpair.2.2.2.2.2 hx, hpair.2.2.2.2.2 hy] using
        (hyperbolicDistance_contract hpair.1 hψ unitDisk_hyperbolic hall
          (x := φ x) (y := φ y))
    · exact hyperbolicDistance_contract hpair.2.1 hφ hall unitDisk_hyperbolic
  let u := φ ∘ f
  let v := φ ∘ g
  have hφc : ContinuousOn φ V := fun x hx => (hpair.2.1.2 x hx).continuousAt.continuousWithinAt
  have hu : DiffContOnCl ℂ u D :=
    ⟨fun x hx => ((hpair.2.1.2 _ (hfV (subset_closure hx))).comp x (hf.2 x hx)).differentiableWithinAt,
      hφc.comp hfc hfV⟩
  have hv : DiffContOnCl ℂ v D :=
    ⟨fun x hx => ((hpair.2.1.2 _ (hgV (subset_closure hx))).comp x (hg.2 x hx)).differentiableWithinAt,
      hφc.comp hgc hgV⟩
  have huD := hφ.comp hfV
  have hvD := hφ.comp hgV
  obtain ⟨w, hw, hsep⟩ := diskSeparation_le_on_frontier hD hu hv huD hvD hz
  have hw' := frontier_subset_closure hw
  change hyperbolicDistance V (f z) (g z) ≤ C
  rw [hdist (hfV hz) (hgV hz)]
  exact (diskDistance_mono (huD hz) (hvD hz) (huD hw') (hvD hw') hsep).trans
    ((hdist (hfV hw') (hgV hw')).symm.le.trans (hbd w hw))

end YeChenExp
