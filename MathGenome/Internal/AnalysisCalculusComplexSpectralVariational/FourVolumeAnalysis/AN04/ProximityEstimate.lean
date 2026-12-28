import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.ProximityEstimate
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Ramification
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Reciprocity

noncomputable section
open Set Filter D12Complex D12Complex.LocalQuotientsArithmetic Real
open scoped Topology Classical
namespace FourVolumeAnalysis.Nevanlinna.ProximityEstimate

open Expected

private lemma separation (A : Finset ℂ) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → d + d ≤ dist a b := by
  have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ a ∈ A, ∀ b ∈ A, a ≠ b → d + d ≤ dist a b := by
    apply (eventually_all_finset A).2
    intro a _
    apply (eventually_all_finset A).2
    intro b _
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ hn => (hn hab).elim
    filter_upwards [(gt_mem_nhds (show 0 < dist a b / 2 by
      exact half_pos (dist_pos.mpr hab))) |> mem_nhdsWithin_of_mem_nhds] with d hd
    intro _
    linarith
  have hp : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  exact (hp.and h).exists

private lemma product (x y : ℂ) :
    posLog ‖x * y‖ ≤ posLog ‖x‖ + posLog ‖y‖ := by
  rw [norm_mul]
  exact posLog_mul

private lemma pointwise (A : Finset ℂ) (d : ℝ) (hd : 0 < d)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → d + d ≤ dist a b) (w v : ℂ) (hv : v ≠ 0) :
    (∑ a ∈ A, posLog ‖(w - a)⁻¹‖) ≤ posLog ‖v⁻¹‖ +
      (∑ a ∈ A, posLog ‖v / (w - a)‖) + ∑ _a ∈ A, posLog d⁻¹ := by
  let p := fun a : ℂ => posLog ‖(w - a)⁻¹‖
  let q := fun a : ℂ => posLog ‖v / (w - a)‖
  have far (a : ℂ) (ha : d ≤ dist w a) : p a ≤ posLog d⁻¹ := by
    rw [dist_eq_norm] at ha
    unfold p
    rw [norm_inv]
    exact posLog_le_posLog (by linarith [inv_nonneg.mpr (norm_nonneg (w-a))])
       (by simpa only [one_div] using one_div_le_one_div_of_le hd ha)
  have hq : 0 ≤ ∑ a ∈ A, q a := Finset.sum_nonneg fun _ _ => posLog_nonneg
  by_cases h : ∃ a ∈ A, dist w a < d
  · obtain ⟨a,ha,hwa⟩ := h
    have h₁ : p a ≤ posLog ‖v⁻¹‖ + ∑ b ∈ A, q b := by
      have e := product v⁻¹ (v / (w-a))
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hv, one_mul, ← div_eq_mul_inv] at e
      exact e.trans (add_le_add_right (Finset.single_le_sum (f := q)
        (fun _ _ => posLog_nonneg) ha) _)
    have h₂ : (∑ b ∈ A.erase a, p b) ≤ ∑ _b ∈ A, posLog d⁻¹ := by
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a A)
        (fun _ _ _ => posLog_nonneg))
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
      apply far
      linarith [hs a ha b hb hne.symm, dist_triangle_left a b w]
    exact (Finset.add_sum_erase A p ha).symm.le.trans (add_le_add h₁ h₂)
  · push Not at h
    exact (Finset.sum_le_sum (fun a ha => far a (h a ha))).trans
      (le_add_of_nonneg_left (add_nonneg posLog_nonneg hq))

private lemma average_le {f g : ℂ → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hf : CircleIntegrable f 0 r) (hg : CircleIntegrable g 0 r)
    (h : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, f w ≤ g w) :
    circleAverage f 0 r ≤ circleAverage g 0 r := by
  have he : f =ᶠ[codiscreteWithin (Metric.sphere 0 |r|)] fun w => min (f w) (g w) := by
    apply mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr
    intro z _
    filter_upwards [h z] with w hw using Or.inl (min_eq_left hw).symm
  rw [circleAverage_congr_codiscreteWithin he (by linarith)]
  exact circleAverage_mono (CircleIntegrable.congr_codiscreteWithin he hf) hg
    (fun _ _ => min_le_right _ _)

private lemma nz {G : Map} (h : Expected.NonzeroMap G) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, scalarFinitePart G w ≠ 0 := by
  have hm : MeromorphicOn (scalarFinitePart G) univ := scalar_meromorphicAt univ G h.1
  apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm z trivial)).mp
  intro ht
  exact leading_ne_zero ⟨G,h⟩ (MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top
    (hm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (mem_univ z)
      (mem_univ 0) ht))

private def L (f : ℂ → ℂ) (z : ℂ) := posLog ‖f z‖

private lemma avg_fill {f : ℂ → ℂ} (hf : Meromorphic f) {r : ℝ} (hr : 1 ≤ r) :
    Expected.proximity (fill f) r = circleAverage (L f) 0 r :=
  (CountingBridge.representatives (fill f) f (fun z => finitePart_fill_germ (hf z)) r hr).2.1

private lemma ci {f : ℂ → ℂ} (hf : Meromorphic f) (r : ℝ) :
    CircleIntegrable (L f) 0 r := hf.meromorphicOn.circleIntegrable_posLog_norm

private lemma scalar {F : Map} (hF : ScalarMeromorphicOn univ F) :
    Meromorphic (scalarFinitePart F) := fun z => scalar_meromorphicAt univ F hF z trivial

theorem derivativeBound : Expected.ProximityEstimate.derivativeBound := by
  intro F hF r hr
  let f := scalarFinitePart F
  let g := scalarFinitePart (Expected.derivative F)
  have hf : Meromorphic f := scalar hF.1
  have hg : Meromorphic g := scalar (Ramification.nonzero F hF).1
  have hn : Expected.NonzeroMap F := by
    refine ⟨hF.1, ?_⟩
    obtain ⟨x,y,hxy⟩ := hF.2
    by_contra! he
    exact hxy ((he x).trans (he y).symm)
  have h : circleAverage (L g) 0 r ≤ circleAverage (L f + L (g / f)) 0 r := by
    apply average_le hr (ci hg r) ((ci hf r).add (ci (hg.div hf) r))
    intro z
    filter_upwards [nz hn z] with w hw
    have he := product (f w) (g w / f w)
    rw [mul_div_cancel₀ _ (show f w ≠ 0 from hw)] at he
    exact he
  rw [circleAverage_add (ci hf r) (ci (hg.div hf) r)] at h
  change circleAverage (L g) 0 r + Expected.counting (Expected.derivative F) sphereInfty r ≤
    circleAverage (L f) 0 r + Expected.counting F sphereInfty r +
    Expected.reducedCounting F sphereInfty r + Expected.proximity (fill (g / f)) r
  rw [Ramification.poleCount F hF r hr, avg_fill (hg.div hf) hr]
  linarith only [h]

private lemma shift_germ {F : Map} (hF : ScalarMeromorphicOn univ F) (a z : ℂ) :
    scalarFinitePart (Expected.meromorphicSub F (fun _ => sphereFinite a)) =ᶠ[𝓝[≠] z]
      (fun w => scalarFinitePart F w - a) := by
  simp only [Expected.meromorphicSub, D12Complex.LocalQuotientsArithmetic.sub, Pi.sub_def,
    scalarFinitePart, finiteCoordinate_sphereFinite]
  exact finitePart_fill_germ ((scalar hF z).sub analyticAt_const.meromorphicAt)

private lemma combine {s m n p t u c k : ℝ}
    (h : s ≤ t + u + c) (he : m - t = n - p + k) :
    s ≤ m + p - n + u + (c - k) := by linarith

theorem sumBound : Expected.ProximityEstimate.sumBound := by
  intro F hF A
  obtain ⟨d,hd,hs⟩ := separation A
  let G := Expected.derivative F
  have hG : Expected.NonzeroMap G := Ramification.nonzero F hF
  let c := ∑ _a ∈ A, posLog d⁻¹
  refine ⟨c - log ‖Expected.leading ⟨G,hG⟩‖, ?_⟩
  intro r hr
  let g := scalarFinitePart G
  let s := fun (a w : ℂ) => scalarFinitePart F w - a
  have hg : Meromorphic g := scalar hG.1
  have hm (a : ℂ) : Meromorphic (s a) :=
    fun z => (scalar hF.1 z).sub analyticAt_const.meromorphicAt
  have hi (a : ℂ) : Expected.proximity (Expected.meromorphicInv
      (Expected.meromorphicSub F (fun _ => sphereFinite a))) r =
      circleAverage (L (s a)⁻¹) 0 r := by
    rw [← avg_fill (hm a).inv hr]
    apply congrArg (fun H => Expected.proximity H r)
    funext z
    exact fill_congr _ _ z (shift_germ hF.1 a z).inv
  have hj (a : ℂ) : Expected.proximity (Expected.meromorphicDiv G
      (Expected.meromorphicSub F (fun _ => sphereFinite a))) r =
      circleAverage (L (g / s a)) 0 r := by
    rw [← avg_fill (hg.div (hm a)) hr]
    apply congrArg (fun H => Expected.proximity H r)
    funext z
    exact fill_congr _ _ z ((EventuallyEq.refl _ g).div (shift_germ hF.1 a z))
  have he := Reciprocity.proximityDifference ⟨G,hG⟩ r hr
  change Expected.proximity G r - Expected.proximity (fill g⁻¹) r =
    Expected.counting G (sphereFinite 0) r - Expected.counting G sphereInfty r +
      log ‖Expected.leading ⟨G,hG⟩‖ at he
  rw [avg_fill hg.inv hr] at he
  refine combine ?_ he
  change (∑ a ∈ A, Expected.proximity (Expected.meromorphicInv
      (Expected.meromorphicSub F (fun _ => sphereFinite a))) r) ≤
    circleAverage (L g⁻¹) 0 r + (∑ a ∈ A, Expected.proximity (Expected.meromorphicDiv G
      (Expected.meromorphicSub F (fun _ => sphereFinite a))) r) + c
  simp only [hi, hj]
  have hx : ∀ a ∈ A, CircleIntegrable (L (s a)⁻¹) 0 r := fun a _ => ci (hm a).inv r
  have hy : ∀ a ∈ A, CircleIntegrable (L (g / s a)) 0 r := fun a _ => ci (hg.div (hm a)) r
  have hz := (ci hg.inv r).add (CircleIntegrable.sum A hy)
  rw [← circleAverage_sum hx, ← circleAverage_sum hy,
    ← circleAverage_add (ci hg.inv r) (CircleIntegrable.sum A hy),
    ← circleAverage_const c 0 r, ← circleAverage_add hz (circleIntegrable_const c 0 r)]
  apply average_le hr (CircleIntegrable.sum A hx) (hz.add (circleIntegrable_const c 0 r))
  intro z
  filter_upwards [nz hG z] with w hw
  simp only [Pi.add_apply, Finset.sum_apply]
  exact pointwise A d hd hs (scalarFinitePart F w) (g w) hw

end FourVolumeAnalysis.Nevanlinna.ProximityEstimate
