import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CRotation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Instances.ENNReal.Lemmas

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CFlux
noncomputable section

open Filter Function Set D12Complex
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.Base (unitDisk)
open Specs.YeChenExp.CAnnulusDef
open Specs.YeChenExp.CRotation
open Specs.YeChenExp.Geometry (IsRiemannComponent normalizedRiemannPair)

private theorem depth_tendsto_atTop_iff {ι : Type} {l : Filter ι}
    {I : Set ℝ} {σ x : ℝ} {H : ι → ℝ}
    {Φ : (i : ι) → ℝ → AddCircle (H i) → ℂ} {c z : ι → ℂ}
    (hσ : σ = 1 ∨ σ = -1)
    (hray : ∀ r ≥ (0 : ℝ), x + σ * r ∈ I)
    (hz : ∀ᶠ i in l, z i ∈ annulusInnerDisk (Φ i) x)
    (hb : ∀ y ∈ I, 0 < σ * (y - x) →
      ∀ ε > (0 : ℝ), ∀ᶠ i in l, SectionHeightBounds (Φ i) x y σ (c i) ε) :
    Tendsto (fun i => scaledGreenHeight (H i) (annulusInnerDisk (Φ i) x) (c i) (z i))
        l (𝓝 ⊤) ↔
      ∀ y ∈ I, 0 < σ * (y - x) → ∀ᶠ i in l, z i ∈ annulusInnerDisk (Φ i) y := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  constructor
  · intro h y hy hd
    let m := 2 * Real.pi * σ * (y - x)
    let t := Real.toNNReal (m + 1)
    have ht : (t : ℝ≥0∞) = ENNReal.ofReal (m + 1) := rfl
    filter_upwards [hz, hb y hy hd 1 zero_lt_one, h t] with i hi hb' hlarge
    by_contra hn
    exact (not_le_of_gt hlarge) (ht ▸ hb'.2.2 _ ⟨hi, hn⟩)
  · intro h M
    let r := ((M : ℝ) + 2) / (2 * Real.pi)
    have hπ : 0 < 2 * Real.pi := by positivity
    have hr : 0 < r := by dsimp [r]; positivity
    let y := x + σ * r
    have hy : y ∈ I := hray r hr.le
    have hdist : σ * (y - x) = r := by
      rcases hσ with hσ | hσ <;> simp [y, hσ]
    have hdy : 0 < σ * (y - x) := hdist.symm ▸ hr
    filter_upwards [h y hy hdy, hb y hy hdy 1 zero_lt_one] with i hi hbi
    have heq : 2 * Real.pi * σ * (y - x) - 1 = (M : ℝ) + 1 := by
      rw [mul_assoc, hdist]
      dsimp [r]
      rw [mul_div_cancel₀ _ hπ.ne']
      ring
    have hlt : (M : ℝ≥0∞) < ENNReal.ofReal ((M : ℝ) + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal (p := M)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _)
    exact hlt.trans_le (heq ▸ hbi.2.1 _ hi)

/-- Boundary inclusion in a disk with connected, unbounded complement gives
closed-disk inclusion for an open map. -/
private theorem image_closure_subset_of_frontier {D A : Set ℂ} {F : ℂ → ℂ}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hF : Continuous F)
    (hFo : IsOpenMap F) (hAc : IsPreconnected Aᶜ) (hAu : ¬ Bornology.IsBounded Aᶜ)
    (hFrontier : MapsTo F (frontier D) A) :
    MapsTo F (closure D) A := by
  let K := F '' closure D
  have hK : IsCompact K := hb.isCompact_closure.image hF
  have hsub : F '' D ⊆ K := image_mono subset_closure
  have hcover : Aᶜ ⊆ (F '' D) ∪ Kᶜ := by
    intro w hw
    by_cases hmem : w ∈ K
    · obtain ⟨z, hz, rfl⟩ := hmem
      rw [closure_eq_self_union_frontier] at hz
      rcases hz with hz | hz
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact (hw (hFrontier hz)).elim
    · exact Or.inr hmem
  have hdisj : Disjoint (F '' D) Kᶜ :=
    disjoint_left.mpr (fun _ hz hn => hn (hsub hz))
  have hcomp : Aᶜ ⊆ Kᶜ := by
    rcases hAc.subset_or_subset (hFo D hD) hK.isClosed.isOpen_compl hdisj hcover with h | h
    · exact (hAu (hK.isBounded.subset (h.trans hsub))).elim
    · exact h
  intro z hz
  by_contra h
  exact hcomp h ⟨z, hz, rfl⟩

private theorem rotation_bound_on_closure {D A : Set ℂ} {F φ ψ : ℂ → ℂ}
    {H ε : ℝ} {ω : ℂ}
    (hD : Bornology.IsBounded D) (hH : 0 < H)
    (hF : Differentiable ℂ F) (hφ : BiholomorphicPair unitDisk A ψ φ)
    (hDA : closure D ⊆ A) (hFA : MapsTo F (closure D) A)
    (hb : ∀ z ∈ frontier D, H * ‖φ (F z) - ω * φ z‖ ≤ ε) :
    ∀ z ∈ closure D, H * ‖φ (F z) - ω * φ z‖ ≤ ε := by
  have hd : DifferentiableOn ℂ (fun z => φ (F z) - ω * φ z) (closure D) := by
    intro z hz
    exact (((hφ.2.1.2 _ (hFA hz)).comp z (hF z)).sub
      ((hφ.2.1.2 _ (hDA hz)).const_mul ω)).differentiableWithinAt
  intro z hz
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hD hd.diffContOnCl
    (fun w hw => (le_div_iff₀ hH).2 (by simpa [mul_comm] using hb w hw)) hz
  simpa [mul_comm] using (le_div_iff₀ hH).1 h

/-- Integrating the logarithmic derivative with an exponential integrating factor
does not require choosing a branch of the complex logarithm. -/
private theorem rotation_bound_on_segment {K : Set ℂ} {G : ℂ → ℂ}
    {Z W k : ℂ} {H B ε : ℝ}
    (hK : Convex ℝ K) (hZ : Z ∈ K) (hW : W ∈ K) (hH : 0 < H)
    (hd : ∀ z ∈ K, DifferentiableAt ℂ G z)
    (hg : ∀ z ∈ K, G z ≠ 0 ∧ ‖G z‖ ≤ 1)
    (he : ∀ z ∈ K, ‖(H : ℂ) * (deriv G z / G z) - k‖ ≤ ε)
    (hB : ∀ z ∈ K, ‖Complex.exp (-(k / (H : ℂ)) * (z - Z))‖ ≤ B) :
    H * ‖G W - Complex.exp ((k / (H : ℂ)) * (W - Z)) * G Z‖ ≤
      ‖Complex.exp ((k / (H : ℂ)) * (W - Z))‖ * (B * ε * ‖W - Z‖) := by
  let θ := k / (H : ℂ)
  let E := fun z => Complex.exp (-θ * (z - Z))
  let P := fun z => E z * G z
  have hHc : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
  have hder (z : ℂ) (hz : z ∈ K) :
      HasDerivAt P (E z * G z * ((H : ℂ) * (deriv G z / G z) - k) / (H : ℂ)) z := by
    have ht := (((hasDerivAt_id z).sub_const Z).const_mul (-θ)).cexp
    have ht' : HasDerivAt E (E z * (-θ)) z := by
      simpa only [E, id_eq, mul_one] using ht
    have hp := ht'.mul (hd z hz).hasDerivAt
    change HasDerivAt P _ z at hp
    convert hp using 1
    dsimp only [θ]
    field_simp [hHc, (hg z hz).1]
    ring
  have hnorm (z : ℂ) (hz : z ∈ K) : ‖deriv P z‖ ≤ B * ε / H := by
    rw [(hder z hz).deriv, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hH]
    apply div_le_div_of_nonneg_right _ hH.le
    calc
      ‖E z‖ * ‖G z‖ * ‖(H : ℂ) * (deriv G z / G z) - k‖ ≤
          (B * 1) * ε := by
        exact mul_le_mul
          (mul_le_mul (hB z hz) (hg z hz).2 (norm_nonneg _)
            ((norm_nonneg _).trans (hB z hz)))
          (he z hz) (norm_nonneg _)
          (mul_nonneg ((norm_nonneg _).trans (hB z hz)) zero_le_one)
      _ = B * ε := by rw [mul_one]
  have hLip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hder z hz).differentiableAt) hnorm hK hZ hW
  have hPW : H * ‖P W - P Z‖ ≤ B * ε * ‖W - Z‖ := by
    calc
      H * ‖P W - P Z‖ ≤ H * (B * ε / H * ‖W - Z‖) :=
        mul_le_mul_of_nonneg_left hLip hH.le
      _ = B * ε * ‖W - Z‖ := by
        rw [← mul_assoc, mul_comm H, div_mul_cancel₀ _ hH.ne']
  have hcancel : Complex.exp (θ * (W - Z)) * E W = 1 := by
    rw [show E W = Complex.exp (-(θ * (W - Z))) by simp [E, neg_mul]]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hEq : G W - Complex.exp (θ * (W - Z)) * G Z =
      Complex.exp (θ * (W - Z)) * (P W - P Z) := by
    have hPZ : P Z = G Z := by simp [P, E]
    rw [hPZ]
    change G W - _ = _ * (E W * G W - G Z)
    rw [mul_sub (Complex.exp (θ * (W - Z))) (E W * G W) (G Z)]
    rw [← mul_assoc, hcancel, one_mul]
  change H * ‖G W - Complex.exp (θ * (W - Z)) * G Z‖ ≤ _
  rw [hEq, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hPW (norm_nonneg _)

/-- The segment multiplier may be replaced by that of the limiting vertical
translation, with a scaled error controlled by the displacement error. -/
private theorem rotation_factor_error {H k β : ℝ} {d : ℂ} (hH : 0 < H)
    (hs : ‖(k : ℂ) / (H : ℂ) * (d - (β : ℂ) * Complex.I)‖ ≤ 1) :
    H * ‖Complex.exp ((k : ℂ) / (H : ℂ) * d) -
        Complex.exp (((k * β / H : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * |k| * ‖d - (β : ℂ) * Complex.I‖ := by
  let θ : ℂ := (k : ℂ) / (H : ℂ)
  let B : ℂ := ((k * β / H : ℝ) : ℂ) * Complex.I
  let E : ℂ := θ * (d - (β : ℂ) * Complex.I)
  have hBE : B + E = θ * d := by
    dsimp [B, E, θ]
    push_cast
    ring
  have hB : ‖Complex.exp B‖ = 1 := by
    rw [Complex.norm_exp]
    simp [B]
  change H * ‖Complex.exp (θ * d) - Complex.exp B‖ ≤ _
  rw [← hBE, Complex.exp_add, ← mul_sub_one, norm_mul, hB, one_mul]
  calc
    H * ‖Complex.exp E - 1‖ ≤ H * (2 * ‖E‖) :=
      mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hs) hH.le
    _ = _ := by
      dsimp [E, θ]
      simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
      field_simp

open D12Complex.HarmonicRemovable (harmonicOn_mono)
open private inverse_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

private theorem scaledGreenHeight_of_ne {A : Set ℂ} {H : ℝ} {c z : ℂ}
    (hH : 0 < H) (hz : z ≠ c) :
    scaledGreenHeight H A c z = ENNReal.ofReal (H * Specs.YeChenExp.Green.planeGreen A c z) := by
  change ENNReal.ofReal H * Specs.YeChenExp.Green.planeGreenExtended A c z = _
  rw [planeGreenExtended_of_ne hz, ENNReal.ofReal_mul hH.le]

private theorem scaledGreenHeight_at_pole {A : Set ℂ} {H : ℝ} {c : ℂ}
    (hH : 0 < H) (hc : c ∈ A) : scaledGreenHeight H A c c = ⊤ := by
  change ENNReal.ofReal H * Specs.YeChenExp.Green.planeGreenExtended A c c = ⊤
  rw [planeGreenExtended_pole hc,
    ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hH))]

/-- The disk map turns the lower height bound into an upper modulus bound,
so the pole is handled by the same maximum-modulus argument. -/
private theorem lower_green_bound {A D : Set ℂ} {c : ℂ} {H L : ℝ}
    (hA : IsRiemannComponent A c) (hcomp : connectedComponentIn A c = A)
    (hDA : closure D ⊆ A) (hD : Bornology.IsBounded D)
    (hH : 0 < H) (hc : c ∈ D)
    (hb : ∀ z ∈ frontier D, L ≤ H * Specs.YeChenExp.Green.planeGreen A c z)
    (hopen : IsOpen D) :
    ∀ z ∈ D, ENNReal.ofReal L ≤ scaledGreenHeight H A c z := by
  obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair hA
  rw [hcomp] at hp
  let φ := (normalizedRiemannPair A c).2
  have hlog (z : ℂ) (hz : z ∈ A) (hn : z ≠ c) :
      Specs.YeChenExp.Green.planeGreen A c z = -Real.log ‖φ z‖ := by
    apply planeGreen_eq_riemann hA (hcomp.symm ▸ hp) h0 (hcomp.symm ▸ hz) hn
  have hpos (z : ℂ) (hz : z ∈ A) (hn : z ≠ c) : 0 < ‖φ z‖ :=
    norm_pos_iff.mpr (inverse_ne_zero hp h0 hz hn)
  have hd : DifferentiableOn ℂ φ (closure D) :=
    fun z hz => (hp.2.1.2 z (hDA hz)).differentiableWithinAt
  have hbd (z : ℂ) (hz : z ∈ frontier D) : ‖φ z‖ ≤ Real.exp (-L / H) := by
    have hn : z ≠ c := by
      rintro rfl
      exact ((hopen.frontier_eq ▸ hz).2 hc)
    have hA' := hDA (frontier_subset_closure hz)
    have hb' := hb z hz
    rw [hlog z hA' hn] at hb'
    apply (Real.log_le_iff_le_exp (hpos z hA' hn)).1
    apply (le_div_iff₀ hH).2
    nlinarith only [hb']
  intro z hz
  by_cases hn : z = c
  · rw [hn, scaledGreenHeight_at_pole hH hA.2.1]
    exact le_top
  · have hzA := hDA (subset_closure hz)
    have hmod := Complex.norm_le_of_forall_mem_frontier_norm_le hD hd.diffContOnCl
      hbd (subset_closure hz)
    have hlog' := (le_div_iff₀ hH).1 ((Real.log_le_iff_le_exp (hpos z hzA hn)).2 hmod)
    rw [scaledGreenHeight_of_ne hH hn, hlog z hzA hn]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hlog']

/-- The upper bound propagates through the bounded annulus, where the Green
function has no pole, and takes the boundary value zero at the outer section. -/
private theorem upper_green_bound {A D : Set ℂ} {c : ℂ} {H M : ℝ}
    (hA : IsRiemannComponent A c) (hcomp : connectedComponentIn A c = A)
    (hAB : Bornology.IsBounded A) (hc : c ∈ D) (hopen : IsOpen D)
    (hH : 0 < H) (hM : 0 ≤ M)
    (hb : ∀ z ∈ frontier D, H * Specs.YeChenExp.Green.planeGreen A c z ≤ M) :
    ∀ z ∈ A \ D, scaledGreenHeight H A c z ≤ ENNReal.ofReal M := by
  let E := A \ closure D
  have ho : IsOpen E := hA.1.sdiff isClosed_closure
  have hsub : E ⊆ A \ {c} := by
    rintro z ⟨hz, hzc⟩
    exact ⟨hz, fun he => hzc (mem_singleton_iff.mp he ▸ subset_closure hc)⟩
  have hhA : HarmonicOn (A \ {c}) (Specs.YeChenExp.Green.planeGreen A c) :=
    Eq.mp (congrArg (fun S => HarmonicOn (S \ {c})
      (Specs.YeChenExp.Green.planeGreen A c)) hcomp) (planeGreen_harmonic hA)
  have hh : HarmonicOn E (Specs.YeChenExp.Green.planeGreen A c) :=
    harmonicOn_mono hhA ho hsub
  have hlim : BoundaryLimsupLE E (Specs.YeChenExp.Green.planeGreen A c) (M / H) := by
    intro w hw ε hε
    have hwcl : w ∈ closure E := frontier_subset_closure hw
    have hwd : w ∉ D := by
      have hE : E ⊆ Dᶜ := fun _ hz hzD => hz.2 (subset_closure hzD)
      exact (closure_minimal hE hopen.isClosed_compl) hwcl
    have ht : Tendsto (Specs.YeChenExp.Green.planeGreen A c) (𝓝 w) (𝓝 (Specs.YeChenExp.Green.planeGreen A c w)) := by
      by_cases hwA : w ∈ A
      · have hwN : w ∈ A \ {c} :=
          ⟨hwA, fun he => hwd (mem_singleton_iff.mp he ▸ hc)⟩
        exact ((hhA.2.1.continuousOn _ hwN).continuousAt (hhA.1.mem_nhds hwN)).tendsto
      · have hw' : w ∉ connectedComponentIn A c := hcomp.symm ▸ hwA
        rw [planeGreen_zero hw']
        exact planeGreen_boundary hA hw'
    have hwle : Specs.YeChenExp.Green.planeGreen A c w ≤ M / H := by
      by_cases hwA : w ∈ A
      · have hwD : w ∈ closure D := by
          by_contra hn
          exact hw.2 (ho.interior_eq.symm ▸ (show w ∈ E from ⟨hwA, hn⟩))
        have hwF : w ∈ frontier D := hopen.frontier_eq.symm ▸ ⟨hwD, hwd⟩
        exact (le_div_iff₀ hH).2 (by simpa [mul_comm] using hb w hwF)
      · rw [planeGreen_zero (hcomp.symm ▸ hwA)]
        exact div_nonneg hM hH.le
    have hevent : ∀ᶠ z in 𝓝 w, Specs.YeChenExp.Green.planeGreen A c z < M / H + ε :=
      ht.eventually (eventually_lt_nhds (lt_add_of_le_of_pos hwle hε))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hevent
    exact ⟨δ, hδ, fun z _ hz => (hball z hz).le⟩
  intro z hz
  have hne : z ≠ c := fun he => hz.2 (he ▸ hc)
  rw [scaledGreenHeight_of_ne hH hne]
  apply ENNReal.ofReal_le_ofReal
  by_cases hcl : z ∈ closure D
  · exact hb z (hopen.frontier_eq.symm ▸ ⟨hcl, hz.2⟩)
  · have h := harmonic_boundary_maximum E (Specs.YeChenExp.Green.planeGreen A c) (M / H)
      (hAB.subset sdiff_subset) hh hlim z ⟨hz.1, hcl⟩
    simpa [mul_comm] using (le_div_iff₀ hH).1 h

open Specs.YeChenExp.CReturnDef (returnHeight returnSliceCount)
open private height_cells_finite baseHeight_strictMono from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusBaseHeight_full from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem annulusPhi_half_open {f χ : ℂ → ℂ} {U V : Set ℂ} {p q j : ℕ}
    {a b x v : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hj : j < returnSliceCount p q) (hv : v ∈ Ico 0 (annulusSliceHeight p q a b j)) :
    annulusPhi f χ U V p q a b x
        (↑(annulusBaseHeight p q a b j + v) : AddCircle (returnHeight p q a b)) =
      annulusSliceMap f χ U V p q a b j x v := by
  let B := annulusBaseHeight p q a b
  have hstep : B ((j : ℤ) + 1) - B j = annulusSliceHeight p q a b j :=
    annulusBaseHeight_succ ..
  have hs : B j + v ∈ Ico (B j) (B ((j : ℤ) + 1)) :=
    ⟨le_add_of_nonneg_right hv.1, by linarith [hv.2]⟩
  have hmono := (baseHeight_strictMono (p := p) (q := q) ha hb).monotone
  have hB0 : B 0 = 0 := annulusBaseHeight_zero ..
  have hBL : B (returnSliceCount p q) = returnHeight p q a b :=
    annulusBaseHeight_full hp hq a b
  have h0 : 0 ≤ B j := by
    rw [← hB0]
    exact hmono (Int.natCast_nonneg j)
  have h1 : B ((j : ℤ) + 1) ≤ returnHeight p q a b := by
    rw [← hBL]
    exact hmono (by exact_mod_cast Nat.succ_le_of_lt hj)
  have hy : B j + v ∈ Ico 0 (returnHeight p q a b) :=
    ⟨h0.trans hs.1, hs.2.trans_le h1⟩
  rw [annulusPhi_on_slice ha hb (height_cells_finite hp hq ha hb).1 hj hy hs]
  change annulusSliceMap f χ U V p q a b j x (B j + v - B j) = _
  rw [add_sub_cancel_left]

private theorem crossSection_slice_point {f chart : ℂ → ℂ} {U V : Set ℂ}
    {p q : ℕ} {a b y : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : z ∈ annulusCrossSection (annulusPhi f chart U V p q a b) y) :
    ∃ (j : ℕ) (v : ℝ), j < returnSliceCount p q ∧
      v ∈ Ico 0 (annulusSliceHeight p q a b j) ∧
      z = annulusIterateChart f chart p q j (annulusSliceCoordinate f chart U V p q a b j y v) := by
  obtain ⟨t, rfl⟩ := hz
  obtain ⟨_, hcell⟩ := height_cells_finite hp hq ha hb
  obtain ⟨j, v, hj, hv, rfl⟩ := hcell t
  exact ⟨j, v, hj, hv, annulusPhi_half_open hp hq ha hb hj hv⟩

private theorem slice_coordinate_error_le {f chart : ℂ → ℂ} {U V : Set ℂ}
    {p q : ℕ} {a b y v : ℝ} {j : ℤ}
    (hh : 0 < annulusSliceHeight p q a b j) (hv : v ∈ Icc 0 (annulusSliceHeight p q a b j)) :
    ‖annulusSliceCoordinate f chart U V p q a b j y v - ((y : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      ‖annulusTransition f chart U V p q j y -
        ((y : ℂ) + (annulusSliceHeight p q a b j : ℂ) * Complex.I)‖ := by
  let C := annulusTransition f chart U V p q j y
  let h := annulusSliceHeight p q a b j
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hEq : annulusSliceCoordinate f chart U V p q a b j y v -
      ((y : ℂ) + (v : ℂ) * Complex.I) =
      ((v / h : ℝ) : ℂ) * (C - ((y : ℂ) + (h : ℂ) * Complex.I)) := by
    change (y : ℂ) + ((v / h : ℝ) : ℂ) * (C - y) -
      ((y : ℂ) + (v : ℂ) * Complex.I) = _
    rw [Complex.ofReal_div]
    field_simp
    ring
  rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hv.1 hh.le)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hh).mpr hv.2)

open Specs.YeChenExp.CSlope (inwardDistance)

/-- Pass the compact-coordinate height estimate to a section that is covered
by those coordinates with horizontal error tending uniformly to zero. -/
private theorem green_height_on_section {ι : Type} {l : Filter ι}
    {H : ι → ℝ} {Φ : (i : ι) → ℝ → AddCircle (H i) → ℂ} {c : ι → ℂ}
    {Ξ : ι → ℤ → ℂ → ℂ} {K : Set ℂ} {x y σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hcover : ∀ δ > (0 : ℝ), ∀ᶠ i in l, ∀ z ∈ annulusCrossSection (Φ i) y,
      ∃ j : ℤ, ∃ w ∈ K, Ξ i j w = z ∧ |w.re - y| < δ)
    (hscale : ∀ δ > (0 : ℝ), ∀ᶠ i in l, ∀ j : ℤ, ∀ w ∈ K,
      |H i * Specs.YeChenExp.Green.planeGreen (annulusInnerDisk (Φ i) x) (c i) (Ξ i j w) -
        2 * Real.pi * inwardDistance x σ w| < δ) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ z ∈ annulusCrossSection (Φ i) y,
      |H i * Specs.YeChenExp.Green.planeGreen (annulusInnerDisk (Φ i) x) (c i) z -
        2 * Real.pi * σ * (y - x)| < ε := by
  intro ε hε
  have hπ : 0 < 2 * Real.pi := by positivity
  have hδ : 0 < ε / 2 / (2 * Real.pi) := by positivity
  filter_upwards [hcover (ε / 2 / (2 * Real.pi)) hδ, hscale (ε / 2) (by positivity)]
    with i hcov hsc z hz
  obtain ⟨j, w, hw, rfl, hclose⟩ := hcov z hz
  have hσabs : |σ| = 1 := by
    rcases hσ with rfl | rfl <;> simp
  let u := H i * Specs.YeChenExp.Green.planeGreen (annulusInnerDisk (Φ i) x) (c i) (Ξ i j w)
  let v := 2 * Real.pi * inwardDistance x σ w
  let m := 2 * Real.pi * σ * (y - x)
  have hv : |v - m| < ε / 2 := by
    rw [show v - m = (2 * Real.pi) * (σ * (w.re - y)) by
      dsimp [v, m, inwardDistance]
      ring, abs_mul (2 * Real.pi), abs_mul σ, hσabs, one_mul, abs_of_pos hπ]
    simpa [mul_comm] using (lt_div_iff₀ hπ).1 hclose
  have hu : |u - v| < ε / 2 := hsc j w hw
  change |u - m| < ε
  calc
    |u - m| ≤ |u - v| + |v - m| := abs_sub_le _ _ _
    _ < ε := by linarith

private theorem sectionHeightBounds_of_boundary {H x y σ ε : ℝ}
    {Φ : ℝ → AddCircle H → ℂ} {c : ℂ}
    (hH : 0 < H) (hε : 0 < ε) (hy : 0 < σ * (y - x))
    (hA : IsRiemannComponent (annulusInnerDisk Φ x) c)
    (hcomp : connectedComponentIn (annulusInnerDisk Φ x) c = annulusInnerDisk Φ x)
    (hAB : Bornology.IsBounded (annulusInnerDisk Φ x))
    (hD : Bornology.IsBounded (annulusInnerDisk Φ y))
    (ho : IsOpen (annulusInnerDisk Φ y)) (hc : c ∈ annulusInnerDisk Φ y)
    (hDA : closure (annulusInnerDisk Φ y) ⊆ annulusInnerDisk Φ x)
    (hfrontier : frontier (annulusInnerDisk Φ y) = annulusCrossSection Φ y)
    (hb : ∀ z ∈ annulusCrossSection Φ y,
      |H * Specs.YeChenExp.Green.planeGreen (annulusInnerDisk Φ x) c z -
        2 * Real.pi * σ * (y - x)| ≤ ε) :
    SectionHeightBounds Φ x y σ c ε := by
  let A := annulusInnerDisk Φ x
  let D := annulusInnerDisk Φ y
  let m := 2 * Real.pi * σ * (y - x)
  have hm : 0 ≤ m := by
    dsimp [m]
    rw [mul_assoc]
    positivity
  have hb' (z : ℂ) (hz : z ∈ frontier D) :
      m - ε ≤ H * Specs.YeChenExp.Green.planeGreen A c z ∧
        H * Specs.YeChenExp.Green.planeGreen A c z ≤ m + ε := by
    have h := abs_le.mp (hb z (hfrontier ▸ hz))
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨?_, lower_green_bound hA hcomp hDA hD hH hc (fun z hz => (hb' z hz).1) ho,
    upper_green_bound hA hcomp hAB hc ho hH (by linarith) (fun z hz => (hb' z hz).2)⟩
  intro z hz
  have hz' : z ∈ frontier D := hfrontier.symm ▸ hz
  have hne : z ≠ c := by
    rintro rfl
    exact (ho.frontier_eq ▸ hz').2 hc
  rw [scaledGreenHeight_of_ne hH hne]
  exact ⟨ENNReal.ofReal_le_ofReal (hb' z hz').1, ENNReal.ofReal_le_ofReal (hb' z hz').2⟩

open Specs.YeChenExp.CReturnDef
open private rectangle_compact rectangle_convex compact_in_rectangle from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private intervalExhaustion diagonalChoice from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

/-- Return data only test the charts on fixed compact subsets of the strip. -/
private theorem returnData_of_eqOn_compacts {ι : Type} {l : Ultrafilter ι}
    {I : Set ℝ} {f : ℂ → ℂ} {χ χ' : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ}
    (h : ReturnData l f I χ p q a b)
    (heq : ∀ K : Set ℂ, IsCompact K → K ⊆ returnStrip I →
      ∀ᶠ i in l.toFilter, EqOn (χ' i) (χ i) K) :
    ReturnData l f I χ' p q a b := by
  obtain ⟨hf, hnc, hI, hne, hord, ha, hb, hpos, hcharts, hp, hq, hov⟩ := h
  have hc : ReturnChartFamily l.toFilter (returnStrip I) χ' := by
    intro x₀ x₁ y₀ y₁ hR
    let R := returnRectangle x₀ x₁ y₀ y₁
    obtain ⟨x₀', x₁', y₀', y₁', hR', hsub⟩ :=
      compact_in_rectangle hI hord (rectangle_compact x₀ x₁ y₀ y₁) hR
    let R' := returnRectangle x₀' x₁' y₀' y₁'
    filter_upwards [hcharts x₀' x₁' y₀' y₁' hR',
      heq R' (rectangle_compact ..) hR'] with i ⟨V, hV, huniv⟩ hei
    refine ⟨interior R', hsub, ⟨isOpen_interior, fun z hz => ?_⟩, ?_⟩
    · apply (huniv.1.2 _ (hV (interior_subset hz))).congr_of_eventuallyEq
      exact (isOpen_interior.eventually_mem hz).mono (fun _ hw => hei (interior_subset hw))
    · intro z hz w hw he
      rw [hei (interior_subset hz), hei (interior_subset hw)] at he
      exact huniv.2 (hV (interior_subset hz)) (hV (interior_subset hw)) he
  have hret (t : ι → ℕ) (d : ℝ)
      (ht : ReturnConverges l.toFilter (returnStrip I) f χ t d) :
      ReturnConverges l.toFilter (returnStrip I) f χ' t d := by
    intro K hK hKs
    obtain ⟨x₀, x₁, y₀, y₁, hR, hsub, hmaps, hdom, hlim⟩ := ht hK hKs
    let R := returnRectangle x₀ x₁ y₀ y₁
    let S := interior R
    have he := heq R (rectangle_compact ..) hR
    refine ⟨x₀, x₁, y₀, y₁, hR, hsub, hmaps, ?_, ?_⟩
    · filter_upwards [he, hdom] with i hei hdi z hz
      obtain ⟨_, w, hw, hw'⟩ := hdi hz
      exact ⟨hsub hz, w, hw, by
        rw [hei (interior_subset hw), hei (interior_subset (hsub hz))]
        exact hw'⟩
    · have hmapEq : ∀ᶠ i in l.toFilter, ∀ z ∈ K,
          returnMap f (χ' i) S (t i) z = returnMap f (χ i) S (t i) z := by
        filter_upwards [he] with i hei z hz
        classical
        -- Both choices run over the same predicate on the fixed chart domain.
        have hpred : (fun w => w ∈ S ∧ χ' i w = (f^[t i]) (χ' i z)) =
            (fun w => w ∈ S ∧ χ i w = (f^[t i]) (χ i z)) := by
          funext w
          apply propext
          by_cases hw : w ∈ S
          · rw [hei (interior_subset hw), hei (interior_subset (hsub hz))]
          · simp [hw]
        unfold returnMap Specs.YeChenExp.CReturnDef.returnMap Function.invFunOn
        exact congrArg (fun P : ℂ → Prop =>
          if hh : ∃ w, P w then Classical.choose hh else Classical.choice inferInstance) hpred
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [hmapEq, Metric.tendstoUniformlyOn_iff.mp hlim ε hε] with i hei hli z hz
      change dist (z + (d : ℂ) * Complex.I) (returnMap f (χ' i) S (t i) z) < ε
      rw [hei z hz]
      exact hli z hz
  refine ⟨hf, hnc, hI, hne, hord, ha, hb, hpos, hc, hret p a hp, hret q (-b) hq, ?_⟩
  intro K hK hKs
  obtain ⟨B, hB⟩ := hov hK hKs
  refine ⟨B, fun ε hε => ?_⟩
  filter_upwards [heq K hK hKs, hB ε hε] with i hei hbi u v z w hu hv hz hw he
  rw [hei hz, hei hw] at he
  exact hbi u v z w hu hv hz hw he

private def projectRectangle (l r s t : ℝ) (hr : l ≤ r) (ht : s ≤ t) (z : ℂ) : ℂ :=
  ⟨projIcc l r hr z.re, projIcc s t ht z.im⟩

private theorem projectRectangle_continuous {l r s t : ℝ} {hr : l ≤ r} {ht : s ≤ t} :
    Continuous (projectRectangle l r s t hr ht) := by
  unfold projectRectangle
  exact Complex.equivRealProdCLM.toHomeomorph.symm.continuous.comp
    ((continuous_subtype_val.comp ((continuous_projIcc (h := hr)).comp Complex.continuous_re)).prodMk
      (continuous_subtype_val.comp ((continuous_projIcc (h := ht)).comp Complex.continuous_im)))

private theorem projectRectangle_mem {l r s t : ℝ} {hr : l ≤ r} {ht : s ≤ t} (z : ℂ) :
    projectRectangle l r s t hr ht z ∈ returnRectangle l r s t :=
  ⟨(projIcc l r hr z.re).2, (projIcc s t ht z.im).2⟩

private theorem projectRectangle_eq_self {l r s t : ℝ} {hr : l ≤ r} {ht : s ≤ t} {z : ℂ}
    (hz : z ∈ returnRectangle l r s t) : projectRectangle l r s t hr ht z = z := by
  apply Complex.ext
  · exact congrArg Subtype.val (projIcc_of_mem hr hz.1)
  · exact congrArg Subtype.val (projIcc_of_mem ht hz.2)

private theorem eq_of_projectRectangle_eq {l r s t : ℝ} {hr : l ≤ r} {ht : s ≤ t} {z w : ℂ}
    (hw : w ∈ interior (returnRectangle l r s t))
    (he : projectRectangle l r s t hr ht z = w) : z = w := by
  have hpre : returnRectangle l r s t =
      Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Icc l r ×ˢ Icc s t) := rfl
  have hi : w.re ∈ Ioo l r ∧ w.im ∈ Ioo s t := by
    rw [hpre, ← Complex.equivRealProdCLM.toHomeomorph.preimage_interior,
      interior_prod_eq, interior_Icc, interior_Icc] at hw
    exact hw
  apply Complex.ext
  · have h := congrArg Complex.re he
    change (max l (min r z.re)) = w.re at h
    rcases le_total z.re l with hl | hl
    · rw [min_eq_right (hl.trans hr), max_eq_left hl] at h
      exact (hi.1.1.ne h).elim
    · rcases le_total r z.re with hr' | hr'
      · rw [min_eq_left hr', max_eq_right hr] at h
        exact (hi.1.2.ne h.symm).elim
      · rwa [min_eq_right hr', max_eq_right hl] at h
  · have h := congrArg Complex.im he
    change (max s (min t z.im)) = w.im at h
    rcases le_total z.im s with hl | hl
    · rw [min_eq_right (hl.trans ht), max_eq_left hl] at h
      exact (hi.2.1.ne h).elim
    · rcases le_total t z.im with hr' | hr'
      · rw [min_eq_left hr', max_eq_right ht] at h
        exact (hi.2.2.ne h.symm).elim
      · rwa [min_eq_right hr', max_eq_right hl] at h

open private annulusSliceHeight_pos returnSliceCount_mul from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem annulusPhi_at_base {f χ : ℂ → ℂ} {U V : Set ℂ} {p q j : ℕ}
    {a b x : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hj : j ≤ returnSliceCount p q) :
    annulusPhi f χ U V p q a b x (↑(annulusBaseHeight p q a b j)) =
      annulusIterateChart f χ p q j x := by
  rcases hj.lt_or_eq with hj' | rfl
  · have he := annulusPhi_half_open (f := f) (χ := χ) (U := U) (V := V) (x := x)
      hp hq ha hb hj' ⟨le_rfl, annulusSliceHeight_pos ha hb _⟩
    simpa only [add_zero, Specs.YeChenExp.CAnnulusDef.annulusSliceMap,
      Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate, zero_div, Complex.ofReal_zero,
      zero_mul, add_zero] using he
  · let L := returnSliceCount p q
    have hL : 0 < L := by
      have hm := returnSliceCount_mul p q
      change returnGCD p q * L = p + q at hm
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn, mul_zero] at hm
      omega
    have h0 := annulusPhi_half_open (f := f) (χ := χ) (U := U) (V := V) (x := x)
      hp hq ha hb hL ⟨le_rfl, annulusSliceHeight_pos ha hb _⟩
    have hp' := congrFun ((annulusSlice_periodic hp hq f χ U V a b).1 0) (x : ℂ)
    rw [annulusBaseHeight_full hp hq a b, AddCircle.coe_period]
    simp only [Nat.cast_zero, annulusBaseHeight_zero, add_zero, AddCircle.coe_zero,
      Specs.YeChenExp.CAnnulusDef.annulusSliceMap, Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate,
      zero_div, Complex.ofReal_zero, zero_mul] at h0
    simpa only [zero_add] using h0.trans (by simpa only [zero_add] using hp'.symm)

/-- Continuity of the cylinder forces the endpoint of each slice to equal the
base of the next one, regardless of how its total inverse was selected. -/
private theorem transition_seam_identity_of_continuous {f χ : ℂ → ℂ} {U V : Set ℂ}
    {p q j : ℕ} {a b α γ x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) (hj : j < returnSliceCount p q)
    (hx : x ∈ Icc α γ) (hf : Continuous f) (hχ : Continuous χ)
    (hΦ : Continuous (annulusCylinderMap (annulusPhi f χ U V p q a b) α γ)) :
    annulusIterateChart f χ p q j (annulusTransition f χ U V p q j x) =
      annulusIterateChart f χ p q ((j : ℤ) + 1) x := by
  let H := returnHeight p q a b
  let B := annulusBaseHeight p q a b
  let h := annulusSliceHeight p q a b j
  let Z := annulusSliceCoordinate f χ U V p q a b j x
  let Ξ := annulusIterateChart f χ p q j
  let P := fun v : ℝ => annulusPhi f χ U V p q a b x (↑(B j + v) : AddCircle H)
  let Q := fun v : ℝ => Ξ (Z v)
  have hpos : 0 < h := annulusSliceHeight_pos ha hb _
  have hP : Continuous P := by
    let lift : ℝ → Icc α γ × AddCircle H := fun v => (⟨x, hx⟩, ↑(B j + v))
    have hlift : Continuous lift := continuous_const.prodMk
      ((AddCircle.continuous_mk' H).comp (continuous_const.add continuous_id))
    exact hΦ.comp hlift
  have hQ : Continuous Q := by
    have hZ : Continuous Z := by
      unfold Z annulusSliceCoordinate Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate
      fun_prop
    exact ((hf.iterate _).comp hχ).comp hZ
  have : (𝓝[Ico 0 h] h).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hpos.ne]
    exact ⟨hpos.le, le_rfl⟩
  have hEq : P =ᶠ[𝓝[Ico 0 h] h] Q :=
    (show ∀ᶠ v in 𝓝[Ico 0 h] h, v ∈ Ico 0 h from self_mem_nhdsWithin).mono
      (fun _ hv => annulusPhi_half_open hp hq ha hb hj hv)
  have hend : P h = Q h := tendsto_nhds_unique
    (hP.continuousAt.continuousWithinAt) (hQ.continuousAt.continuousWithinAt.tendsto.congr' hEq.symm)
  have hstep : B ((j : ℤ) + 1) = B j + h := by
    have he : B ((j : ℤ) + 1) - B j = h := annulusBaseHeight_succ ..
    linarith
  have hPH : P h = annulusIterateChart f χ p q ((j : ℤ) + 1) x := by
    have he := annulusPhi_at_base (f := f) (χ := χ) (U := U) (V := V) (x := x)
      hp hq ha hb (Nat.succ_le_of_lt hj)
    change annulusPhi f χ U V p q a b x (↑(B j + h) : AddCircle H) = _
    rw [← hstep, ← Nat.cast_succ]
    exact he
  have hQH : Q h = Ξ (annulusTransition f χ U V p q j x) := by
    apply congrArg Ξ
    change (x : ℂ) + ((h / h : ℝ) : ℂ) * (_ - (x : ℂ)) = _
    rw [div_self hpos.ne', Complex.ofReal_one, one_mul, add_sub_cancel]
  exact hQH.symm.trans (hend.symm.trans hPH)

/-- Extend each chart continuously by projecting to a rectangle. The rectangles
exhaust the strip along the ultrafilter and retain injectivity of the initial iterates. -/
private theorem projectedReturnData {ι : Type} {l : Ultrafilter ι} {I : Set ℝ}
    {f : ℂ → ℂ} {χ : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ}
    (h : ReturnData l f I χ p q a b) :
    ∃ (R : ι → Set ℂ) (ρ : ι → ℂ → ℂ),
      (∀ i, Convex ℝ (R i) ∧ MapsTo (ρ i) univ (R i) ∧ EqOn (ρ i) id (R i) ∧
        ∀ z w, w ∈ interior (R i) → ρ i z = w → z = w) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ returnStrip I →
        ∀ᶠ i in l.toFilter, K ⊆ interior (R i)) ∧
      (∀ᶠ i in l.toFilter, Continuous (χ i ∘ ρ i) ∧
        (∀ u ≤ returnTime (p i) (q i), InjOn ((f^[u]) ∘ χ i) (R i))) ∧
      ReturnData l f I (fun i => χ i ∘ ρ i) p q a b := by
  have ⟨hf, _, hI, hne, hord, ha, hb, hpos, hcharts, hp, hq, _⟩ := h
  obtain ⟨lo, hi, hIcc, hex⟩ := intervalExhaustion hI hne hord
  let R₀ (n : ℕ) := returnRectangle (lo n) (hi n) (-(n : ℝ) - 1) ((n : ℝ) + 1)
  have hRs (n : ℕ) : R₀ n ⊆ returnStrip I := fun _ hz => (hIcc n).2 hz.1
  let good (n : ℕ) (i : ι) :=
    ContinuousOn (χ i) (R₀ n) ∧
      ∀ u ≤ returnTime (p i) (q i), InjOn ((f^[u]) ∘ χ i) (R₀ n)
  have hgood (n : ℕ) : ∀ᶠ i in l.toFilter, good n i := by
    filter_upwards [returnIterates_univalent l f I χ p q a b hf hI hord hcharts hp hq
      1 zero_lt_one _ _ _ _ (hRs n)] with i ⟨N, hN, hi'⟩
    have h0 := hi' 0 (by simp)
    exact ⟨fun z hz => (h0.1.2 z (hN hz)).continuousAt.continuousWithinAt,
      fun u hu => (hi' u (by simpa only [one_mul] using (Nat.cast_le (α := ℝ)).mpr hu)).2.mono hN⟩
  obtain ⟨n, hn, hni⟩ := diagonalChoice
    (returnSliceCount_tendsto l f I χ p q a b hI hne hord ha hb hpos hcharts hp hq) hgood
  let R i := R₀ (n i)
  let ρ (i : ι) := projectRectangle (lo (n i)) (hi (n i)) (-(n i : ℝ) - 1) ((n i : ℝ) + 1)
    (hIcc (n i)).1 (by linarith [Nat.cast_nonneg (α := ℝ) (n i)])
  have hmem (i : ι) (z : ℂ) : ρ i z ∈ R i := projectRectangle_mem z
  have hfix (i : ι) : EqOn (ρ i) id (R i) := fun _ hz => projectRectangle_eq_self hz
  have hrect (K : Set ℂ) (hK : IsCompact K) (hKs : K ⊆ returnStrip I) :
      ∀ᶠ i in l.toFilter, K ⊆ interior (R i) := by
    obtain ⟨a₀, a₁, b₀, b₁, hR', hsub⟩ := compact_in_rectangle hI hord hK hKs
    rcases K.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · exact Eventually.of_forall (fun _ => empty_subset _)
    have hw := interior_subset (hsub hz)
    have hJ : IsAnnulusInterval I a₀ a₁ := by
      refine ⟨hw.1.1.trans hw.1.2, fun r hr => ?_⟩
      exact hR' (show (⟨r, z.im⟩ : ℂ) ∈ returnRectangle a₀ a₁ b₀ b₁ from ⟨hr, hw.2⟩)
    obtain ⟨m, hm⟩ := hex hJ
    obtain ⟨d, hd⟩ := exists_nat_ge (max (-b₀) b₁)
    filter_upwards [tendsto_atTop.mp hn (max m d)] with i hi'
    have hiM : m ≤ n i := (le_max_left ..).trans hi'
    have hiD : (d : ℝ) ≤ n i := by exact_mod_cast (le_max_right m d).trans hi'
    apply hsub.trans (interior_mono ?_)
    intro w hw
    refine ⟨hm (n i) hiM hw.1, ⟨?_, ?_⟩⟩
    · linarith [hw.2.1, (le_max_left (-b₀) b₁).trans hd]
    · linarith [hw.2.2, (le_max_right (-b₀) b₁).trans hd]
  refine ⟨R, ρ, fun i => ⟨rectangle_convex .., fun z _ => hmem i z, hfix i, fun z w hw he =>
    eq_of_projectRectangle_eq hw he⟩, hrect, ?_, ?_⟩
  · filter_upwards [hni] with i hi'
    exact ⟨hi'.1.comp_continuous projectRectangle_continuous (fun z => hmem i z), hi'.2⟩
  · apply returnData_of_eqOn_compacts h
    intro K hK hKs
    filter_upwards [hrect K hK hKs] with i hi' z hz
    change χ i (ρ i z) = χ i z
    rw [hfix i (interior_subset (hi' hz))]
    rfl

open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open Specs.YeChenExp.CNesting (AnnulusNestingOn)

private theorem transitions_for_rect {f χ : ℂ → ℂ} {R : Set ℂ} {p q : ℕ} {y P Q : ℂ}
    (hχ : InjOn χ R) (hQ : InjOn ((f^[q]) ∘ χ) R)
    (hy : y ∈ R) (hp : P ∈ R) (hq : Q ∈ R)
    (heP : χ P = (f^[p]) (χ y)) (heQ : (f^[q]) (χ Q) = χ y) :
    returnMap f χ R p y = P ∧ annulusBackwardReturn f χ R R q y = Q ∧
      y ∈ returnMapDomain f χ R p ∧
      y ∈ returnMap f χ R q '' (R ∩ returnMapDomain f χ R q) := by
  have hdomQ : Q ∈ returnMapDomain f χ R q := ⟨hq, y, hy, heQ.symm⟩
  have he := returnMap_eq_of_eq hχ hy heQ.symm
  have hmem : y ∈ returnMap f χ R q '' (R ∩ returnMapDomain f χ R q) :=
    ⟨Q, ⟨hq, hdomQ⟩, he⟩
  refine ⟨returnMap_eq_of_eq hχ hp heP, ?_, ⟨hy, P, hp, heP⟩, hmem⟩
  obtain ⟨hback, hbackEq⟩ := annulusBackwardReturn_spec hmem
  exact hQ hback.1 hq (hbackEq.trans heQ.symm)

/-- Genuine local transitions, evaluated on a rectangle large enough to contain
their inputs and values, give the same annulus transitions on that rectangle. -/
private theorem eventual_rect_transitions {ι : Type} {l : Ultrafilter ι}
    {I : Set ℝ} {f : ℂ → ℂ} {χ : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α γ : ℝ}
    {R : ι → Set ℂ}
    (h : ReturnData l f I χ p q a b) (hIcc : IsAnnulusInterval I α γ)
    (hex : ∀ K : Set ℂ, IsCompact K → K ⊆ returnStrip I →
      ∀ᶠ i in l.toFilter, K ⊆ interior (R i))
    (hi : ∀ᶠ i in l.toFilter, ∀ u ≤ returnTime (p i) (q i),
      InjOn ((f^[u]) ∘ χ i) (R i)) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ y ∈ Icc α γ, ∀ j : ℤ,
      let T := annulusTransition f (χ i) (R i) (R i) (p i) (q i) j (y : ℂ)
      let Ξ := annulusIterateChart f (χ i) (p i) (q i)
      (y : ℂ) ∈ interior (R i) ∧ T ∈ interior (R i) ∧ Ξ j T = Ξ (j + 1) y ∧
        ‖T - ((y : ℂ) + (annulusSliceHeight (p i) (q i) a b j : ℂ) * Complex.I)‖ < ε := by
  have ⟨_, _, hI, _, hord, _, _, hpos, _, _, _, _⟩ := h
  let K := Complex.ofReal '' Icc α γ
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKs : K ⊆ returnStrip I := by rintro _ ⟨y, hy, rfl⟩; exact hIcc.2 hy
  obtain ⟨W, U, V, _, hKW, _, hbranch, hconv, _⟩ := annulusReturnBranches h K hK hKs
  let P := fun i => returnMap f (χ i) (U i) (p i)
  let Q := fun i => annulusBackwardReturn f (χ i) (U i) (V i) (q i)
  let vert (d : ℝ) (z : ℂ) := z + (d : ℂ) * Complex.I
  let J := K ∪ (vert a '' K ∪ vert b '' K)
  have hc (d : ℝ) : Continuous (vert d) := continuous_id.add continuous_const
  have hJ : IsCompact J := hK.union ((hK.image (hc a)).union (hK.image (hc b)))
  have hv (d : ℝ) : vert d '' K ⊆ returnStrip I := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [vert, returnStrip, Specs.YeChenExp.CReturnDef.returnStrip] using hKs hz
  have hJs : J ⊆ returnStrip I := union_subset hKs (union_subset (hv a) (hv b))
  obtain ⟨s, t, u, v, hR', hJsub⟩ := compact_in_rectangle hI hord hJ hJs
  let S := returnRectangle s t u v
  obtain ⟨δ, hδ, hball⟩ := hJ.exists_thickening_subset_open isOpen_interior hJsub
  intro ε hε
  let e := min ε δ
  have he : 0 < e := lt_min hε hδ
  have hpconv := Metric.tendstoUniformlyOn_iff.mp ((hconv 0).1 hK hKW).2 e he
  have hqconv := Metric.tendstoUniformlyOn_iff.mp ((hconv 0).2 hK hKW).2 e he
  filter_upwards [hpos, hbranch, hpconv, hqconv, hi, hex S (rectangle_compact ..) hR']
    with i hpi hbi hpa hqa hii hSi y hy j
  have hyK : (y : ℂ) ∈ K := ⟨y, hy, rfl⟩
  have hyW := hKW hyK
  have hyR : (y : ℂ) ∈ interior (R i) := hSi (interior_subset (hJsub (Or.inl hyK)))
  have hPclose : dist (vert a y) (P i y) < e := by simpa [P, vert] using hpa y hyK
  have hQclose : dist (vert b y) (Q i y) < e := by simpa [Q, vert] using hqa y hyK
  have hPi : P i y ∈ interior (R i) := hSi (interior_subset
    (hball (Metric.mem_thickening_iff.mpr ⟨_, Or.inr (Or.inl ⟨_, hyK, rfl⟩),
      (dist_comm _ _).trans_lt (hPclose.trans_le (min_le_right ..))⟩)))
  have hQi : Q i y ∈ interior (R i) := hSi (interior_subset
    (hball (Metric.mem_thickening_iff.mpr ⟨_, Or.inr (Or.inr ⟨_, hyK, rfl⟩),
      (dist_comm _ _).trans_lt (hQclose.trans_le (min_le_right ..))⟩)))
  have heP := (returnMap_spec (hbi.2.2.2.2.1 hyW)).2
  have hmemQ : (y : ℂ) ∈ returnMap f (χ i) (U i) (q i) ''
      (V i ∩ returnMapDomain f (χ i) (U i) (q i)) := by
    obtain ⟨z, hz, heq⟩ := hbi.2.2.2.2.2.1 hyW
    exact ⟨z, ⟨hz, hbi.2.2.1 hz⟩, heq⟩
  have heQ := (annulusBackwardReturn_spec hmemQ).2
  obtain ⟨hpEq, hqEq, hpdom, hqdom⟩ := transitions_for_rect
    (by simpa using hii 0 (Nat.zero_le _))
    (hii (q i) (by simp [Specs.YeChenExp.CReturnDef.returnTime]))
    (interior_subset hyR) (interior_subset hPi) (interior_subset hQi) heP heQ
  have hpBound : ‖P i y - vert a y‖ < ε := by
    rw [← dist_eq_norm, dist_comm]
    exact hPclose.trans_le (min_le_left ..)
  have hqBound : ‖Q i y - vert b y‖ < ε := by
    rw [← dist_eq_norm, dist_comm]
    exact hQclose.trans_le (min_le_left ..)
  refine ⟨hyR, ?_, annulusTransition_identity hpi.1 hpi.2 hpdom hqdom j, ?_⟩
  · simp only [annulusTransition, Specs.YeChenExp.CAnnulusDef.annulusTransition]
    split
    · simpa only [hpEq] using hPi
    · simpa only [hqEq] using hQi
  · simp only [annulusTransition, Specs.YeChenExp.CAnnulusDef.annulusTransition,
      annulusSliceHeight, Specs.YeChenExp.CAnnulusDef.annulusSliceHeight]
    split
    · simpa only [hpEq, vert] using hpBound
    · simpa only [hqEq, vert] using hqBound

open private sliceInterpolation from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

/-- Projecting to a rectangle prevents an inverse branch outside the controlled
chart from making a different section with the same seam marks. -/
private theorem projected_annulus_agrees {f χ ρ : ℂ → ℂ} {R U V : Set ℂ}
    {p q : ℕ} {a b α γ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hR : Convex ℝ R) (hρ : MapsTo ρ univ R) (hfix : EqOn ρ id R)
    (hfiber : ∀ z w, w ∈ interior R → ρ z = w → z = w)
    (hinj : ∀ u ≤ returnTime p q, InjOn ((f^[u]) ∘ χ) R)
    (hf : Continuous f) (hχ : Continuous (χ ∘ ρ))
    (hΦ : Continuous (annulusCylinderMap (annulusPhi f (χ ∘ ρ) U V p q a b) α γ))
    (hT : ∀ y ∈ Icc α γ, ∀ j : ℤ,
      let T := annulusTransition f χ R R p q j (y : ℂ)
      let Ξ := annulusIterateChart f χ p q
      (y : ℂ) ∈ interior R ∧ T ∈ interior R ∧ Ξ j T = Ξ (j + 1) y) :
    ∀ y ∈ Icc α γ, annulusPhi f (χ ∘ ρ) U V p q a b y = annulusPhi f χ R R p q a b y := by
  intro y hy
  funext t
  obtain ⟨_, hcell⟩ := height_cells_finite hp hq ha hb
  obtain ⟨j, v, hj, hv, rfl⟩ := hcell t
  obtain ⟨hyR, hTR, hTeq⟩ := hT y hy j
  have hseam := transition_seam_identity_of_continuous hp hq ha hb hj hy hf hχ hΦ
  let T := annulusTransition f χ R R p q j (y : ℂ)
  let T' := annulusTransition f (χ ∘ ρ) U V p q j (y : ℂ)
  have hseam' : annulusIterateChart f χ p q j (ρ T') =
      annulusIterateChart f χ p q ((j : ℤ) + 1) y := by
    change annulusIterateChart f χ p q j (ρ T') =
      annulusIterateChart f χ p q ((j : ℤ) + 1) (ρ y) at hseam
    rwa [hfix (interior_subset hyR)] at hseam
  have htime : annulusTime p q j ≤ returnTime p q :=
    (annulusTime_lt (by simpa [Specs.YeChenExp.CReturnDef.returnTime] using Nat.add_pos_left hp q)
      (j : ℤ)).le
  have he : T' = T := hfiber _ _ hTR (hinj _ htime (hρ (mem_univ _)) (interior_subset hTR)
    (hseam'.trans hTeq.symm))
  rw [annulusPhi_half_open hp hq ha hb hj hv, annulusPhi_half_open hp hq ha hb hj hv]
  let Z := annulusSliceCoordinate f χ R R p q a b j y v
  have hZ : Z ∈ R := by
    change annulusSliceCoordinate f χ R R p q a b j y v ∈ R
    rw [sliceInterpolation]
    have hh : 0 < annulusSliceHeight p q a b j := annulusSliceHeight_pos ha hb _
    exact hR.add_smul_sub_mem (interior_subset hyR) (interior_subset hTR)
      ⟨div_nonneg hv.1 hh.le, (div_le_one hh).mpr hv.2.le⟩
  have hZ' : annulusSliceCoordinate f (χ ∘ ρ) U V p q a b j y v = Z := by
    rw [sliceInterpolation, show Z = (y : ℂ) + (v / annulusSliceHeight p q a b j) •
      (T - (y : ℂ)) from sliceInterpolation y v]
    change (y : ℂ) + _ • (T' - (y : ℂ)) = _
    rw [he]
  change annulusIterateChart f χ p q j (ρ (annulusSliceCoordinate f (χ ∘ ρ) U V p q a b j y v)) =
    annulusIterateChart f χ p q j Z
  rw [hZ', hfix hZ]
  rfl

open Specs.YeChenExp.JordanSides (RegularJordanLoop ParameterCircle IsJordanSides)
open private section_sides component_eq_side from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

private theorem section_domain {H x : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    {κ : RegularJordanLoop} (hH : 0 < H)
    (hκ : ∀ t : ℝ, κ.curve (t : ParameterCircle) = Φ x (↑(H * t)))
    {c : ℂ} (hc : c ∈ annulusInnerDisk Φ x) :
    IsRiemannComponent (annulusInnerDisk Φ x) c ∧
      connectedComponentIn (annulusInnerDisk Φ x) c = annulusInnerDisk Φ x ∧
      Bornology.IsBounded (annulusInnerDisk Φ x) ∧
      IsPreconnected (annulusInnerDisk Φ x)ᶜ ∧
      ¬ Bornology.IsBounded (annulusInnerDisk Φ x)ᶜ := by
  obtain ⟨htrace, _, _⟩ := section_sides hH hκ
  obtain ⟨D, E, hside, hs⟩ := regularJordanSeparation κ
  have hD : annulusInnerDisk Φ x = D := by
    ext z
    change (z ∈ (range (Φ x))ᶜ ∧
      Bornology.IsBounded (connectedComponentIn (range (Φ x))ᶜ z)) ↔ z ∈ D
    rw [← htrace]
    constructor
    · rintro ⟨hz, hbounded⟩
      rcases (show z ∈ D ∪ E from hside.union_eq.symm ▸ hz) with hd | he
      · exact hd
      · have hE : E ⊆ connectedComponentIn κ.traceᶜ z :=
          hside.connected_outside.isPreconnected.subset_connectedComponentIn he
            (fun _ hw => hside.union_eq ▸ Or.inr hw)
        exact (hside.unbounded_outside (hbounded.subset hE)).elim
    · intro hz
      exact ⟨hside.union_eq ▸ Or.inl hz, component_eq_side hside hz ▸ hside.bounded_inside⟩
  rw [hD] at hc ⊢
  have hcomp := hside.connected_inside.isPreconnected.connectedComponentIn hc
  have hcompl : closure E = Dᶜ := by
    rw [closure_eq_self_union_frontier, hside.frontier_outside]
    ext z
    have hu : z ∈ D ∪ E ↔ z ∉ κ.trace := by rw [hside.union_eq]; rfl
    change (z ∈ D ∨ z ∈ E) ↔ _ at hu
    have hd : z ∈ D → z ∉ E := fun hz he => disjoint_left.mp hside.disjoint hz he
    change (z ∈ E ∨ z ∈ κ.trace) ↔ z ∉ D
    tauto
  refine ⟨⟨hside.open_inside, hc, ?_, ?_⟩, hcomp, hside.bounded_inside, ?_, ?_⟩
  · rwa [hcomp]
  · rw [hcomp]
    intro he
    exact hside.bounded_inside.isCompact_closure.ne_univ (by rw [he, closure_univ])
  · rw [← hcompl]
    exact hside.connected_outside.isPreconnected.closure
  · rw [← hcompl]
    exact fun hb => hside.unbounded_outside (hb.subset subset_closure)

/-- A uniform displacement and logarithmic-derivative error on a bounded
convex chart gives the scaled rotation error at the endpoints. -/
private theorem segment_rotation_error {K : Set ℂ} {G : ℂ → ℂ} {Z W : ℂ}
    {H k β d η : ℝ} (hH : 1 ≤ H) (_hd : 0 ≤ d) (hη : 0 ≤ η)
    (hsmall : |k| * η ≤ 1) (hK : Convex ℝ K) (hZ : Z ∈ K) (hW : W ∈ K)
    (hdiam : ∀ z ∈ K, ‖z - Z‖ ≤ d)
    (hG : ∀ z ∈ K, DifferentiableAt ℂ G z)
    (hn : ∀ z ∈ K, G z ≠ 0 ∧ ‖G z‖ ≤ 1)
    (hlog : ∀ z ∈ K, ‖(H : ℂ) * (deriv G z / G z) - (k : ℂ)‖ ≤ η)
    (hstep : ‖W - Z - (β : ℂ) * Complex.I‖ ≤ η) :
    H * ‖G W - Complex.exp (((k * β / H : ℝ) : ℂ) * Complex.I) * G Z‖ ≤
      η * ((Real.exp (|k| * d)) ^ 2 * d + 2 * |k|) := by
  let θ : ℂ := (k : ℂ) / (H : ℂ)
  let B := Real.exp (|k| * d)
  have hB : 0 < B := Real.exp_pos _
  have hHp : 0 < H := by linarith
  have hθ : ‖θ‖ ≤ |k| := by
    simp only [θ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHp]
    exact (div_le_iff₀ hHp).2 (le_mul_of_one_le_right (abs_nonneg _) hH)
  have hexp {z : ℂ} (hz : ‖z‖ ≤ d) : ‖Complex.exp (θ * z)‖ ≤ B := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul]
    exact mul_le_mul hθ hz (norm_nonneg _) (abs_nonneg _)
  have hneg (z : ℂ) (hz : z ∈ K) : ‖Complex.exp (-θ * (z - Z))‖ ≤ B := by
    rw [neg_mul, ← mul_neg]
    exact hexp (by simpa only [norm_neg] using hdiam z hz)
  let A := Complex.exp (θ * (W - Z))
  let C := Complex.exp (((k * β / H : ℝ) : ℂ) * Complex.I)
  have hseg := rotation_bound_on_segment hK hZ hW hHp hG hn hlog hneg
  have hseg' : H * ‖G W - A * G Z‖ ≤ B ^ 2 * d * η := by
    apply hseg.trans
    calc
      ‖A‖ * (B * η * ‖W - Z‖) ≤ B * (B * η * d) := by
        gcongr
        · exact hexp (hdiam W hW)
        · exact hdiam W hW
      _ = _ := by ring
  have hmul : ‖θ * (W - Z - (β : ℂ) * Complex.I)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul hθ hstep (norm_nonneg _) (abs_nonneg _)).trans hsmall
  have hfac : H * ‖(A - C) * G Z‖ ≤ 2 * |k| * η := by
    rw [norm_mul, ← mul_assoc]
    calc
      H * ‖A - C‖ * ‖G Z‖ ≤ H * ‖A - C‖ :=
        mul_le_of_le_one_right (by positivity) (hn Z hZ).2
      _ ≤ 2 * |k| * η :=
        (rotation_factor_error hHp hmul).trans
          (mul_le_mul_of_nonneg_left hstep (by positivity))
  calc
    H * ‖G W - C * G Z‖ ≤ H * (‖G W - A * G Z‖ + ‖(A - C) * G Z‖) := by
      apply mul_le_mul_of_nonneg_left _ hHp.le
      rw [show G W - C * G Z = (G W - A * G Z) + (A - C) * G Z by ring]
      exact norm_add_le _ _
    _ ≤ B ^ 2 * d * η + 2 * |k| * η := by
      rw [mul_add]
      exact add_le_add hseg' hfac
    _ = _ := by ring

open Specs.YeChenExp.CSlope (inwardHalfPlane)
open private hasReturn_of_converges vertical from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private sliceHeight_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams

private theorem compact_inward_return_charts {ι : Type} {l : Ultrafilter ι}
    {f : ℂ → ℂ} {I : Set ℝ} {χ : ι → ℂ → ℂ} {p q : ι → ℕ} {a b x y σ : ℝ}
    {R : ι → Set ℂ}
    (h : ReturnData l f I χ p q a b) (hy : y ∈ I) (hy' : 0 < σ * (y - x))
    (hT : ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j : ℤ,
      ‖annulusTransition f (χ i) (R i) (R i) (p i) (q i) j y -
        ((y : ℂ) + (annulusSliceHeight (p i) (q i) a b j : ℂ) * Complex.I)‖ < ε) :
    ∃ K : Set ℂ, IsCompact K ∧ Convex ℝ K ∧ K ⊆ inwardHalfPlane x σ ∧ K ⊆ returnStrip I ∧
      (∀ᶠ i in l.toFilter, ∀ j : ℤ, ∀ z ∈ K,
        DifferentiableAt ℂ (annulusIterateChart f (χ i) (p i) (q i) j) z) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
        ∀ z ∈ annulusCrossSection (annulusPhi f (χ i) (R i) (R i) (p i) (q i) a b) y,
          ∃ j : ℤ, ∃ Z ∈ K,
            annulusIterateChart f (χ i) (p i) (q i) j Z = z ∧ |Z.re - y| < ε ∧
            ∀ t : ℕ, ∀ β : ℝ, (t = p i ∧ β = a) ∨ (t = q i ∧ β = -b) →
              ∃ W ∈ K, annulusIterateChart f (χ i) (p i) (q i) j W = (f^[t]) z ∧
                ‖W - Z - (β : ℂ) * Complex.I‖ < ε) := by
  obtain ⟨hf, _, hI, _, hord, ha, hb, hpos, hcharts, hp, hq, _⟩ := h
  let J := I ∩ {r : ℝ | 0 < σ * (r - x)}
  have hJo : IsOpen J := hI.inter (isOpen_lt continuous_const
    (continuous_const.mul (continuous_id.sub continuous_const)))
  have hJc : OrdConnected J := by
    refine ⟨fun r hr s hs t ht => ⟨hord.out hr.1 hs.1 ht, ?_⟩⟩
    rcases le_total 0 σ with hσ | hσ
    · exact hr.2.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.1 x) hσ)
    · exact hs.2.trans_le (mul_le_mul_of_nonpos_left (sub_le_sub_right ht.2 x) hσ)
  let L := returnRectangle y y 0 (max a b)
  have hL : IsCompact L := rectangle_compact ..
  have hLs : L ⊆ returnStrip J := by
    intro z hz
    have hr := le_antisymm hz.1.2 hz.1.1
    change z.re ∈ J; rw [hr]; exact ⟨hy, hy'⟩
  obtain ⟨s₀, t₀, u₀, v₀, hKs, hLK⟩ := compact_in_rectangle hJo hJc hL hLs
  let K₀ := returnRectangle s₀ t₀ u₀ v₀
  have hK₀ : IsCompact K₀ := rectangle_compact ..
  have hK₀s : K₀ ⊆ returnStrip I := fun _ hz => (hKs hz).1
  let A := K₀ ∪ (vertical a '' K₀ ∪ vertical (-b) '' K₀)
  have hvc (d : ℝ) : Continuous (vertical d) := continuous_id.add continuous_const
  have hA : IsCompact A := hK₀.union ((hK₀.image (hvc a)).union (hK₀.image (hvc (-b))))
  have hAs : A ⊆ returnStrip J := by
    rintro z (hz | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact hKs hz
    all_goals simpa [vertical, returnStrip, Specs.YeChenExp.CReturnDef.returnStrip] using hKs hw
  obtain ⟨s, t, u, v, hKS, hAK⟩ := compact_in_rectangle hJo hJc hA hAs
  let K := returnRectangle s t u v
  have hKK (z : ℂ) (hz : z ∈ K₀) : z ∈ K := interior_subset (hAK (Or.inl hz))
  obtain ⟨r₀, hr₀, hth₀⟩ := hL.exists_thickening_subset_open isOpen_interior hLK
  obtain ⟨r₁, hr₁, hth₁⟩ := hA.exists_thickening_subset_open isOpen_interior hAK
  obtain ⟨_, _, _, hp'⟩ := hasReturn_of_converges hp hK₀ hK₀s
  obtain ⟨_, _, _, hq'⟩ := hasReturn_of_converges hq hK₀ hK₀s
  refine ⟨K, rectangle_compact .., rectangle_convex .., fun _ hz => (hKS hz).2, fun _ hz => (hKS hz).1, ?_, ?_⟩
  · filter_upwards [returnIterates_univalent l f I χ p q a b hf hI hord hcharts hp hq
      1 zero_lt_one s t u v (fun _ hz => (hKS hz).1), hpos] with i ⟨N, hN, hNi⟩ hi j z hz
    exact (hNi _ (by simpa only [one_mul] using
      (Nat.cast_le (α := ℝ)).mpr (annulusTime_lt
        (by simpa [Specs.YeChenExp.CReturnDef.returnTime] using Nat.add_pos_left hi.1 (q i)) j).le)).1.2 z (hN hz)
  · intro ε hε
    let e₀ := min ε r₀
    let e₁ := min ε r₁
    filter_upwards [hpos, hT e₀ (lt_min hε hr₀), hp' e₁ (lt_min hε hr₁),
      hq' e₁ (lt_min hε hr₁)] with i hi ht hp'' hq'' z hz
    obtain ⟨j, v', _, hv, heq⟩ := crossSection_slice_point hi.1 hi.2 ha hb hz
    let Z := annulusSliceCoordinate f (χ i) (R i) (R i) (p i) (q i) a b j y v'
    have hℓ : 0 < annulusSliceHeight (p i) (q i) a b j := annulusSliceHeight_pos ha hb _
    have hv' : (y : ℂ) + (v' : ℂ) * Complex.I ∈ L := by
      change ((y : ℂ) + (v' : ℂ) * Complex.I).re ∈ Icc y y ∧ _
      have he : v' ≤ max a b := hv.2.le.trans (sliceHeight_bounds (p i) (q i) a b j).2
      simpa [L] using And.intro hv.1 he
    have hc₀ : ‖Z - ((y : ℂ) + (v' : ℂ) * Complex.I)‖ < e₀ :=
      (slice_coordinate_error_le hℓ ⟨hv.1, hv.2.le⟩).trans_lt (ht j)
    have hZ₀ : Z ∈ K₀ := interior_subset (hth₀ (Metric.mem_thickening_iff.mpr
      ⟨_, hv', by rw [dist_eq_norm]; exact hc₀.trans_le (min_le_right ..)⟩))
    have hZclose : |Z.re - y| < ε := by
      have hn := Complex.abs_re_le_norm (Z - ((y : ℂ) + (v' : ℂ) * Complex.I))
      have hh := (hn.trans_lt hc₀).trans_le (min_le_left ε r₀)
      simpa using hh
    refine ⟨j, Z, hKK Z hZ₀, heq.symm, hZclose, ?_⟩
    intro t' β ht'
    have hrep (t' : ℕ) (d : ℝ) (W : ℂ) (hr : χ i W = (f^[t']) (χ i Z))
        (hw : ‖W - vertical d Z‖ < e₁) (hvert : vertical d Z ∈ A) :
        ∃ W ∈ K, annulusIterateChart f (χ i) (p i) (q i) j W = (f^[t']) z ∧
          ‖W - Z - (d : ℂ) * Complex.I‖ < ε := by
      have hWK : W ∈ K := interior_subset (hth₁ (Metric.mem_thickening_iff.mpr
        ⟨_, hvert, by rw [dist_eq_norm]; exact hw.trans_le (min_le_right ..)⟩))
      refine ⟨W, hWK, ?_, ?_⟩
      · rw [heq]
        change (f^[annulusTime (p i) (q i) j]) (χ i W) =
          (f^[t']) ((f^[annulusTime (p i) (q i) j]) (χ i Z))
        rw [hr, ← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
      · exact (by simpa [vertical, sub_sub] using hw.trans_le (min_le_left ε r₁))
    rcases ht' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨W, _, hW, hclose⟩ := hp'' Z hZ₀
      exact hrep _ _ W hW hclose (Or.inr (Or.inl ⟨_, hZ₀, rfl⟩))
    · obtain ⟨W, _, hW, hclose⟩ := hq'' Z hZ₀
      exact hrep _ _ W hW hclose (Or.inr (Or.inr ⟨_, hZ₀, rfl⟩))

private theorem annulusNestingOn_congr_sections {H α γ σ : ℝ}
    {Φ Ψ : ℝ → AddCircle H → ℂ} (he : EqOn Φ Ψ (Icc α γ))
    (hn : AnnulusNestingOn Φ id α γ σ) : AnnulusNestingOn Ψ id α γ σ := by
  have hd {y : ℝ} (hy : y ∈ Icc α γ) : annulusInnerDisk Φ y = annulusInnerDisk Ψ y := by
    simp only [annulusInnerDisk, Specs.YeChenExp.CAnnulusDef.annulusInnerDisk,
      Specs.YeChenExp.CAnnulusDef.annulusCrossSection, he hy]
  have hΦ : annulusCylinderMap Φ α γ = annulusCylinderMap Ψ α γ := by
    funext z
    exact congrFun (he z.1.2) z.2
  simp only [AnnulusNestingOn, id_eq] at hn ⊢
  refine ⟨Eq.mp (congrArg Topology.IsEmbedding hΦ) hn.1,
    fun y hy => ?_, fun y hy => ?_, fun s hs t ht hst => ?_⟩
  · obtain ⟨κ, hκ⟩ := hn.2.1 y hy
    exact ⟨κ, fun r => (hκ r).trans (congrFun (he hy) _)⟩
  · simpa only [hd hy] using hn.2.2.1 y hy
  · obtain ⟨h₁, _, h₂⟩ := hn.2.2.2 s hs t ht hst
    have hsub : Icc s t ⊆ Icc α γ := Icc_subset_Icc hs.1 ht.2
    have hs' : IsAnnulusInwardSign s t (annulusInnerDisk Ψ) σ :=
      ⟨h₁.1, fun y hy y' hy' hyy' => by
        rw [← hd (hsub hy), ← hd (hsub hy')]
        exact h₁.2 y hy y' hy' hyy'⟩
    have hr : (fun z : Ioo s t × AddCircle H => Φ z.1.val z.2) =
        (fun z : Ioo s t × AddCircle H => Ψ z.1.val z.2) := by
      funext z
      exact congrFun (he (hsub (Ioo_subset_Icc_self z.1.2))) z.2
    exact ⟨hs', hs', by simpa only [hr, hd hs, hd ht] using h₂⟩

/-- The analytic part of the argument on a single fixed inward section. -/
private theorem rotation_on_section {ι : Type} {l : Filter ι} {f : ℂ → ℂ}
    {H : ι → ℝ} {Φ : (i : ι) → ℝ → AddCircle (H i) → ℂ} {c : ι → ℂ}
    {Ξ : ι → ℤ → ℂ → ℂ} {p q : ι → ℕ} {K : Set ℂ} {x y a b σ : ℝ}
    (hf : Differentiable ℂ f)
    (hopen : ∀ t : ℕ, IsOpenMap (f^[t]))
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hH : ∀ᶠ i in l, 1 ≤ H i)
    (hreg : ∀ᶠ i in l, ∀ j : ℤ, ∀ z ∈ K, DifferentiableAt ℂ (Ξ i j) z)
    (hgeom : ∀ᶠ i in l,
      let A := annulusInnerDisk (Φ i) x
      let D := annulusInnerDisk (Φ i) y
      IsOpen D ∧ Bornology.IsBounded D ∧ frontier D = annulusCrossSection (Φ i) y ∧
        closure D ⊆ A ∧ IsPreconnected Aᶜ ∧ ¬ Bornology.IsBounded Aᶜ)
    (hc : ∀ᶠ i in l, c i ∈ annulusInnerDisk (Φ i) x)
    (hcover : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ z ∈ annulusCrossSection (Φ i) y,
      ∃ j : ℤ, ∃ Z ∈ K, Ξ i j Z = z ∧ |Z.re - y| < ε ∧
        ∀ t : ℕ, ∀ β : ℝ, (t = p i ∧ β = a) ∨ (t = q i ∧ β = -b) →
          ∃ W ∈ K, Ξ i j W = (f^[t]) z ∧ ‖W - Z - (β : ℂ) * Complex.I‖ < ε)
    (hscale : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ j : ℤ, ∀ z ∈ K,
      let A := annulusInnerDisk (Φ i) x
      Ξ i j z ∈ A ∧ Ξ i j z ≠ c i ∧
      ∀ ψ φ : ℂ → ℂ, BiholomorphicPair unitDisk A ψ φ → φ (c i) = 0 →
        ‖(H i : ℂ) * (deriv (φ ∘ Ξ i j) z / (φ ∘ Ξ i j) z) -
          ((-2 * Real.pi * σ : ℝ) : ℂ)‖ < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ t : ℕ, ∀ β : ℝ,
      (t = p i ∧ β = a) ∨ (t = q i ∧ β = -b) →
      let A := annulusInnerDisk (Φ i) x
      let D := annulusInnerDisk (Φ i) y
      (f^[t]) '' closure D ⊆ A ∧
      ∀ ψ φ : ℂ → ℂ, BiholomorphicPair unitDisk A ψ φ → φ (c i) = 0 →
        ∀ z ∈ closure D, H i * ‖φ ((f^[t]) z) - returnRotation (H i) σ β * φ z‖ < ε := by
  intro ε hε
  obtain ⟨d₀, hd₀⟩ := Metric.isBounded_iff.mp hK.isBounded
  let d := max 1 d₀
  let k := -2 * Real.pi * σ
  let B := Real.exp (|k| * d)
  let C := B ^ 2 * d + 2 * |k|
  let η := min (ε / (2 * (C + 1))) (1 / (|k| + 1))
  have hd : 0 ≤ d := zero_le_one.trans (le_max_left ..)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hsmall : |k| * η ≤ 1 := calc
    |k| * η ≤ |k| * (1 / (|k| + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right ..) (abs_nonneg _)
    _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hηC : η * C ≤ ε / 2 := by
    calc
      η * C ≤ (ε / (2 * (C + 1))) * (C + 1) :=
        mul_le_mul (min_le_left ..) (by linarith) hC (by positivity)
      _ = ε / 2 := by field_simp
  filter_upwards [hH, hreg, hgeom, hc, hcover η hη, hscale η hη]
    with i hHi hregi hgeomi hci hcovi hsci t β ht
  obtain ⟨hDo, hDb, hfront, hDA, hAc, hAu⟩ := hgeomi
  have himg : MapsTo (f^[t]) (frontier (annulusInnerDisk (Φ i) y))
      (annulusInnerDisk (Φ i) x) := by
    intro z hz
    obtain ⟨j, Z, hZ, _, _, hret⟩ := hcovi z (hfront ▸ hz)
    obtain ⟨W, hW, heW, _⟩ := hret t β ht
    exact heW ▸ (hsci j W hW).1
  have hFA := image_closure_subset_of_frontier hDo hDb (hf.iterate t).continuous
    (hopen t) hAc hAu himg
  refine ⟨image_subset_iff.mpr hFA, fun ψ φ hφ hφ0 z hz => ?_⟩
  have hpos : 0 < H i := zero_lt_one.trans_le hHi
  have hnorm (j : ℤ) (w : ℂ) (hw : w ∈ K) : (φ ∘ Ξ i j) w ≠ 0 ∧ ‖(φ ∘ Ξ i j) w‖ ≤ 1 := by
    obtain ⟨hW, hn, _⟩ := hsci j w hw
    have hn' : φ (Ξ i j w) ≠ 0 := by
      intro hzero
      have he : φ (Ξ i j w) = φ (c i) := hzero.trans hφ0.symm
      exact hn (hφ.2.2.2.2.2.injOn hW hci he)
    have hm : φ (Ξ i j w) ∈ Metric.ball (0 : ℂ) 1 := hφ.2.2.2.1 hW
    exact ⟨hn', (by simpa only [Metric.mem_ball, dist_zero_right, Function.comp_apply] using hm : ‖(φ ∘ Ξ i j) w‖ < 1).le⟩
  have hbd (w : ℂ) (hw : w ∈ frontier (annulusInnerDisk (Φ i) y)) :
      H i * ‖φ ((f^[t]) w) - returnRotation (H i) σ β * φ w‖ ≤ ε / 2 := by
    obtain ⟨j, Z, hZ, hZeq, _, hret⟩ := hcovi w (hfront ▸ hw)
    obtain ⟨W, hW, hWeq, hWclose⟩ := hret t β ht
    have hdiam (z : ℂ) (hz : z ∈ K) : ‖z - Z‖ ≤ d := by
      rw [← dist_eq_norm]
      exact (hd₀ hz hZ).trans (le_max_right ..)
    have hG (z : ℂ) (hz : z ∈ K) : DifferentiableAt ℂ (φ ∘ Ξ i j) z :=
      (hφ.2.1.2 _ (hsci j z hz).1).comp z (hregi j z hz)
    have hs := segment_rotation_error hHi hd hη.le hsmall hconv hZ hW hdiam hG
      (hnorm j) (fun z hz => ((hsci j z hz).2.2 ψ φ hφ hφ0).le) hWclose.le
    exact (show H i * ‖φ ((f^[t]) w) - returnRotation (H i) σ β * φ w‖ ≤ η * C by
      simpa only [Function.comp_apply, hZeq, hWeq, returnRotation, k, C, B] using hs).trans hηC
  exact (rotation_bound_on_closure hDb hpos (hf.iterate t) hφ hDA hFA hbd z hz).trans_lt
    (by linarith)

/-- Conditional form of Corollary 4.7, using the frozen Green scaling theorem. -/
theorem diskCoordinateRotations_conditional
    (scaling : Specs.YeChenExp.CFlux.sliceGreenScaling_type) :
    diskCoordinateRotations_type := by
  intro ι l f I χ p q a b x h hx
  have ⟨hf, hnon, hI, hne, hord, ha, hb, hpos, hcharts, hp, hq, _⟩ := h
  obtain ⟨R, ρ, hρ, hrect, hcont, hproject⟩ := projectedReturnData h
  let χ' := fun i => χ i ∘ ρ i
  obtain ⟨U, V, σ, c, hσ, hnest', hcenter', hscale'⟩ := scaling hproject hx
  let H := fun i => returnHeight (p i) (q i) a b
  let Ξ := fun i => annulusIterateChart f (χ i) (p i) (q i)
  let Φ := fun i => annulusPhi f (χ i) (R i) (R i) (p i) (q i) a b
  let Φ' := fun i => annulusPhi f (χ' i) (U i) (V i) (p i) (q i) a b
  let D := fun i => annulusInnerDisk (Φ i)
  have hT {α γ : ℝ} (hJ : IsAnnulusInterval I α γ) :=
    eventual_rect_transitions h hJ hrect (hcont.mono fun _ hi => hi.2)
  have hagree (α γ : ℝ) (hJ : IsAnnulusInterval I α γ) :
      ∀ᶠ i in l.toFilter, EqOn (Φ' i) (Φ i) (Icc α γ) := by
    filter_upwards [hpos, hcont, hnest' α γ hJ, hT hJ 1 zero_lt_one]
      with i hi hci hn ht
    exact projected_annulus_agrees hi.1 hi.2 ha hb (hρ i).1 (hρ i).2.1
      (hρ i).2.2.1 (hρ i).2.2.2 hci.2 hf.continuous hci.1 hn.1.continuous
      (fun y hy j => ⟨(ht y hy j).1, (ht y hy j).2.1, (ht y hy j).2.2.1⟩)
  have hDisk (y : ℝ) (hy : y ∈ I) :
      ∀ᶠ i in l.toFilter, annulusInnerDisk (Φ' i) y = D i y := by
    filter_upwards [hagree y y ⟨le_rfl, by simpa using hy⟩] with i hi
    unfold D
    exact congrArg (fun g => {z ∈ (range g)ᶜ |
      Bornology.IsBounded (connectedComponentIn (range g)ᶜ z)}) (hi ⟨le_rfl, le_rfl⟩)
  have hnest (α γ : ℝ) (hJ : IsAnnulusInterval I α γ) :
      ∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id α γ σ := by
    filter_upwards [hagree α γ hJ, hnest' α γ hJ] with i hi hn
    exact annulusNestingOn_congr_sections hi hn
  have hcenter (y : ℝ) (hy : y ∈ I) (hy' : 0 ≤ σ * (y - x)) :
      ∀ᶠ i in l.toFilter, c i ∈ D i y ∧ (f^[p i]) (c i) = c i ∧
        (f^[returnGCD (p i) (q i)]) (c i) = c i ∧
        ∀ z ∈ D i y, (f^[p i]) z = z → z = c i := by
    filter_upwards [hDisk y hy, hcenter' y hy hy'] with i hd hc
    refine ⟨hd ▸ (show c i ∈ annulusInnerDisk (Φ' i) y from hc.1), hc.2.1, hc.2.2.1,
      fun z hz he => hc.2.2.2 z (show z ∈ annulusInnerDisk (Φ' i) y from hd.symm ▸ hz) he⟩
  refine ⟨R, R, σ, c, hσ, hnest, hcenter, ?_⟩
  intro hray
  have hcenterx := hcenter x hx (by simp)
  have hH : ∀ᶠ i in l.toFilter, 1 ≤ H i :=
    tendsto_atTop.mp (returnHeight_tendsto l p q a b ha hb
      (returnSliceCount_tendsto l f I χ p q a b hI hne hord ha hb hpos hcharts hp hq)) 1
  have hfo : IsOpenMap f := by
    rcases (show AnalyticOnNhd ℂ f univ from fun z _ => hf.analyticAt z).is_constant_or_isOpenMap
      with ⟨w, hw⟩ | hfo
    · obtain ⟨z, v, hne⟩ := hnon
      exact (hne ((hw z).trans (hw v).symm)).elim
    · exact hfo
  have hfo' (u : ℕ) : IsOpenMap (f^[u]) := by
    induction u with
    | zero =>
      rw [Function.iterate_zero]
      exact fun V hV => by simpa using hV
    | succ u hu => simpa only [Function.iterate_succ] using hu.comp hfo
  have hscale (K : Set ℂ) (hK : IsCompact K) (hKi : K ⊆ inwardHalfPlane x σ)
      (hKs : K ⊆ returnStrip I) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in l.toFilter, ∀ j : ℤ, ∀ z ∈ K,
        Ξ i j z ∈ D i x ∧ Ξ i j z ≠ c i ∧
        |H i * Specs.YeChenExp.Green.planeGreen (D i x) (c i) (Ξ i j z) -
          2 * Real.pi * inwardDistance x σ z| < ε ∧
        ∀ ψ φ : ℂ → ℂ, BiholomorphicPair unitDisk (D i x) ψ φ → φ (c i) = 0 →
          ‖(H i : ℂ) * (deriv (φ ∘ Ξ i j) z / (φ ∘ Ξ i j) z) -
            ((-2 * Real.pi * σ : ℝ) : ℂ)‖ < ε := by
    filter_upwards [hDisk x hx, hrect K hK hKs, hscale' hray K hK hKi ε hε]
      with i hd hKi' hs j z hz
    let Ξ' := annulusIterateChart f (χ' i) (p i) (q i) j
    have he : Ξ' =ᶠ[𝓝 z] Ξ i j := by
      filter_upwards [isOpen_interior.eventually_mem (hKi' hz)] with w hw
      change (f^[annulusTime (p i) (q i) j]) (χ i (ρ i w)) = _
      rw [(hρ i).2.2.1 (interior_subset hw)]
      rfl
    have hez := he.eq_of_nhds
    obtain ⟨hzA, hzne, hval, _, hder⟩ := hs j z hz
    change Ξ' z ∈ annulusInnerDisk (Φ' i) x at hzA
    change Ξ' z ≠ c i at hzne
    change ‖H i * Specs.YeChenExp.Green.planeGreen (annulusInnerDisk (Φ' i) x) (c i)
      (Ξ' z) - 2 * Real.pi * inwardDistance x σ z‖ < ε at hval
    rw [hd, hez] at hzA hval
    rw [hez] at hzne
    refine ⟨hzA, hzne, by simpa only [Real.norm_eq_abs] using hval, fun ψ φ hp' hz' => ?_⟩
    have hdc : φ ∘ Ξ' =ᶠ[𝓝 z] φ ∘ Ξ i j := he.fun_comp φ
    have res := hder ψ φ (Eq.mp (congrArg (fun A => BiholomorphicPair unitDisk A ψ φ)
      hd.symm) hp') hz'
    change ‖(H i : ℂ) * (deriv (φ ∘ Ξ') z / (φ ∘ Ξ') z) -
      ((-2 * Real.pi * σ : ℝ) : ℂ)‖ < ε at res
    rwa [hdc.deriv_eq, hdc.eq_of_nhds] at res
  have hall (y : ℝ) (hy : y ∈ I) (hy' : 0 < σ * (y - x)) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in l.toFilter, 0 < H i ∧ SectionHeightBounds (Φ i) x y σ (c i) ε ∧
        ∀ t : ℕ, ∀ β : ℝ, (t = p i ∧ β = a) ∨ (t = q i ∧ β = -b) →
          (f^[t]) '' closure (D i y) ⊆ D i x ∧
          ∀ ψ φ : ℂ → ℂ, BiholomorphicPair unitDisk (D i x) ψ φ → φ (c i) = 0 →
            ∀ z ∈ closure (D i y),
              H i * ‖φ ((f^[t]) z) - returnRotation (H i) σ β * φ z‖ < ε := by
    let α := min x y
    let γ := max x y
    have hx' : x ∈ Icc α γ := ⟨min_le_left .., le_max_left ..⟩
    have hyc : y ∈ Icc α γ := ⟨min_le_right .., le_max_right ..⟩
    have hJ : IsAnnulusInterval I α γ :=
      ⟨hx'.1.trans hx'.2, hord.out (min_rec' (· ∈ I) hx hy) (max_rec' (· ∈ I) hx hy)⟩
    have ht (δ : ℝ) (hδ : 0 < δ) := (hT hJ δ hδ).mono (fun _ hi j => (hi y hyc j).2.2.2)
    obtain ⟨K, hK, hKc, hKi, hKs, hreg, hcov⟩ := compact_inward_return_charts h hy hy' ht
    have hgeometry : ∀ᶠ i in l.toFilter,
        IsRiemannComponent (D i x) (c i) ∧ connectedComponentIn (D i x) (c i) = D i x ∧
        Bornology.IsBounded (D i x) ∧ IsOpen (D i y) ∧ Bornology.IsBounded (D i y) ∧
        frontier (D i y) = annulusCrossSection (Φ i) y ∧ closure (D i y) ⊆ D i x ∧
        IsPreconnected (D i x)ᶜ ∧ ¬ Bornology.IsBounded (D i x)ᶜ := by
      filter_upwards [hnest α γ hJ, hH, hcenterx] with i hn hhi hci
      have hHi : 0 < H i := zero_lt_one.trans_le hhi
      obtain ⟨κx, hkx⟩ := hn.2.1 _ hx'
      obtain ⟨κy, hky⟩ := hn.2.1 _ hyc
      obtain ⟨hr, hcomp, hb, hAc, hAu⟩ := section_domain hHi hkx hci.1
      obtain ⟨htrace, _, hside⟩ := section_sides hHi hky
      have hin := (hn.2.2.2 α ⟨le_rfl, hJ.1⟩ γ ⟨hJ.1, le_rfl⟩ hJ.1).1.2 x hx' y hyc hy'
      exact ⟨hr, hcomp, hb, hside.open_inside, hside.bounded_inside,
        hside.frontier_inside.trans htrace, hin, hAc, hAu⟩
    have hbc := green_height_on_section (K := K) (Φ := Φ) (c := c) (Ξ := Ξ) hσ
      (fun e he => (hcov e he).mono fun _ hi z hz => by
        obtain ⟨j, Z, hZ, heq, hcl, _⟩ := hi z hz
        exact ⟨j, Z, hZ, heq, hcl⟩)
      (fun e he => (hscale K hK hKi hKs e he).mono fun _ hi j z hz => (hi j z hz).2.2.1)
    have hrot := rotation_on_section (H := H) (Φ := Φ) (c := c) (Ξ := Ξ)
      (p := p) (q := q) (a := a) (b := b) (x := x) (y := y) (σ := σ) hf hfo'
      hK hKc hH hreg
      (hgeometry.mono fun _ ⟨_, _, _, h₁, h₂, h₃, h₄, h₅, h₆⟩ =>
        ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩) (hcenterx.mono fun _ hi => hi.1) hcov
      (fun e he => (hscale K hK hKi hKs e he).mono fun i hi j z hz =>
        ⟨(hi j z hz).1, (hi j z hz).2.1, (hi j z hz).2.2.2⟩) ε hε
    filter_upwards [hH, hgeometry, hcenter y hy hy'.le, hbc ε hε, hrot]
      with i hhi ⟨hr, hcomp, hb, ho, hDb, hfront, hDA, _, _⟩ hci hbci hroti
    have hHi : 0 < H i := zero_lt_one.trans_le hhi
    exact ⟨hHi, sectionHeightBounds_of_boundary hHi hε hy' hr hcomp hb hDb ho hci.1 hDA
      hfront (fun z hz => (hbci z hz).le), hroti⟩
  refine ⟨hall, ?_⟩
  intro z hz
  exact depth_tendsto_atTop_iff hσ hray hz
    (fun y hy hy' ε hε => (hall y hy hy' ε hε).mono fun _ hi => hi.2.1)

end YeChenExp

theorem _root_.«YeChenExp».«diskCoordinateRotations» : _root_.«Specs».«YeChenExp».«CRotation».«diskCoordinateRotations_type» :=
  @_root_.«YeChenExp».«diskCoordinateRotations_conditional» (@_root_.«YeChenExp».«sliceGreenScaling»)
