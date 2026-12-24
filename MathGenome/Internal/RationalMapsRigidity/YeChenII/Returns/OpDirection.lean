import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.OpDirection
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.LatIndependent
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Order.OrderClosed

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.LatIndependent
open Filter Function Set
open scoped Topology

noncomputable section

namespace YeChenII
namespace OpDirection

open DiskSpec (S disk PlaneSphereUnivalentOn)
open RatdefsSpec (Rat ratIterate)

private lemma norm_le_re_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc
    ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ _ := by simpa [norm_mul, Real.norm_eq_abs] using
      norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)

-- Floor rounding is sufficient for the horizontal corrections.
private def corrections (d : ℂ) (t : ℝ) (j : ℕ) : ℕ :=
  ⌊(j : ℝ) * |d.re| / |t|⌋₊

private lemma corrections_mono (d : ℂ) (t : ℝ) : Monotone (corrections d t) := by
  intro a b h
  apply Nat.floor_mono
  gcongr

private lemma corrections_bounds (d : ℂ) {t : ℝ} (ht : t ≠ 0) (j : ℕ) :
    (corrections d t j : ℝ) * |t| ≤ (j : ℝ) * |d.re| ∧
    (j : ℝ) * |d.re| < ((corrections d t j : ℝ) + 1) * |t| := by
  have hp := abs_pos.mpr ht
  exact ⟨(le_div_iff₀ hp).mp (Nat.floor_le (by positivity)),
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)⟩

private def offset (d : ℂ) (t : ℝ) (j k : ℕ) : ℂ :=
  j • d + k • (t : ℂ)

private lemma offset_im (d : ℂ) (t : ℝ) (j k : ℕ) :
    (offset d t j k).im = (j : ℝ) * d.im := by
  simp [offset, nsmul_eq_mul, Complex.mul_im]

private lemma offset_bound {d : ℂ} {t L : ℝ} (ht : t ≠ 0) (hs : t * d.re ≤ 0)
    (hdL : ‖d‖ ≤ L) (htL : |t| ≤ L) {j k : ℕ}
    (hm : (j : ℝ) * |d.im| ≤ L) (hk : corrections d t j ≤ k)
    (hk' : k ≤ corrections d t (j + 1)) : ‖offset d t j k‖ ≤ 2 * L := by
  have hlo := (corrections_bounds d ht j).2
  have hhi := (corrections_bounds d ht (j + 1)).1
  have h₁ : (corrections d t j : ℝ) * |t| ≤ (k : ℝ) * |t| :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (abs_nonneg _)
  have h₂ : (k : ℝ) * |t| ≤ (corrections d t (j + 1) : ℝ) * |t| :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk') (abs_nonneg _)
  have hab : abs ((j : ℝ) * |d.re| - (k : ℝ) * |t|) ≤ L := by
    rw [abs_le]
    push_cast at hhi
    have := (Complex.abs_re_le_norm d).trans hdL
    constructor <;> linarith
  have heq : |(offset d t j k).re| = abs ((j : ℝ) * |d.re| - (k : ℝ) * |t|) := by
    simp only [offset, Complex.add_re, nsmul_eq_mul, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, zero_mul, sub_zero]
    rcases lt_or_gt_of_ne ht with ht' | ht'
    · have h := nonneg_of_mul_nonpos_right hs ht'
      rw [abs_of_neg ht', abs_of_nonneg h]
      congr 1
      ring
    · have h := nonpos_of_mul_nonpos_right hs ht'
      rw [abs_of_pos ht', abs_of_nonpos h, ← abs_neg ((j : ℝ) * d.re + (k : ℝ) * t)]
      congr 1
      ring
  apply (norm_le_re_im _).trans
  rw [heq, offset_im, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ j from Nat.cast_nonneg j)]
  linarith

private lemma corrected_offset_bound {d : ℂ} {t L : ℝ} (ht : t ≠ 0)
    (hs : t * d.re ≤ 0) (hdL : ‖d‖ ≤ L) (htL : |t| ≤ L) {j : ℕ}
    (hm : (j : ℝ) * |d.im| ≤ L) : ‖offset d t j (corrections d t j)‖ ≤ 2 * L :=
  offset_bound ht hs hdL htL hm le_rfl (corrections_mono d t (Nat.le_succ _))

private def risingCount (L : ℝ) (d : ℂ) : ℕ := max 1 ⌊L / |d.im|⌋₊

private lemma risingCount_bounds {L : ℝ} {d : ℂ} (hi : d.im ≠ 0) (hL : ‖d‖ ≤ L) :
    L / 2 ≤ (risingCount L d : ℝ) * |d.im| ∧
    (risingCount L d : ℝ) * |d.im| ≤ L := by
  have hp := abs_pos.mpr hi
  have ha := (Complex.abs_im_le_norm d).trans hL
  have hx : 1 ≤ L / |d.im| := (le_div_iff₀ hp).2 (by simpa using ha)
  have he : risingCount L d = ⌊L / |d.im|⌋₊ :=
    max_eq_right ((Nat.one_le_floor_iff _).2 hx)
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le (zero_le_one.trans hx) :
    (⌊L / |d.im|⌋₊ : ℝ) ≤ L / |d.im|)
  have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (L / |d.im|))
  have h₃ : (1 : ℝ) ≤ ⌊L / |d.im|⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).2 hx
  rw [he]
  constructor
  · nlinarith
  · exact h₁

private def horizontalCount (L t : ℝ) : ℕ := max 1 ⌈L / |t|⌉₊

private lemma horizontalCount_bounds {L t : ℝ} (ht : t ≠ 0) (hL : |t| ≤ L) :
    L ≤ (horizontalCount L t : ℝ) * |t| ∧
    (horizontalCount L t : ℝ) * |t| ≤ 2 * L := by
  have hp := abs_pos.mpr ht
  have hx : 1 ≤ L / |t| := (le_div_iff₀ hp).2 (by simpa using hL)
  have he : horizontalCount L t = ⌈L / |t|⌉₊ :=
    max_eq_right (Nat.one_le_ceil_iff.2 (zero_lt_one.trans_le hx))
  rw [he]
  have h₁ := (div_le_iff₀ hp).mp (Nat.le_ceil (L / |t|))
  have hceil : (⌈L / |t|⌉₊ : ℝ) ≤ L / |t| + 1 :=
    (show (⌈L / |t|⌉₊ : ℝ) ≤ (⌊L / |t|⌋₊ : ℝ) + 1 by
      exact_mod_cast Nat.ceil_le_floor_add_one (L / |t|)).trans
      (add_le_add (Nat.floor_le (zero_le_one.trans hx)) le_rfl)
  have h₂ : (⌈L / |t|⌉₊ : ℝ) * |t| ≤ (L / |t| + 1) * |t| :=
    mul_le_mul_of_nonneg_right hceil hp.le
  rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h₂
  exact ⟨h₁, by linarith⟩

private lemma error_add {w w' y s : ℂ} {a b : ℝ}
    (h : ‖w - y‖ ≤ a) (h' : ‖w' - (w + s)‖ ≤ b) :
    ‖w' - (y + s)‖ ≤ a + b := by
  calc
    ‖w' - (y + s)‖ = ‖(w - y) + (w' - (w + s))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h h')

private lemma input_in_disk {x w v c : ℂ} {L E r : ℝ}
    (h : ‖w - (x + v)‖ ≤ E) (hv : ‖v‖ ≤ 3 * L)
    (hr : ‖x - c‖ + 3 * L + E < r) : w ∈ disk c r := by
  change dist w c < r
  rw [dist_eq_norm]
  calc
    ‖w - c‖ = ‖(x - c) + v + (w - (x + v))‖ := by congr 1; ring
    _ ≤ ‖x - c‖ + 3 * L + E := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le (x - c) v).trans (add_le_add_right hv _)) h)
    _ < r := hr

private lemma repeat_step {X : Type*} (f : X → X) (P : ℂ → X) (V : ℂ → ℂ)
    (q : ℕ) (c s x y w : ℂ) (r a b B : ℝ) (N : ℕ)
    (ha : 0 ≤ a) (hr : ‖x - c‖ + B + (b + (N : ℝ) * a) < r)
    (h₀ : ‖w - (x + y)‖ ≤ b) (hpath : ∀ k ≤ N, ‖y + k • s‖ ≤ B)
    (hV : ∀ z ∈ disk c r, (f^[q]) (P z) = P (V z) ∧ ‖V z - (z + s)‖ ≤ a) :
    ∃ v, (f^[N * q]) (P w) = P v ∧ ‖v - (x + (y + N • s))‖ ≤ b + (N : ℝ) * a := by
  have hprefix : ∀ k ≤ N, ∃ v, (f^[k * q]) (P w) = P v ∧
      ‖v - (x + (y + k • s))‖ ≤ b + (k : ℝ) * a := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨w, by simp, by simpa using h₀⟩
    | succ k ih =>
      intro hk
      have hk' := (Nat.le_succ k).trans hk
      obtain ⟨v, hev, hdv⟩ := ih hk'
      have hdv' : ‖v - (x + (y + k • s))‖ ≤ b + (N : ℝ) * a := by
        have hc : (k : ℝ) ≤ N := by exact_mod_cast hk'
        exact hdv.trans (add_le_add_right (mul_le_mul_of_nonneg_right hc ha) _)
      have hmem : v ∈ disk c r := by
        change dist v c < r
        rw [dist_eq_norm]
        calc
          ‖v - c‖ = ‖(x - c) + (y + k • s) + (v - (x + (y + k • s)))‖ := by
            congr 1
            ring
          _ ≤ ‖x - c‖ + B + (b + (N : ℝ) * a) :=
            (norm_add_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add_right (hpath k hk') _)) hdv')
          _ < r := hr
      obtain ⟨he, herr⟩ := hV v hmem
      refine ⟨V v, ?_, ?_⟩
      · rw [Nat.succ_mul, Nat.add_comm (k * q), iterate_add_apply, hev, he]
      · rw [succ_nsmul, ← add_assoc y, ← add_assoc x]
        convert error_add hdv herr using 1
        push_cast
        ring
  exact hprefix N le_rfl


-- At stage j, perform the horizontal corrections for j + 1 before taking the
-- next oblique step. The estimate for the intermediate offsets uses both counts.
private lemma mixed_steps {X : Type*} (f : X → X) (P : ℂ → X) (U V : ℂ → ℂ)
    (p q : ℕ) (c x d : ℂ) (t L r ε : ℝ) (m : ℕ)
    (ht : t ≠ 0) (hs : t * d.re ≤ 0) (hdL : ‖d‖ ≤ L) (htL : |t| ≤ L)
    (hm : (m : ℝ) * |d.im| ≤ L) (he : 0 ≤ ε)
    (hr : ‖x - c‖ + 3 * L + ε * ((m : ℝ) * ‖d‖ + corrections d t m * |t|) < r)
    (hU : ∀ z ∈ disk c r, (f^[p]) (P z) = P (U z) ∧ ‖U z - (z + d)‖ ≤ ε * ‖d‖)
    (hV : ∀ z ∈ disk c r, (f^[q]) (P z) = P (V z) ∧ ‖V z - (z + (t : ℂ))‖ ≤ ε * |t|) :
    ∃ w, (f^[m * p + corrections d t m * q]) (P x) = P w ∧
      ‖w - (x + offset d t m (corrections d t m))‖ ≤
        ε * ((m : ℝ) * ‖d‖ + corrections d t m * |t|) := by
  let N := corrections d t
  let E := fun j : ℕ => ε * ((j : ℝ) * ‖d‖ + (N j : ℝ) * |t|)
  have hL : 0 ≤ L := (norm_nonneg d).trans hdL
  have hmono : Monotone E := by
    intro i j hij
    dsimp [E]
    gcongr
    exact corrections_mono d t hij
  have hbound : ∀ j ≤ m, (j : ℝ) * |d.im| ≤ L := by
    intro j hj
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (abs_nonneg _)).trans hm
  suffices h : ∀ j ≤ m, ∃ w, (f^[j * p + N j * q]) (P x) = P w ∧
      ‖w - (x + offset d t j (N j))‖ ≤ E j by exact h m le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨x, ?_, ?_⟩
    · simp [N, corrections]
    · simp [E, N, corrections, offset]
  | succ j ih =>
    intro hj
    obtain ⟨w, hw, hwE⟩ := ih ((Nat.le_succ j).trans hj)
    let k := N (j + 1) - N j
    have hk : N j + k = N (j + 1) :=
      Nat.add_sub_of_le (corrections_mono d t (Nat.le_succ j))
    have hcost : E j + (k : ℝ) * (ε * |t|) + ε * ‖d‖ = E (j + 1) := by
      have hkc : (N j : ℝ) + (k : ℝ) = (N (j + 1) : ℝ) := by exact_mod_cast hk
      simp only [E, Nat.cast_add, Nat.cast_one]
      rw [← hkc]
      ring
    have hcostle : E j + (k : ℝ) * (ε * |t|) ≤ E m := by
      have h := hmono hj
      have hp : 0 ≤ ε * ‖d‖ := by positivity
      linarith
    have hr' : ‖x - c‖ + 2 * L + (E j + (k : ℝ) * (ε * |t|)) < r := by
      change ‖x - c‖ + 3 * L + E m < r at hr
      linarith
    have hoff (i : ℕ) : offset d t j (N j) + i • (t : ℂ) = offset d t j (N j + i) := by
      simp only [offset, add_nsmul, add_assoc]
    obtain ⟨v, hv, hvE⟩ := repeat_step f P V q c (t : ℂ) x (offset d t j (N j)) w
      r (ε * |t|) (E j) (2 * L) k (by positivity) hr' hwE
      (fun i hi => by
        rw [hoff]
        apply offset_bound ht hs hdL htL (hbound j ((Nat.le_succ j).trans hj))
        · exact Nat.le_add_right _ _
        · change N j + i ≤ N (j + 1)
          rw [← hk]
          exact Nat.add_le_add_left hi _) hV
    rw [hoff, hk] at hvE
    have hv_mem : v ∈ disk c r := by
      apply input_in_disk (L := L) (hvE.trans hcostle)
      · exact (offset_bound ht hs hdL htL (hbound j ((Nat.le_succ j).trans hj))
          (corrections_mono d t (Nat.le_succ j)) le_rfl).trans (by linarith)
      · exact hr
    obtain ⟨hUv, hUvE⟩ := hU v hv_mem
    refine ⟨U v, ?_, ?_⟩
    · have htime : (j + 1) * p + N (j + 1) * q = p + (k * q + (j * p + N j * q)) := by
        rw [← hk, Nat.add_mul, Nat.add_mul, one_mul]
        ac_rfl
      rw [htime, iterate_add_apply, iterate_add_apply, hw, hv, hUv]
    · rw [← hcost]
      convert error_add hvE hUvE using 2
      simp only [offset, add_nsmul, one_nsmul]
      abel

private lemma mixed_length {d : ℂ} {t L : ℝ} (ht : t ≠ 0) (hi : d.im ≠ 0)
    (hdL : ‖d‖ ≤ L) :
    ((risingCount L d : ℝ) * ‖d‖ + (corrections d t (risingCount L d) : ℝ) * |t|) ≤
      2 * L / (|(d.im)| / ‖d‖) := by
  have hd : 0 < ‖d‖ := (abs_pos.mpr hi).trans_le (Complex.abs_im_le_norm d)
  have hm := (risingCount_bounds hi hdL).2
  have hc := (corrections_bounds d ht (risingCount L d)).1
  have hb : (risingCount L d : ℝ) * |d.re| ≤ (risingCount L d : ℝ) * ‖d‖ := by
    gcongr
    exact Complex.abs_re_le_norm d
  rw [div_div_eq_mul_div, le_div_iff₀ (abs_pos.mpr hi)]
  calc
    _ ≤ (2 * ((risingCount L d : ℝ) * ‖d‖)) * |d.im| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = ((risingCount L d : ℝ) * |d.im|) * (2 * ‖d‖) := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2 * ‖d‖) using 1
      ring


open LimitSpec (freeFilter chartInverse chartInverseDomain compDomain TendstoLocallyUniformlyOn)
open RtTranslationsSpec (TranslationDirectionsIndependent)

private lemma affine_disk {c z : ℂ} {a r : ℝ} (ha : 0 < a) :
    c + (a : ℂ) * z ∈ disk c r ↔ z ∈ disk 0 (r / a) := by
  change dist (c + (a : ℂ) * z) c < r ↔ dist z 0 < r / a
  simp only [dist_eq_norm, sub_zero, add_sub_cancel_left,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  rw [lt_div_iff₀ ha, mul_comm]

private lemma affine_chart {P : ℂ → S} {c : ℂ} {r a : ℝ} (ha : 0 < a)
    (hP : PlaneSphereUnivalentOn (disk c r) P) :
    PlaneSphereUnivalentOn (disk 0 (r / a)) (fun z => P (c + (a : ℂ) * z)) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hfun : Differentiable ℂ (fun z : ℂ => c + (a : ℂ) * z) :=
    (differentiable_const c).add (differentiable_id.const_mul (a : ℂ))
  have maps : MapsTo (fun z : ℂ => c + (a : ℂ) * z) (disk 0 (r / a)) (disk c r) :=
    fun _ hz => (affine_disk ha).2 hz
  refine ⟨⟨Metric.isOpen_ball, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨hcont, co, hco, W, hzW, hW⟩ := hP.1.2 _ (maps hz)
    refine ⟨(show ContinuousAt (P ∘ fun z : ℂ => c + (a : ℂ) * z) z from
      ContinuousAt.comp (f := fun z : ℂ => c + (a : ℂ) * z) (g := P)
        hcont hfun.continuous.continuousAt), co, hco,
      (fun z : ℂ => c + (a : ℂ) * z) ⁻¹' W, hzW, ?_⟩
    refine ⟨hW.1.preimage hfun.continuous, ?_⟩
    intro u hu
    change DifferentiableAt ℂ ((fun b => D12Complex.sphereCoordinate co (P b)) ∘
      fun z : ℂ => c + (a : ℂ) * z) u
    exact (hW.2 _ hu).comp u (hfun u)
  · intro z hz w hw he
    have he' := hP.2 (maps hz) (maps hw) he
    exact mul_left_cancel₀ ha' (add_left_cancel he')

private lemma rescale_witness {P : ℂ → S} {f : S → S} {j : ℕ} {c z w v : ℂ}
    {r L E : ℝ} (hL : 0 < L)
    (hw : w ∈ disk c r)
    (hiter : (f^[j]) (P (c + (L : ℂ) * z)) = P w)
    (herror : ‖w - ((c + (L : ℂ) * z) + v)‖ ≤ L * E) :
    ∃ y ∈ disk 0 (r / L), (f^[j]) (P (c + (L : ℂ) * z)) = P (c + (L : ℂ) * y) ∧
      dist y (z + v / (L : ℂ)) ≤ E := by
  let y := (w - c) / (L : ℂ)
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hy : c + (L : ℂ) * y = w := by
    dsimp [y]
    field_simp
    ring
  refine ⟨y, (affine_disk hL).1 (hy.symm ▸ hw), hy.symm ▸ hiter, ?_⟩
  rw [dist_eq_norm, ← mul_le_mul_iff_right₀ hL]
  have he : (L : ℂ) * (y - (z + v / (L : ℂ))) = w - ((c + (L : ℂ) * z) + v) := by
    dsimp [y]
    field_simp
    ring
  rw [← he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le] at herror
  exact herror

private lemma conjugate_limit {f : S → S} {F : Filter ℕ} {R E : ℕ → ℝ}
    {Y : ℕ → ℂ → S} {p : ℕ → ℕ} {v : ℕ → ℂ} {A : ℂ}
    (hY : ∀ n, PlaneSphereUnivalentOn (disk 0 (R n)) (Y n))
    (hE : Tendsto E F (𝓝 0)) (hv : Tendsto v F (𝓝 A))
    (hstep : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in F, ∀ z ∈ K,
      z ∈ disk 0 (R n) ∧ ∃ y ∈ disk 0 (R n),
        (f^[p n]) (Y n z) = Y n y ∧ dist y (z + v n) ≤ E n) :
    TendstoLocallyUniformlyOn F dist
      (fun n => compDomain (disk 0 (R n)) ((f^[p n]) ∘ Y n)
        (chartInverseDomain (disk 0 (R n)) (Y n)))
      (fun n => chartInverse (disk 0 (R n)) (Y n) ∘ (f^[p n]) ∘ Y n)
      univ (fun z => z + A) := by
  constructor
  · intro K hK _
    filter_upwards [hstep K hK] with n hn
    intro z hz
    obtain ⟨hz', y, hy, heq, _⟩ := hn z hz
    exact ⟨hz', y, hy, heq.symm⟩
  · intro K hK _ δ hδ
    filter_upwards [hstep K hK, hE.eventually (gt_mem_nhds (half_pos hδ)),
      (Metric.tendsto_nhds.mp hv) (δ / 2) (half_pos hδ)] with n hn hnE hnV z hz
    obtain ⟨_, y, hy, heq, he⟩ := hn z hz
    change dist (chartInverse (disk 0 (R n)) (Y n) ((f^[p n]) (Y n z))) (z + A) < δ
    rw [heq, show chartInverse (disk 0 (R n)) (Y n) (Y n y) = y from
      (hY n).2.leftInvOn_invFunOn hy]
    apply (dist_triangle y (z + v n) (z + A)).trans_lt
    rw [dist_add_left]
    linarith

private lemma transverse_independent {A B : ℂ} (hA : A.im ≠ 0)
    (hB : B.im = 0) (hBr : B.re ≠ 0) : TranslationDirectionsIndependent A B := by
  apply LinearIndependent.pair_iff.mpr
  intro a b h
  have hi : a * A.im + b * B.im = 0 := by
    simpa [Complex.real_smul, Complex.mul_im] using congrArg Complex.im h
  have hr : a * A.re + b * B.re = 0 := by
    simpa [Complex.real_smul, Complex.mul_re] using congrArg Complex.re h
  rw [hB, mul_zero, add_zero] at hi
  have ha := (mul_eq_zero.mp hi).resolve_right hA
  rw [ha, zero_mul, zero_add] at hr
  exact ⟨ha, (mul_eq_zero.mp hr).resolve_right hBr⟩


open LimitSpec (FreeUltrafilter ScaleIsBigO)
open RtTranslationsSpec (TwoTranslationLimits)

private lemma ratio_limit (F : FreeUltrafilter) {e angle : ℕ → ℝ}
    (he : ∀ n, 0 < e n) (hangle : ∀ n, 0 ≤ angle n)
    (h : ¬ ScaleIsBigO (freeFilter F) angle e) :
    Tendsto (fun n => e n / angle n) (freeFilter F) (𝓝 0) ∧
      ∀ᶠ n in freeFilter F, 0 < angle n := by
  have bad (C : ℝ) : ∀ᶠ n in freeFilter F, C * e n < angle n := by
    have hbad : ∀ᶠ n in freeFilter F, ¬ angle n ≤ C * e n := by
      apply (Ultrafilter.eventually_not (f := F.val)).2
      intro hC
      apply h
      refine ⟨Eventually.of_forall he, Asymptotics.IsBigO.of_bound C ?_⟩
      filter_upwards [hC] with n hn
      simpa [Real.norm_of_nonneg (he n).le, Real.norm_of_nonneg (hangle n)] using hn
    exact hbad.mono fun _ hn => lt_of_not_ge hn
  have hpos : ∀ᶠ n in freeFilter F, 0 < angle n := by simpa using bad 0
  refine ⟨Metric.tendsto_nhds.2 ?_, hpos⟩
  intro δ hδ
  filter_upwards [bad (1 / δ), hpos] with n hn hp
  rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (he n).le (hangle n)),
    div_lt_iff₀ hp]
  have hb : e n / δ < angle n := by simpa [div_eq_mul_inv, mul_comm] using hn
  linarith [(div_lt_iff₀ hδ).mp hb]

end OpDirection

open OpDirection
open LimitSpec (freeFilter)
open RtTranslationsSpec (TwoTranslationLimits)
open DiskSpec (disk PlaneSphereUnivalentOn)

/-- The angle estimate of Lemma 11.3, conditional on Proposition 9.1. -/
theorem oppositeStepDirection_conditional :
    LatIndependentSpec.limitingTranslationsDependent_type →
      OpDirectionSpec.oppositeStepDirection_type := by
  intro hind deg hd f μ F r P c p q U V d t e ν
  dsimp only
  intro hfield hr hdata he hLzero hsteps hν hcoeff
  by_contra hfail
  let l := freeFilter F
  let : l.NeBot := F.val.neBot
  let L := fun n => max ‖d n‖ |t n|
  let angle := fun n => |(d n).im| / ‖d n‖
  have hdL (n : ℕ) : ‖d n‖ ≤ L n := le_max_left _ _
  have htL (n : ℕ) : |t n| ≤ L n := le_max_right _ _
  have hL (n : ℕ) : 0 < L n := (norm_pos_iff.mpr (hdata n).2.2.2.1).trans_le (hdL n)
  have ht (n : ℕ) : t n ≠ 0 := (hdata n).2.2.2.2.1
  have hep (n : ℕ) : 0 < e n := (hdata n).2.2.2.2.2.1
  have hs (n : ℕ) : t n * (d n).re ≤ 0 := (hdata n).2.2.2.2.2.2
  have hangle0 (n : ℕ) : 0 ≤ angle n := div_nonneg (abs_nonneg _) (norm_nonneg _)
  obtain ⟨hratio, hangle⟩ := ratio_limit F hep hangle0 hfail
  have him : ∀ᶠ n in l, (d n).im ≠ 0 := by
    filter_upwards [hangle] with n hn hz
    change 0 < angle n at hn
    simp [angle, hz] at hn
  obtain ⟨C, hC, hsteps⟩ := hsteps
  let E := fun n => (2 * C) * (e n / angle n + e n)
  have hE : Tendsto E l (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hratio.add he).const_mul (2 * C)
  have hEn (n : ℕ) : 0 ≤ E n := by
    exact mul_nonneg (by positivity)
      (add_nonneg (div_nonneg (hep n).le (hangle0 n)) (hep n).le)
  let m := fun n => risingCount (L n) (d n)
  let k := fun n => horizontalCount (L n) (t n)
  let v := fun n => offset (d n) (t n) (m n) (corrections (d n) (t n) (m n))
  let w := fun n => k n • (t n : ℂ)
  let a := fun n => v n / (L n : ℂ)
  let b := fun n => w n / (L n : ℂ)
  let i := fun n => m n * p n + corrections (d n) (t n) (m n) * q n
  let j := fun n => k n * q n
  let R := fun n => r / L n
  let Y := fun n z => P n (c n + (L n : ℂ) * z)
  have hY (n : ℕ) : PlaneSphereUnivalentOn (disk 0 (R n)) (Y n) :=
    affine_chart (hL n) (hdata n).1
  have hv (n : ℕ) (hi : (d n).im ≠ 0) : ‖v n‖ ≤ 2 * L n :=
    corrected_offset_bound (ht n) (hs n) (hdL n) (htL n)
      (risingCount_bounds hi (hdL n)).2
  have hw (n : ℕ) : ‖w n‖ ≤ 2 * L n := by
    simpa [w, nsmul_eq_mul, norm_mul, Complex.norm_natCast, Real.norm_eq_abs] using
      (horizontalCount_bounds (ht n) (htL n)).2
  obtain ⟨A, _, hA⟩ := (isCompact_closedBall (0 : ℂ) 2).ultrafilter_le_nhds'
    (F.val.map a) (show ∀ᶠ n in l, a n ∈ Metric.closedBall 0 2 from by
      filter_upwards [him] with n hi
      rw [Metric.mem_closedBall, dist_zero_right]
      simp only [a, norm_div, Complex.norm_real, Real.norm_of_nonneg (hL n).le]
      exact (div_le_iff₀ (hL n)).2 (hv n hi))
  obtain ⟨B, _, hB⟩ := (isCompact_closedBall (0 : ℂ) 2).ultrafilter_le_nhds'
    (F.val.map b) (show ∀ᶠ n in l, b n ∈ Metric.closedBall 0 2 from by
      apply Eventually.of_forall
      intro n
      rw [Metric.mem_closedBall, dist_zero_right]
      simp only [b, norm_div, Complex.norm_real, Real.norm_of_nonneg (hL n).le]
      exact (div_le_iff₀ (hL n)).2 (hw n))
  change Tendsto a l (𝓝 A) at hA
  change Tendsto b l (𝓝 B) at hB
  have hAlow : (1 / 2 : ℝ) ≤ |A.im| := by
    apply ge_of_tendsto (continuous_abs.continuousAt.tendsto.comp
      (Complex.continuous_im.continuousAt.tendsto.comp hA))
    filter_upwards [him] with n hi
    change (1 / 2 : ℝ) ≤ |(a n).im|
    rw [show (a n).im = (v n).im / L n by simp [a, Complex.div_ofReal_im],
      abs_div, abs_of_pos (hL n), le_div_iff₀ (hL n)]
    simp only [v, offset_im, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ m n from Nat.cast_nonneg _)]
    simpa [div_eq_mul_inv, mul_comm] using (risingCount_bounds hi (hdL n)).1
  have hBim : B.im = 0 := by
    have h := Complex.continuous_im.continuousAt.tendsto.comp hB
    have hzero : ∀ n, (b n).im = 0 := by
      intro n
      simp [b, w, nsmul_eq_mul, Complex.div_ofReal_im, Complex.mul_im]
    exact tendsto_nhds_unique h (by simpa only [Function.comp_def, hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) l (𝓝 0)))
  have hBr : B.re ≠ 0 := by
    have hBlow : (1 : ℝ) ≤ ‖B‖ := by
      apply ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hB)
      apply Eventually.of_forall
      intro n
      change (1 : ℝ) ≤ ‖b n‖
      simp only [b, norm_div, Complex.norm_real, Real.norm_of_nonneg (hL n).le]
      apply (le_div_iff₀ (hL n)).2
      simpa [w, nsmul_eq_mul, norm_mul, Complex.norm_natCast, Real.norm_eq_abs] using
        (horizontalCount_bounds (ht n) (htL n)).1
    intro hz
    have hb0 : B = 0 := Complex.ext (by simpa using hz) (by simpa using hBim)
    norm_num [hb0] at hBlow
  -- Uniform control of the physical orbit on each compact set in rescaled units.
  have hlocal : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K,
      z ∈ disk 0 (R n) ∧
      (∃ y ∈ disk 0 (R n), (f.val^[i n]) (Y n z) = Y n y ∧ dist y (z + a n) ≤ E n) ∧
      (∃ y ∈ disk 0 (R n), (f.val^[j n]) (Y n z) = Y n y ∧ dist y (z + b n) ≤ E n) := by
    intro K hK
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have hsmall : ∀ᶠ n in l, (M + 3 + E n) * L n < r / 2 := by
      have hlim : Tendsto (fun n => (M + 3 + E n) * L n) l (𝓝 0) := by
        simpa only [add_zero, mul_zero] using
          (tendsto_const_nhds.add hE).mul hLzero
      exact hlim.eventually (gt_mem_nhds (half_pos hr))
    filter_upwards [hsteps, him, hsmall] with n hn hi hnsmall z hz
    let x := c n + (L n : ℂ) * z
    have hxnorm : ‖x - c n‖ = L n * ‖z‖ := by
      simp [x, Complex.norm_real, Real.norm_of_nonneg (hL n).le]
    have hznorm : ‖z‖ ≤ M := by simpa [Metric.mem_closedBall] using hM hz
    have hxsmall : ‖x - c n‖ + 3 * L n + L n * E n < r / 2 := by
      rw [hxnorm]
      have hb := mul_le_mul_of_nonneg_left hznorm (hL n).le
      nlinarith
    have hxbase : x ∈ disk (c n) r := by
      change dist x (c n) < r
      rw [dist_eq_norm]
      have hb := mul_nonneg (hL n).le (hEn n)
      linarith [(hL n).le]
    have hU : ∀ z ∈ disk (c n) (r / 2),
        (f.val^[p n]) (P n z) = P n (U n z) ∧ ‖U n z - (z + d n)‖ ≤ C * e n * ‖d n‖ :=
      fun z hz => ⟨(hn z hz).2.2.1, (hn z hz).2.2.2.2.1⟩
    have hV : ∀ z ∈ disk (c n) (r / 2),
        (f.val^[q n]) (P n z) = P n (V n z) ∧ ‖V n z - (z + (t n : ℂ))‖ ≤ C * e n * |t n| :=
      fun z hz => ⟨(hn z hz).2.2.2.1, (hn z hz).2.2.2.2.2⟩
    have hce : 0 ≤ C * e n := mul_nonneg hC (hep n).le
    refine ⟨(affine_disk (hL n)).1 hxbase, ?_, ?_⟩
    · have hcost : C * e n * ((m n : ℝ) * ‖d n‖ +
          corrections (d n) (t n) (m n) * |t n|) ≤ L n * E n := by
        apply (mul_le_mul_of_nonneg_left (mixed_length (ht n) hi (hdL n)) hce).trans
        change C * e n * (2 * L n / angle n) ≤ L n * E n
        rw [show C * e n * (2 * L n / angle n) = L n * ((2 * C) * (e n / angle n)) by ring]
        dsimp only [E]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hep n).le) (by positivity))
          (hL n).le
      have hmargin := lt_of_le_of_lt (add_le_add_right hcost _) hxsmall
      obtain ⟨y, hy, hyE⟩ := mixed_steps f.val (P n) (U n) (V n) (p n) (q n)
        (c n) x (d n) (t n) (L n) (r / 2) (C * e n) (m n)
        (ht n) (hs n) (hdL n) (htL n) (risingCount_bounds hi (hdL n)).2
        hce hmargin hU hV
      have hyE' := hyE.trans hcost
      have hymem := input_in_disk hyE' ((hv n hi).trans (by linarith [(hL n).le]))
        (hxsmall.trans (half_lt_self hr))
      exact rescale_witness (hL n) hymem hy hyE'
    · have hcost : (k n : ℝ) * (C * e n * |t n|) ≤ L n * E n := calc
        _ = (C * e n) * ((k n : ℝ) * |t n|) := by ring
        _ ≤ (C * e n) * (2 * L n) := mul_le_mul_of_nonneg_left
          (horizontalCount_bounds (ht n) (htL n)).2 hce
        _ ≤ L n * E n := by
          rw [show C * e n * (2 * L n) = L n * ((2 * C) * e n) by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
              (div_nonneg (hep n).le (hangle0 n))) (by positivity)) (hL n).le
      have hmargin : ‖x - c n‖ + 2 * L n + (0 + (k n : ℝ) * (C * e n * |t n|)) < r / 2 := by
        linarith [(hL n).le]
      obtain ⟨y, hy, hyE⟩ := repeat_step f.val (P n) (V n) (q n) (c n) (t n : ℂ) x 0 x
        (r / 2) (C * e n * |t n|) 0 (2 * L n) (k n) (mul_nonneg hce (abs_nonneg _)) hmargin
        (by simp) (fun u hu => by
          simp only [zero_add, nsmul_eq_mul, norm_mul, Complex.norm_natCast,
            Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (abs_nonneg _)).trans
            (horizontalCount_bounds (ht n) (htL n)).2) hV
      have hyE' : ‖y - (x + w n)‖ ≤ L n * E n := by
        simpa [w] using hyE.trans (by simpa using hcost)
      have hymem := input_in_disk hyE' ((hw n).trans (by linarith [(hL n).le]))
        (hxsmall.trans (half_lt_self hr))
      exact rescale_witness (hL n) hymem hy hyE'
  have htwo : TwoTranslationLimits l hd f μ R Y i j A B ν := by
    refine ⟨hfield, ?_, conjugate_limit hY hE hA ?_, conjugate_limit hY hE hB ?_, hν, hcoeff⟩
    · intro n
      have hm : 0 < m n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      have hk : 0 < k n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      have hp := (hdata n).2.1
      have hq := (hdata n).2.2.1
      exact ⟨div_pos hr (hL n), hY n, Nat.add_pos_left (Nat.mul_pos hm hp) _,
        Nat.mul_pos hk hq⟩
    · intro K hK
      exact (hlocal K hK).mono fun _ hn z hz => ⟨(hn z hz).1, (hn z hz).2.1⟩
    · intro K hK
      exact (hlocal K hK).mono fun _ hn z hz => ⟨(hn z hz).1, (hn z hz).2.2⟩
  exact hind F htwo (transverse_independent (by intro hz; norm_num [hz] at hAlow) hBim hBr)

end YeChenII

theorem _root_.«YeChenII».«oppositeStepDirection» : _root_.«YeChenII».«OpDirectionSpec».«oppositeStepDirection_type» :=
  @_root_.«YeChenII».«oppositeStepDirection_conditional» (@_root_.«YeChenII».«limitingTranslationsDependent»)
