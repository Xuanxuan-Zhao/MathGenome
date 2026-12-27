import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C06_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BesselSquare
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C06_02

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open P102.Specs.U3 (Euclidean WeakTempered)
open P102.U2.CZLpData (Exponent)
open Specs.FourierAN06.Scales
open Specs.JointAnalysis.AN11.Bessel (JValue)
open AN06.Fourier.Tempered (regularLp regularLp_apply)
namespace JointAnalysis.AN11.Potential

variable {d : ℕ} {u v : Exponent} {g h : Func d} {T U : WeakTempered d}

open scoped ContDiff in
theorem Represents.unique (hg : Represents g T) (hh : Represents h T) : g = h := by
  apply AEEqFun.ext
  apply ae_eq_of_integral_contDiff_smul_eq hg.1 hh.1
  intro f hf hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ f) := hc.comp_left rfl
  have hf' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ f) := by fun_prop
  let φ := hc'.toSchwartzMap hf'
  simpa [φ, Complex.real_smul] using (hg.2 φ).trans (hh.2 φ).symm

abbrev LP (d : ℕ) (u : Exponent) := Lp ℂ u.val (volume : Measure (Euclidean d))

private theorem testInt (x : LP d u) (φ : SchwartzMap (Euclidean d) ℂ) :
    Integrable (fun z => φ z * x z) volume := by
  let := ENNReal.HolderConjugate.inv_one_sub_inv' u.one_lt.le
  simpa [Pi.mul_def, mul_comm] using
    (Lp.memLp x).integrable_mul (φ.memLp (1 - u.val⁻¹)⁻¹ volume)

theorem sumRep (x : LP d u) (y : LP d v) :
    Represents (x.val + y.val) (regularLp x + regularLp y) := by
  have e := AEEqFun.coeFn_add x.val y.val
  constructor
  · exact ((Lp.memLp x).locallyIntegrable u.one_lt.le |>.add
      ((Lp.memLp y).locallyIntegrable v.one_lt.le)).congr e.symm
  intro φ
  change _ = regularLp x φ + regularLp y φ
  rw [regularLp_apply, regularLp_apply, ← integral_add (testInt x φ) (testInt y φ)]
  apply integral_congr_ae
  filter_upwards [e] with z hz
  rw [hz, Pi.add_apply, mul_add]

theorem sum_eq (hg : Represents g T) (x : LP d u) (y : LP d v) :
    x.val + y.val = g ↔ regularLp x + regularLp y = T := by
  constructor
  · intro e
    apply DFunLike.ext
    intro φ
    rw [← (sumRep x y).2 φ, e, hg.2]
  · intro e
    exact Represents.unique (e ▸ sumRep x y) hg

private theorem method_le {q : ℝ≥0∞} (θ : ℝ) (hq : 1 ≤ q) {A : ℝ≥0}
    {K L : ℝ → ℝ≥0∞} (h : ∀ t, K t ≤ A * L t) :
    method θ q K ≤ A * method θ q L := by
  have H (t : ℝ) : ENNReal.ofReal t ^ (-θ) * K t ≤
      A * (ENNReal.ofReal t ^ (-θ) * L t) :=
    (mul_le_mul' le_rfl (h t)).trans_eq (mul_left_comm _ _ _)
  unfold method
  split
  · exact iSup₂_le fun t ht => (H t).trans (mul_le_mul' le_rfl (le_iSup₂_of_le t ht le_rfl))
  next ht =>
    have hp := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' ht
    refine (ENNReal.rpow_le_rpow (lintegral_mono fun t =>
      ENNReal.rpow_le_rpow (H t) hp.le) (one_div_pos.mpr hp).le).trans_eq ?_
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp.ne', ENNReal.rpow_one]

variable (a : InhomogeneousResolution d) (s : ℝ)

private theorem endpoint (w : Exponent) :
    ∃ A : ℝ≥0, 0 < A ∧
      (∀ X, F a s w X < ∞ → ∃ x : LP d w, regularLp x = JValue s X ∧
        ‖x‖ₑ ≤ A * F a s w X) ∧
      ∀ x : LP d w, F a s w (JValue (-s) (regularLp x)) ≤ A * ‖x‖ₑ := by
  obtain ⟨A,B,hA,_,H⟩ := BesselSquare.isomorphism a s w
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro X hX
    obtain ⟨x,hx,_⟩ := (H X).1.mp hX
    exact ⟨x,hx, ((H X).2 x |>.2 hx).1.trans
      (mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_left _ _)) le_rfl)⟩
  · intro x
    have h := (H (JValue (-s) (regularLp x))).2 x
    exact (h.2 (h.1.mpr rfl)).2.trans
      (mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_right _ _)) le_rfl)

private theorem combine {A B : ℝ≥0} {x y X Y : ℝ≥0∞} (r : ℝ≥0∞)
    (hx : x ≤ A * X) (hy : y ≤ B * Y) :
    x + r * y ≤ (↑(max A B) : ℝ≥0∞) * (X + r * Y) := by
  rw [mul_add, mul_left_comm _ r]
  exact add_le_add (hx.trans (mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_left _ _)) le_rfl))
    (mul_le_mul' le_rfl (hy.trans
      (mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_right _ _)) le_rfl)))

private theorem transfer (C : RealCouple ℂ (Func d) (LP d u) (LP d v))
    (hl : ∀ x, C.left x = x.val) (hr : ∀ y, C.right y = y.val) :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ T : WeakTempered d,
      ((∃ X Y, Split a s u v T X Y) →
        ∃ g : Func d, Represents g (JValue s T)) ∧
      ∀ g : Func d, Represents g (JValue s T) →
        (g ∈ C.sumSpace → ∃ X Y, Split a s u v T X Y) ∧
        (∀ t, C.K t g ≤ A * cost a s u v T t) ∧
        (∀ t, cost a s u v T t ≤ A * C.K t g) := by
  obtain ⟨A,hA,Au,Bu⟩ := endpoint a s u
  obtain ⟨B,_,Av,Bv⟩ := endpoint a s v
  have hn : (↑(max A B) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (hA.trans_le (le_max_left _ _)).ne'
  refine ⟨max A B, hA.trans_le (le_max_left _ _), fun T => ?_⟩
  constructor
  · rintro ⟨X,Y,⟨rfl,hX,hY⟩⟩
    obtain ⟨x,hx,_⟩ := Au X hX
    obtain ⟨y,hy,_⟩ := Av Y hY
    refine ⟨x.val + y.val, ?_⟩
    rw [map_add, ← hx, ← hy]
    exact sumRep x y
  intro g hg
  have back (x : LP d u) (y : LP d v) (he : C.left x + C.right y = g) :
      Split a s u v T (JValue (-s) (regularLp x)) (JValue (-s) (regularLp y)) := by
    rw [hl, hr] at he
    refine ⟨?_, (Bu x).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top),
      (Bv y).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)⟩
    rw [← map_add, (sum_eq hg x y).mp he]
    exact BesselSquare.inverse s T
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    obtain ⟨x,y,he⟩ := (C.mem_sumSpace_iff g).mp hm
    exact ⟨_,_,back x y he⟩
  · intro t
    rw [mul_comm, ← ENNReal.div_le_iff hn ENNReal.coe_ne_top]
    apply le_sInf
    rintro _ ⟨X,Y,⟨rfl,hX,hY⟩,rfl⟩
    obtain ⟨x,hx,hx'⟩ := Au X hX
    obtain ⟨y,hy,hy'⟩ := Av Y hY
    have he : C.left x + C.right y = g := by
      rw [hl, hr, sum_eq hg, hx, hy, map_add]
    rw [ENNReal.div_le_iff hn ENNReal.coe_ne_top, mul_comm _ (↑(max A B) : ℝ≥0∞)]
    exact le_trans (sInf_le ⟨x,y,he,rfl⟩ : C.K t g ≤ ‖x‖ₑ + ENNReal.ofReal t * ‖y‖ₑ)
      (combine _ hx' hy')
  · intro t
    rw [mul_comm, ← ENNReal.div_le_iff hn ENNReal.coe_ne_top]
    apply le_sInf
    rintro _ ⟨x,y,he,rfl⟩
    rw [ENNReal.div_le_iff hn ENNReal.coe_ne_top, mul_comm _ (↑(max A B) : ℝ≥0∞)]
    refine le_trans ?_ (combine _ (Bu x) (Bv y))
    exact sInf_le ⟨_,_,back x y he,rfl⟩

theorem lorentzPotential : Statement := by
  intro d a s u v θ p q huv ht ht' hp hq
  obtain ⟨⟨C,hl,hr,hs,_,A,B,hA,hB,H⟩,⟨D,hd⟩,_⟩ :=
    Lebesgue.interpolation (𝕜 := ℂ) (volume : Measure (Euclidean d))
      u.one_lt.le huv ht ht' hp hq
  obtain ⟨M,hM,tr⟩ := transfer a s (u := u) (v := v) C hl hr
  refine ⟨D,hd,?_⟩
  obtain ⟨_,_,_,_,E,G,hE,hG,L⟩ := hd
  refine ⟨G * (A * M), M * (B * E), mul_pos hG (mul_pos hA hM),
    mul_pos hM (mul_pos hB hE), fun T => ?_⟩
  let N := method θ q (cost a s u v T)
  have bounds (g : Func d) (hg : Represents g (JValue s T)) :
      Lebesgue.Q p q g ≤ A * ((M : ℝ≥0∞) * N) ∧
      N ≤ M * ((B : ℝ≥0∞) * Lebesgue.Q p q g) := by
    obtain ⟨_,h₁,h₂⟩ := (tr T).2 g hg
    have h₁' : C.size θ q g ≤ M * N := method_le θ hq h₁
    have h₂' : N ≤ M * C.size θ q g := method_le θ hq h₂
    exact ⟨(H g).1.trans (mul_le_mul' le_rfl h₁'),
      h₂'.trans (mul_le_mul' le_rfl (H g).2)⟩
  constructor
  · constructor
    · rintro ⟨hm,hn⟩
      obtain ⟨g,hg⟩ := (tr T).1 hm
      exact ⟨g,hg,(bounds g hg).1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hn))⟩
    · rintro ⟨g,hg,hfin⟩
      have hm : g ∈ C.space θ q := by rw [hs]; exact hfin
      exact ⟨((tr T).2 g hg).1 hm.2.2.1, (bounds g hg).2.trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin))⟩
  · intro g hg
    simp only [ENNReal.coe_mul, mul_assoc]
    exact ⟨(L g).2.trans (mul_le_mul' le_rfl (bounds g hg).1),
      (bounds g hg).2.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (L g).1))⟩

end JointAnalysis.AN11.Potential
