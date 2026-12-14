import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSpace
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZConventions
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homeomorph.Quotient

namespace LocalUniformity.Eisenstein.ZQuotient

open scoped Matrix
open Matrix Topology Hyperbolic ZSeriesSpec ZQuotientSpec
open KubSpec (Group level upperShear)
open Classical

noncomputable section

private def cm (g : Group) : ComplexMatrix := g.val.map embedding

private theorem cm_det (g : Group) : (cm g).det = 1 := by
  change ((SpecialLinearGroup.map embedding.toRingHom) g).val.det = 1
  exact ((SpecialLinearGroup.map embedding.toRingHom) g).property

private theorem act_upper (g : Group) {p : Coordinates} (hp : p ∈ upper) :
    integralAction g p ∈ upper :=
  (Hyperbolic.Implementation.actionFormula (cm g) p (cm_det g) hp).1

private theorem act_one {p : Coordinates} (hp : p ∈ upper) :
    integralAction 1 p = p := by
  have he : cm 1 = 1 := by
    change ((SpecialLinearGroup.map embedding.toRingHom) 1).val = 1
    rw [map_one, SpecialLinearGroup.coe_one]
  change action (cm 1) p = p
  rw [he]
  exact Hyperbolic.Implementation.actionLaws.1 p hp

private theorem act_mul (g h : Group) {p : Coordinates} (hp : p ∈ upper) :
    integralAction (g * h) p = integralAction g (integralAction h p) := by
  have he : cm (g * h) = cm g * cm h := by
    change ((SpecialLinearGroup.map embedding.toRingHom) (g * h)).val = cm g * cm h
    rw [map_mul, SpecialLinearGroup.coe_mul]
    rfl
  change action (cm (g * h)) p = action (cm g) (action (cm h) p)
  rw [he]
  exact Hyperbolic.Implementation.actionLaws.2 (cm g) (cm h) p (cm_det g) (cm_det h) hp

private instance : MulAction Group Upper where
  smul g p := ⟨integralAction g p.val, act_upper g p.property⟩
  one_smul p := Subtype.ext (act_one p.property)
  mul_smul g h p := Subtype.ext (act_mul g h p.property)

private theorem height (g : Group) {p : Coordinates} (hp : p ∈ upper) :
    integralAction g p 2 =
      p 2 / (normSquared (embedding (g 1 0) * horizontal p + embedding (g 1 1)) +
        normSquared (embedding (g 1 0)) * p 2 ^ 2) :=
  Hyperbolic.Implementation.heightFormula (cm g) p (cm_det g) hp

private theorem smooth_action (g : Group) {p : Coordinates} (hp : p ∈ upper) :
    ContDiffAt ℝ ⊤ (integralAction g) p ∧
      ∀ u v : Coordinates,
        metric (integralAction g p) (fderiv ℝ (integralAction g) p u)
          (fderiv ℝ (integralAction g) p v) = metric p u v :=
  Hyperbolic.Implementation.metricInvariance (cm g) p (cm_det g) hp

private theorem normSq_ge_one {a : Integer} (ha : a ≠ 0) :
    1 ≤ normSquared (embedding a) := by
  rw [(embedding_norm a).1]
  have h : (0 : ℝ) < (a.norm : ℝ) := by
    rw [← (embedding_norm a).1, normSquared]
    exact pow_pos (norm_pos_iff.mpr (by simpa using embedding_injective.ne ha)) _
  exact_mod_cast (show 1 ≤ a.norm by exact_mod_cast h)

private theorem finite_norm (B : ℝ) : {a : Integer | ‖embedding a‖ ≤ B}.Finite := by
  let f : Integer → ℤ × ℤ := fun a => (a.re, a.im)
  have hf : Function.Injective f := fun a b h =>
    QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * max B 0 + 1)
  have hi : (Set.Icc (-(n : ℤ)) (n : ℤ)).Finite := Set.finite_Icc _ _
  apply ((hi.prod hi).preimage hf.injOn).subset
  intro a ha
  change ‖embedding a‖ ≤ B at ha
  change (-(n : ℤ) ≤ a.re ∧ a.re ≤ n) ∧ (-(n : ℤ) ≤ a.im ∧ a.im ≤ n)
  have he := (embedding_norm a).1.trans (embedding_norm a).2
  unfold normSquared at he
  have hBn : 0 ≤ B := (norm_nonneg _).trans ha
  have hs := mul_le_mul ha ha (norm_nonneg _) hBn
  have hn' : 2 * B + 1 < (n : ℝ) := by simpa [max_eq_left hBn] using hn
  have h₁ : |(a.re : ℝ)| ≤ 2 * B := by
    have hh : (a.re : ℝ) ^ 2 ≤ 4 * B ^ 2 := by
      nlinarith [sq_nonneg ((a.re : ℝ) - 2 * a.im)]
    rw [← sq_abs (a.re : ℝ)] at hh
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by nlinarith)
  have h₂ : |(a.im : ℝ)| ≤ 2 * B := by
    have hh : (a.im : ℝ) ^ 2 ≤ 4 * B ^ 2 := by
      nlinarith [sq_nonneg ((a.im : ℝ) - 2 * a.re)]
    rw [← sq_abs (a.im : ℝ)] at hh
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by nlinarith)
  obtain ⟨h₁l, h₁r⟩ := abs_le.mp h₁
  obtain ⟨h₂l, h₂r⟩ := abs_le.mp h₂
  exact ⟨⟨by exact_mod_cast (show -(n : ℝ) ≤ (a.re : ℝ) by linarith),
    by exact_mod_cast (show (a.re : ℝ) ≤ n by linarith)⟩,
    ⟨by exact_mod_cast (show -(n : ℝ) ≤ (a.im : ℝ) by linarith),
    by exact_mod_cast (show (a.im : ℝ) ≤ n by linarith)⟩⟩

private theorem row_bounds {p : Coordinates} {g : Group} {ε M B : ℝ}
    (hε : 0 < ε) (hy : ε ≤ p 2) (hM : p 2 ≤ M) (hz : ‖horizontal p‖ ≤ B)
    (ho : ε ≤ integralAction g p 2) :
    ‖embedding (g 1 0)‖ ≤ Real.sqrt (M / ε / ε ^ 2) ∧
    ‖embedding (g 1 1)‖ ≤ Real.sqrt (M / ε) +
      Real.sqrt (M / ε / ε ^ 2) * B := by
  let c := embedding (g 1 0)
  let d := embedding (g 1 1)
  have hp : p ∈ upper := hε.trans_le hy
  have hout := height g hp
  change integralAction g p 2 =
    p 2 / (‖c * horizontal p + d‖ ^ 2 + ‖c‖ ^ 2 * p 2 ^ 2) at hout
  have hn : 0 ≤ ‖c * horizontal p + d‖ ^ 2 + ‖c‖ ^ 2 * p 2 ^ 2 := by positivity
  have hn' : 0 < ‖c * horizontal p + d‖ ^ 2 + ‖c‖ ^ 2 * p 2 ^ 2 := by
    by_contra! h
    rw [le_antisymm h hn, div_zero] at hout
    linarith
  have hb := (le_div_iff₀ hn').mp (hout ▸ ho)
  have hs : ‖c * horizontal p + d‖ ^ 2 + ‖c‖ ^ 2 * p 2 ^ 2 ≤ M / ε := by
    apply (le_div_iff₀ hε).mpr
    linarith
  have hc : ‖c‖ ≤ Real.sqrt (M / ε / ε ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    have hy' : ε ^ 2 ≤ p 2 ^ 2 := (sq_le_sq₀ hε.le hp.le).2 hy
    nlinarith [mul_le_mul_of_nonneg_left hy' (sq_nonneg ‖c‖),
      sq_nonneg ‖c * horizontal p + d‖]
  have hcd : ‖c * horizontal p + d‖ ≤ Real.sqrt (M / ε) :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (sq_nonneg ‖c‖) (sq_nonneg (p 2))])
  refine ⟨hc, ?_⟩
  calc
    ‖d‖ = ‖(c * horizontal p + d) - c * horizontal p‖ := by ring_nf
    _ ≤ ‖c * horizontal p + d‖ + ‖c * horizontal p‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      exact add_le_add hcd (mul_le_mul hc hz (norm_nonneg _) (Real.sqrt_nonneg _))

private theorem exists_max_height (p : Upper) :
    ∃ g : Group, ∀ a : Group, integralAction a p.val 2 ≤ integralAction g p.val 2 := by
  let f : Group → Integer × Integer := fun g => (g 1 0, g 1 1)
  let Y : Integer × Integer → ℝ := fun v =>
    rowHeight (embedding v.1) (embedding v.2) p.val
  let R : Set (Integer × Integer) :=
    f '' {g | p.val 2 ≤ integralAction g p.val 2}
  have hY (g : Group) : integralAction g p.val 2 = Y (f g) := height g p.property
  have hR : R.Finite := by
    apply ((finite_norm (Real.sqrt (p.val 2 / p.val 2 / p.val 2 ^ 2))).prod
      (finite_norm (Real.sqrt (p.val 2 / p.val 2) +
        Real.sqrt (p.val 2 / p.val 2 / p.val 2 ^ 2) * ‖horizontal p.val‖))).subset
    rintro _ ⟨g, hg, rfl⟩
    exact row_bounds p.property le_rfl le_rfl le_rfl hg
  have hn : R.Nonempty := ⟨f 1, 1, by change p.val 2 ≤ integralAction 1 p.val 2; rw [act_one p.property], rfl⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, hmax⟩ := Set.exists_min_image (β := ℝᵒᵈ) R Y hR hn
  refine ⟨g, fun a => ?_⟩
  by_cases ha : p.val 2 ≤ integralAction a p.val 2
  · rw [hY, hY]; exact hmax (f a) ⟨a, ha, rfl⟩
  · exact (le_of_not_ge ha).trans hg

private theorem action_of_shear (t : Integer) {p : Coordinates} (hp : p ∈ upper) :
    integralAction (upperShear t) p = translate t p := by
  have hy : p 2 ≠ 0 := ne_of_gt hp
  have hyc : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  have hcm : cm (upperShear t) = !![1, embedding t; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cm, upperShear]
  have h01 : (cm (upperShear t) * model p * (cm (upperShear t))ᴴ) 0 1 =
      ((p 2 : ℂ)⁻¹) * (horizontal p + embedding t) := by
    rw [hcm]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, model]
    ring
  have h11 : (cm (upperShear t) * model p * (cm (upperShear t))ᴴ) 1 1 =
      (p 2 : ℂ)⁻¹ := by
    rw [hcm]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, model]
  change fromMatrix (cm (upperShear t) * model p * (cm (upperShear t))ᴴ) = _
  funext i
  fin_cases i <;>
    simp [fromMatrix, translate, h01, h11, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.mul_im, horizontal] <;> field_simp

private def inversion : Group :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

theorem height_reduction : heightReductionStatement := by
  intro p hp
  obtain ⟨g, hg⟩ := exists_max_height ⟨p, hp⟩
  let q := integralAction g p
  have hq : q ∈ upper := act_upper g hp
  obtain ⟨w, ⟨t, rfl⟩, ht⟩ := Eis.covering_radius.1 (horizontal q)
  let k := upperShear (-t) * g
  have hk : integralAction k p = translate (-t) q := by
    rw [act_mul _ _ hp, action_of_shear _ hq]
  have hkh : integralAction k p 2 = q 2 := by rw [hk]; rfl
  have hm (a : Group) : integralAction a p 2 ≤ integralAction k p 2 :=
    hkh ▸ hg a
  have hu : integralAction k p ∈ upper := act_upper k hp
  have hz : normSquared (horizontal (integralAction k p)) ≤ 1 / 3 := by
    have he : horizontal (integralAction k p) = horizontal q - embedding t := by
      rw [hk, translate, map_neg]
      apply Complex.ext <;> simp [horizontal, sub_eq_add_neg]
    rw [he, normSquared]
    calc
      _ ≤ (1 / Real.sqrt 3) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ht
      _ = _ := by rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_pow]
  have hinv := hm (inversion * k)
  rw [act_mul _ _ hp, height inversion hu] at hinv
  simp [inversion, normSquared] at hinv
  have hh : 0 < integralAction k p 2 := hu
  have hpos : 0 < ‖horizontal (integralAction k p)‖ ^ 2 +
      integralAction k p 2 ^ 2 := by positivity
  have hi := (div_le_iff₀ hpos).mp hinv
  have hs : 1 ≤ ‖horizontal (integralAction k p)‖ ^ 2 +
      integralAction k p 2 ^ 2 := by
    apply (le_of_mul_le_mul_left ?_ hh)
    simpa [mul_comm] using hi
  exact ⟨k, hu, hm, hz, by unfold normSquared at hz; linarith⟩


private theorem det_entries (g : Group) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

private theorem level_dvd_entry {H : Subgroup Group} {m : Integer}
    (hle : H ≤ (reducedGroup m).ker) (hm : level ∣ m) {h : Group} (hh : h ∈ H)
    (i j : Fin 2) : level ∣ h i j - (1 : Group) i j := by
  have he : reducedGroup m h = 1 := hle hh
  have he' : reduceAt m (h i j) = reduceAt m ((1 : Group) i j) := by
    have he₁ : reducedGroup m (1 : Group) = 1 := map_one _
    exact congrArg (fun g : SpecialLinearGroup (Fin 2) (Integer ⧸ principal m) =>
      g i j) (he.trans he₁.symm)
  have hz : reduceAt m (h i j - (1 : Group) i j) = 0 := by rw [map_sub, he', sub_self]
  exact hm.trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))

private theorem normSq_large_of_level_dvd {a : Integer} (ha : a ≠ 0) (hd : level ∣ a) :
    81 ≤ normSquared (embedding a) := by
  obtain ⟨b, rfl⟩ := hd
  have hb : b ≠ 0 := fun h => ha (by rw [h, mul_zero])
  have h := normSq_ge_one hb
  rw [level_eq_nine, map_mul, show embedding (9 : Integer) = (9 : ℂ) from map_ofNat _ _,
    normSquared, norm_mul, mul_pow]
  norm_num
  exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).1 (by simpa [normSquared] using h)

private theorem height_le_of_c_ne_zero {g : Group} {p : Coordinates}
    (hp : p ∈ upper) (hc : g 1 0 ≠ 0) :
    integralAction g p 2 ≤ 1 / (normSquared (embedding (g 1 0)) * p 2) := by
  have hc' := normSq_ge_one hc
  have hpos : 0 < normSquared (embedding (g 1 0)) * p 2 ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos hp)
  rw [height g hp]
  calc
    _ ≤ p 2 / (normSquared (embedding (g 1 0)) * p 2 ^ 2) := by
      apply div_le_div_of_nonneg_left hp.le hpos
      exact le_add_of_nonneg_left (sq_nonneg _)
    _ = _ := by
      have hp0 : 0 < p 2 := hp
      field_simp [ne_of_gt hp0, show normSquared (embedding (g 1 0)) ≠ 0 by linarith]

private theorem eq_shear {H : Subgroup Group} {m : Integer}
    (hle : H ≤ (reducedGroup m).ker) (hm : level ∣ m) {h : Group} (hh : h ∈ H)
    (hc : h 1 0 = 0) : h = upperShear (h 0 1) := by
  have hdet := det_entries h
  rw [hc, mul_zero, sub_zero] at hdet
  have hnorm : normSquared (embedding (h 0 0)) = 1 := by
    have h₀ : h 0 0 ≠ 0 := by intro he; rw [he, zero_mul] at hdet; norm_num at hdet
    have h₁ : h 1 1 ≠ 0 := by intro he; rw [he, mul_zero] at hdet; norm_num at hdet
    have hn₀ := normSq_ge_one h₀
    have hn₁ := normSq_ge_one h₁
    have hmul : normSquared (embedding (h 0 0)) * normSquared (embedding (h 1 1)) = 1 := by
      unfold normSquared
      rw [← mul_pow ‖embedding (h 0 0)‖ ‖embedding (h 1 1)‖ 2,
        ← norm_mul, ← map_mul, hdet, map_one, norm_one, one_pow]
    have hh' := mul_le_mul_of_nonneg_left hn₁ (show 0 ≤ normSquared (embedding (h 0 0)) by linarith)
    rw [hmul, mul_one] at hh'
    exact le_antisymm hh' hn₀
  have ha : h 0 0 = 1 := by
    by_contra ha
    have hd : level ∣ h 0 0 - 1 := by
      simpa [SpecialLinearGroup.coe_one] using level_dvd_entry hle hm hh 0 0
    have hlarge := normSq_large_of_level_dvd (sub_ne_zero.mpr ha) hd
    rw [map_sub, map_one, normSquared] at hlarge
    unfold normSquared at hnorm
    have hn : ‖embedding (h 0 0)‖ ≤ 1 :=
      (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hnorm, one_pow])
    have hsmall : ‖embedding (h 0 0) - 1‖ ≤ 2 := by
      calc
        _ ≤ ‖embedding (h 0 0)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    have hs := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).2 hsmall
    linarith
  have hd : h 1 1 = 1 := by simpa [ha] using hdet
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upperShear, ha, hc, hd]

private theorem high_c_eq_zero {g : Group} {p q : Upper}
    (hp : p ∈ high 2) (hq : q ∈ high 2)
    (he : integralAction g p.val = q.val) : g 1 0 = 0 := by
  by_contra hc
  have hn := normSq_ge_one hc
  have hbound := height_le_of_c_ne_zero p.property hc
  rw [he] at hbound
  have hpos : 0 < normSquared (embedding (g 1 0)) * p.val 2 :=
    mul_pos (by linarith) p.property
  have hk := (le_div_iff₀ hpos).mp hbound
  have hy : (2 : ℝ) < p.val 2 := hp
  have hy' : (2 : ℝ) < q.val 2 := hq
  have h₁ := mul_le_mul_of_nonneg_right hn (show 0 ≤ p.val 2 from p.property.le)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ q.val 2 from q.property.le)
  have h₃ := mul_lt_mul_of_pos_right hy (show 0 < q.val 2 from q.property)
  nlinarith

private theorem high_ids {H : Subgroup Group} {m : Integer}
    (hle : H ≤ (reducedGroup m).ker) (hm : level ∣ m) (hN : H.Normal) :
    HighIdentifications H := by
  intro g h hh p q hp hq he
  have hg : g⁻¹ * h * g ∈ H := by
    simpa using hN.conj_mem h hh g⁻¹
  have hs := eq_shear hle hm hg (high_c_eq_zero hp hq he)
  exact ⟨(g⁻¹ * h * g) 0 1, hs, by rw [hs, action_of_shear _ p.property] at he; exact he.symm⟩

private theorem free_of_congruence {H : Subgroup Group} {m : Integer}
    (hle : H ≤ (reducedGroup m).ker) (hm : level ∣ m) (hN : H.Normal) :
    FreeAction H := by
  intro h hh p he
  obtain ⟨g, hq, _, _, hy⟩ := height_reduction p.val p.property
  let q : Upper := g • p
  let k : Group := g * h * g⁻¹
  have hk : k ∈ H := hN.conj_mem h hh g
  have hs : h • p = p := Subtype.ext he
  have hfix : k • q = q := by
    simp [k, q, mul_smul, hs]
  have hfixed : integralAction k q.val = q.val := congrArg Subtype.val hfix
  have hc : k 1 0 = 0 := by
    by_contra hc
    have hlarge := normSq_large_of_level_dvd hc (by
      simpa [SpecialLinearGroup.coe_one] using level_dvd_entry hle hm hk 1 0)
    have hb := height_le_of_c_ne_zero q.property hc
    rw [hfixed] at hb
    have hpos : 0 < normSquared (embedding (k 1 0)) * q.val 2 :=
      mul_pos (by linarith) q.property
    have hh' := (le_div_iff₀ hpos).mp hb
    change (2 : ℝ) / 3 ≤ q.val 2 ^ 2 at hy
    have hmul := mul_le_mul hlarge hy (by norm_num : 0 ≤ (2 : ℝ) / 3)
      (by linarith : 0 ≤ normSquared (embedding (k 1 0)))
    nlinarith
  have hshear := eq_shear hle hm hk hc
  rw [hshear, action_of_shear _ q.property] at hfixed
  have hreal := congrFun hfixed 0
  have himag := congrFun hfixed 1
  simp [translate] at hreal himag
  have hz : embedding (k 0 1) = 0 := Complex.ext (by simpa using hreal) (by simpa using himag)
  have hz' : k 0 1 = 0 := embedding_injective (by simpa using hz)
  have hon : upperShear 0 = 1 := by
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [upperShear, SpecialLinearGroup.coe_one]
  have hk1 : k = 1 := by rw [hshear, hz', hon]
  have hh1 := congrArg (fun a : Group => g⁻¹ * a * g) hk1
  simpa [k, mul_assoc] using hh1


private theorem continuous_horizontal : Continuous horizontal := by
  have he : horizontal = fun p : Coordinates => (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [horizontal, Complex.mul_re, Complex.mul_im]
  rw [he]
  fun_prop

private theorem inv_entries (g : Group) :
    (g⁻¹) 1 0 = -(g 1 0) ∧ (g⁻¹) 1 1 = g 0 0 := by
  simp [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

private theorem proper_of_congruence {H : Subgroup Group} {m : Integer}
    (hle : H ≤ (reducedGroup m).ker) (hm : level ∣ m) : ProperAction H := by
  intro K L hK hL
  let E := K ∪ L
  have hE : IsCompact E := hK.union hL
  let S : Set Group := {h | h ∈ H ∧
    ∃ p ∈ K, ∃ q ∈ L, integralAction h p.val = q.val}
  change S.Finite
  by_cases hne : E.Nonempty
  · have cy : Continuous (fun p : Upper => p.val 2) :=
      (continuous_apply 2).comp continuous_subtype_val
    have cz : Continuous (fun p : Upper => horizontal p.val) :=
      continuous_horizontal.comp continuous_subtype_val
    obtain ⟨p₀, _, hp₀⟩ := hE.exists_isMinOn hne cy.continuousOn
    obtain ⟨p₁, _, hp₁⟩ := hE.exists_isMaxOn hne cy.continuousOn
    obtain ⟨B, hB⟩ := hE.exists_bound_of_continuousOn cz.continuousOn
    let ε := p₀.val 2
    let M := p₁.val 2
    have hε : 0 < ε := p₀.property
    let C := Real.sqrt (M / ε / ε ^ 2)
    let D := Real.sqrt (M / ε) + C * B
    have hBnd {h : Group} (hh : h ∈ S) :
        ‖embedding (h 1 0)‖ ≤ C ∧ ‖embedding (h 1 1)‖ ≤ D ∧
          ‖embedding (h 0 0)‖ ≤ D := by
      obtain ⟨_, p, hp, q, hq, he⟩ := hh
      have hpE : p ∈ E := Or.inl hp
      have hqE : q ∈ E := Or.inr hq
      have hp' : ε ≤ p.val 2 := hp₀ hpE
      have hq' : ε ≤ q.val 2 := hp₀ hqE
      have he' : integralAction h⁻¹ q.val = p.val := by
        rw [← he, ← act_mul _ _ p.property, inv_mul_cancel, act_one p.property]
      have h1 := row_bounds (g := h) hε hp' (hp₁ hpE) (hB p hpE) (he.symm ▸ hq')
      have h2 := row_bounds (g := h⁻¹) hε hq' (hp₁ hqE) (hB q hqE) (he'.symm ▸ hp')
      exact ⟨h1.1, h1.2, (inv_entries h).2 ▸ h2.2⟩
    let f : Group → Integer × Integer × Integer := fun h => (h 1 0, h 1 1, h 0 0)
    have hpos : (S ∩ {h : Group | h 1 0 ≠ 0}).Finite := by
      apply Set.Finite.of_finite_image (f := f)
      · apply ((finite_norm C).prod ((finite_norm D).prod (finite_norm D))).subset
        rintro _ ⟨h, hh, rfl⟩
        exact hBnd hh.1
      · intro a ha b _ hab
        have hc : a 1 0 = b 1 0 := congrArg Prod.fst hab
        have hd : a 1 1 = b 1 1 := congrArg (fun x => x.2.1) hab
        have haa : a 0 0 = b 0 0 := congrArg (fun x => x.2.2) hab
        have hda := det_entries a
        have hdb := det_entries b
        rw [← hc, ← hd, ← haa] at hdb
        have hprod : a 0 1 * a 1 0 = b 0 1 * a 1 0 := by
          linear_combination hdb - hda
        have hb : a 0 1 = b 0 1 := mul_right_cancel₀ ha.2 hprod
        apply SpecialLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j
        exacts [haa, hb, hc, hd]
    have hzero : (S ∩ {h : Group | h 1 0 = 0}).Finite := by
      apply ((finite_norm (B + B)).image upperShear).subset
      intro h hh
      obtain ⟨hmh, p, hp, q, hq, he⟩ := hh.1
      have hs := eq_shear hle hm hmh hh.2
      refine ⟨h 0 1, ?_, hs.symm⟩
      rw [hs, action_of_shear _ p.property] at he
      have hz : horizontal q.val = horizontal p.val + embedding (h 0 1) := by
        rw [← he]
        apply Complex.ext <;> simp [horizontal, translate]
      have hZ : embedding (h 0 1) = horizontal q.val - horizontal p.val := by rw [hz]; abel
      change ‖embedding (h 0 1)‖ ≤ B + B
      rw [hZ]
      exact (norm_sub_le _ _).trans (add_le_add (hB q (Or.inr hq)) (hB p (Or.inl hp)))
    apply (hpos.union hzero).subset
    intro h hh
    by_cases hc : h 1 0 = 0
    · exact Or.inr ⟨hh, hc⟩
    · exact Or.inl ⟨hh, hc⟩
  · apply Set.finite_empty.subset
    rintro h ⟨_, p, hp, _, _, _⟩
    exact False.elim (hne ⟨p, Or.inl hp⟩)


private theorem upper_open : IsOpen upper :=
  isOpen_lt continuous_const (continuous_apply 2)

private instance : LocallyCompactSpace Upper := upper_open.locallyCompactSpace

private instance : ContinuousConstSMul Group Upper where
  continuous_const_smul g := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp
      (fun p hp => (smooth_action g hp).1.continuousAt.continuousWithinAt)

private instance (H : Subgroup Group) : ContinuousConstSMul H Upper where
  continuous_const_smul h := continuous_const_smul (h.val : Group)

private theorem orbit_iff {H : Subgroup Group} (p q : Upper) :
    OrbitRelation H p q ↔ MulAction.orbitRel H Upper p q := by
  change (∃ h : Group, h ∈ H ∧ integralAction h p.val = q.val) ↔ ∃ h : H, h • q = p
  constructor
  · rintro ⟨h, hh, he⟩
    let a : H := ⟨h, hh⟩
    have ha : a • p = q := Subtype.ext he
    exact ⟨a⁻¹, by rw [← ha, inv_smul_smul]⟩
  · rintro ⟨h, he⟩
    refine ⟨(h⁻¹ : H).val, (h⁻¹ : H).property, ?_⟩
    have hr : h⁻¹ • p = q := by rw [← he, inv_smul_smul]
    exact congrArg Subtype.val hr

private def orbitHomeomorph (H : Subgroup Group) :
    OrbitSpace H ≃ₜ MulAction.orbitRel.Quotient H Upper :=
  Homeomorph.Quot.congrRight orbit_iff

private theorem project_eq {H : Subgroup Group} {p q : Upper} :
    project H p = project H q ↔ OrbitRelation H p q := by
  constructor
  · intro he
    apply (orbit_iff p q).mpr
    exact Quotient.exact (congrArg (orbitHomeomorph H) he)
  · exact Quot.sound

private theorem project_open (H : Subgroup Group) : IsOpenQuotientMap (project H) := by
  exact (orbitHomeomorph H).symm.isOpenQuotientMap.comp
    (MulAction.isOpenQuotientMap_quotientMk (Γ := H))

private theorem project_smul {H : Subgroup Group} (h : Group) (hh : h ∈ H) (p : Upper) :
    project H (h • p) = project H p :=
  ((project_eq (p := p) (q := h • p)).2 ⟨h, hh, rfl⟩).symm

private theorem quotient_charts {H : Subgroup Group} (hP : ProperAction H)
    (hF : FreeAction H) : QuotientCharts H := by
  let : ProperlyDiscontinuousSMul H Upper := { 
    finite_disjoint_inter_image {K L} hK hL := by
      apply ((hP K L hK hL).preimage Subtype.val_injective.injOn).subset
      rintro h ⟨_, ⟨p, hp, rfl⟩, hq⟩
      exact ⟨h.property, p, hp, h • p, hq, rfl⟩ }
  let : IsCancelSMul H Upper :=
    isCancelSMul_iff_eq_one_of_smul_eq.mpr fun h p he =>
      Subtype.ext (hF h.val h.property p (congrArg Subtype.val he))
  have ht : T2Space (OrbitSpace H) := (orbitHomeomorph H).symm.t2Space
  have hLH : IsLocalHomeomorph (project H) :=
    (orbitHomeomorph H).symm.isLocalHomeomorph.comp
      isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul
  refine ⟨ht, (project_open H).secondCountableTopology, ?_, ?_⟩
  · intro p
    obtain ⟨e, hp, he⟩ := hLH p
    refine ⟨e.source, e.open_source, hp, ?_⟩
    rw [he]
    exact e.isOpenEmbedding_restrict
  · intro p q he
    obtain ⟨h, hh, hh'⟩ := project_eq.mp he
    exact ⟨h, hh, hh', fun p hp => (smooth_action h hp).1.contDiffWithinAt,
      fun p hp => (smooth_action h hp).2⟩


/-- On the overlap of two lifted quotient charts, the unique representative
in the second chart is locally obtained by one fixed group element. -/
theorem quotient_chart_overlap : quotientChartOverlapStatement := by
  intro H hQ U V hU hV hVinj p q hp hq he
  obtain ⟨h, hh, hhp, hsmooth, hmetric⟩ := hQ.2.2.2 p q he
  let W := U ∩ (fun x : Upper => h • x) ⁻¹' V
  have hhp' : h • p = q := Subtype.ext hhp
  refine ⟨h, W, hh, hU.inter (hV.preimage (continuous_const_smul h)),
    ⟨hp, by change h • p ∈ V; rwa [hhp']⟩, fun _ hx => hx.1, hsmooth, ?_⟩
  intro x hx
  let y : V := ⟨h • x, hx.2⟩
  have hey : project H y.val = project H x := project_smul h hh x
  exact ⟨y, hey, rfl, fun y' hy' => hVinj.injective (hy'.trans hey.symm),
    hmetric x.val x.property⟩

private theorem height_of_triangular {g : Group} (hc : g 1 0 = 0) {p : Coordinates}
    (hp : p ∈ upper) : integralAction g p 2 = p 2 := by
  have hd := det_entries g
  rw [hc, mul_zero, sub_zero] at hd
  have hne₀ : g 0 0 ≠ 0 := by intro he; rw [he, zero_mul] at hd; norm_num at hd
  have hne₁ : g 1 1 ≠ 0 := by intro he; rw [he, mul_zero] at hd; norm_num at hd
  have h₀ := normSq_ge_one hne₀
  have h₁ := normSq_ge_one hne₁
  have hm : normSquared (embedding (g 0 0)) * normSquared (embedding (g 1 1)) = 1 := by
    unfold normSquared
    rw [← mul_pow, ← norm_mul, ← map_mul, hd, map_one, norm_one, one_pow]
  have hb := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ normSquared (embedding (g 1 1)) by linarith)
  rw [hm, one_mul] at hb
  rw [height g hp, hc, map_zero, zero_mul, zero_add, le_antisymm hb h₁]
  simp [normSquared]

private theorem shear_zero : upperShear 0 = 1 := by
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upperShear, SpecialLinearGroup.coe_one]

private theorem shear_add (a b : Integer) :
    upperShear (a + b) = upperShear a * upperShear b := by
  apply SpecialLinearGroup.ext
  intro i j
  change _ = ((upperShear a).val * (upperShear b).val) i j
  fin_cases i <;> fin_cases j <;> simp [upperShear, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem shear_neg (a : Integer) : upperShear (-a) = (upperShear a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← shear_add, neg_add_cancel, shear_zero]

private def cuspLattice (H : Subgroup Group) (g : Group) : AddSubgroup ℂ where
  carrier := {z | ∃ t : Integer, embedding t = z ∧ g * upperShear t * g⁻¹ ∈ H}
  zero_mem' := ⟨0, map_zero _, by simp [shear_zero]⟩
  add_mem' := by
    rintro x y ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    refine ⟨a + b, map_add _ _ _, ?_⟩
    simpa [shear_add, mul_assoc] using H.mul_mem ha hb
  neg_mem' := by
    rintro x ⟨a, rfl, ha⟩
    refine ⟨-a, map_neg _ _, ?_⟩
    simpa [shear_neg, mul_assoc] using H.inv_mem ha

private theorem cusp_lattice_at {H : Subgroup Group} {m : Integer} (hm : m ≠ 0)
    (htrans : ∀ t : Integer, m ∣ t → ∀ g : Group, g * upperShear t * g⁻¹ ∈ H)
    (g : Group) : LatticeAt H m g (cuspLattice H g) := by
  let Λ := cuspLattice H g
  have hper (t : Integer) (ht : m ∣ t) : embedding t ∈ Λ := ⟨t, rfl, htrans t ht g⟩
  refine ⟨?_, ?_, fun _ => Iff.rfl, hper⟩
  · rw [discreteTopology_iff_isOpen_singleton_zero]
    have he : ({0} : Set Λ) = Subtype.val ⁻¹' Metric.ball (0 : ℂ) 1 := by
      ext z
      constructor
      · rintro (hz : z = 0)
        rw [hz]
        exact Metric.mem_ball_self zero_lt_one
      · intro hz
        apply Set.mem_singleton_iff.mpr
        apply Subtype.ext
        obtain ⟨t, ht, _⟩ := z.property
        by_contra he
        have htn : t ≠ 0 := by
          intro h
          apply he
          simpa [h] using ht.symm
        have hn := normSq_ge_one htn
        have hz' : ‖embedding t‖ < 1 := by
          simpa [Set.mem_preimage, Metric.mem_ball, dist_zero_right, ht] using hz
        have hn' := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hz'
        unfold normSquared at hn
        linarith
    rw [he]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  · let R := ‖embedding m‖ * (1 / Real.sqrt 3)
    let K : Set ℂ := Metric.closedBall 0 R
    have hK : IsCompact K := isCompact_closedBall _ _
    have hIm : QuotientAddGroup.mk (s := Λ) '' K = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
      have hmn : embedding m ≠ 0 := by simpa using embedding_injective.ne hm
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := Eis.covering_radius.1 (z / embedding m)
      refine ⟨z - embedding (m * t), ?_, ?_⟩
      · have he : z - embedding (m * t) = embedding m * (z / embedding m - embedding t) := by
          rw [map_mul, mul_sub]
          field_simp
        change dist (z - embedding (m * t)) 0 ≤ R
        rw [dist_zero_right, he, norm_mul]
        exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
      · apply QuotientAddGroup.eq_iff_sub_mem.mpr
        have h : embedding (m * t) ∈ Λ := hper _ (dvd_mul_right m t)
        convert Λ.neg_mem h using 1
        abel
    exact ⟨hIm ▸ hK.image (QuotientAddGroup.isOpenQuotientMap_mk (N := Λ)).continuous⟩


private theorem high_open (T : ℝ) : IsOpen (high T) :=
  isOpen_lt continuous_const ((continuous_apply 2).comp continuous_subtype_val)

private def highProduct (T : ℝ) (hT : 0 ≤ T) : ↥(high T) ≃ₜ ℂ × Set.Ioi T where
  toFun p := (horizontal p.val.val, ⟨p.val.val 2, p.property⟩)
  invFun x := ⟨⟨![x.1.re, x.1.im, x.2.val], hT.trans_lt x.2.property⟩, x.2.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv x := by
    apply Prod.ext
    · exact Complex.ext rfl rfl
    · rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_horizontal.comp (continuous_subtype_val.comp continuous_subtype_val)
    · exact ((continuous_apply 2).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have c₀ := Complex.continuous_re.comp (continuous_fst (X := ℂ) (Y := Set.Ioi T))
    have c₁ := Complex.continuous_im.comp (continuous_fst (X := ℂ) (Y := Set.Ioi T))
    have c₂ := continuous_subtype_val.comp (continuous_snd (X := ℂ) (Y := Set.Ioi T))
    fin_cases i
    exacts [c₀, c₁, c₂]

private theorem cusp_image (H : Subgroup Group) (g : Group) (T : ℝ) :
    cuspRegion H g T = (fun p : Upper => project H (g • p)) '' high T := by
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, congrArg (project H) (Subtype.ext hq.symm)⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, g • p, rfl, rfl⟩

private theorem cusp_open (H : Subgroup Group) (g : Group) (T : ℝ) :
    IsOpen (cuspRegion H g T) := by
  rw [cusp_image]
  exact ((project_open H).isOpenMap.comp (isOpenMap_smul g)) _ (high_open T)

private def cuspProject (H : Subgroup Group) (g : Group) (T : ℝ) :
    ↥(high T) → cuspRegion H g T :=
  fun p => ⟨project H (g • p.val), p.val, p.property, g • p.val, rfl, rfl⟩

private theorem cusp_project_open_quotient (H : Subgroup Group) (g : Group) (T : ℝ) :
    IsOpenQuotientMap (cuspProject H g T) := by
  constructor
  · rintro ⟨x, p, hp, q, hq, he⟩
    refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
    exact (congrArg (project H) (Subtype.ext hq.symm)).trans he
  · exact (((project_open H).continuous.comp (continuous_const_smul g)).comp
      continuous_subtype_val).subtype_mk _
  · exact (((project_open H).isOpenMap.comp (isOpenMap_smul g)).domRestrict
      (high_open T)).subtype_mk _

private def torusProject (H : Subgroup Group) (g : Group) (T : ℝ) :
    ↥(high T) → (ℂ ⧸ cuspLattice H g) × Set.Ioi T :=
  fun p => (QuotientAddGroup.mk (horizontal p.val.val), ⟨p.val.val 2, p.property⟩)

private theorem torus_project_open_quotient (H : Subgroup Group) (g : Group) (T : ℝ)
    (hT : 0 ≤ T) : IsOpenQuotientMap (torusProject H g T) :=
  (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).comp
    (highProduct T hT).isOpenQuotientMap

private theorem cusp_project_eq_iff {H : Subgroup Group} (hH : HighIdentifications H)
    (g : Group) {T : ℝ} (hT : 2 ≤ T) (p q : ↥(high T)) :
    torusProject H g T p = torusProject H g T q ↔ cuspProject H g T p = cuspProject H g T q := by
  have hp : p.val ∈ high 2 := hT.trans_lt p.property
  have hq : q.val ∈ high 2 := hT.trans_lt q.property
  constructor
  · intro he
    have hz : horizontal q.val.val - horizontal p.val.val ∈ cuspLattice H g :=
      QuotientAddGroup.eq_iff_sub_mem.mp (congrArg Prod.fst he.symm)
    have hy : p.val.val 2 = q.val.val 2 := congrArg (fun x => x.2.val) he
    obtain ⟨t, ht, hh⟩ := hz
    have htr : translate t p.val.val = q.val.val := by
      have ez : horizontal p.val.val + embedding t = horizontal q.val.val := by rw [ht]; abel
      funext i
      fin_cases i
      · exact congrArg Complex.re ez
      · exact congrArg Complex.im ez
      · exact hy
    have hshear : upperShear t • p.val = q.val :=
      Subtype.ext ((action_of_shear t p.val.property).trans htr)
    apply Subtype.ext
    apply project_eq.mpr
    refine ⟨g * upperShear t * g⁻¹, hh, ?_⟩
    have ha : (g * upperShear t * g⁻¹) • (g • p.val) = g • q.val := by
      simp [mul_smul, hshear]
    exact congrArg Subtype.val ha
  · intro he
    have he' : project H (g • p.val) = project H (g • q.val) := congrArg Subtype.val he
    obtain ⟨h, hh, hk⟩ := project_eq.mp he'
    have hk' : h • (g • p.val) = g • q.val := Subtype.ext hk
    have ha : (g⁻¹ * h * g) • p.val = q.val := by
      rw [mul_smul, mul_smul, hk', inv_smul_smul]
    obtain ⟨t, ht, ht'⟩ := hH g h hh p.val q.val hp hq (congrArg Subtype.val ha)
    apply Prod.ext
    · symm
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have hz : horizontal q.val.val - horizontal p.val.val = embedding t := by
        rw [ht']
        apply Complex.ext <;> simp [horizontal, translate]
      rw [hz]
      refine ⟨t, rfl, ?_⟩
      rw [← ht]
      simpa [mul_assoc] using hh
    · exact Subtype.ext (congrFun ht' 2).symm

private theorem cusp_coordinates {H : Subgroup Group} (hH : HighIdentifications H)
    (g : Group) {T : ℝ} (hT : 2 ≤ T) : CuspCoordinates H g T (cuspLattice H g) := by
  have hf := (torus_project_open_quotient H g T (by linarith)).isQuotientMap
  have hg := (cusp_project_open_quotient H g T).isQuotientMap
  let e := Homeomorph.Quotient.congrRight
    (r := Setoid.ker (torusProject H g T)) (r' := Setoid.ker (cuspProject H g T))
    (cusp_project_eq_iff hH g hT)
  let ef : Quotient (Setoid.ker (torusProject H g T)) ≃ₜ
      (ℂ ⧸ cuspLattice H g) × Set.Ioi T := Topology.IsQuotientMap.homeomorph (f := ⟨torusProject H g T, hf.continuous⟩) hf
  let eg : Quotient (Setoid.ker (cuspProject H g T)) ≃ₜ
      cuspRegion H g T := Topology.IsQuotientMap.homeomorph (f := ⟨cuspProject H g T, hg.continuous⟩) hg
  refine ⟨ef.symm.trans (e.trans eg), ?_⟩
  intro p hp q hq
  let p' : ↥(high T) := ⟨p, hp⟩
  have he : ef (Quotient.mk _ p') = torusProject H g T p' := rfl
  have he' : ef.symm (torusProject H g T p') = Quotient.mk _ p' := ef.symm_apply_eq.mpr he
  change (eg (e (ef.symm (torusProject H g T p')))).val = project H q
  rw [he']
  exact congrArg (project H) (Subtype.ext hq.symm)

private theorem cusp_eq_of_overlap {H : Subgroup Group} {g a : Group} {T : ℝ}
    (hT : 2 ≤ T) (h : (cuspRegion H g T ∩ cuspRegion H a T).Nonempty) :
    cuspRegion H g T = cuspRegion H a T := by
  obtain ⟨x, hx, hx'⟩ := h
  rw [cusp_image] at hx hx'
  obtain ⟨p, hp, he⟩ := hx
  obtain ⟨q, hq, he'⟩ := hx'
  obtain ⟨k, hk, hka⟩ := project_eq.mp (he.trans he'.symm)
  have hka' : k • (g • p) = a • q := Subtype.ext hka
  let b := a⁻¹ * k * g
  have hb : b • p = q := by
    simp only [b, mul_smul, hka', inv_smul_smul]
  have hc : b 1 0 = 0 :=
    high_c_eq_zero (hT.trans_lt hp) (hT.trans_lt hq) (congrArg Subtype.val hb)
  have hc' : (b⁻¹) 1 0 = 0 := by rw [(inv_entries b).1, hc, neg_zero]
  have heq (s : Upper) : project H (a • (b • s)) = project H (g • s) := by
    simpa [b, mul_smul] using project_smul k hk (g • s)
  rw [cusp_image, cusp_image]
  apply Set.Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨b • s, ?_, heq s⟩
    change T < integralAction b s.val 2
    rwa [height_of_triangular hc s.property]
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨b⁻¹ • s, ?_, ?_⟩
    · change T < integralAction b⁻¹ s.val 2
      rwa [height_of_triangular hc' s.property]
    · simpa using (heq (b⁻¹ • s)).symm

private theorem cusp_eq_of_same_coset {H : Subgroup Group} [H.Normal]
    {g a : Group} {T : ℝ} (h : (g : Group ⧸ H) = a) :
    cuspRegion H g T = cuspRegion H a T := by
  have hh := QuotientGroup.eq_iff_div_mem.mp h
  have he (p : Upper) : project H (g • p) = project H (a • p) := by
    simpa [div_eq_mul_inv, mul_smul] using project_smul (g / a) hh (a • p)
  simp_rw [cusp_image, he]

private def truncatedBox (T : ℝ) : Set Coordinates :=
  Set.Icc ![-1, -1, 1 / 2] ![1, 1, T]

private theorem truncatedBox_upper (T : ℝ) : truncatedBox T ⊆ upper := by
  intro p hp
  exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hp.1 2)

private theorem truncatedBox_compact (T : ℝ) :
    IsCompact (Subtype.val ⁻¹' truncatedBox T : Set Upper) :=
  IsEmbedding.subtypeVal.isInducing.isCompact_preimage' isCompact_Icc
    (by simpa using truncatedBox_upper T)

private theorem mem_truncatedBox {p : Upper} {T : ℝ}
    (hz : normSquared (horizontal p.val) ≤ 1 / 3) (hy : 2 / 3 ≤ p.val 2 ^ 2)
    (hT : p.val 2 ≤ T) : p.val ∈ truncatedBox T := by
  have hnorm : ‖horizontal p.val‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    unfold normSquared at hz
    linarith
  have hx₀ := abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)
  have hx₁ := abs_le.mp ((Complex.abs_im_le_norm _).trans hnorm)
  have hlow : (1 : ℝ) / 2 ≤ p.val 2 := by
    apply (sq_le_sq₀ (by norm_num) p.property.le).mp
    linarith
  constructor <;> intro i <;> fin_cases i
  exacts [hx₀.1, hx₁.1, hlow, hx₀.2, hx₁.2, hT]

private theorem compact_core_and_ends {H : Subgroup Group} [H.Normal] [H.FiniteIndex]
    {m : Integer} (hm : m ≠ 0)
    (htrans : ∀ t : Integer, m ∣ t → ∀ g : Group, g * upperShear t * g⁻¹ ∈ H)
    (hH : HighIdentifications H) : CompactCoreAndEnds H m := by
  intro T hT
  obtain ⟨r, hr⟩ := (QuotientGroup.mk_surjective (s := H)).hasRightInverse
  let C : Set (Set (OrbitSpace H)) := Set.range (fun g : Group => cuspRegion H g T)
  have hC : C.Finite := by
    apply (Set.finite_range fun c : Group ⧸ H => cuspRegion H (r c) T).subset
    rintro _ ⟨g, rfl⟩
    exact ⟨(g : Group ⧸ H), cusp_eq_of_same_coset (hr g)⟩
  let : Fintype C := hC.fintype
  let n := Fintype.card C
  let e : Fin n ≃ C := (Fintype.equivFin C).symm
  have hex (i : Fin n) : ∃ g : Group, cuspRegion H g T = (e i).val := (e i).property
  choose g hg using hex
  refine ⟨n, g, cuspLattice H ∘ g, fun i =>
    ⟨cusp_lattice_at hm htrans (g i), cusp_open H (g i) T, cusp_coordinates hH (g i) hT⟩,
    ?_, ?_⟩
  · intro i j hij
    by_contra h
    have he := cusp_eq_of_overlap hT (Set.not_disjoint_iff_nonempty_inter.mp h)
    rw [hg i, hg j] at he
    exact hij (e.injective (Subtype.ext he))
  · let B : Set Upper := Subtype.val ⁻¹' truncatedBox T
    let K : Set (OrbitSpace H) :=
      ⋃ c : Group ⧸ H, (fun p : Upper => project H (r c • p)) '' B
    have hK : IsCompact K := isCompact_iUnion fun c =>
      (truncatedBox_compact T).image ((project_open H).continuous.comp (continuous_const_smul (r c)))
    apply hK.of_isClosed_subset ((isOpen_iUnion fun i => cusp_open H (g i) T).isClosed_compl)
    intro x hx
    obtain ⟨p, rfl⟩ := Quot.mk_surjective x
    obtain ⟨a, _, _, hz, hy⟩ := height_reduction p.val p.property
    let q := a • p
    let c : Group ⧸ H := (a⁻¹ : Group)
    have hq : a⁻¹ • q = p := inv_smul_smul _ _
    have hrep : project H (r c • q) = project H p := by
      have hh := QuotientGroup.eq_iff_div_mem.mp (hr c)
      simpa [c, q, div_eq_mul_inv, mul_smul] using project_smul (r c / a⁻¹) hh (a⁻¹ • q)
    by_cases hhigh : q ∈ high T
    · exfalso
      apply hx
      have hi : cuspRegion H a⁻¹ T ∈ C := ⟨a⁻¹, rfl⟩
      let i := e.symm ⟨cuspRegion H a⁻¹ T, hi⟩
      have he : cuspRegion H (g i) T = cuspRegion H a⁻¹ T :=
        (hg i).trans (congrArg Subtype.val (e.apply_symm_apply _))
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [he, cusp_image]
      exact ⟨q, hhigh, congrArg (project H) hq⟩
    · apply Set.mem_iUnion.mpr
      refine ⟨c, q, mem_truncatedBox hz hy ?_, hrep⟩
      exact le_of_not_gt hhigh

private theorem geometry_of_congruence {H : Subgroup Group} {m : Integer}
    (hle : H ≤ (reducedGroup m).ker) (hm : level ∣ m) (hm' : m ≠ 0)
    (hN : H.Normal) (hI : H.FiniteIndex)
    (htrans : ∀ t : Integer, m ∣ t → ∀ g : Group, g * upperShear t * g⁻¹ ∈ H) :
    Geometry H m := by
  have hF := free_of_congruence hle hm hN
  have hP := proper_of_congruence hle hm
  have hH := high_ids hle hm hN
  exact ⟨hF, hP, quotient_charts hP hF, hH, compact_core_and_ends hm' htrans hH⟩

private theorem kernel_quotient {m : Integer} (hm : level ∣ m) (hm' : m ≠ 0) :
    kernelQuotientStatement m := by
  intro ρ H _ _ he hN hI ht
  apply geometry_of_congruence _ hm hm' hN hI ht
  rw [he]
  exact inf_le_right

private theorem level_nonzero : level ≠ 0 := by
  rw [level_eq_nine]
  intro he
  have hz : embedding (9 : Integer) = 0 := by rw [he, map_zero]
  rw [show embedding (9 : Integer) = (9 : ℂ) from map_ofNat _ _] at hz
  norm_num at hz

theorem base_kernel_quotient : baseKernelQuotientStatement :=
  kernel_quotient dvd_rfl level_nonzero

theorem common_kernel_quotient : commonKernelQuotientStatement :=
  fun π => kernel_quotient (dvd_mul_right level π.val) (mul_ne_zero level_nonzero π.property.2.ne_zero)

theorem base_quotient : baseQuotientStatement := by
  intro ν
  obtain ⟨ρ, H, hM, hR, he, hn, hi, ht, hf⟩ := ZSeries.base_normal_subgroup ν
  exact ⟨ρ, H, hM, hR, he, hn, hi, ht, hf, base_kernel_quotient ρ H hM hR he hn hi ht⟩

theorem common_quotient : commonQuotientStatement := by
  intro ν π
  obtain ⟨ρ, H, hM, hR, he, hn, hi, ht, hf⟩ := ZSeries.common_normal_subgroup ν π
  exact ⟨ρ, H, hM, hR, he, hn, hi, ht, hf, common_kernel_quotient π ρ H hM hR he hn hi ht⟩

end
end LocalUniformity.Eisenstein.ZQuotient
