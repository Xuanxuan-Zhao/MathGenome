import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C06_DITZIAN_FIRST
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C06_COSINE_TRANSPORT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C06_MODULUS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.WeightedModulus

namespace JointExpansions.AN13
open Real Periodic

private lemma fold (x y : ℝ) :
    |arccos (cos x) - arccos (cos y)| ≤ |x-y| := by
  let d := arccos (cos x) - arccos (cos y)
  have hd : |d| ≤ π := by
    unfold d
    exact abs_le.mpr (by constructor <;> linarith [arccos_nonneg (cos x), arccos_nonneg (cos y), arccos_le_pi (cos x), arccos_le_pi (cos y)])
  change |d| ≤ _
  by_cases h : |x-y| ≤ π
  · rw [← arccos_cos (abs_nonneg d) hd, ← arccos_cos (abs_nonneg _) h]
    apply antitone_arccos
    have hs (z : ℝ) : sin (arccos (cos z)) = |sin z| := by
      rw [sin_arccos, show 1 - cos z ^ 2 = sin z ^ 2 by linarith [sin_sq_add_cos_sq z],
        sqrt_sq_eq_abs]
    unfold d
    rw [cos_abs, cos_abs, cos_sub, cos_sub, cos_arccos (neg_one_le_cos _) (cos_le_one _),
      cos_arccos (neg_one_le_cos _) (cos_le_one _), hs, hs, ← abs_mul]
    exact add_le_add le_rfl (le_abs_self _)
  exact hd.trans (le_of_not_ge h)

private lemma geometry (u v : SymmInterval) (hu : v.val ≤ u.val) :
    let d := arccos v.val - arccos u.val
    let w := endpointWeight ((u.val + v.val)/2)
    √2 / π * d * w ≤ u.val - v.val ∧ u.val - v.val ≤ d * w := by
  let a := (arccos u.val + arccos v.val)/2
  let b := (arccos v.val - arccos u.val)/2
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (antitone_arccos hu)) (by norm_num)
  have ha : b ≤ a := by dsimp [a,b]; linarith [arccos_nonneg u.val]
  have hc : a + b ≤ π := by dsimp [a,b]; linarith [arccos_le_pi v.val]
  have sb := sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
  have sa : sin b ≤ sin a := by
    by_cases h : a ≤ π / 2
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h ha
    rw [← sin_pi_sub a]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have U : cos a * cos b + sin a * sin b = u.val := by
    rw [← cos_sub, show a-b = arccos u.val by dsimp [a,b]; ring,
      cos_arccos u.property.1 u.property.2]
  have V : cos a * cos b - sin a * sin b = v.val := by
    rw [← cos_add, show a+b = arccos v.val by dsimp [a,b]; ring,
      cos_arccos v.property.1 v.property.2]
  have id : 1 - ((u.val + v.val)/2)^2 = sin a ^ 2 + cos a ^ 2 * sin b ^ 2 := by
    rw [show (u.val + v.val)/2 = cos a * cos b by linarith]
    rw [show sin a ^ 2 = 1 - cos a ^ 2 by linarith [sin_sq_add_cos_sq a],
      show sin b ^ 2 = 1 - cos b ^ 2 by linarith [sin_sq_add_cos_sq b]]
    ring
  let w := endpointWeight ((u.val + v.val)/2)
  have sn := sb.trans sa
  have lo : sin a ≤ w := le_sqrt_of_sq_le (by rw [id]; exact le_add_of_nonneg_right (by positivity))
  have hi : w ≤ √2 * sin a := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [id, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have c : cos a ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq a]
    nlinarith [mul_le_mul_of_nonneg_right c (sq_nonneg (sin b)), pow_le_pow_left₀ sb sa 2]
  change √2 / π * _ * w ≤ _ ∧ _ ≤ _ * w
  rw [show arccos v.val - arccos u.val = 2*b by dsimp [b]; ring,
    show u.val - v.val = 2*sin a*sin b by linarith]
  constructor
  · calc
      _ ≤ √2 / π * (2*b) * (√2 * sin a) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 2*sin a*(2/π*b) := by
        rw [show √2 / π * (2*b) * (√2 * sin a) = (√2)^2 * (2/π*b) * sin a by ring,
          sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_sin hb (by linarith)) (by positivity)
  · nlinarith only [mul_le_mul_of_nonneg_left (sin_le hb) sn, mul_le_mul_of_nonneg_left lo hb]

variable {𝕂 : Type} [RCLike 𝕂] (f : C(SymmInterval, 𝕂)) {t : ℝ}

private lemma firstLub (ht : 0 < t) :
    IsLUB {y | ∃ (x : SymmInterval) (h : ℝ), weightedAdmissible 1 t x h ∧
      y = ‖f (intervalPoint (x.val + h * endpointWeight x / 2)) -
        f (intervalPoint (x.val - h * endpointWeight x / 2))‖} (firstWeightedModulus f t) := by
  apply isLUB_csSup
  · let x : SymmInterval := ⟨1, neg_le_self zero_le_one, le_rfl⟩
    exact ⟨_, x, t, (weightedAdmissible_endpoints 1 t x t ht le_rfl (.inr rfl)).1, rfl⟩
  · refine ⟨‖f‖ + ‖f‖, ?_⟩
    rintro _ ⟨x,h,_,rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))

private lemma firstPos (ht : 0 < t) : 0 ≤ firstWeightedModulus f t := by
  let x : SymmInterval := ⟨1, neg_le_self zero_le_one, le_rfl⟩
  have h := (weightedAdmissible_endpoints 1 t x t ht le_rfl (.inr rfl)).1
  exact le_trans (norm_nonneg _) ((firstLub f ht).1 ⟨x,t,h,rfl⟩)

private lemma ordered (ht : 0 < t) (u v : SymmInterval) (hu : v.val ≤ u.val)
    (hd : arccos v.val - arccos u.val ≤ t) :
    ‖f u - f v‖ ≤ firstWeightedModulus f t := by
  rcases hu.eq_or_lt with e|e
  · rw [Subtype.ext e, sub_self, norm_zero]
    exact firstPos f ht
  let x : SymmInterval := ⟨(u.val + v.val)/2, by
    constructor <;> linarith [u.property.2, v.property.1]⟩
  have g : u.val - v.val ≤ (arccos v.val - arccos u.val) * endpointWeight x :=
    (geometry u v hu).2
  have hw : 0 < endpointWeight x := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (antitone_arccos hu)) h]
  let h := (u.val - v.val) / endpointWeight x
  have H : h * endpointWeight x = u.val - v.val := div_mul_cancel₀ _ hw.ne'
  have U : x.val + h * endpointWeight x / 2 = u.val := by rw [H]; dsimp [x]; ring
  have V : x.val - h * endpointWeight x / 2 = v.val := by rw [H]; dsimp [x]; ring
  have ha : weightedAdmissible 1 t x h := by
    refine ⟨div_pos (sub_pos.mpr e) hw, ((div_le_iff₀ hw).mpr g).trans hd, ?_⟩
    rw [Nat.cast_one, one_mul, U, V]
    exact ⟨v.property,u.property⟩
  apply (firstLub f ht).1
  refine ⟨x,h,ha,?_⟩
  rw [U,V,intervalPoint, Set.projIcc_of_mem _ u.property,
    Set.projIcc_of_mem _ v.property]

private lemma angularLower (ht : 0 < t) :
    modulusSup 1 (cosineLift 𝕂 f) t ≤ firstWeightedModulus f t := by
  letI : Nonempty {h : ℝ // |h| ≤ t} := ⟨0, by simpa using ht.le⟩
  apply ciSup_le
  intro h
  apply (ContinuousMap.norm_le _ (firstPos f ht)).2
  intro z
  induction z using QuotientAddGroup.induction_on with
  | _ x =>
    unfold Specs.JointExpansions.AN13.Periodic.differenceSup
    rw [pow_one]
    change ‖f (cosPoint ((x : AngleCircle) + (h.val : AngleCircle))) -
      f (cosPoint (x : AngleCircle))‖ ≤ _
    rw [← AddCircle.coe_add]
    let u := cosPoint ((x+h.val : ℝ) : AngleCircle)
    let v := cosPoint (x : AngleCircle)
    have H : |arccos u.val - arccos v.val| ≤ t := by
      dsimp only [u,v]
      rw [cosineAngle,cosineAngle]
      exact (fold _ _).trans (by simpa using h.property)
    rcases le_total v.val u.val with e|e
    · exact ordered f ht u v e (by linarith [(abs_le.mp H).1])
    rw [norm_sub_rev]
    exact ordered f ht v u e (abs_le.mp H).2

private lemma angularPair (u v : SymmInterval)
    (hd : |arccos v.val - arccos u.val| ≤ t) :
    ‖f u - f v‖ ≤ modulusSup 1 (cosineLift 𝕂 f) t := by
  let h : {h : ℝ // |h| ≤ t} := ⟨_,hd⟩
  let g := cosineLift 𝕂 f
  have bd : BddAbove (Set.range (fun k : {h : ℝ // |h| ≤ t} =>
      ‖differenceSup 1 k.val g‖)) := by
    refine ⟨‖g‖ + ‖g‖, ?_⟩
    rintro _ ⟨k,rfl⟩
    change ‖differenceSup 1 k.val g‖ ≤ _
    unfold differenceSup Specs.JointExpansions.AN13.Periodic.differenceSup
    rw [pow_one]
    change ‖translateSup k.val g - g‖ ≤ _
    exact (norm_sub_le _ _).trans (by rw [norm_translateSup])
  apply le_trans _ (le_ciSup bd h)
  apply le_trans _ ((differenceSup 1 h.val g).norm_coe_le_norm
    ((arccos u.val : ℝ) : AngleCircle))
  unfold differenceSup Specs.JointExpansions.AN13.Periodic.differenceSup
  rw [pow_one, norm_sub_rev]
  change _ ≤ ‖f (cosPoint ((arccos u.val : AngleCircle) + (h.val : AngleCircle))) -
    f (cosPoint (arccos u.val : AngleCircle))‖
  have H (x : SymmInterval) : cosPoint (arccos x.val : AngleCircle) = x :=
    Subtype.ext ((cosineAngle _).trans (cos_arccos x.property.1 x.property.2))
  rw [← AddCircle.coe_add, show arccos u.val + h.val = arccos v.val by dsimp [h]; ring, H, H]

private lemma angularUpper (ht : 0 < t) :
    firstWeightedModulus f t ≤ modulusSup 1 (cosineLift 𝕂 f) (π / √2 * t) := by
  apply (firstLub f ht).2
  rintro _ ⟨x,h,ha,rfl⟩
  obtain ⟨hp,hh,hl,hr⟩ := ha
  rw [Nat.cast_one, one_mul] at hl hr
  let u : SymmInterval := ⟨_,hr⟩
  let v : SymmInterval := ⟨_,hl⟩
  unfold intervalPoint
  rw [Set.projIcc_of_mem _ hr, Set.projIcc_of_mem _ hl]
  apply angularPair f u v
  have H : u.val - v.val = h * endpointWeight x := by dsimp [u,v]; ring
  have hw : 0 ≤ endpointWeight x := sqrt_nonneg _
  have hu : v.val ≤ u.val := sub_nonneg.mp (H.symm ▸ mul_nonneg hp.le hw : 0 ≤ u.val - v.val)
  rw [abs_of_nonneg (sub_nonneg.mpr (antitone_arccos hu))]
  rcases hw.eq_or_lt with e|e
  · rw [← e, mul_zero] at H
    rw [sub_eq_zero.mp H, sub_self]
    positivity
  have G := (geometry u v hu).1
  rw [show (u.val + v.val)/2 = x.val by dsimp [u,v]; ring, H] at G
  have K := (le_of_mul_le_mul_right G e).trans hh
  calc
    _ = π / √2 * (√2 / π * (arccos v.val - arccos u.val)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left K (by positivity)

theorem firstComparison : Expected.firstComparison := by
  intro 𝕂 inst f t ht
  refine ⟨angularLower f ht, angularUpper f ht, (angularUpper f ht).trans ?_⟩
  have H := (modulusSup_bounds 1 le_rfl (cosineLift 𝕂 f) (π / √2 * t) t
    (by positivity) ht).1
  rw [mul_div_cancel_right₀ _ ht.ne', pow_one] at H
  exact H

private lemma transfer {A B : ℝ} (hA : 0 < A)
    (H : Expected.angularBounds 1 A B (fun k => algebraicErrorSup k f)
      (modulusSup 1 (cosineLift 𝕂 f))) :
    Expected.angularBounds 1 A ((1 + π / √2) * B) (fun k => algebraicErrorSup k f)
      (firstWeightedModulus f) := by
  have hc : 0 < 1 + π / √2 := by positivity
  have hpos (n : ℕ) (hn : 1 ≤ n) : 0 < 1 / (n : ℝ) := by
    have : 0 < n := hn
    positivity
  refine ⟨fun n hn => (H.1 n hn).trans (mul_le_mul_of_nonneg_left
    (firstComparison f _ (hpos n hn)).1 hA.le), ?_, ?_⟩
  · intro n hn
    apply (firstComparison f _ (hpos n hn)).2.2.trans
    exact (mul_le_mul_of_nonneg_left (H.2.1 n hn) hc.le).trans (by
      simp only [mul_assoc, le_refl])
  intro α ha hb
  refine (H.2.2 α ha hb).trans ?_
  constructor
  · rintro ⟨D,hD,h⟩
    refine ⟨_, mul_pos hc hD, fun t ht h1 => ?_⟩
    rw [mul_assoc]
    exact (firstComparison f t ht).2.2.trans (mul_le_mul_of_nonneg_left (h t ht h1) hc.le)
  · rintro ⟨D,hD,h⟩
    exact ⟨D,hD,fun t ht h1 => (firstComparison f t ht).1.trans (h t ht h1)⟩

theorem firstEstimates : Expected.firstEstimates := by
  obtain ⟨A,B,hA,hB,R,C,_⟩ := cosineEstimates 1 le_rfl
  exact ⟨A,(1 + π / √2) * B,hA,by positivity,
    fun f => transfer f hA (R f), fun f => transfer f hA (C f)⟩

end JointExpansions.AN13
