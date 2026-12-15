import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineSignedEmbedding
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeTransfer
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.DistinguishedFactors
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
open LocalUniformity (ShortInterval primeBand primeBandCount finiteAverage)
open LocalUniformity.Box (cyclicExtend)
open LocalUniformity.CubeSpec (groupGowers)
open private interval_cast_inj cyclicExtend_apply cyclicExtend_eq_zero
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

namespace OrdinaryV89.AffineSignedEmbedding

open AffineSignedEmbeddingSpec

noncomputable section

abbrev modulus := @AffineSignedEmbeddingSpec.modulus
abbrev primeIndices := AffineSignedEmbeddingSpec.primeIndices
abbrev addresses := AffineSignedEmbeddingSpec.addresses
abbrev innerMean := @AffineSignedEmbeddingSpec.innerMean
abbrev groupMean := @AffineSignedEmbeddingSpec.groupMean

private abbrev maxSlope {l : ℕ} (d : Fin l → ℤ) : ℕ :=
  Finset.univ.sup (fun j => (d j).natAbs)

private theorem slope_le_max {l : ℕ} (d : Fin l → ℤ) (j : Fin l) :
    (d j).natAbs ≤ maxSlope d :=
  Finset.le_sup (f := fun j => (d j).natAbs) (Finset.mem_univ j)

theorem signedSlopeUnit : signedSlopeUnitStatement := by
  intro l P d j hj
  let A := 20 * (l + 2).factorial * (1 + maxSlope d).factorial * P
  have hd : (d j).natAbs ∣ (1 + maxSlope d).factorial :=
    Nat.dvd_factorial (Int.natAbs_pos.mpr hj) (by have := slope_le_max d j; omega)
  have hA : (d j).natAbs ∣ A :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  have hu : IsUnit ((d j).natAbs : ZMod (A + 1)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_add_iff_right hA).2 (Nat.coprime_one_right _)
  change IsUnit (d j : ZMod (A + 1))
  obtain he | he := Int.natAbs_eq (d j)
  · rw [he, Int.cast_natCast]
    exact hu
  · rw [he, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

private theorem modulus_room {l P : ℕ} (d : Fin l → ℤ) :
    10 * ((1 + maxSlope d) * P) < modulus d P := by
  change _ < 20 * (l + 2).factorial * (1 + maxSlope d).factorial * P + 1
  have h₁ : 10 ≤ 20 * (l + 2).factorial := by
    have := Nat.factorial_pos (l + 2)
    omega
  have h₂ := Nat.mul_le_mul h₁ (Nat.self_le_factorial (1 + maxSlope d))
  calc
    _ = (10 * (1 + maxSlope d)) * P := by rw [Nat.mul_assoc]
    _ ≤ (20 * (l + 2).factorial * (1 + maxSlope d).factorial) * P :=
      Nat.mul_le_mul_right P h₂
    _ < _ := Nat.lt_succ_self _

private theorem block_eq (P : ℕ) :
    blockInterval P = AffineCubeTransferSpec.translatedBlock 0 P := by
  simp [blockInterval, AffineCubeTransferSpec.translatedBlock]

private theorem blockIntegers (P : ℕ) :
    (blockInterval P).integers = Finset.Ico (0 : ℤ) (P : ℤ) := by
  simpa [block_eq] using AffineCubeTransfer.translatedBlockIntegers 0 P

private theorem blockCard (P : ℕ) : (blockInterval P).integers.card = P :=
  by rw [block_eq, AffineCubeTransfer.translatedBlockCard]

private theorem mem_primeIndices {P : ℕ} {q : ℤ} :
    q ∈ primeIndices P ↔ ∃ p ∈ primeBand P, (p : ℤ) = q := by
  exact Finset.mem_map

private theorem primeIndices_bounds {P : ℕ} {q : ℤ} (hq : q ∈ primeIndices P) :
    (P : ℤ) < q ∧ q ≤ 2 * (P : ℤ) := by
  obtain ⟨p, hp, rfl⟩ := mem_primeIndices.mp hq
  have hp' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
  exact_mod_cast hp'

private def enclosingInterval {l : ℕ} (d : Fin l → ℤ) (P : ℕ) : ShortInterval :=
  let R := (1 + maxSlope d) * P
  AffineCubeTransferSpec.translatedBlock (-2 * (R : ℤ)) (5 * R)

private theorem enclosing_room {l P : ℕ} (d : Fin l → ℤ) :
    2 * (enclosingInterval d P).integers.card < modulus d P := by
  rw [enclosingInterval, AffineCubeTransfer.translatedBlockCard]
  have := modulus_room (P := P) d
  omega

private theorem le_enclosingRadius {l P : ℕ} (d : Fin l → ℤ) :
    P ≤ (1 + maxSlope d) * P := by
  simpa only [one_mul] using Nat.mul_le_mul_right P (show 1 ≤ 1 + maxSlope d by omega)

private theorem addresses_subset {l P : ℕ} (d : Fin l → ℤ) (j : Fin l) :
    addresses P (d j) ⊆ (enclosingInterval d P).integers := by
  intro a ha
  obtain ⟨⟨i, q⟩, hiq, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hi, hq⟩ := Finset.mem_product.mp hiq
  rw [blockIntegers, Finset.mem_Ico] at hi
  obtain ⟨hq₁, hq₂⟩ := primeIndices_bounds hq
  have hnorm : |d j| ≤ (maxSlope d : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast slope_le_max d j
  have hmul : |d j * q| ≤ (maxSlope d : ℤ) * (2 * (P : ℤ)) := by
    rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ q)]
    exact mul_le_mul hnorm hq₂ (by omega) (by positivity)
  have hR : (P : ℤ) ≤ (((1 + maxSlope d) * P : ℕ) : ℤ) := by
    exact_mod_cast le_enclosingRadius (P := P) d
  rw [abs_le] at hmul
  rw [enclosingInterval, AffineCubeTransfer.translatedBlockIntegers, Finset.mem_Ico]
  push_cast at hR ⊢
  constructor <;> nlinarith [hi.1, hi.2, hmul.1, hmul.2]

theorem addressEmbedding : addressEmbeddingStatement := by
  intro l P d j
  exact (interval_cast_inj (enclosingInterval d P) (enclosing_room d)).mono
    (addresses_subset d j)

private theorem block_room {l P : ℕ} (d : Fin l → ℤ) :
    2 * (blockInterval P).integers.card < modulus d P := by
  rw [blockCard]
  have := le_enclosingRadius (P := P) d
  have := modulus_room (P := P) d
  omega

private theorem primeEmbedding {l P : ℕ} (d : Fin l → ℤ) :
    Set.InjOn (fun q : ℤ => (q : ZMod (modulus d P))) (primeIndices P) := by
  apply (interval_cast_inj (enclosingInterval d P) (enclosing_room d)).mono
  intro q hq
  change q ∈ (enclosingInterval d P).integers
  obtain ⟨hlo, hhi⟩ := primeIndices_bounds hq
  have hR : (P : ℤ) ≤ (((1 + maxSlope d) * P : ℕ) : ℤ) := by
    exact_mod_cast le_enclosingRadius (P := P) d
  rw [enclosingInterval, AffineCubeTransfer.translatedBlockIntegers, Finset.mem_Ico]
  push_cast at hR ⊢
  omega

private theorem cyclicExtend_bounded {M : ℕ} {S : Finset ℤ} {f : ℤ → ℂ}
    (hinj : Set.InjOn (fun a : ℤ => (a : ZMod M)) S)
    (hf : ∀ a ∈ S, ‖f a‖ ≤ 1) (z : ZMod M) :
    ‖cyclicExtend M S f z‖ ≤ 1 := by
  by_cases hz : ∃ a ∈ S, (a : ZMod M) = z
  · obtain ⟨a, ha, rfl⟩ := hz
    rw [cyclicExtend_apply hinj ha]
    exact hf a ha
  · rw [cyclicExtend_eq_zero f hz, norm_zero]
    exact zero_le_one

private def cancellingPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

private theorem cancellingPhase_norm (z : ℂ) : ‖cancellingPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [cancellingPhase, hz]
  rw [cancellingPhase, ite_eq_right hz, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg z), norm_star, div_self (norm_ne_zero_iff.mpr hz)]

private theorem cancellingPhase_mul (z : ℂ) : cancellingPhase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [cancellingPhase, ite_eq_right hz, div_mul_eq_mul_div]
  change (starRingEnd ℂ z) * z / (‖z‖ : ℂ) = _
  rw [Complex.conj_mul']
  have hnorm : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  field_simp

-- Restrict the group sum to the product of the two supports and undo the casts.
private theorem mean_eq {l P : ℕ} (d : Fin l → ℤ) (f : ℤ → ℂ)
    (v : Fin l → ℤ → ℂ) (a : ℤ → ℂ) (hP : 0 < P) (hπ : 0 < primeBandCount P) :
    let M := modulus d P
    letI : NeZero M := ⟨Nat.succ_ne_zero _⟩
    let F := cyclicExtend M (blockInterval P).integers f
    let V := fun j => cyclicExtend M (addresses P (d j)) (v j)
    let w := cyclicExtend M (primeIndices P) a
    (∀ q ∈ primeIndices P,
        a q * innerMean P d f v q =
          ((P : ℂ) / (primeBandCount P : ℂ)) * (‖innerMean P d f v q‖ : ℂ)) →
    ((finiteAverage (primeBand P) (fun q => ‖innerMean P d f v (q : ℤ)‖) : ℝ) : ℂ) =
      ((M : ℂ) / (P : ℂ)) ^ 2 * groupMean d F w V := by
  classical
  dsimp only
  intro hphase
  let M := modulus d P
  let _ : NeZero M := ⟨Nat.succ_ne_zero _⟩
  let I := (blockInterval P).integers
  let Q := primeIndices P
  let e (iq : ℤ × ℤ) : ZMod M × ZMod M := (iq.1, iq.2)
  let F := cyclicExtend M I f
  let V := fun j => cyclicExtend M (addresses P (d j)) (v j)
  let w := cyclicExtend M Q a
  let K (iq : ZMod M × ZMod M) :=
    F iq.1 * w iq.2 * ∏ j, V j (iq.1 + (d j : ZMod M) * iq.2)
  change _ = ((M : ℂ) / (P : ℂ)) ^ 2 * finiteAverage Finset.univ K
  have hI := interval_cast_inj (blockInterval P) (block_room d)
  have hQ := primeEmbedding (P := P) d
  have hinj : Set.InjOn e (↑(I ×ˢ Q) : Set (ℤ × ℤ)) := by
    intro x hx y hy he
    obtain ⟨hxi, hxq⟩ := Finset.mem_product.mp hx
    obtain ⟨hyi, hyq⟩ := Finset.mem_product.mp hy
    exact Prod.ext (hI hxi hyi (congrArg Prod.fst he)) (hQ hxq hyq (congrArg Prod.snd he))
  have hzero (x : ZMod M × ZMod M) (hx : x ∉ (I ×ˢ Q).image e) : K x = 0 := by
    by_cases hi : ∃ i ∈ I, (i : ZMod M) = x.1
    · by_cases hq : ∃ q ∈ Q, (q : ZMod M) = x.2
      · obtain ⟨i, hi, hei⟩ := hi
        obtain ⟨q, hq, heq⟩ := hq
        exact (hx (Finset.mem_image.mpr ⟨(i,q), Finset.mem_product.mpr ⟨hi,hq⟩,
          Prod.ext hei heq⟩)).elim
      · have hw : w x.2 = 0 := cyclicExtend_eq_zero a hq
        simp [K, hw]
    · have hF : F x.1 = 0 := cyclicExtend_eq_zero f hi
      simp [K, hF]
  have hterm {i q : ℤ} (hi : i ∈ I) (hq : q ∈ Q) :
      K (e (i,q)) = a q * (f i * ∏ j, v j (i + d j * q)) := by
    change F (i : ZMod M) * w (q : ZMod M) *
      (∏ j, V j ((i : ZMod M) + (d j : ZMod M) * (q : ZMod M))) = _
    have hf : F (i : ZMod M) = f i := cyclicExtend_apply hI hi
    have hw : w (q : ZMod M) = a q := cyclicExtend_apply hQ hq
    have hv (j : Fin l) :
        V j ((i : ZMod M) + (d j : ZMod M) * (q : ZMod M)) = v j (i + d j * q) := by
      have ha : i + d j * q ∈ addresses P (d j) :=
        Finset.mem_image.mpr ⟨(i,q), Finset.mem_product.mpr ⟨hi,hq⟩, rfl⟩
      simpa only [Int.cast_add, Int.cast_mul] using
        (cyclicExtend_apply (f := v j) (addressEmbedding d j) ha)
    rw [hf, hw]
    simp_rw [hv]
    ring
  have hsum : ∑ x, K x = ∑ q ∈ Q,
      (((P : ℂ) ^ 2 / (primeBandCount P : ℂ)) * (‖innerMean P d f v q‖ : ℂ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ ((I ×ˢ Q).image e))
      (fun x _ hx => hzero x hx), Finset.sum_image hinj,
      Finset.sum_product_right I Q (fun x => K (e x))]
    apply Finset.sum_congr rfl
    intro q hq
    rw [show (∑ i ∈ I, K (e (i,q))) =
      ∑ i ∈ I, a q * (f i * ∏ j, v j (i + d j * q)) from
        Finset.sum_congr rfl (fun i hi => hterm hi hq)]
    rw [← Finset.mul_sum]
    have hp0 : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    calc
      _ = (a q * innerMean P d f v q) * (P : ℂ) := by
        change a q * _ = (a q * (_ / (P : ℂ))) * (P : ℂ)
        rw [mul_assoc, div_mul_cancel₀ _ hp0]
      _ = _ := by rw [hphase q hq]; ring
  rw [finiteAverage, finiteAverage, Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    hsum, ← Finset.mul_sum, Finset.card_univ, Fintype.card_prod, ZMod.card]
  rw [Complex.ofReal_div, Complex.ofReal_sum]
  have hrewrite : ∑ q ∈ Q, (‖innerMean P d f v q‖ : ℂ) =
      ∑ q ∈ primeBand P, (‖innerMean P d f v (q : ℤ)‖ : ℂ) := Finset.sum_map _ _ _
  rw [hrewrite]
  push_cast
  have hp0 : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hm0 : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hπ0 : ((primeBandCount P : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  change _ / (primeBandCount P : ℂ) = _
  field_simp

private theorem extension_le {l P : ℕ} (d : Fin l → ℤ) (f : ℤ → ℂ) (hP : 0 < P) :
    let M := modulus d P
    letI : NeZero M := ⟨Nat.succ_ne_zero _⟩
    groupGowers (l + 1) (cyclicExtend M (blockInterval P).integers f) ≤
      blockGowers (l + 1) P f := by
  let M := modulus d P
  let _ : NeZero M := ⟨Nat.succ_ne_zero _⟩
  let I := blockInterval P
  change groupGowers (l + 1) (cyclicExtend M I.integers f) ≤ _
  have hs : 0 < l + 1 := by omega
  have hroom : 2 * I.integers.card < M := block_room (P := P) d
  rw [AffineCubeTransfer.intervalGowersTransfer (s := l + 1) I f hs hroom]
  have hcard : 0 < I.integers.card := by simpa only [I, blockCard] using hP
  have hM : I.integers.card ≤ M := by omega
  have hc :
      ((LocalUniformity.CubeSpec.intervalCubes (l + 1) I).card : ℝ) ≤
        (M : ℝ) ^ (l + 1 + 1) := by
    exact_mod_cast (LocalUniformity.Cube.intervalCube_count (l + 1) I hcard).2.trans
      (Nat.pow_le_pow_left hM _)
  have hratio :
      ((LocalUniformity.CubeSpec.intervalCubes (l + 1) I).card : ℝ) /
        (M : ℝ) ^ (l + 1 + 1) ≤ 1 :=
    (div_le_one (by have := NeZero.pos M; positivity)).2 hc
  exact mul_le_of_le_one_left
    (Real.rpow_nonneg (LocalUniformity.Box.intervalCube_nonneg I f hs).2 _)
    (Real.rpow_le_one (by positivity) hratio (by positivity))

private theorem primeBandCount_pos_scale {P : ℕ} (hπ : 0 < primeBandCount P) : 0 < P := by
  by_contra! hp
  have hP : P = 0 := Nat.eq_zero_of_le_zero hp
  subst P
  simp [primeBandCount, primeBand] at hπ

theorem signedEmbedding : signedEmbeddingStatement := by
  classical
  intro l P d hl _ hd hπ f v _ hv
  dsimp only
  let M := modulus d P
  let _ : NeZero M := ⟨Nat.succ_ne_zero _⟩
  let F := cyclicExtend M (blockInterval P).integers f
  let V := fun j => cyclicExtend M (addresses P (d j)) (v j)
  let r : ℝ := (P : ℝ) / primeBandCount P
  let a (q : ℤ) : ℂ := (r : ℂ) * cancellingPhase (innerMean P d f v q)
  let w := cyclicExtend M (primeIndices P) a
  have hP := primeBandCount_pos_scale hπ
  have hphase (q : ℤ) : a q * innerMean P d f v q =
      (r : ℂ) * (‖innerMean P d f v q‖ : ℂ) := by
    dsimp only [a]
    rw [mul_assoc, cancellingPhase_mul]
  have hw (q : ℕ) (hq : q ∈ primeBand P) : w (q : ZMod M) = a (q : ℤ) := by
    have hmem : (q : ℤ) ∈ primeIndices P := mem_primeIndices.mpr ⟨q, hq, rfl⟩
    simpa only [Int.cast_natCast] using
      (cyclicExtend_apply (f := a) (primeEmbedding d) hmem)
  change ∃ w' : ZMod M → ℂ, _
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply cyclicExtend_eq_zero a
    rintro ⟨q, hq, he⟩
    obtain ⟨p, hp, rfl⟩ := mem_primeIndices.mp hq
    exact hz ⟨p, hp, by simpa only [Int.cast_natCast] using he⟩
  · intro q hq
    change ‖w (q : ZMod M)‖ = r ∧ w (q : ZMod M) * innerMean P d f v (q : ℤ) =
      ((r * ‖innerMean P d f v (q : ℤ)‖ : ℝ) : ℂ)
    rw [hw q hq]
    constructor
    · dsimp only [a]
      rw [norm_mul, cancellingPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by dsimp [r]; positivity)]
    · rw [hphase, Complex.ofReal_mul]
  · exact mean_eq d f v a hP hπ (fun q _ => by
      rw [hphase]
      push_cast [r]
      rfl)
  · change ‖groupMean d F w V‖ ≤ _
    have hu (j : Fin l) := signedSlopeUnit (P := P) d j (hd j)
    let c : Fin l → (ZMod M)ˣ := fun j => (hu j).unit
    have hV (j : Fin l) : ∀ z, ‖V j z‖ ≤ 1 :=
      cyclicExtend_bounded (addressEmbedding d j) (hv j)
    have htwo := LocalUniformity.DistinguishedFactors.twoDistinguishedFactors M l hl c F w V hV
    have hc (j : Fin l) : (c j : ZMod M) = (d j : ZMod M) := (hu j).unit_spec
    simp_rw [hc] at htwo
    exact htwo.trans (mul_le_mul_of_nonneg_right (extension_le d f hP)
      (Real.rpow_nonneg (LocalUniformity.Box.groupCube_nonneg w (by omega : 0 < l + 1)).2 _))

end
end OrdinaryV89.AffineSignedEmbedding
