import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Sim
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPetal
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Linearization
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Sim

open InvSizeSpec SimSpec

noncomputable section

/-- Fractional parts in a common short interval have no carry on additive quadruples. -/
theorem fract_additive_of_mem_Ico {a : Fin 4 → ℕ} (h : a 0 + a 1 = a 2 + a 3)
    (β lo hi : ℝ) (hlen : hi - lo ≤ 1 / 20)
    (ha : ∀ c : Fin 4, Int.fract (β * (a c : ℝ)) ∈ Set.Ico lo hi) :
    Int.fract (β * (a 0 : ℝ)) + Int.fract (β * (a 1 : ℝ)) =
      Int.fract (β * (a 2 : ℝ)) + Int.fract (β * (a 3 : ℝ)) := by
  let f (j : Fin 4) := β * (a j : ℝ)
  have he : f 0 + f 1 = f 2 + f 3 := by
    change β * (a 0 : ℝ) + β * (a 1 : ℝ) = β * (a 2 : ℝ) + β * (a 3 : ℝ)
    rw [← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add, h]
  let k : ℤ := ⌊f 2⌋ + ⌊f 3⌋ - ⌊f 0⌋ - ⌊f 1⌋
  have hk : (k : ℝ) = Int.fract (f 0) + Int.fract (f 1) -
      (Int.fract (f 2) + Int.fract (f 3)) := by
    simp only [k, Int.fract, Int.cast_add, Int.cast_sub]
    linarith
  change ∀ c, Int.fract (f c) ∈ Set.Ico lo hi at ha
  have hk₁ : (-1 : ℝ) < k := by
    rw [hk]
    linarith [(ha 0).1, (ha 1).1, (ha 2).2, (ha 3).2]
  have hk₂ : (k : ℝ) < 1 := by
    rw [hk]
    linarith [(ha 0).2, (ha 1).2, (ha 2).1, (ha 3).1]
  have hk₀ : k = 0 := by
    have h₁ : -1 < k := by exact_mod_cast hk₁
    have h₂ : k < 1 := by exact_mod_cast hk₂
    omega
  change Int.fract (f 0) + Int.fract (f 1) = Int.fract (f 2) + Int.fract (f 3)
  rw [hk₀, Int.cast_zero] at hk
  exact sub_eq_zero.mp hk.symm

private theorem exists_large_fiber {α γ : Type} [DecidableEq γ] {S : Finset α} {T : Finset γ}
    {f : α → γ} {R : ℝ} (hf : ∀ a ∈ S, f a ∈ T) (hT : T.Nonempty)
    (hR : (T.card : ℝ) * R ≤ S.card) :
    ∃ y ∈ T, R ≤ ((S.filter fun a => f a = y).card : ℝ) := by
  classical
  by_contra! h
  have hsum : (S.card : ℝ) = ∑ y ∈ T, ((S.filter fun a => f a = y).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hf
  have hlt := Finset.sum_lt_sum_of_nonempty hT h
  rw [← hsum, Finset.sum_const, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge hR) hlt

private abbrev Quad := Fin 4 → ℕ

private def firstFiber (B : Finset Quad) (h : ℕ) : Finset Quad :=
  B.filter (fun b => b 0 = h)

private theorem pair_injective {B : Finset Quad}
    (hB : ∀ b ∈ B, b 0 + b 1 = b 2 + b 3) {h : ℕ} (c : Fin 4)
    (hc : c = 2 ∨ c = 3) :
    Set.InjOn (fun b : Quad => (b 1, b c)) (firstFiber B h : Set Quad) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, firstFiber, Finset.mem_filter] at ha hb
  have h₀ : a 0 = b 0 := ha.2.trans hb.2.symm
  have h₁ : a 1 = b 1 := congrArg Prod.fst hab
  have h₂₃ : a c = b c := congrArg Prod.snd hab
  have ea := hB a ha.1
  have eb := hB b hb.1
  rcases hc with rfl | rfl
  · have h₃ : a 3 = b 3 := by omega
    funext j
    fin_cases j <;> assumption
  · have h₂ : a 2 = b 2 := by omega
    funext j
    fin_cases j <;> assumption

private theorem firstFiber_card_le {B : Finset Quad} {H : Finset ℕ} {h : ℕ}
    (hB : ∀ b ∈ B, (∀ c, b c ∈ H) ∧ b 0 + b 1 = b 2 + b 3) :
    (firstFiber B h).card ≤ H.card ^ 2 := by
  have hb (b : Quad) (hb : b ∈ firstFiber B h) := (Finset.mem_filter.mp hb).1
  rw [sq, ← Finset.card_product]
  exact Finset.card_le_card_of_injOn (fun b : Quad => (b 1, b 2))
    (fun b hb' => Finset.mem_product.mpr ⟨(hB b (hb b hb')).1 1, (hB b (hb b hb')).1 2⟩)
    (pair_injective (fun b hb => (hB b hb).2) 2 (Or.inl rfl))

/-- A dense family of additive tuples has a dense subfamily whose first entries
extend both fixed pairs in the original family. -/
theorem common_extensions {B : Finset Quad} {H : Finset ℕ} {N : ℕ} {K : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hHN : H.card ≤ N)
    (hB : ∀ b ∈ B, (∀ c, b c ∈ H) ∧ b 0 + b 1 = b 2 + b 3)
    (hBcard : (N : ℝ)^3 / K ≤ B.card) :
    ∃ (H₂ : Finset ℕ) (B₂ : Finset Quad) (s t : ℕ × ℕ),
      H₂ ⊆ H ∧ B₂ ⊆ B ∧
      (N : ℝ) / (8 * K^3) ≤ H₂.card ∧
      (N : ℝ)^3 / (16 * K^4) ≤ B₂.card ∧
      (∀ b ∈ B₂, b 0 ∈ H₂) ∧
      ∀ h ∈ H₂,
        (∃ b ∈ firstFiber B h, (b 1, b 2) = s) ∧
        (∃ b ∈ firstFiber B h, (b 1, b 3) = t) := by
  classical
  let R : ℝ := (N : ℝ)^2 / (2 * K)
  let H₁ := H.filter fun h => R ≤ (firstFiber B h).card
  have hR : 0 < R := by dsimp [R]; positivity
  have hHN' : (H.card : ℝ) ≤ N := by exact_mod_cast hHN
  have hbig : (N : ℝ) / (2 * K) ≤ H₁.card := by
    have hs : (B.card : ℝ) = ∑ h ∈ H, ((firstFiber B h).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (fun b hb => (hB b hb).1 0)
    have hle : (B.card : ℝ) ≤ (H₁.card : ℝ) * (N : ℝ)^2 + (H.card : ℝ) * R := by
      rw [hs]
      calc
        _ ≤ ∑ h ∈ H, ((if R ≤ (firstFiber B h).card then (N : ℝ)^2 else 0) + R) := by
          apply Finset.sum_le_sum
          intro h hh
          split_ifs with hh₁
          · have hb := firstFiber_card_le (h := h) hB
            have hb' : ((firstFiber B h).card : ℝ) ≤ (H.card : ℝ)^2 := by exact_mod_cast hb
            have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (H.card : ℝ)) hHN' 2
            linarith
          · simpa using (not_le.mp hh₁).le
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul]
    have hHNR := mul_le_mul_of_nonneg_right hHN' hR.le
    have hscale : (N : ℝ)^3 / K = 2 * ((N : ℝ) * R) := by dsimp [R]; ring
    rw [hscale] at hBcard
    have hnl : (N : ℝ) * R ≤ (H₁.card : ℝ) * (N : ℝ)^2 := by linarith
    have hnl' : ((N : ℝ) / (2 * K)) * (N : ℝ)^2 ≤ (H₁.card : ℝ) * (N : ℝ)^2 := by
      calc
        _ = (N : ℝ) * R := by dsimp [R]; ring
        _ ≤ _ := hnl
    exact (mul_le_mul_iff_of_pos_right (by positivity)).mp hnl'
  let S := H₁.sigma fun h => (firstFiber B h) ×ˢ (firstFiber B h)
  let T := (H ×ˢ H) ×ˢ (H ×ˢ H)
  let f (p : Σ _ : ℕ, Quad × Quad) :=
    ((p.2.1 1, p.2.1 2), (p.2.2 1, p.2.2 3))
  have hf : ∀ a ∈ S, f a ∈ T := by
    intro ⟨h, a, b⟩ hp
    simp only [S, Finset.mem_sigma, Finset.mem_product, firstFiber, Finset.mem_filter] at hp
    simp only [f, T, Finset.mem_product]
    exact ⟨⟨(hB a hp.2.1.1).1 1, (hB a hp.2.1.1).1 2⟩,
      (hB b hp.2.2.1).1 1, (hB b hp.2.2.1).1 3⟩
  have hH₁pos : 0 < H₁.card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (N : ℝ) / (2 * K)) hbig)
  obtain ⟨h, hh⟩ := Finset.card_pos.mp hH₁pos
  have hT : T.Nonempty :=
    ⟨((h,h),(h,h)), by simpa [T] using (Finset.mem_filter.mp hh).1⟩
  have hS : (N : ℝ)^5 / (8 * K^3) ≤ S.card := by
    simp only [S, Finset.card_sigma, Nat.cast_sum, Finset.card_product, Nat.cast_mul]
    calc
      _ = (N : ℝ) / (2 * K) * (R * R) := by dsimp [R]; field_simp; ring
      _ ≤ (H₁.card : ℝ) * (R * R) := by gcongr
      _ = ∑ h ∈ H₁, R * R := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro h hh
        have hr := (Finset.mem_filter.mp hh).2
        gcongr
  have hTcard : (T.card : ℝ) ≤ (N : ℝ)^4 := by
    simp only [T, Finset.card_product, Nat.cast_mul]
    calc
      _ ≤ ((N : ℝ) * N) * ((N : ℝ) * N) := by gcongr
      _ = _ := by ring
  have hcut : (T.card : ℝ) * ((N : ℝ) / (8 * K^3)) ≤ S.card := by
    calc
      _ ≤ (N : ℝ)^4 * ((N : ℝ) / (8 * K^3)) := by gcongr
      _ = (N : ℝ)^5 / (8 * K^3) := by ring
      _ ≤ _ := hS
  obtain ⟨⟨s,t⟩, _, hst⟩ := exists_large_fiber hf hT hcut
  let E := S.filter fun a => f a = (s,t)
  let H₂ := E.image Sigma.fst
  have hinj : Set.InjOn Sigma.fst (E : Set (Σ _ : ℕ, Quad × Quad)) := by
    intro ⟨a, b, c⟩ hb ⟨a', b', c'⟩ hb' ha
    change a = a' at ha
    subst a'
    simp only [Finset.mem_coe, E, S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
      f, Prod.mk.injEq] at hb hb'
    have he := pair_injective (fun b hb => (hB b hb).2) 2 (Or.inl rfl)
      hb.1.2.1 hb'.1.2.1 (hb.2.1.trans hb'.2.1.symm)
    have he' := pair_injective (fun b hb => (hB b hb).2) 3 (Or.inr rfl)
      hb.1.2.2 hb'.1.2.2 (hb.2.2.trans hb'.2.2.symm)
    simp_all
  have hH₂ : H₂ ⊆ H₁ := by
    intro h hh
    obtain ⟨⟨a,b,c⟩, hp, rfl⟩ := Finset.mem_image.mp hh
    exact (Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1).1
  let B₂ := B.filter fun b => b 0 ∈ H₂
  have h₂card : (N : ℝ) / (8 * K^3) ≤ H₂.card := by
    rw [Finset.card_image_of_injOn hinj]
    exact hst
  refine ⟨H₂, B₂, s, t, hH₂.trans (Finset.filter_subset ..), Finset.filter_subset ..,
    h₂card, ?_, fun b hb => (Finset.mem_filter.mp hb).2, ?_⟩
  · have hs : (B₂.card : ℝ) = ∑ h ∈ H₂, ((firstFiber B h).card : ℝ) := by
      have hs := Finset.card_eq_sum_card_fiberwise (s := B₂) (t := H₂)
        (f := fun b => b 0) (fun b hb => (Finset.mem_filter.mp hb).2)
      rw [hs, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro h hh
      have he : B₂.filter (fun b => b 0 = h) = firstFiber B h := by
        ext b
        simp [B₂, firstFiber, and_assoc, show b 0 ∈ H₂ ∧ b 0 = h ↔ b 0 = h by
          constructor
          · exact And.right
          · rintro rfl; exact ⟨hh,rfl⟩]
      rw [he]
    rw [hs]
    calc
      _ = (N : ℝ) / (8 * K^3) * R := by dsimp [R]; field_simp; ring
      _ ≤ (H₂.card : ℝ) * R := by gcongr
      _ = ∑ h ∈ H₂, R := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun h hh => (Finset.mem_filter.mp (hH₂ hh)).2)
  · intro h hh
    obtain ⟨⟨a,b,c⟩, hp, rfl⟩ := Finset.mem_image.mp hh
    simp only [E, S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product, f,
      Prod.mk.injEq] at hp
    exact ⟨⟨b, hp.1.2.1, hp.2.1⟩, c, hp.1.2.2, hp.2.2⟩

open RatNSpec (realMap)
open private RatN.controlled_section RatN.matrix_height_mul RatN.realMap_mul
  RatN.count_le RatN.q_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

/-- A rational linear map that vanishes on the kernel of another factors
through it with a controlled rational matrix. -/
theorem controlled_factorization {ι κ ζ : Type} [Fintype ι] [Fintype κ]
    {A : ℝ} {C : ℕ} (hA : 2 ≤ A)
    (hκ : ControlledCount A C (Fintype.card κ))
    (T : Matrix ι κ ℚ) (F : Matrix ζ κ ℚ)
    (hT : ∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C)
    (hF : ∀ i j, (rationalHeight (F i j) : ℝ) ≤ Q A C)
    (hker : LinearMap.ker (realMap T) ≤ LinearMap.ker (realMap F)) :
    ∃ V : Matrix ζ ι ℚ, (∀ i j, (rationalHeight (V i j) : ℝ) ≤ Q A (((C + 3) * 4 + 3) * 4)) ∧
      ∀ x, realMap V (realMap T x) = realMap F x := by
  let D := (C + 3) * 4
  have hCD : C ≤ D := by dsimp [D]; omega
  obtain ⟨S, hS, hTS⟩ := RatN.controlled_section hA hκ T hT
  refine ⟨F * S, RatN.matrix_height_mul hA (RatN.count_le hA hCD hκ) F S
    (fun i j => (hF i j).trans (RatN.q_le hA hCD)) hS, ?_⟩
  intro x
  have hw : x - realMap S (realMap T x) ∈ LinearMap.ker (realMap T) :=
    LinearMap.mem_ker.mpr (by rw [map_sub, hTS, sub_self])
  have hv := LinearMap.mem_ker.mp (hker hw)
  rw [map_sub, sub_eq_zero] at hv
  rw [RatN.realMap_mul, hv]

/-- Bounded rational data in polynomially many coordinates can be fixed on
a single subfamily at the exponential density scale. -/
theorem fix_rational_data (C : ℕ) :
    ∃ D : ℕ, ∀ {ι α : Type} [Fintype ι] (A : ℝ) (B : Finset α),
      2 ≤ A → ControlledCount A C (Fintype.card ι) → B.Nonempty →
      ∀ r : α → ι → ℚ, (∀ b ∈ B, ∀ i, (rationalHeight (r b i) : ℝ) ≤ Q A C) →
        ∃ (B' : Finset α) (r₀ : ι → ℚ), B' ⊆ B ∧
          (B.card : ℝ) / Q A D ≤ B'.card ∧
          (∀ i, (rationalHeight (r₀ i) : ℝ) ≤ Q A C) ∧
          ∀ b ∈ B', r b = r₀ := by
  classical
  obtain ⟨D, hcount⟩ := RatN.count C
  refine ⟨D, ?_⟩
  intro ι α _ A B hA hι hB r hr
  obtain ⟨n, hn, ⟨enc⟩⟩ := hcount A ι hA hι
  let T := B.attach.image (fun (b : {b // b ∈ B}) => enc ⟨r b, hr b b.2⟩)
  have hT : T.Nonempty := by
    obtain ⟨b, hb⟩ := hB
    exact ⟨enc ⟨r b, hr b hb⟩, Finset.mem_image.mpr ⟨⟨b,hb⟩, by simp, rfl⟩⟩
  have hTn : T.card ≤ n := by simpa using Finset.card_le_univ T
  have hTR : (T.card : ℝ) * ((B.card : ℝ) / Q A D) ≤ B.attach.card := by
    have hTD := (Nat.cast_le.mpr hTn).trans hn
    rw [Finset.card_attach]
    calc
      _ ≤ Q A D * ((B.card : ℝ) / Q A D) := mul_le_mul_of_nonneg_right hTD (div_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
      _ = _ := mul_div_cancel₀ _ (ne_of_gt (Real.exp_pos _))
  obtain ⟨j, hj, hlarge⟩ := exists_large_fiber
    (S := B.attach) (T := T) (f := fun (b : {b // b ∈ B}) => enc ⟨r b, hr b b.2⟩)
    (fun b hb => Finset.mem_image.mpr ⟨b,hb,rfl⟩) hT hTR
  obtain ⟨b₀, _, hb₀⟩ := Finset.mem_image.mp hj
  let E := B.attach.filter fun (b : {b // b ∈ B}) => enc ⟨r b, hr b b.2⟩ = j
  let B' := E.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨B', r b₀, ?_, ?_, hr b₀ b₀.2, ?_⟩
  · intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hb
    exact a.2
  · simpa only [B', Finset.card_map] using hlarge
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    have h := enc.injective ((Finset.mem_filter.mp ha).2.trans hb₀.symm)
    exact congrArg Subtype.val h

open private RatN.q_mul RatN.q_one_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

private theorem rational_height_of_approximation {A : ℝ} {C N j : ℕ} {z e : ℝ}
    {a : ℤ} {q : ℕ} (hA : 2 ≤ A) (hN : 0 < N) (hq : 0 < q)
    (hqC : (q : ℝ) ≤ Q A C) (hz : |z| ≤ Q A C)
    (he : |e| ≤ Q A C / (N : ℝ)^j) (hze : z = (a : ℝ) / (q : ℝ) + e) :
    (rationalHeight ((a : ℚ) / (q : ℚ)) : ℝ) ≤ Q A (C+2) := by
  let r := (a : ℚ) / (q : ℚ)
  have hr : (r : ℝ) = z - e := by
    change (((a : ℚ) / (q : ℚ) : ℚ) : ℝ) = _
    push_cast
    linarith
  have hdenDvd : ((r.den : ℕ) : ℤ) ∣ (q : ℤ) := by
    simpa only [r, Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd a (q : ℤ)
  have hden : (r.den : ℝ) ≤ Q A C := by
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hq (by exact_mod_cast hdenDvd))).trans hqC
  have hN1 : 1 ≤ (N : ℝ) ^ j :=
    one_le_pow₀ (by exact_mod_cast hN)
  have her := he.trans (div_le_self (Real.exp_nonneg _) hN1)
  have hrBound : |(r : ℝ)| ≤ Q A C + Q A C := by
    rw [hr]
    exact (abs_sub _ _).trans (add_le_add hz her)
  have hnumEq : (r.num : ℝ) = (r : ℝ) * (r.den : ℝ) := by
    have heq : ((r.num : ℚ) / (r.den : ℚ) : ℚ) = r := r.num_div_den
    have heq' := congrArg (fun v : ℚ => (v : ℝ)) heq
    push_cast at heq'
    exact (div_eq_iff (by exact_mod_cast r.den_ne_zero)).mp heq'
  have hnum : (r.num.natAbs : ℝ) ≤ (Q A C + Q A C) * Q A C := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, hnumEq, abs_mul, abs_of_nonneg (show 0 ≤ (r.den : ℝ) from Nat.cast_nonneg _)]
    exact mul_le_mul hrBound hden (Nat.cast_nonneg _) (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hone := RatN.q_one_le hA C
  have htwo : (2 : ℝ) ≤ Q A (C+1) := by
    have hx := (RatN.q_le hA (show 1 ≤ C+1 by omega) : Q A 1 ≤ Q A (C+1))
    have hy : 2 ≤ Q A 1 := by
      simp only [Q, power, pow_one]
      linarith [Real.add_one_le_exp A]
    exact hy.trans hx
  have hsize : (Q A C + Q A C) * Q A C ≤ Q A (C+2) := by
    calc
      _ = 2 * (Q A C * Q A C) := by ring
      _ ≤ Q A (C+1) * Q A (C+1) :=
        mul_le_mul htwo (RatN.q_mul hA C) (by positivity) (Real.exp_nonneg _)
      _ ≤ _ := RatN.q_mul hA (C+1)
  change ((max r.num.natAbs r.den : ℕ) : ℝ) ≤ Q A (C+2)
  rw [Nat.cast_max]
  exact max_le (hnum.trans hsize) (hden.trans (RatN.q_le hA (by omega)))

/-- Fix the rational parts of bounded small-modulo-rational vectors at
different orders in a common restriction. -/
theorem fix_approximate_rationals (C : ℕ) :
    ∃ D : ℕ, ∀ {ι α : Type} [Fintype ι] (A : ℝ) (N : ℕ) (B : Finset α),
      2 ≤ A → 0 < N → ControlledCount A C (Fintype.card ι) → B.Nonempty →
      ∀ (w : ι → ℕ) (z : α → ι → ℝ),
        (∀ b ∈ B, ∀ i, |z b i| ≤ Q A C) →
        (∀ b ∈ B, ∀ i, ∃ (a : ℤ) (q : ℕ) (e : ℝ), 0 < q ∧ (q : ℝ) ≤ Q A C ∧
          z b i = (a : ℝ) / (q : ℝ) + e ∧ |e| ≤ Q A C / (N : ℝ)^(w i)) →
        ∃ (B' : Finset α) (r : ι → ℚ), B' ⊆ B ∧ (B.card : ℝ) / Q A D ≤ B'.card ∧
          (∀ i, (rationalHeight (r i) : ℝ) ≤ Q A (C+2)) ∧
          ∀ b ∈ B', ∀ i, |z b i - (r i : ℝ)| ≤ Q A C / (N : ℝ)^(w i) := by
  classical
  obtain ⟨D, hfix⟩ := fix_rational_data (C+2)
  refine ⟨D, ?_⟩
  intro ι α _ A N B hA hN hι hB w z hz happ
  choose a q e hqp hq hz' herr using fun b : {b // b ∈ B} => happ b b.2
  let r (b : α) (i : ι) : ℚ :=
    if hb : b ∈ B then (a ⟨b,hb⟩ i : ℚ) / (q ⟨b,hb⟩ i : ℚ) else 0
  have hheight : ∀ b ∈ B, ∀ i, (rationalHeight (r b i) : ℝ) ≤ Q A (C+2) := by
    intro b hb i
    simpa only [r, dite_eq_left hb] using rational_height_of_approximation hA hN (hqp ⟨b,hb⟩ i)
      (hq ⟨b,hb⟩ i) (hz b hb i) (herr ⟨b,hb⟩ i) (hz' ⟨b,hb⟩ i)
  obtain ⟨B',r₀,hsub,hcard,hr₀,hr⟩ :=
    hfix A B hA (RatN.count_le hA (by omega) hι) hB r hheight
  refine ⟨B', r₀, hsub, hcard, hr₀, ?_⟩
  intro b hb i
  have hb' := hsub hb
  have hz'' : z b i - (r₀ i : ℝ) = e ⟨b,hb'⟩ i := by
    rw [← hr b hb]
    simp only [r, dite_eq_left hb']
    rw [hz' ⟨b,hb'⟩ i]
    push_cast
    ring
  exact hz'' ▸ herr ⟨b,hb'⟩ i

open private RatN.small_map RatN.matrixExponent RatN.small_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

private theorem quotient_map_mono {d m : ℕ} {A : ℝ} {C D : ℕ} {W : Submodule ℝ (Fin d → ℝ)}
    {T : Matrix (Fin m) (Fin d) ℚ} (hA : 2 ≤ A) (hCD : C ≤ D)
    (hT : IsQuotientCoordinateMap A C W T) : IsQuotientCoordinateMap A D W T :=
  ⟨RatN.count_le hA hCD hT.1, RatN.count_le hA hCD hT.2.1,
    fun i j => (hT.2.2.1 i j).trans (RatN.q_le hA hCD), hT.2.2.2⟩

/-- A fixed rational section of the quotient equations gives a bounded
representative of each bounded input. Its rational approximation uses the
same section even if the original quotient coordinates vary with the input. -/
theorem controlled_quotient_residual (C : ℕ) :
    ∃ D : ℕ, ∀ (A : ℝ) (d : ℕ) (W : Submodule ℝ (Fin d → ℝ)), 2 ≤ A →
      ControlledSubspace A C W →
      ∃ R : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ),
        (∀ z, z - R z ∈ W) ∧
        (∀ z, (∀ i, |z i| ≤ Q A C) → ∀ i, |R z i| ≤ Q A D) ∧
        ∀ N j z, RjInQuotient A C N j W z → Rj A D N j (R z) := by
  obtain ⟨Cq, hq⟩ := RatN.quotient C
  let E := max C Cq
  obtain ⟨Cb, hb⟩ := RatN.changeCoordinates E
  let P := (E + 3) * 4
  let M₁ := RatN.matrixExponent E
  let K := max (max E P) (max M₁ Cb)
  let D := RatN.matrixExponent K
  refine ⟨D, ?_⟩
  intro A d W hA hW
  obtain ⟨m,T,hT⟩ := (hq A d W hA hW).1
  have hTE := quotient_map_mono hA (le_max_right C Cq) hT
  obtain ⟨S,hS,hST⟩ := RatN.controlled_section (C := E) hA
    (by simpa only [Fintype.card_fin] using hTE.1) T hTE.2.2.1
  have hEK : E ≤ K := by dsimp [K]; omega
  have hPK : P ≤ K := by dsimp [K]; omega
  have hMK : M₁ ≤ K := by dsimp [K]; omega
  have hBK : Cb ≤ K := by dsimp [K]; omega
  have hdimD : ControlledCount A K (Fintype.card (Fin d)) :=
    RatN.count_le hA hEK (by simpa only [Fintype.card_fin] using hTE.1)
  have hdimM : ControlledCount A K (Fintype.card (Fin m)) :=
    RatN.count_le hA hEK (by simpa only [Fintype.card_fin] using hTE.2.1)
  have hSK (i j) : (rationalHeight (S i j) : ℝ) ≤ Q A K :=
    (hS i j).trans (RatN.q_le hA hPK)
  refine ⟨(realMap S).comp (realMap T), ?_, ?_, ?_⟩
  · intro z
    rw [← hTE.2.2.2.2]
    apply LinearMap.mem_ker.mpr
    change realMap T (z - realMap S (realMap T z)) = 0
    rw [map_sub, hST, sub_self]
  · intro z hz i
    have hz₀ : RatNSpec.Small false A E 1 1 z := by
      apply (RatN.smallError A E 1 1 z hA).2
      exact ⟨by omega, by omega, fun k => by
        simpa using (hz k).trans (RatN.q_le hA (le_max_left C Cq))⟩
    have htz := RatN.small_map hA
      (by simpa only [Fintype.card_fin] using hTE.2.1)
      (by simpa only [Fintype.card_fin] using hTE.1) T z hTE.2.2.1 hz₀
    have hsz := RatN.small_map (C := K) hA hdimD hdimM S _ hSK
      (RatN.small_mono (RatN.q_le hA hMK) htz)
    have hh := (RatN.smallError A D 1 1 _ hA).1 hsz
    simpa using hh.2.2 i
  · intro N j z hz
    obtain ⟨n,U,hU,hu⟩ := hz
    have hchange := hb A N j d n m hA W U T z true
      (quotient_map_mono hA (le_max_left C Cq) hU) hTE
      (RatN.small_mono (RatN.q_le hA (le_max_left C Cq)) ((RatN.smallRj _ _ _ _ _).2 hu))
    have hnew := RatN.small_map (C := K) hA hdimD hdimM S _ hSK
      (RatN.small_mono (RatN.q_le hA hBK) hchange)
    exact (RatN.smallRj _ _ _ _ _).1 hnew

/-- The bounded coefficient tuples which are small modulo the given subspaces
lie near a fixed rational translate on a single subfamily. -/
theorem fixed_translates (C : ℕ) :
    ∃ D : ℕ, ∀ {ι α : Type} [Fintype ι] (A : ℝ) (N : ℕ) (d : ι → ℕ)
      (B : Finset α) (w : ι → ℕ), 2 ≤ A → 0 < N → B.Nonempty →
      ControlledCount A C (Fintype.card (Σ i, Fin (d i))) →
      ∀ (W : ∀ i, Submodule ℝ (Fin (d i) → ℝ)) (x : ∀ i, α → Fin (d i) → ℝ),
        (∀ i, ControlledSubspace A C (W i)) →
        (∀ i b, b ∈ B → ∀ j, |x i b j| ≤ Q A C) →
        (∀ i b, b ∈ B → RjInQuotient A C N (w i) (W i) (x i b)) →
        ∃ (B' : Finset α) (r : ∀ i, Fin (d i) → ℚ),
          B' ⊆ B ∧ (B.card : ℝ) / Q A D ≤ B'.card ∧
          (∀ i j, (rationalHeight (r i j) : ℝ) ≤ Q A D) ∧
          ∀ i b, b ∈ B' → ∃ v ∈ W i,
            ∀ j, |x i b j - (r i j : ℝ) - v j| ≤ Q A D / (N : ℝ)^(w i) := by
  classical
  obtain ⟨E, hE⟩ := controlled_quotient_residual C
  let K := max C E
  obtain ⟨M,hM⟩ := fix_approximate_rationals K
  let D := max M (K+2)
  refine ⟨D, ?_⟩
  intro ι α _ A N d B w hA hN hB hdim W x hW hx hRQ
  choose R hR hbound hsmall using fun i => hE A (d i) (W i) hA (hW i)
  let I := Σ i, Fin (d i)
  let f (b : α) (k : I) := R k.1 (x k.1 b) k.2
  have hval : ∀ b ∈ B, ∀ k, |f b k| ≤ Q A K := by
    intro b hb k
    exact (hbound _ _ (hx _ b hb) _).trans (RatN.q_le hA (le_max_right C E))
  have happ (b : α) (hb : b ∈ B) (k : I) :
      ∃ (a : ℤ) (q : ℕ) (e : ℝ), 0 < q ∧ (q : ℝ) ≤ Q A K ∧
        f b k = (a : ℝ) / (q : ℝ) + e ∧ |e| ≤ Q A K / (N : ℝ)^(w k.1) := by
    obtain ⟨_,_,q,a,e,hq,hqE,he⟩ := hsmall k.1 N (w k.1) (x k.1 b) (hRQ _ _ hb)
    have hlog := RatN.q_le hA (le_max_right C E)
    exact ⟨a k.2,q,e k.2,hq,hqE.trans hlog,(he k.2).1,
      (he k.2).2.trans (div_le_div_of_nonneg_right hlog (by positivity))⟩
  obtain ⟨B',r,hsub,hcard,hr,hclose⟩ := hM A N B hA hN
    (RatN.count_le hA (le_max_left C E) hdim) hB (fun k : I => w k.1) f hval happ
  refine ⟨B',fun i j => r ⟨i,j⟩,hsub,?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.exp_pos _)
      (RatN.q_le hA (le_max_left M (K+2)))).trans hcard
  · intro i j
    exact (hr ⟨i,j⟩).trans (RatN.q_le hA (le_max_right M (K+2)))
  · intro i b hb
    refine ⟨x i b - R i (x i b), hR i _, fun j => ?_⟩
    change |x i b j - (r ⟨i,j⟩ : ℝ) - (x i b j - R i (x i b) j)| ≤ _
    rw [show x i b j - (r ⟨i,j⟩ : ℝ) - (x i b j - R i (x i b) j) =
      R i (x i b) j - (r ⟨i,j⟩ : ℝ) by ring]
    exact (hclose b hb ⟨i,j⟩).trans
      (div_le_div_of_nonneg_right (RatN.q_le hA (by dsimp [D]; omega)) (by positivity))

/-- A rational matrix sends coordinate errors at a fixed order to coordinate
errors of that same order, with a uniform increase in the exponent. -/
theorem matrix_error {ι κ : Type} [Fintype ι] [Fintype κ] {A : ℝ} {C N j : ℕ}
    (hA : 2 ≤ A) (hN : 0 < N) (hj : 0 < j)
    (hi : ControlledCount A C (Fintype.card ι)) (hk : ControlledCount A C (Fintype.card κ))
    (T : Matrix ι κ ℚ) (hT : ∀ i k, (rationalHeight (T i k) : ℝ) ≤ Q A C)
    (z : κ → ℝ) (hz : ∀ k, |z k| ≤ Q A C / (N : ℝ)^j) :
    ∀ i, |realMap T z i| ≤ Q A (RatN.matrixExponent C) / (N : ℝ)^j := by
  exact ((RatN.smallError _ _ _ _ _ hA).1 (RatN.small_map hA hi hk T z hT
    ((RatN.smallError _ _ _ _ _ hA).2 ⟨hN,hj,hz⟩))).2.2

private theorem zero_height (A : ℝ) (C : ℕ) (hA : 2 ≤ A) :
    (rationalHeight 0 : ℝ) ≤ Q A C := by
  simpa [rationalHeight] using RatN.q_one_le hA C

private theorem neg_height (q : ℚ) : rationalHeight (-q) = rationalHeight q := by
  simp [rationalHeight]

private def matrixFirstRows {d k : ℕ} (B : Matrix (Fin (4*d)) (Fin k) ℚ) :
    Matrix (Fin d) (Fin k) ℚ :=
  B.submatrix (fun i => finProdFinEquiv (0,i)) id

private theorem realMap_firstRows {d k : ℕ} (B : Matrix (Fin (4*d)) (Fin k) ℚ)
    (y : Fin k → ℝ) (i : Fin d) :
    realMap (matrixFirstRows B) y i = realMap B y (finProdFinEquiv (0,i)) := rfl

private def copyTail {d : ℕ} (z : Fin 4 → Fin d → ℝ) (i : Fin 4 × Fin d) : ℝ :=
  if i.1 = 0 then 0 else z i.1 i.2

private def matrixTailRows {d k : ℕ} (B : Matrix (Fin (4*d)) (Fin k) ℚ) :
    Matrix (Fin 4 × Fin d) (Fin k) ℚ :=
  fun i j => if i.1 = 0 then 0 else B (finProdFinEquiv i) j

private theorem realMap_tailRows {d k : ℕ} (B : Matrix (Fin (4*d)) (Fin k) ℚ)
    (y : Fin k → ℝ) (i : Fin 4 × Fin d) :
    realMap (matrixTailRows B) y i =
      copyTail (fun c j => realMap B y (finProdFinEquiv (c,j))) i := by
  rcases i with ⟨c,i⟩
  by_cases hc : c = 0
  · change ∑ j, (((if c = 0 then 0 else B (finProdFinEquiv (c,i)) j) : ℚ) : ℝ) * y j = _
    simp [hc, copyTail]
  · change ∑ j, (((if c = 0 then 0 else B (finProdFinEquiv (c,i)) j) : ℚ) : ℝ) * y j =
      if c = 0 then 0 else ∑ j, ((B (finProdFinEquiv (c,i)) j : ℚ) : ℝ) * y j
    simp [hc]

private abbrev realCoordinates (d : ℕ) :=
  SimSpec.copyCoordinates (LinearEquiv.refl ℝ (Fin d → ℝ))

private theorem realCoordinates_symm {d : ℕ} (z : Fin (4*d) → ℝ) (c : Fin 4) (i : Fin d) :
    (realCoordinates d).symm z c i = z (finProdFinEquiv (c,i)) := rfl

/-- The first coordinate modulo the petal space is a fixed controlled linear
function of the last three coordinates on the four-copy space. -/
theorem petal_coordinate_factorization {A : ℝ} {C d k m : ℕ}
    (hA : 2 ≤ A) (hd : ControlledCount A C d) (hk : ControlledCount A C k)
    (J : Submodule ℝ (Fin 4 → Fin d → ℝ)) (B : Matrix (Fin (4*d)) (Fin k) ℚ)
    (T : Matrix (Fin m) (Fin d) ℚ)
    (hB : ∀ i j, (rationalHeight (B i j) : ℝ) ≤ Q A C)
    (hT : ∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C)
    (hspan : LinearMap.range (realMap B) = J.map (realCoordinates d).toLinearMap)
    (hker : InvPetalSpec.petalSpace J ≤ LinearMap.ker (realMap T)) :
    ∃ K : Matrix (Fin m) (Fin 4 × Fin d) ℚ,
      (∀ i j, (rationalHeight (K i j) : ℝ) ≤
        Q A (((((C+3)*4)+3)*4+3)*4)) ∧
      ∀ z ∈ J, realMap T (z 0) = realMap K (copyTail z) := by
  let D := (C+3)*4
  have hCD : C ≤ D := by dsimp [D]; omega
  let E := matrixTailRows B
  let F := T * matrixFirstRows B
  have hE : ∀ i j, (rationalHeight (E i j) : ℝ) ≤ Q A D := by
    intro i j
    change (rationalHeight (if i.1 = 0 then 0 else B (finProdFinEquiv i) j) : ℝ) ≤ _
    split_ifs
    · exact zero_height A D hA
    · exact (hB _ _).trans (RatN.q_le hA hCD)
  have hF : ∀ i j, (rationalHeight (F i j) : ℝ) ≤ Q A D :=
    RatN.matrix_height_mul hA (by simpa only [Fintype.card_fin] using hd) T (matrixFirstRows B)
      hT (fun _ _ => hB _ _)
  have hFK : LinearMap.ker (realMap E) ≤ LinearMap.ker (realMap F) := by
    intro y hy
    let z := (realCoordinates d).symm (realMap B y)
    have hz : z ∈ J := by
      have hw : realMap B y ∈ J.map (realCoordinates d).toLinearMap :=
        hspan ▸ LinearMap.mem_range_self _ y
      obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp hw
      change (realCoordinates d) v = realMap B y at he
      simpa only [z, ← he, LinearEquiv.symm_apply_apply] using hv
    have htail : ∀ c : Fin 4, c ≠ 0 → z c = 0 := by
      intro c hc
      funext i
      have he := congrFun (LinearMap.mem_ker.mp hy) (c,i)
      rw [realMap_tailRows] at he
      simpa only [copyTail, ite_eq_right hc, Pi.zero_apply, z, realCoordinates_symm] using he
    have hzP : z 0 ∈ InvPetalSpec.petalSpace J := by
      change Pi.single (0 : Fin 4) (z 0) ∈ J
      convert hz using 1
      funext c
      by_cases hc : c = 0
      · subst c; simp
      · simp [hc, htail c hc]
    have htz := LinearMap.mem_ker.mp (hker hzP)
    apply LinearMap.mem_ker.mpr
    rw [RatN.realMap_mul]
    have hfirst : realMap (matrixFirstRows B) y = z 0 := funext (realMap_firstRows B y)
    rw [hfirst, htz]
  obtain ⟨K,hK,hKe⟩ := controlled_factorization hA
    (RatN.count_le hA hCD (by simpa only [Fintype.card_fin] using hk)) E F hE hF hFK
  refine ⟨K,hK,?_⟩
  intro z hz
  have hm : realCoordinates d z ∈ LinearMap.range (realMap B) :=
    hspan.symm ▸ Submodule.mem_map_of_mem hz
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hm
  have he : (fun c j => realMap B y (finProdFinEquiv (c,j))) = z := by
    funext c j
    rw [hy]
    exact congrArg (fun i => z i.1 i.2) (finProdFinEquiv.symm_apply_apply (c,j))
  have ht : realMap E y = copyTail z := by
    funext i
    rw [realMap_tailRows, he]
  have hf : realMap (matrixFirstRows B) y = z 0 := by
    funext i
    exact (realMap_firstRows B y i).trans (congrFun (congrFun he 0) i)
  rw [← ht, hKe, RatN.realMap_mul, hf]

private def pairData {d : ℕ} (z v : Fin 4 → Fin d → ℝ) (i : Fin 5 × Fin d) : ℝ :=
  ![z 1 i.2, z 2 i.2, v 1 i.2, v 3 i.2, z 0 i.2 - v 0 i.2] i.1

private def pairRows {d k : ℕ} (B : Matrix (Fin (4*d)) (Fin k) ℚ) :
    Matrix (Fin 5 × Fin d) (Fin k ⊕ Fin k) ℚ :=
  fun i j => match j with
    | .inl j => ![B (finProdFinEquiv (1,i.2)) j, B (finProdFinEquiv (2,i.2)) j,
        0, 0, B (finProdFinEquiv (0,i.2)) j] i.1
    | .inr j => ![0, 0, B (finProdFinEquiv (1,i.2)) j, B (finProdFinEquiv (3,i.2)) j,
        -B (finProdFinEquiv (0,i.2)) j] i.1

private def pairFirst {d k : ℕ} (B : Matrix (Fin (4*d)) (Fin k) ℚ) :
    Matrix (Fin d) (Fin k ⊕ Fin k) ℚ :=
  fun i j => match j with
    | .inl j => matrixFirstRows B i j
    | .inr _ => 0

private theorem realMap_pairRows {d k : ℕ} (B : Matrix (Fin (4*d)) (Fin k) ℚ)
    (y : Fin k ⊕ Fin k → ℝ) :
    realMap (pairRows B) y =
      pairData ((realCoordinates d).symm (realMap B (y ∘ Sum.inl)))
        ((realCoordinates d).symm (realMap B (y ∘ Sum.inr))) := by
  funext ⟨c,i⟩
  change (∑ j, ((pairRows B (c,i) j : ℚ) : ℝ) * y j) = _
  rw [Fintype.sum_sum_type]
  fin_cases c <;> simp [pairRows, pairData, realCoordinates_symm, realMap,
    Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem realMap_pairFirst {d k : ℕ} (B : Matrix (Fin (4*d)) (Fin k) ℚ)
    (y : Fin k ⊕ Fin k → ℝ) :
    realMap (pairFirst B) y = (realCoordinates d).symm (realMap B (y ∘ Sum.inl)) 0 := by
  funext i
  change (∑ j, ((pairFirst B i j : ℚ) : ℝ) * y j) = _
  rw [Fintype.sum_sum_type]
  simp [pairFirst, matrixFirstRows, realCoordinates_symm, realMap,
    Matrix.mulVec, dotProduct]

set_option maxHeartbeats 1000000 in
/-- On two tuples belonging to the comparison space, the first coordinate modulo
the double space is controlled by the four specified entries and the difference of
the two first entries. -/
theorem double_coordinate_factorization {A : ℝ} {C d k m : ℕ}
    (hA : 2 ≤ A) (hd : ControlledCount A C d)
    (hk : ControlledCount A C (Fintype.card (Fin k ⊕ Fin k)))
    (J : Submodule ℝ (Fin 4 → Fin d → ℝ)) (B : Matrix (Fin (4*d)) (Fin k) ℚ)
    (T : Matrix (Fin m) (Fin d) ℚ)
    (hB : ∀ i j, (rationalHeight (B i j) : ℝ) ≤ Q A C)
    (hT : ∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C)
    (hspan : LinearMap.range (realMap B) = J.map (realCoordinates d).toLinearMap)
    (hker : InvPetalSpec.doubleSpace J ≤ LinearMap.ker (realMap T)) :
    ∃ K : Matrix (Fin m) (Fin 5 × Fin d) ℚ,
      (∀ i j, (rationalHeight (K i j) : ℝ) ≤
        Q A (((((C+3)*4)+3)*4+3)*4)) ∧
      ∀ z ∈ J, ∀ v ∈ J, realMap T (z 0) = realMap K (pairData z v) := by
  let D := (C+3)*4
  have hCD : C ≤ D := by dsimp [D]; omega
  let E := pairRows B
  let F := T * pairFirst B
  have hz : (rationalHeight (0 : ℚ) : ℝ) ≤ Q A C := zero_height A C hA
  have hE : ∀ i j, (rationalHeight (E i j) : ℝ) ≤ Q A D := by
    rintro ⟨c,i⟩ (j | j)
    · fin_cases c
      · exact (hB (finProdFinEquiv (1,i)) j).trans (RatN.q_le hA hCD)
      · exact (hB (finProdFinEquiv (2,i)) j).trans (RatN.q_le hA hCD)
      · exact hz.trans (RatN.q_le hA hCD)
      · exact hz.trans (RatN.q_le hA hCD)
      · exact (hB (finProdFinEquiv (0,i)) j).trans (RatN.q_le hA hCD)
    · fin_cases c
      · exact hz.trans (RatN.q_le hA hCD)
      · exact hz.trans (RatN.q_le hA hCD)
      · exact (hB (finProdFinEquiv (1,i)) j).trans (RatN.q_le hA hCD)
      · exact (hB (finProdFinEquiv (3,i)) j).trans (RatN.q_le hA hCD)
      · change (rationalHeight (-B (finProdFinEquiv (0,i)) j) : ℝ) ≤ _
        rw [neg_height]
        exact (hB (finProdFinEquiv (0,i)) j).trans (RatN.q_le hA hCD)
  have hF : ∀ i j, (rationalHeight (F i j) : ℝ) ≤ Q A D :=
    RatN.matrix_height_mul hA (by simpa only [Fintype.card_fin] using hd) T (pairFirst B)
      hT (by rintro i (j | j); exact hB _ _; exact hz)
  have hmem (y : Fin k → ℝ) : (realCoordinates d).symm (realMap B y) ∈ J := by
    have hw : realMap B y ∈ J.map (realCoordinates d).toLinearMap :=
      hspan ▸ LinearMap.mem_range_self _ y
    obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp hw
    change (realCoordinates d) v = realMap B y at he
    rw [← he, LinearEquiv.symm_apply_apply]
    exact hv
  have hFK : LinearMap.ker (realMap E) ≤ LinearMap.ker (realMap F) := by
    intro y hy
    let z := (realCoordinates d).symm (realMap B (y ∘ Sum.inl))
    let v := (realCoordinates d).symm (realMap B (y ∘ Sum.inr))
    have hp : pairData z v = 0 := by
      rw [← realMap_pairRows]
      exact LinearMap.mem_ker.mp hy
    have hz₁ : z 1 = 0 := funext fun j => congrFun hp (0,j)
    have hz₂ : z 2 = 0 := funext fun j => congrFun hp (1,j)
    have hv₁ : v 1 = 0 := funext fun j => congrFun hp (2,j)
    have hv₃ : v 3 = 0 := funext fun j => congrFun hp (3,j)
    have hvz : z 0 = v 0 := funext fun j => sub_eq_zero.mp (congrFun hp (4,j))
    have hza : Pi.single (0 : Fin 4) (z 0) + Pi.single 3 (z 3) = z := by
      funext c
      fin_cases c <;> simp [hz₁, hz₂, Pi.add_apply]
    have hva : Pi.single (0 : Fin 4) (v 0) + Pi.single 2 (v 2) = v := by
      funext c
      fin_cases c <;> simp [hv₁, hv₃, Pi.add_apply]
    have hD : z 0 ∈ InvPetalSpec.doubleSpace J := by
      refine ⟨⟨z 3, ?_⟩, ⟨v 2, ?_⟩⟩
      · rw [hza]; exact hmem _
      · rw [hvz, hva]; exact hmem _
    have htz := LinearMap.mem_ker.mp (hker hD)
    apply LinearMap.mem_ker.mpr
    rw [RatN.realMap_mul, realMap_pairFirst, htz]
  obtain ⟨K,hK,hKe⟩ := controlled_factorization hA (RatN.count_le hA hCD hk) E F hE hF hFK
  refine ⟨K,hK,?_⟩
  intro z hz v hv
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp
    (hspan.symm ▸ Submodule.mem_map_of_mem (f := (realCoordinates d).toLinearMap) hz)
  obtain ⟨b, hb⟩ := LinearMap.mem_range.mp
    (hspan.symm ▸ Submodule.mem_map_of_mem (f := (realCoordinates d).toLinearMap) hv)
  let y := Sum.elim a b
  have hya : y ∘ Sum.inl = a := rfl
  have hyb : y ∘ Sum.inr = b := rfl
  have he : realMap E y = pairData z v := by
    rw [realMap_pairRows, hya, hyb, ha, hb]
    simp
  rw [← he, hKe, RatN.realMap_mul, realMap_pairFirst, hya, ha]
  simp

private theorem two_le_q {A : ℝ} (hA : 2 ≤ A) (C : ℕ) : (2 : ℝ) ≤ Q A (C+1) := by
  apply le_trans _ (RatN.q_le hA (show 1 ≤ C+1 by omega))
  simp only [Q, power, pow_one]
  linarith [Real.add_one_le_exp A]

private theorem q_le_error {A : ℝ} {C D N j : ℕ} (hA : 2 ≤ A) (hCD : C ≤ D) :
    Q A C / (N : ℝ)^j ≤ Q A D / (N : ℝ)^j :=
  div_le_div_of_nonneg_right (RatN.q_le hA hCD) (by positivity)

private theorem double_error {A : ℝ} {C N j : ℕ} (hA : 2 ≤ A) :
    Q A C / (N : ℝ)^j + Q A C / (N : ℝ)^j ≤ Q A (C+2) / (N : ℝ)^j := by
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    Q A C + Q A C = 2 * Q A C := by ring
    _ ≤ Q A (C+1) * Q A (C+1) :=
      mul_le_mul (two_le_q hA C) (RatN.q_le hA (by omega)) (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ ≤ _ := RatN.q_mul hA (C+1)

private theorem diff_error {A : ℝ} {C N j : ℕ} {x y u v : ℝ} (hA : 2 ≤ A)
    (hx : |x-u| ≤ Q A C / (N : ℝ)^j) (hy : |y-v| ≤ Q A C / (N : ℝ)^j) :
    |(x-y)-(u-v)| ≤ Q A (C+2) / (N : ℝ)^j := by
  rw [show x-y-(u-v) = (x-u)-(y-v) by ring]
  exact ((abs_sub _ _).trans (add_le_add hx hy)).trans (double_error hA)

private theorem controlled_product_dim {A : ℝ} {C d n p : ℕ} (hA : 2 ≤ A)
    (hd : ControlledCount A C d) (hn : n ≤ 2^p) :
    ControlledCount A (C+p) (Fintype.card (Fin n × Fin d)) := by
  simp only [ControlledCount, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, power, pow_add]
  rw [mul_comm (n : ℝ)]
  have hn' : (n : ℝ) ≤ A ^ p := by
    exact (show (n : ℝ) ≤ (2 : ℝ)^p by exact_mod_cast hn).trans
      (pow_le_pow_left₀ (by norm_num) hA p)
  exact mul_le_mul hd hn' (Nat.cast_nonneg _) (by positivity)

private def tailCoordinate {d : ℕ} (c : Fin 4) (x : Fin d → ℝ) (i : Fin 4 × Fin d) : ℝ :=
  if i.1 = c then x i.2 else 0

private theorem copyTail_eq {d : ℕ} (x : Fin 4 → Fin d → ℝ) :
    copyTail x = tailCoordinate 1 (x 1) + tailCoordinate 2 (x 2) +
      tailCoordinate 3 (x 3) := by
  funext ⟨c,i⟩
  fin_cases c <;> simp [copyTail, tailCoordinate, Pi.add_apply]

/-- After fixing a rational translate, the petal quotient supplies the four
functions to which P.1 applies. -/
theorem petal_approximate_additivity {C d m N j : ℕ} {A : ℝ}
    (hA : 2 ≤ A) (hN : 0 < N) (hj : 0 < j)
    (hd : ControlledCount A C d) (hm : ControlledCount A C m)
    (J : Submodule ℝ (Fin 4 → Fin d → ℝ))
    (T : Matrix (Fin m) (Fin d) ℚ) (K : Matrix (Fin m) (Fin 4 × Fin d) ℚ)
    (hT : ∀ i k, (rationalHeight (T i k) : ℝ) ≤ Q A C)
    (hK : ∀ i k, (rationalHeight (K i k) : ℝ) ≤ Q A C)
    (hfactor : ∀ z ∈ J, realMap T (z 0) = realMap K (copyTail z))
    (x : ℕ → Fin d → ℝ) (r : Fin 4 → Fin d → ℝ) :
    ∃ f : Fin 4 → ℕ → Fin m → ℝ, (∀ h, f 0 h = realMap T (x h - r 0)) ∧
      ∀ b : Quad, (∃ z ∈ J,
        ∀ c i, |x (b c) i - r c i - z c i| ≤ Q A C / (N : ℝ)^j) →
        ∀ i, |f 0 (b 0) i + f 1 (b 1) i - f 2 (b 2) i - f 3 (b 3) i| ≤
          Q A (RatN.matrixExponent (C+2) + 2) / (N : ℝ)^j := by
  let y (c : Fin 4) (h : ℕ) := x h - r c
  let f : Fin 4 → ℕ → Fin m → ℝ :=
    ![fun h => realMap T (y 0 h), fun h => - realMap K (tailCoordinate 1 (y 1 h)),
      fun h => realMap K (tailCoordinate 2 (y 2 h)), fun h => realMap K (tailCoordinate 3 (y 3 h))]
  refine ⟨f, fun _ => rfl, ?_⟩
  intro b ⟨z,hz,hclose⟩ i
  have hDim : ControlledCount A (C+2) (Fintype.card (Fin 4 × Fin d)) :=
    controlled_product_dim hA hd (n := 4) (p := 2) (by decide)
  have hM : ControlledCount A (C+2) (Fintype.card (Fin m)) :=
    RatN.count_le (C := C) hA (by omega) (by simpa only [Fintype.card_fin] using hm)
  have hD : ControlledCount A (C+2) (Fintype.card (Fin d)) :=
    RatN.count_le (C := C) hA (by omega) (by simpa only [Fintype.card_fin] using hd)
  have h1 := matrix_error hA hN hj hM hD T
    (fun a b => (hT a b).trans (RatN.q_le hA (by omega)))
    (y 0 (b 0) - z 0) (fun k => (hclose 0 k).trans (q_le_error hA (by omega))) i
  let u (c : Fin 4) := y c (b c)
  have h2 := matrix_error hA hN hj hM hDim K
    (fun a b => (hK a b).trans (RatN.q_le hA (by omega)))
    (copyTail u - copyTail z) (fun ⟨c,k⟩ => by
      by_cases hc : c = 0
      · simp only [copyTail, ite_eq_left hc, Pi.sub_apply, sub_self, abs_zero]
        exact div_nonneg (Real.exp_nonneg _) (pow_nonneg (Nat.cast_nonneg N) j)
      · simpa only [copyTail, ite_eq_right hc, Pi.sub_apply, u, y] using
          ((hclose c k).trans (q_le_error hA (show C ≤ C+2 by omega)))) i
  have he : f 0 (b 0) i + f 1 (b 1) i - f 2 (b 2) i - f 3 (b 3) i =
      realMap T (u 0 - z 0) i - realMap K (copyTail u - copyTail z) i := by
    have hf := congrFun (hfactor z hz) i
    change realMap T (u 0) i + -realMap K (tailCoordinate 1 (u 1)) i -
      realMap K (tailCoordinate 2 (u 2)) i - realMap K (tailCoordinate 3 (u 3)) i = _
    simp only [copyTail_eq u, map_sub, map_add, Pi.sub_apply, Pi.add_apply, hf]
    ring
  rw [he]
  exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans (double_error hA)

/-- Two matched pairs control the variation modulo the double space. The
matching conditions apply to the original coordinate differences. -/
theorem double_approximate_constancy {C d m N j : ℕ} {A : ℝ}
    (hA : 2 ≤ A) (hN : 0 < N) (hj : 0 < j)
    (hd : ControlledCount A C d) (hm : ControlledCount A C m)
    (J : Submodule ℝ (Fin 4 → Fin d → ℝ))
    (T : Matrix (Fin m) (Fin d) ℚ) (K : Matrix (Fin m) (Fin 5 × Fin d) ℚ)
    (hT : ∀ i k, (rationalHeight (T i k) : ℝ) ≤ Q A C)
    (hK : ∀ i k, (rationalHeight (K i k) : ℝ) ≤ Q A C)
    (hfactor : ∀ z ∈ J, ∀ v ∈ J, realMap T (z 0) = realMap K (pairData z v))
    (x₁ x₂ x₃ x₄ z₁ z₂ z₃ z₄ : Fin 4 → Fin d → ℝ)
    (hz₁ : z₁ ∈ J) (hz₂ : z₂ ∈ J) (hz₃ : z₃ ∈ J) (hz₄ : z₄ ∈ J)
    (he₁ : ∀ c i, |x₁ c i - z₁ c i| ≤ Q A C / (N : ℝ)^j)
    (he₂ : ∀ c i, |x₂ c i - z₂ c i| ≤ Q A C / (N : ℝ)^j)
    (he₃ : ∀ c i, |x₃ c i - z₃ c i| ≤ Q A C / (N : ℝ)^j)
    (he₄ : ∀ c i, |x₄ c i - z₄ c i| ≤ Q A C / (N : ℝ)^j)
    (h₁ : x₁ 1 = x₂ 1) (h₂ : x₁ 2 = x₂ 2)
    (h₃ : x₃ 1 = x₄ 1) (h₄ : x₃ 3 = x₄ 3)
    (h0 : x₁ 0 - x₂ 0 = x₃ 0 - x₄ 0) :
    ∀ i, |realMap T (x₁ 0 - x₂ 0) i| ≤ Q A (RatN.matrixExponent (C+4) + 2) / (N : ℝ)^j := by
  let z := z₁ - z₂
  let v := z₃ - z₄
  have hDim : ControlledCount A (C+4) (Fintype.card (Fin 5 × Fin d)) :=
    RatN.count_le hA (show C+3 ≤ C+4 by omega)
      (controlled_product_dim hA hd (n := 5) (p := 3) (by decide))
  have hM : ControlledCount A (C+4) (Fintype.card (Fin m)) :=
    RatN.count_le (C := C) hA (by omega) (by simpa only [Fintype.card_fin] using hm)
  have hD : ControlledCount A (C+4) (Fintype.card (Fin d)) :=
    RatN.count_le (C := C) hA (by omega) (by simpa only [Fintype.card_fin] using hd)
  have hz (c i) : |(x₁ c - x₂ c) i - z c i| ≤ Q A (C+2) / (N : ℝ)^j :=
    diff_error hA (he₁ c i) (he₂ c i)
  have hv (c i) : |(x₃ c - x₄ c) i - v c i| ≤ Q A (C+2) / (N : ℝ)^j :=
    diff_error hA (he₃ c i) (he₄ c i)
  have hpair (k : Fin 5 × Fin d) : |pairData z v k| ≤ Q A (C+4) / (N : ℝ)^j := by
    obtain ⟨c,i⟩ := k
    have ha₁ := hz 1 i
    have ha₂ := hz 2 i
    have ha₃ := hv 1 i
    have ha₄ := hv 3 i
    rw [h₁, sub_self, Pi.zero_apply, zero_sub, abs_neg] at ha₁
    rw [h₂, sub_self, Pi.zero_apply, zero_sub, abs_neg] at ha₂
    rw [h₃, sub_self, Pi.zero_apply, zero_sub, abs_neg] at ha₃
    rw [h₄, sub_self, Pi.zero_apply, zero_sub, abs_neg] at ha₄
    have ha₀ := diff_error hA (hz 0 i) (hv 0 i)
    rw [h0, sub_self, zero_sub, abs_neg] at ha₀
    fin_cases c
    · exact ha₁.trans (q_le_error hA (by omega))
    · exact ha₂.trans (q_le_error hA (by omega))
    · exact ha₃.trans (q_le_error hA (by omega))
    · exact ha₄.trans (q_le_error hA (by omega))
    · exact ha₀
  have hB := matrix_error hA hN hj hM hDim K
    (fun a b => (hK a b).trans (RatN.q_le hA (by omega))) (pairData z v) hpair
  have hA' := matrix_error hA hN hj hM hD T
    (fun a b => (hT a b).trans (RatN.q_le hA (by omega))) (x₁ 0 - x₂ 0 - z 0)
    (fun k => (hz 0 k).trans (q_le_error hA (by omega)))
  intro i
  have he := hfactor z (J.sub_mem hz₁ hz₂) v (J.sub_mem hz₃ hz₄)
  have hs : realMap T (x₁ 0 - x₂ 0) = realMap T (x₁ 0 - x₂ 0 - z 0) + realMap K (pairData z v) := by
    rw [← he]
    simp only [map_sub, sub_add_cancel]
  rw [hs, Pi.add_apply]
  exact ((abs_add_le _ _).trans (add_le_add (hA' i) (hB i))).trans (double_error hA)

open private RatN.heightCap RatN.cap_pos RatN.cap_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private InvPetal.boundedRational_of_span InvPetal.boundedVectors
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPetal

private theorem controlled_of_boundedRational {A : ℝ} {C d M : ℕ}
    (W : Submodule ℝ (Fin d → ℝ)) (hW : InvPetalSpec.BoundedRational M W)
    (hd : ControlledCount A C d) (hM : (M : ℝ) ≤ Q A C) : ControlledSubspace A C W := by
  classical
  obtain ⟨f, hf, hspan, hind⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (InvPetal.boundedVectors M W)
  choose q hq hqf using fun j => (hf j).2
  let m := Module.finrank ℝ (Submodule.span ℝ (InvPetal.boundedVectors M W))
  let B : Matrix (Fin d) (Fin m) ℚ := fun i j => q j i
  have hm : m ≤ d := by
    simpa [m, Module.finrank_pi] using Submodule.finrank_le
      (Submodule.span ℝ (InvPetal.boundedVectors M W))
  have hcol : (fun j i => (B i j : ℝ)) = f := funext fun j => (hqf j).symm
  refine ⟨m,B,hd,(Nat.cast_le.mpr hm).trans hd,fun i j => (Nat.cast_le.mpr (hq j i)).trans hM,?_,?_⟩
  · rw [hcol]; exact hind
  · rw [hcol, hspan]; exact hW

/-- The paper's complements in fixed real coordinates, with a single
exponential rational height bound. -/
theorem controlled_splitting (C : ℕ) :
    ∃ D : ℕ, ∀ (A : ℝ) (d : ℕ) (J : Submodule ℝ (Fin 4 → Fin d → ℝ)), 2 ≤ A →
      ControlledSubspace A C (J.map (realCoordinates d).toLinearMap) →
      let P := InvPetalSpec.petalSpace J
      let S := InvPetalSpec.doubleSpace J
      let W := InvPetalSpec.firstImage J
      ControlledSubspace A D P ∧ ControlledSubspace A D S ∧
      ∃ L U : Submodule ℝ (Fin d → ℝ), Disjoint L P ∧ L ⊔ P = S ∧
        Disjoint U S ∧ U ⊔ S = W ∧ ControlledSubspace A D L ∧ ControlledSubspace A D U := by
  obtain ⟨B,hB⟩ := InvPetal.splitting
  obtain ⟨E,hE⟩ := InvPetal.splittingBudget_le B C C
  let D := max C E
  refine ⟨D, ?_⟩
  intro A d J hA hJ
  obtain ⟨m,K,hd,hm,hK,_,hspan⟩ := hJ
  have hd' : ControlledCount A C d :=
    (Nat.cast_le.mpr (by omega : d ≤ 4*d)).trans hd
  let M := RatN.heightCap A C
  let c := (LinearEquiv.curry ℝ ℝ (Fin 4) (Fin d)).symm
  let F := c.toLinearMap.comp (realCoordinates d).symm.toLinearMap
  have he : (J.map (realCoordinates d).toLinearMap).map F = J.map c.toLinearMap := by
    rw [← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    change c ((realCoordinates d).symm (realCoordinates d x)) = c x
    rw [LinearEquiv.symm_apply_apply]
  have hrat : InvPetalSpec.BoundedRational M (J.map c.toLinearMap) := by
    apply InvPetal.boundedRational_of_span
      (T := F '' Set.range (fun j i => (K i j : ℝ)))
    · rw [← Submodule.map_span, hspan, he]
    · rintro _ ⟨_, ⟨j,rfl⟩, rfl⟩
      refine ⟨fun i => K (finProdFinEquiv i) j, fun i => Nat.le_floor (hK _ _), ?_⟩
      rfl
  obtain ⟨_,_,hP,hS,_,L,U,hLP,hLS,hUS,hUW,hL,hU⟩ :=
    hB d M J (RatN.cap_pos hA C) hrat
  have hbound := (hE A d M hA (RatN.cap_pos hA C) hd' (RatN.cap_le A C)).trans
    (RatN.q_le hA (le_max_right C E))
  have hc := RatN.count_le hA (le_max_left C E) hd'
  exact ⟨controlled_of_boundedRational _ hP hc hbound,
    controlled_of_boundedRational _ hS hc hbound,L,U,hLP,hLS,hUS,hUW,
    controlled_of_boundedRational _ hL hc hbound,controlled_of_boundedRational _ hU hc hbound⟩

set_option maxHeartbeats 1200000 in
/-- Lift a bracket-linear description of the petal quotient back to the
chosen linear directions, absorbing the lift of its error coordinatewise. -/
theorem lift_petal_coordinates {A : ℝ} {C d m N j n : ℕ}
    (hA : 2 ≤ A) (hN : 0 < N) (hj : 0 < j)
    (hd : ControlledCount A C d) (hm : ControlledCount A C m)
    (W D P L : Submodule ℝ (Fin d → ℝ))
    (hDW : D ≤ W) (hLP : L ⊔ P = D)
    (hL : ControlledSubspace A C L) (T : Matrix (Fin m) (Fin d) ℚ)
    (hT : ∀ i k, (rationalHeight (T i k) : ℝ) ≤ Q A C)
    (hTP : LinearMap.ker (realMap T) = P)
    (S : Finset ℕ) (z : ℕ → Fin d → ℝ)
    (w : Fin d → ℝ) (hw : w ∈ W)
    (v ε : ℕ → Fin d → ℝ)
    (hv : ∀ h ∈ S, v h ∈ D ∧ z h = w + v h + ε h ∧
      ∀ k, |ε h k| ≤ Q A C / (N : ℝ)^j)
    (b : Fin m → ℝ) (a : Fin n → Fin m → ℝ)
    (β : Fin n → ℝ) (E : ℕ → Fin m → ℝ)
    (hlin : ∀ h ∈ S,
      realMap T (z h) = b + (∑ k, Int.fract (β k * (h : ℝ)) • a k) + E h ∧
      ∀ k, |E h k| ≤ Q A C / (N : ℝ)^j) :
    ∃ (c : Fin d → ℝ) (α : Fin n → Fin d → ℝ) (err p : ℕ → Fin d → ℝ),
      c ∈ W ∧ (∀ k, α k ∈ L) ∧
      ∀ h ∈ S, p h ∈ P ∧
        z h = err h + c + (∑ k, Int.fract (β k * (h : ℝ)) • α k) + p h ∧
        ∀ k, |err h k| ≤
          Q A (RatN.matrixExponent (((((((C+3)*4)+3)*4+3)*4)+3)*4) + 4) / (N : ℝ)^j := by
  obtain ⟨l,B,_,hl,hB,_,hspan⟩ := hL
  have hBL : LinearMap.range (realMap B) = L := by
    rw [realMap, Matrix.range_mulVecLin]
    exact hspan
  let C₁ := (C+3)*4
  let C₂ := (C₁+3)*4
  let C₃ := (C₂+3)*4
  have h₁ : C ≤ C₁ := by dsimp [C₁]; omega
  have h₂ : C ≤ C₂ := by dsimp [C₂,C₁]; omega
  have h₃ : C ≤ C₃ := by dsimp [C₃,C₂,C₁]; omega
  have hd' : ControlledCount A C (Fintype.card (Fin d)) := by simpa only [Fintype.card_fin] using hd
  have hm' : ControlledCount A C (Fintype.card (Fin m)) := by simpa only [Fintype.card_fin] using hm
  have hl' : ControlledCount A C (Fintype.card (Fin l)) := by simpa only [Fintype.card_fin] using hl
  have hTB := RatN.matrix_height_mul hA hd' T B hT hB
  obtain ⟨U,hU,hUeq⟩ := RatN.controlled_section hA (RatN.count_le hA h₁ hl') (T*B) hTB
  let R := B * U
  let F := R * T
  have hR : ∀ i k, (rationalHeight (R i k) : ℝ) ≤ Q A C₃ := by
    exact RatN.matrix_height_mul hA (RatN.count_le hA h₂ hl') _ _
      (fun i k => (hB i k).trans (RatN.q_le hA h₂)) hU
  let C₄ := (C₃+3)*4
  have h₄ : C ≤ C₄ := by dsimp [C₄,C₃,C₂,C₁]; omega
  have h₃₄ : C₃ ≤ C₄ := by dsimp [C₄]; omega
  have hF : ∀ i k, (rationalHeight (F i k) : ℝ) ≤ Q A C₄ :=
    RatN.matrix_height_mul hA (RatN.count_le hA h₃ hm') R T hR
      (fun i k => (hT i k).trans (RatN.q_le hA h₃))
  have hRL (u : Fin m → ℝ) : realMap R u ∈ L := by
    rw [RatN.realMap_mul, ← hBL]
    exact LinearMap.mem_range_self _ _
  have hFL (u : Fin d → ℝ) : realMap F u ∈ L := by
    rw [RatN.realMap_mul]
    exact hRL _
  have hFW (u : Fin d → ℝ) : realMap F u ∈ W :=
    hDW (show realMap F u ∈ D from hLP ▸ (show realMap F u ∈ L ⊔ P from Submodule.mem_sup_left (hFL u)))
  have hRW (u : Fin m → ℝ) : realMap R u ∈ W :=
    hDW (show realMap R u ∈ D from hLP ▸ (show realMap R u ∈ L ⊔ P from Submodule.mem_sup_left (hRL u)))
  have hrem (u : Fin d → ℝ) (hu : u ∈ D) : u - realMap F u ∈ P := by
    obtain ⟨a,ha,p,hp,rfl⟩ := Submodule.mem_sup.mp (hLP.symm ▸ hu)
    obtain ⟨k,rfl⟩ := LinearMap.mem_range.mp (hBL.symm ▸ ha)
    have hp' : realMap T p = 0 := LinearMap.mem_ker.mp (hTP.symm ▸ hp)
    rw [← hTP]
    apply LinearMap.mem_ker.mpr
    rw [map_sub, map_add, hp', add_zero, RatN.realMap_mul, map_add, hp', add_zero,
      RatN.realMap_mul]
    have hh := hUeq k
    simp only [RatN.realMap_mul] at hh
    rw [hh, sub_self]
  let c := w - realMap F w + realMap R b
  let err h := ε h - realMap F (ε h) + realMap R (E h)
  let p h := v h - realMap F (v h)
  refine ⟨c, fun k => realMap R (a k), err, p, W.add_mem (W.sub_mem hw (hFW w)) (hRW b), (fun k => hRL (a k)), ?_⟩
  intro h hh
  refine ⟨hrem _ (hv h hh).1, ?_, ?_⟩
  · have he := congrArg (realMap R) (hlin h hh).1
    rw [← RatN.realMap_mul, (hv h hh).2.1] at he
    simp only [map_add, map_sum, map_smul] at he
    dsimp only [c, err, p]
    rw [(hv h hh).2.1]
    let s := ∑ k, Int.fract (β k * (h : ℝ)) • realMap R (a k)
    change realMap F w + realMap F (v h) + realMap F (ε h) =
      realMap R b + s + realMap R (E h) at he
    change w + v h + ε h = _ + _ + s + _
    calc
      _ = (w + v h + ε h - (realMap F w + realMap F (v h) + realMap F (ε h))) +
          (realMap F w + realMap F (v h) + realMap F (ε h)) := by abel
      _ = _ := by
        nth_rw 2 [he]
        abel
  · intro k
    have hE := matrix_error hA hN hj (RatN.count_le hA h₄ hd') (RatN.count_le hA h₄ hm') R
      (fun i j => (hR i j).trans (RatN.q_le hA h₃₄)) (E h)
      (fun i => ((hlin h hh).2 i).trans (q_le_error hA h₄)) k
    have hε := matrix_error hA hN hj (RatN.count_le hA h₄ hd') (RatN.count_le hA h₄ hd') F hF
      (ε h) (fun i => ((hv h hh).2.2 i).trans (q_le_error hA h₄)) k
    let M := RatN.matrixExponent C₄
    have hCM : C ≤ M := by dsimp [M, RatN.matrixExponent]; omega
    have hsmall := ((hv h hh).2.2 k).trans (q_le_error hA (N := N) (j := j) hCM)
    have hadd := ((abs_sub _ _).trans (add_le_add hsmall hε)).trans (double_error hA)
    change _ ≤ Q A (M+4) / (N : ℝ)^j
    exact ((abs_add_le _ _).trans (add_le_add hadd
      (hE.trans (q_le_error hA (show M ≤ M+2 by omega))))).trans (double_error hA)

open private RatN.quotient_forward from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

private theorem controlledSubspace_mono {A : ℝ} {C D d : ℕ}
    {W : Submodule ℝ (Fin d → ℝ)} (hA : 2 ≤ A) (hCD : C ≤ D)
    (hW : ControlledSubspace A C W) : ControlledSubspace A D W := by
  obtain ⟨m,B,hd,hm,hB,hi,hs⟩ := hW
  exact ⟨m,B,RatN.count_le hA hCD hd,RatN.count_le hA hCD hm,
    fun i j => (hB i j).trans (RatN.q_le hA hCD),hi,hs⟩

set_option maxHeartbeats 1400000 in
/-- Prepare one degree for the simultaneous use of P.1. The shifts and
extension pairs are shared inputs to this construction. -/
theorem prepare_degree (C : ℕ) :
    ∃ E : ℕ, ∀ (A : ℝ) (N j d : ℕ), 2 ≤ A → 0 < N → 0 < j →
      ∀ (J : Submodule ℝ (Fin 4 → Fin d → ℝ)) (x : ℕ → Fin d → ℝ)
        (r : Fin 4 → Fin d → ℝ) (B : Finset Quad) (H : Finset ℕ) (s t : ℕ × ℕ),
      ControlledSubspace A C (J.map (realCoordinates d).toLinearMap) →
      (∀ b ∈ B, ∃ z ∈ J, ∀ c k, |x (b c) k - r c k - z c k| ≤ Q A C / (N : ℝ)^j) →
      H.Nonempty →
      (∀ h ∈ H, (∃ b ∈ firstFiber B h, (b 1, b 2) = s) ∧
        (∃ b ∈ firstFiber B h, (b 1, b 3) = t)) →
      let W := InvPetalSpec.firstImage J
      let P := InvPetalSpec.petalSpace J
      let D := InvPetalSpec.doubleSpace J
      ∃ (L U : Submodule ℝ (Fin d → ℝ)) (m : ℕ) (T : Matrix (Fin m) (Fin d) ℚ)
        (f : Fin 4 → ℕ → Fin m → ℝ) (w : Fin d → ℝ) (v err : ℕ → Fin d → ℝ),
        Disjoint L P ∧ L ⊔ P = D ∧ Disjoint U D ∧ U ⊔ D = W ∧
        ControlledSubspace A E L ∧ ControlledSubspace A E U ∧
        ControlledCount A E d ∧ IsQuotientCoordinateMap A E P T ∧
        w ∈ W ∧
        (∀ h ∈ H, v h ∈ D ∧ x h - r 0 = w + v h + err h ∧
          ∀ k, |err h k| ≤ Q A E / (N : ℝ)^j) ∧
        (∀ h, f 0 h = realMap T (x h - r 0)) ∧
        ∀ b ∈ B, ∀ i, |f 0 (b 0) i + f 1 (b 1) i - f 2 (b 2) i - f 3 (b 3) i| ≤
          Q A E / (N : ℝ)^j := by
  obtain ⟨S, hsplit⟩ := controlled_splitting C
  let C₀ := max C S
  obtain ⟨V, hquot⟩ := RatN.quotient C₀
  let C₁ := max C₀ V + 1
  let C₂ := (((((C₁+3)*4)+3)*4+3)*4)
  let C₃ := RatN.matrixExponent (C₂+4) + 2
  let C₄ := max C₃ V
  let C₅ := RatN.matrixExponent ((C₄+3)*4)
  let E := max (max C₀ V) (max C₃ C₅ + 2)
  refine ⟨E, ?_⟩
  intro A N j d hA hN hj J x r B H s t hJ hclose hH hpair
  dsimp only
  let P := InvPetalSpec.petalSpace J
  let D := InvPetalSpec.doubleSpace J
  let W := InvPetalSpec.firstImage J
  have hC₁ : C ≤ C₁ := by dsimp [C₁,C₀]; omega
  have hC₂ : C₁ ≤ C₂ := by dsimp [C₂]; omega
  have hC₃ : C₂ ≤ C₃ := by dsimp [C₃,RatN.matrixExponent]; omega
  have hC₄ : C₃ ≤ C₄ := le_max_left _ _
  have hC₅ : C₄ ≤ C₅ := by dsimp [C₅,RatN.matrixExponent]; omega
  have hSE : S ≤ E := by dsimp [E,C₀]; omega
  have hCE : C ≤ E := by dsimp [E,C₀]; omega
  have hVE : V ≤ E := by dsimp [E]; omega
  obtain ⟨hP,hD,L,U,hLP,hLD,hUD,hUW,hL,hU⟩ := hsplit A d J hA hJ
  obtain ⟨mP,T,hT⟩ := (hquot A d P hA (controlledSubspace_mono hA (le_max_right C S) hP)).1
  obtain ⟨mD,M,hM⟩ := (hquot A d D hA (controlledSubspace_mono hA (le_max_right C S) hD)).1
  have hTker : LinearMap.ker (realMap T) = P := hT.2.2.2.2
  have hMker : LinearMap.ker (realMap M) = D := hM.2.2.2.2
  obtain ⟨k,K,hd,hk,hK,_,hspan⟩ := hJ
  have hspan' : LinearMap.range (realMap K) = J.map (realCoordinates d).toLinearMap := by
    rw [realMap, Matrix.range_mulVecLin]
    exact hspan
  have hd₀ : ControlledCount A C d := (Nat.cast_le.mpr (by omega : d ≤ 4*d)).trans hd
  have hk₁ : ControlledCount A C₁ (Fintype.card (Fin k ⊕ Fin k)) := by
    apply RatN.count_le hA (show C+1 ≤ C₁ by dsimp [C₁,C₀]; omega)
    have h := controlled_product_dim hA hk (n := 2) (p := 1) (by decide)
    simpa [Fintype.card_sum, Fintype.card_prod, two_mul] using h
  have hd₁ := RatN.count_le hA hC₁ hd₀
  have hK₁ (i j) := (hK i j).trans (RatN.q_le hA hC₁)
  have hV₁ : V ≤ C₁ := by dsimp [C₁]; omega
  obtain ⟨Kp,hKp,hFp⟩ := petal_coordinate_factorization hA hd₁
    (RatN.count_le hA hC₁ hk) J K T hK₁
    (fun i j => (hT.2.2.1 i j).trans (RatN.q_le hA hV₁)) hspan' hTker.ge
  obtain ⟨Kd,hKd,hFd⟩ := double_coordinate_factorization hA hd₁ hk₁ J K M hK₁
    (fun i j => (hM.2.2.1 i j).trans (RatN.q_le hA hV₁)) hspan' hMker.ge
  have hd₂ := RatN.count_le hA (hC₁.trans hC₂) hd₀
  have hV₂ := hV₁.trans hC₂
  have hC₂p : C₂ ≤ C₂+2 := by omega
  obtain ⟨f,hf,hfclose⟩ := petal_approximate_additivity hA hN hj
    (RatN.count_le hA hC₂p hd₂) (RatN.count_le hA (hV₂.trans hC₂p) hT.2.1)
    J T Kp (fun i j => (hT.2.2.1 i j).trans (RatN.q_le hA (hV₂.trans hC₂p)))
    (fun i j => (hKp i j).trans (RatN.q_le hA hC₂p)) hFp x r
  obtain ⟨h₀,hh₀⟩ := hH
  obtain ⟨a₀,ha₀,ha₀s⟩ := (hpair h₀ hh₀).1
  obtain ⟨b₀,hb₀,hb₀t⟩ := (hpair h₀ hh₀).2
  obtain ⟨ha₀B,ha₀h⟩ := Finset.mem_filter.mp ha₀
  obtain ⟨hb₀B,hb₀h⟩ := Finset.mem_filter.mp hb₀
  let X (b : Quad) (c : Fin 4) := x (b c) - r c
  obtain ⟨z₀,hz₀,hz₀e⟩ := hclose a₀ ha₀B
  obtain ⟨v₀,hv₀,hv₀e⟩ := hclose b₀ hb₀B
  have hzero (h : ℕ) (hh : h ∈ H) :
      ∃ u ∈ D, ∀ i, |(x h - x h₀ - u) i| ≤ Q A C₅ / (N : ℝ)^j := by
    obtain ⟨a,ha,has⟩ := (hpair h hh).1
    obtain ⟨b,hb,hbt⟩ := (hpair h hh).2
    obtain ⟨haB,hah⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbB,hbh⟩ := Finset.mem_filter.mp hb
    obtain ⟨z,hz,hze⟩ := hclose a haB
    obtain ⟨v,hv,hve⟩ := hclose b hbB
    have hs := Prod.mk.inj (has.trans ha₀s.symm)
    have ht := Prod.mk.inj (hbt.trans hb₀t.symm)
    have hε {a : Quad} {z : Fin 4 → Fin d → ℝ} (ha : ∀ c i, |x (a c) i - r c i - z c i| ≤ Q A C / (N : ℝ)^j) c i :
        |X a c i - z c i| ≤ Q A C₂ / (N : ℝ)^j :=
      (ha c i).trans (q_le_error hA (hC₁.trans hC₂))
    have hconst := double_approximate_constancy hA hN hj hd₂
      (RatN.count_le hA hV₂ hM.2.1) J M Kd
      (fun i j => (hM.2.2.1 i j).trans (RatN.q_le hA hV₂)) hKd hFd
      (X a) (X a₀) (X b) (X b₀) z z₀ v v₀ hz hz₀ hv hv₀
      (hε hze) (hε hz₀e) (hε hve) (hε hv₀e)
      (by simp [X,hs.1]) (by simp [X,hs.2]) (by simp [X,ht.1]) (by simp [X,ht.2])
      (by simp [X,hah,ha₀h,hbh,hb₀h])
    have hX : X a 0 - X a₀ 0 = x h - x h₀ := by simp [X,hah,ha₀h]
    rw [hX] at hconst
    have hMC := quotient_map_mono hA (le_max_right C₃ V) hM
    have hsmall : RatNSpec.Small false A C₄ N j (realMap M (x h - x h₀)) :=
      (RatN.smallError A C₄ N j _ hA).2
        ⟨hN,hj,fun i => (hconst i).trans (q_le_error hA hC₄)⟩
    obtain ⟨u,hu,he⟩ := RatN.quotient_forward hA
      (by simpa only [Fintype.card_fin] using hMC.2.1)
      (by simpa only [Fintype.card_fin] using hMC.1) M hMC.2.2.1 (x h - x h₀) hsmall
    exact ⟨u,hMker ▸ hu,((RatN.smallError A C₅ N j _ hA).1 he).2.2⟩
  classical
  choose u hu hue using fun h : {h // h ∈ H} => hzero h h.2
  let v (h : ℕ) := if hh : h ∈ H then u ⟨h,hh⟩ else 0
  let err (h : ℕ) := x h - r 0 - (z₀ 0 + v h)
  refine ⟨L,U,mP,T,f,z₀ 0,v,err,hLP,hLD,hUD,hUW,
    controlledSubspace_mono hA hSE hL, controlledSubspace_mono hA hSE hU,
    RatN.count_le hA hCE hd₀, quotient_map_mono hA hVE hT,
    Submodule.mem_map_of_mem hz₀, ?_,hf,?_⟩
  · intro h hh
    refine ⟨by simpa [v,dite_eq_left hh] using hu ⟨h,hh⟩, by dsimp [err]; abel,?_⟩
    intro i
    have he : err h i = (x h₀ i - r 0 i - z₀ 0 i) + (x h i - x h₀ i - v h i) := by
      simp only [err,Pi.sub_apply,Pi.add_apply]
      ring
    rw [he]
    have he₀ := (hz₀e 0 i).trans (q_le_error hA (hC₁.trans (hC₂.trans (hC₃.trans (hC₄.trans hC₅)))))
    rw [ha₀h] at he₀
    have heu : |x h i - x h₀ i - v h i| ≤ Q A C₅ / (N : ℝ)^j := by
      simpa only [v,dite_eq_left hh,Pi.sub_apply] using hue ⟨h,hh⟩ i
    exact (((abs_add_le _ _).trans (add_le_add he₀ heu)).trans (double_error hA)).trans
      (q_le_error hA (by dsimp [E]; omega))
  · intro b hb i
    obtain ⟨z,hz,he⟩ := hclose b hb
    have hf₁ := hfclose b ⟨z,hz,fun c k => (he c k).trans
      (q_le_error hA (hC₁.trans (hC₂.trans hC₂p)))⟩ i
    exact hf₁.trans (q_le_error hA (show C₃ ≤ E by dsimp [E]; omega))

/-- Joint linearization for a family of coefficient coordinates with different
dimensions and error scales. -/
theorem linearize_coordinates {ι : Type} [Fintype ι] (Cdim Cin : ℕ) :
    ∃ Cout : ℕ, ∀ (A : ℝ) (N : ℕ) (d : ι → ℕ), 2 ≤ A → LongEnough A Cout N →
      ControlledCount A Cdim (Fintype.card (Σ i, Fin (d i))) →
      ∀ (H : Fin 4 → Finset ℕ) (B : Finset Quad)
        (f : Fin 4 → ℕ → ∀ i, Fin (d i) → ℝ) (ε : ι → ℝ),
        (∀ j, H j ⊆ initialSegment N) → (∀ i, 0 < ε i) →
        (N : ℝ)^3 / Q A Cin ≤ (B.card : ℝ) →
        (∀ b ∈ B, (∀ c, b c ∈ H c) ∧ b 0 + b 1 = b 2 + b 3 ∧
          ∀ i j, |f 0 (b 0) i j + f 1 (b 1) i j - f 2 (b 2) i j - f 3 (b 3) i j| ≤ ε i) →
        ∃ (H' : Finset ℕ) (m : ℕ) (β lo hi : Fin m → ℝ)
          (c : ∀ i, Fin (d i) → ℝ) (a : Fin m → ∀ i, Fin (d i) → ℝ)
          (E : ℕ → ∀ i, Fin (d i) → ℝ),
          H' ⊆ H 0 ∧ Dense A Cout H'.card N ∧ ControlledCount A Cout m ∧
          (∀ j, 0 ≤ lo j ∧ lo j < hi j ∧ hi j ≤ 1 ∧ hi j - lo j ≤ 1 / 20) ∧
          (∀ h ∈ H', (∀ j, Int.fract (β j * (h : ℝ)) ∈ Set.Ico (lo j) (hi j)) ∧
            ∀ i k, f 0 h i k = c i k + ∑ j, a j i k * Int.fract (β j * (h : ℝ)) + E h i k ∧
              |E h i k| ≤ ε i) ∧
          ∀ b : Quad, (∀ c, b c ∈ H') → b 0 + b 1 = b 2 + b 3 →
            ∀ j, Int.fract (β j * (b 0 : ℝ)) + Int.fract (β j * (b 1 : ℝ)) =
              Int.fract (β j * (b 2 : ℝ)) + Int.fract (β j * (b 3 : ℝ)) := by
  classical
  obtain ⟨Cout, hlin⟩ := Linearization.linearization Cdim Cin
  refine ⟨Cout, ?_⟩
  intro A N d hA hN hdim H B f ε hH hε hcard hB
  let I := Σ i, Fin (d i)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let F (c : Fin 4) (h : ℕ) (j : Fin (Fintype.card I)) := f c h (e.symm j).1 (e.symm j).2
  let δ (j : Fin (Fintype.card I)) := ε (e.symm j).1
  have hsubset : B ⊆ InvGraphSpec.approximateQuadruples H F δ := by
    intro b hb
    obtain ⟨hdom, heq, herr⟩ := hB b hb
    simp only [InvGraphSpec.approximateQuadruples, Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨hdom, heq, fun j => herr _ _⟩
  have hcard' := hcard.trans (Nat.cast_le.mpr (Finset.card_le_card hsubset))
  obtain ⟨H', m, β, c, a, E, lo, hi, hsub, hdens, hm, hint, hrep⟩ :=
    hlin A N _ hA hN hdim H F δ hH (fun j => hε _) hcard'
  refine ⟨H', m, β, lo, hi, fun i k => c (e ⟨i,k⟩),
    fun j i k => a j (e ⟨i,k⟩), fun h i k => E h (e ⟨i,k⟩), hsub,
    ⟨hN.1, ?_, hdens⟩, hm, hint, ?_, ?_⟩
  · have h := Finset.card_le_card (hsub.trans (hH 0))
    simpa [initialSegment, Nat.card_Icc] using h
  · intro h hh
    refine ⟨(hrep h hh).1, fun i k => ?_⟩
    have he : e.symm (e ⟨i,k⟩) = (⟨i,k⟩ : I) := e.symm_apply_apply _
    have hf : F 0 h (e ⟨i,k⟩) = f 0 h i k :=
      congrArg (fun v : I => f 0 h v.1 v.2) he
    have hδ : δ (e ⟨i,k⟩) = ε i := congrArg (fun v : I => ε v.1) he
    simpa only [hf, hδ] using (hrep h hh).2 (e ⟨i,k⟩)
  · intro b hb heq j
    exact fract_additive_of_mem_Ico heq (β j) (lo j) (hi j) (hint j).2.2.2
      (fun c => (hrep (b c) (hb c)).1 j)

private theorem total_dimension {A : ℝ} {C t : ℕ} (hA : 2 ≤ A) (d : Fin t → ℕ)
    (hd : ∀ i, ControlledCount A C (d i)) :
    ControlledCount A (C+t) (Fintype.card (Σ i : Fin t, Fin (d i))) := by
  simp only [ControlledCount, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum, power, pow_add]
  calc
    ∑ i : Fin t, (d i : ℝ) ≤ ∑ _i : Fin t, A ^ C :=
      Finset.sum_le_sum (fun i _ => hd i)
    _ = (t : ℝ) * A ^ C := by simp
    _ ≤ A ^ t * A ^ C := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (show (t : ℝ) ≤ (2 : ℝ)^t by exact_mod_cast t.lt_two_pow_self.le).trans
        (pow_le_pow_left₀ (by norm_num) hA t)
    _ = _ := mul_comm _ _

private theorem quotient_approx_mono {A : ℝ} {C D N j d : ℕ} (hA : 2 ≤ A)
    (hCD : C ≤ D) {W : Submodule ℝ (Fin d → ℝ)} {z : Fin d → ℝ}
    (hz : RjInQuotient A C N j W z) : RjInQuotient A D N j W z := by
  obtain ⟨m,T,hT,hz⟩ := hz
  exact ⟨m,T,quotient_map_mono hA hCD hT,(RatN.smallRj _ _ _ _ _).1
    (RatN.small_mono (RatN.q_le hA hCD) ((RatN.smallRj _ _ _ _ _).2 hz))⟩

private theorem fourth_power_loss {A : ℝ} (hA : 2 ≤ A) (C : ℕ) :
    16 * Q A C ^ 4 ≤ Q A (C+5) := by
  have hp : Q A C ^ 4 ≤ Q A (C+2) := by
    rw [show Q A C ^ 4 = (Q A C * Q A C) * (Q A C * Q A C) by ring]
    exact (mul_le_mul (RatN.q_mul hA C) (RatN.q_mul hA C)
      (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans (RatN.q_mul hA (C+1))
  have h16 : (16 : ℝ) ≤ Q A (C+4) := by
    apply le_trans _ (RatN.q_le hA (show 4 ≤ C+4 by omega))
    have ha : (2 : ℝ)^4 ≤ A^4 := pow_le_pow_left₀ (by norm_num) hA 4
    simp only [Q,power]
    linarith [Real.add_one_le_exp (A^4)]
  exact (mul_le_mul h16 (hp.trans (RatN.q_le hA (by omega))) (by positivity)
    (Real.exp_nonneg _)).trans (RatN.q_mul hA (C+4))

private theorem longEnough_mono {A : ℝ} {C D N : ℕ} (hA : 2 ≤ A)
    (hCD : C ≤ D) (hN : LongEnough A D N) : LongEnough A C N :=
  ⟨hN.1, (InvSize.boundsMonotone A C D hA hCD).1.trans hN.2⟩

set_option maxHeartbeats 2000000 in
private theorem simultaneous_real (t Cin : ℕ) :
    ∃ Cout : ℕ, ∀ (A : ℝ) (N : ℕ), 2 ≤ A → LongEnough A Cout N →
      ∀ (d : Fin t → ℕ) (J : ∀ i, Submodule ℝ (Fin 4 → Fin (d i) → ℝ))
        (H : Finset ℕ) (B : Finset Quad) (x : ∀ i, ℕ → Fin (d i) → ℝ),
      H ⊆ initialSegment N →
      (∀ i, ControlledSubspace A Cin ((J i).map (realCoordinates (d i)).toLinearMap)) →
      (∀ i h, h ∈ H → ∀ k, |x i h k| ≤ Q A Cin) →
      (N : ℝ)^3 / Q A Cin ≤ (B.card : ℝ) →
      (∀ b ∈ B, (∀ c, b c ∈ H) ∧ b 0 + b 1 = b 2 + b 3 ∧
        ∀ i : Fin t, RjInQuotient A Cin N (i.val+1)
          ((J i).map (realCoordinates (d i)).toLinearMap)
          (realCoordinates (d i) (fun c => x i (b c)))) →
      let W := fun i => InvPetalSpec.firstImage (J i)
      let P := fun i => InvPetalSpec.petalSpace (J i)
      let D := fun i => InvPetalSpec.doubleSpace (J i)
      ∃ (H' : Finset ℕ) (L U : ∀ i, Submodule ℝ (Fin (d i) → ℝ))
        (r : ∀ i, Fin (d i) → ℚ) (m : ℕ) (β lo hi : Fin m → ℝ)
        (c : ∀ i, Fin (d i) → ℝ) (a : ∀ i, Fin m → Fin (d i) → ℝ)
        (err p : ∀ i, ℕ → Fin (d i) → ℝ),
        H' ⊆ H ∧ Dense A Cout H'.card N ∧ ControlledCount A Cout m ∧
        (∀ i, Disjoint (L i) (P i) ∧ L i ⊔ P i = D i ∧ Disjoint (U i) (D i) ∧ U i ⊔ D i = W i ∧
          ControlledSubspace A Cout (L i) ∧ ControlledSubspace A Cout (U i) ∧
          (∀ j, (rationalHeight (r i j) : ℝ) ≤ Q A Cout) ∧ c i ∈ W i ∧ ∀ k, a i k ∈ L i) ∧
        (∀ j, 0 ≤ lo j ∧ lo j < hi j ∧ hi j ≤ 1 ∧ hi j - lo j ≤ 1 / 20) ∧
        (∀ h ∈ H', (∀ j, Int.fract (β j * (h : ℝ)) ∈ Set.Ico (lo j) (hi j)) ∧
          ∀ i, (∀ j, |err i h j| ≤ Q A Cout / (N : ℝ)^(i.val+1)) ∧ p i h ∈ P i ∧
            x i h = (fun j => (r i j : ℝ)) + err i h + c i +
              (∑ j, Int.fract (β j * (h : ℝ)) • a i j) + p i h) ∧
        (∀ b : Quad, (∀ c, b c ∈ H') → b 0 + b 1 = b 2 + b 3 →
          ∀ j, Int.fract (β j * (b 0 : ℝ)) + Int.fract (β j * (b 1 : ℝ)) =
            Int.fract (β j * (b 2 : ℝ)) + Int.fract (β j * (b 3 : ℝ))) := by
  classical
  let C₀ := Cin + t
  obtain ⟨C₁,hfix⟩ := fixed_translates C₀
  let C₂ := max Cin C₁
  let Dens := C₂ + 6
  obtain ⟨C₃,hdegree⟩ := prepare_degree C₂
  obtain ⟨C₄,hlinearize⟩ := linearize_coordinates (ι := Fin t) (C₃+t) Dens
  let C₅ := RatN.matrixExponent (((((((C₃+3)*4)+3)*4+3)*4)+3)*4) + 4
  let Cout := max (max C₄ C₅) (max C₁ C₃)
  refine ⟨Cout, ?_⟩
  intro A N hA hN d J H B x hH hJ hx hcard hB
  have hC₀ : Cin ≤ C₀ := by dsimp [C₀]; omega
  have hC₂ : Cin ≤ C₂ := le_max_left _ _
  have hC₁₂ : C₁ ≤ C₂ := le_max_right _ _
  have hC₁ : C₁ ≤ Cout := by dsimp [Cout]; omega
  have hC₃ : C₃ ≤ Cout := by dsimp [Cout]; omega
  have hC₄ : C₄ ≤ Cout := by dsimp [Cout]; omega
  have hC₅ : C₅ ≤ Cout := by dsimp [Cout]; omega
  have hBpos : B.Nonempty := Finset.card_pos.mp (by
    have hn := hN.1
    exact_mod_cast (lt_of_lt_of_le (show 0 < (N : ℝ)^3 / Q A Cin from
      div_pos (by positivity) (Real.exp_pos _)) hcard))
  have hHcard : H.card ≤ N := by simpa [initialSegment] using Finset.card_le_card hH
  let X (i : Fin t) (b : Quad) := realCoordinates (d i) (fun c => x i (b c))
  let Jc (i : Fin t) := (J i).map (realCoordinates (d i)).toLinearMap
  have hd₀ (i : Fin t) : ControlledCount A Cin (4*d i) := by
    obtain ⟨_,_,hd,_,_,_,_⟩ := hJ i
    exact hd
  have hX (i : Fin t) (b : Quad) (hb : b ∈ B) (k : Fin (4*d i)) :
      |X i b k| ≤ Q A C₀ :=
    (hx i _ ((hB b hb).1 _) _).trans (RatN.q_le hA hC₀)
  obtain ⟨B₁,r,hB₁,hB₁card,hr,hclose⟩ := hfix A N (fun i => 4*d i) B (fun i => i.val+1)
    hA hN.1 hBpos (total_dimension hA _ hd₀) Jc X
    (fun i => controlledSubspace_mono hA hC₀ (hJ i)) hX
    (fun i b hb => quotient_approx_mono hA hC₀ ((hB b hb).2.2 i))
  let R (i : Fin t) (c : Fin 4) (k : Fin (d i)) := (r i (finProdFinEquiv (c,k)) : ℝ)
  have hclose' (i : Fin t) (b : Quad) (hb : b ∈ B₁) :
      ∃ z ∈ J i, ∀ c k, |x i (b c) k - R i c k - z c k| ≤ Q A C₂ / (N : ℝ)^(i.val+1) := by
    obtain ⟨v,hv,he⟩ := hclose i b hb
    obtain ⟨z,hz,hzv⟩ := Submodule.mem_map.mp hv
    refine ⟨z,hz,fun c k => ?_⟩
    have h := he (finProdFinEquiv (c,k))
    change (realCoordinates (d i)) z = v at hzv
    rw [← hzv] at h
    change |x i (b (finProdFinEquiv.symm (finProdFinEquiv (c,k))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (c,k))).2 -
        R i c k - z (finProdFinEquiv.symm (finProdFinEquiv (c,k))).1
          (finProdFinEquiv.symm (finProdFinEquiv (c,k))).2| ≤ _ at h
    rw [Equiv.symm_apply_apply] at h
    exact h.trans (q_le_error hA hC₁₂)
  have hcard₁ : (N : ℝ)^3 / Q A (C₂+1) ≤ (B₁.card : ℝ) := by
    have hq : Q A Cin * Q A C₁ ≤ Q A (C₂+1) :=
      (mul_le_mul (RatN.q_le hA hC₂) (RatN.q_le hA hC₁₂)
        (Real.exp_nonneg _) (Real.exp_nonneg _)).trans (RatN.q_mul hA C₂)
    calc
      _ ≤ (N : ℝ)^3 / (Q A Cin * Q A C₁) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hq
      _ = ((N : ℝ)^3 / Q A Cin) / Q A C₁ := by rw [div_div]
      _ ≤ (B.card : ℝ) / Q A C₁ := div_le_div_of_nonneg_right hcard (Real.exp_nonneg _)
      _ ≤ _ := hB₁card
  obtain ⟨H₂,B₂,s,u,hH₂,hB₂,hH₂card,hB₂card,hstart,hpairs⟩ := common_extensions
    hN.1 (Real.exp_pos _) hHcard (fun b hb => ⟨(hB b (hB₁ hb)).1,(hB b (hB₁ hb)).2.1⟩) hcard₁
  have h₂pos : H₂.Nonempty := Finset.card_pos.mp (by
    have hn := hN.1
    exact_mod_cast (lt_of_lt_of_le (show 0 < (N : ℝ) / (8 * Q A (C₂+1)^3) from
      div_pos (by positivity) (mul_pos (by norm_num) (pow_pos (Real.exp_pos _) _))) hH₂card))
  have hB₂dense : (N : ℝ)^3 / Q A Dens ≤ (B₂.card : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) (pow_pos (Real.exp_pos _) _))
      (fourth_power_loss hA (C₂+1))).trans hB₂card
  choose L U m T f w v err hLP hLD hUD hUW hL hU hd hT hw hv hf hfclose using
    fun i : Fin t => hdegree A N (i.val+1) (d i) hA hN.1 (by omega) (J i) (x i) (R i) B₁ H₂ s u
      (controlledSubspace_mono hA hC₂ (hJ i)) (hclose' i) h₂pos hpairs
  let sets (c : Fin 4) := if c = 0 then H₂ else H
  have hsets (c : Fin 4) : sets c ⊆ initialSegment N := by
    by_cases hc : c = 0
    · simpa [sets,hc] using hH₂.trans hH
    · simpa [sets,hc] using hH
  have hBsets (b : Quad) (hb : b ∈ B₂) (c : Fin 4) : b c ∈ sets c := by
    by_cases hc : c = 0
    · simpa [sets,hc] using hstart b hb
    · simpa [sets,hc] using (hB b (hB₁ (hB₂ hb))).1 c
  let ε (i : Fin t) := Q A C₃ / (N : ℝ)^(i.val+1)
  obtain ⟨H',n,β,lo,hi,b,a,e,hsub,hdense,hn,hinterval,hrepr,hadd⟩ :=
    hlinearize A N m hA (longEnough_mono hA hC₄ hN)
      (total_dimension hA _ (fun i => (hT i).2.1)) sets B₂ (fun c h i => f i c h) ε hsets
      (fun i => div_pos (Real.exp_pos _) (pow_pos (Nat.cast_pos.mpr hN.1) _)) hB₂dense
      (fun b hb => ⟨hBsets b hb,(hB b (hB₁ (hB₂ hb))).2.1,fun i => hfclose i b (hB₂ hb)⟩)
  have hsub' : H' ⊆ H₂ := by simpa [sets] using hsub
  have hlin (i : Fin t) (h : ℕ) (hh : h ∈ H') :
      realMap (T i) (x i h - R i 0) =
        b i + (∑ k, Int.fract (β k * (h : ℝ)) • a k i) + e h i ∧
      ∀ k, |e h i k| ≤ ε i := by
    rw [← hf i h]
    refine ⟨?_, fun k => ((hrepr h hh).2 i k).2⟩
    funext k
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      ((hrepr h hh).2 i k).1
  choose c α E p hc hα hidentity using fun i : Fin t =>
    lift_petal_coordinates hA hN.1 (by omega : 0 < i.val+1) (hd i) (hT i).2.1
      _ _ _ (L i) (InvPetal.doubleSpace_le_firstImage (J i)) (hLD i) (hL i)
      (T i) (hT i).2.2.1 (hT i).2.2.2.2 H' (fun h => x i h - R i 0) (w i) (hw i)
      (v i) (err i) (fun h hh => hv i h (hsub' hh))
      (b i) (fun k => a k i) β (fun h => e h i) (hlin i)
  refine ⟨H',L,U,fun i k => r i (finProdFinEquiv (0,k)),n,β,lo,hi,c,α,E,p,
    hsub'.trans hH₂, ⟨hdense.1,hdense.2.1,?_⟩, RatN.count_le hA hC₄ hn, ?_,
    hinterval, ?_, hadd⟩
  · exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.exp_pos _) (RatN.q_le hA hC₄)).trans hdense.2.2
  · intro i
    exact ⟨hLP i,hLD i,hUD i,hUW i,controlledSubspace_mono hA hC₃ (hL i),
      controlledSubspace_mono hA hC₃ (hU i),
      fun j => (hr i _).trans (RatN.q_le hA hC₁),hc i,hα i⟩
  · intro h hh
    refine ⟨(hrepr h hh).1,fun i => ?_⟩
    obtain ⟨hp,he,hebound⟩ := hidentity i h hh
    refine ⟨fun j => (hebound j).trans (q_le_error hA hC₅), hp, ?_⟩
    have he' := sub_eq_iff_eq_add.mp he
    simpa only [R] using (show x i h = (fun j => (r i (finProdFinEquiv (0,j)) : ℝ)) +
      E i h + c i + (∑ j, Int.fract (β j * (h : ℝ)) • α i j) + p i h by rw [he']; abel)


section Coordinates

open InvPetalSpec

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}

private theorem directions_in_coordinates (e : V ≃ₗ[ℝ] (Fin d → ℝ))
    (J : Submodule ℝ (Fin 4 → V)) :
    let K := J.map (InvPetal.copyCoordinates e).toLinearMap
    (firstImage J).map e.toLinearMap = firstImage K ∧
      (petalSpace J).map e.toLinearMap = petalSpace K ∧
      (doubleSpace J).map e.toLinearMap = doubleSpace K := by
  classical
  let C := InvPetal.copyCoordinates e
  let K := J.map C.toLinearMap
  have hmem (x : Fin 4 → V) : C x ∈ K ↔ x ∈ J := by
    change x ∈ K.comap C.toLinearMap ↔ _
    rw [Submodule.comap_map_eq_of_injective C.injective]
  have he (S : Submodule ℝ V) (x : V) : e x ∈ S.map e.toLinearMap ↔ x ∈ S := by
    change x ∈ (S.map e.toLinearMap).comap e.toLinearMap ↔ _
    rw [Submodule.comap_map_eq_of_injective e.injective]
  have hs (c : Fin 4) (x : V) : C (Pi.single c x) = Pi.single c (e x) := by
    funext j k
    change e ((Pi.single c x : Fin 4 → V) j) k = (Pi.single c (e x) : Fin 4 → Fin d → ℝ) j k
    by_cases h : j = c <;> simp [h]
  have hp : (petalSpace J).map e.toLinearMap = petalSpace K := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [he]
    change Pi.single (0 : Fin 4) x ∈ J ↔ Pi.single (0 : Fin 4) (e x) ∈ K
    rw [← hs,hmem]
  have ht (c : Fin 4) (x : V) : e x ∈ twoCoordinateImage K c ↔ x ∈ twoCoordinateImage J c := by
    change (∃ y, Pi.single (0 : Fin 4) (e x) + Pi.single c y ∈ K) ↔
      (∃ y, Pi.single (0 : Fin 4) x + Pi.single c y ∈ J)
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨v,rfl⟩ := e.surjective y
      exact ⟨v, by rwa [← hs 0, ← hs c, ← map_add, hmem] at hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨e y, by rwa [← hs 0, ← hs c, ← map_add, hmem]⟩
  refine ⟨?_,hp,?_⟩
  · change (J.map (LinearMap.proj 0)).map e.toLinearMap =
      (J.map C.toLinearMap).map (LinearMap.proj 0)
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [he]
    change (_ ∧ _) ↔ (_ ∧ _)
    exact (and_congr (ht 3 x) (ht 2 x)).symm

end Coordinates

universe u v

set_option maxHeartbeats 1500000 in
/-- The simultaneous restriction of the normalized shift coefficients. -/
theorem simultaneousRestriction : SimSpec.simultaneousRestrictionStatement.{u,v} := by
  intro t Cin _
  obtain ⟨Cout,hreal⟩ := simultaneous_real t Cin
  refine ⟨Cout, ?_⟩
  intro A N hA hN G F l hl hrank d e J η hnull H B x hH hJ hx hcard hB
  let K (i : Fin t) := (J (i.val+1)).map (InvPetal.copyCoordinates (e i)).toLinearMap
  have hcoord (i : Fin t) : (K i).map (realCoordinates (d i)).toLinearMap =
      (J (i.val+1)).map (SimSpec.copyCoordinates (e i)).toLinearMap := by
    simp only [K, ← Submodule.map_comp]
    rfl
  obtain ⟨H',L,U,r,m,β,lo,hi,c,a,err,p,hsub,hdens,hm,hsplit,hint,hrep,hadd⟩ :=
    hreal A N hA hN d K H B (fun i h => e i (x i h)) hH
      (fun i => (hcoord i).symm ▸ hJ i) hx hcard (fun b hb => by
        obtain ⟨hdom,heq,hq⟩ := hB b hb
        refine ⟨hdom,heq,fun i => ?_⟩
        rw [hcoord]
        exact hq i)
  let E (i : Fin t) := Submodule.orderIsoMapComap (e i)
  let L' (i : Fin t) := (E i).symm (L i)
  let U' (i : Fin t) := (E i).symm (U i)
  let W (i : Fin t) := InvPetalSpec.firstImage (J (i.val+1))
  let P (i : Fin t) := InvPetalSpec.petalSpace (J (i.val+1))
  let D (i : Fin t) := InvPetalSpec.doubleSpace (J (i.val+1))
  have hcoords (i : Fin t) := directions_in_coordinates (e i) (J (i.val+1))
  have hW (i : Fin t) : E i (W i) = InvPetalSpec.firstImage (K i) := (hcoords i).1
  have hP (i : Fin t) : E i (P i) = InvPetalSpec.petalSpace (K i) := (hcoords i).2.1
  have hD (i : Fin t) : E i (D i) = InvPetalSpec.doubleSpace (K i) := (hcoords i).2.2
  have hmem (i : Fin t) (S : Submodule ℝ _) (y : Fin (d i) → ℝ) :
      (e i).symm y ∈ S ↔ y ∈ E i S := by
    change (e i).symm y ∈ S ↔ y ∈ S.map (e i).toLinearMap
    rw [← (e i).apply_symm_apply y]
    change (e i).symm (e i ((e i).symm y)) ∈ S ↔
      (e i).symm y ∈ (S.map (e i).toLinearMap).comap (e i).toLinearMap
    rw [LinearEquiv.symm_apply_apply, Submodule.comap_map_eq_of_injective (e i).injective]
  refine ⟨H',L',U',r,m,β,lo,hi,fun i => (e i).symm (c i),fun i j => (e i).symm (a i j),
    fun i h => (e i).symm (err i h),fun i h => (e i).symm (p i h),
    hsub,hdens,hm,?_,hint,?_,hadd⟩
  · intro i
    obtain ⟨hlp,hld,hud,huw,hLc,hUc,hr,hc,ha⟩ := hsplit i
    change Disjoint (L' i) (P i) ∧ L' i ⊔ P i = D i ∧
      Disjoint (U' i) (D i) ∧ U' i ⊔ D i = W i ∧
      ControlledSubspace A Cout (E i (L' i)) ∧ ControlledSubspace A Cout (E i (U' i)) ∧ _
    have hL : E i (L' i) = L i := (E i).apply_symm_apply _
    have hU : E i (U' i) = U i := (E i).apply_symm_apply _
    refine ⟨?_,?_,?_,?_,hL.symm ▸ hLc,hU.symm ▸ hUc,hr,?_,?_⟩
    · apply disjoint_iff_inf_le.mpr
      apply (E i).le_iff_le.mp
      rw [(E i).map_inf,hL,hP,(E i).map_bot]
      exact disjoint_iff_inf_le.mp hlp
    · apply (E i).injective
      rw [(E i).map_sup,hL,hP,hD,hld]
    · apply disjoint_iff_inf_le.mpr
      apply (E i).le_iff_le.mp
      rw [(E i).map_inf,hU,hD,(E i).map_bot]
      exact disjoint_iff_inf_le.mp hud
    · apply (E i).injective
      rw [(E i).map_sup,hU,hD,hW,huw]
    · rw [hmem,hW]; exact hc
    · intro j
      rw [hmem,hL]; exact ha j
  · intro h hh
    refine ⟨(hrep h hh).1,fun i => ?_⟩
    obtain ⟨he,hp,hformula⟩ := (hrep h hh).2 i
    refine ⟨fun j => ?_,?_,?_⟩
    · simpa only [LinearEquiv.apply_symm_apply] using he j
    · change (e i).symm (p i h) ∈ P i
      rw [hmem,hP]
      exact hp
    · have h := congrArg (e i).symm hformula
      simpa only [LinearEquiv.symm_apply_apply,map_add,map_sum,map_smul] using h


end

end LocalUniformity.Sim
