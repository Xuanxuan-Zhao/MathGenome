import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpBall

namespace LocalUniformity.SpBall

open SpRecordsSpec SpBallSpec

variable {V E : Type*}

attribute [local instance] Classical.propDecidable

private theorem ball_subset_component (I : Incidence V E) (R : Finset E)
    {C : Finset V} {root : V} (hroot : root ∈ C)
    (hclosed : ∀ e ∈ R, I.src e ∈ C → I.dst e ∈ C) (m : ℕ) :
    ball I R root m ⊆ C := by
  classical
  induction m with
  | zero => simpa [ball]
  | succ m ih =>
    intro a ha
    rw [ball, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact ih ha
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨heR, hsrc⟩ := Finset.mem_filter.mp he
      exact hclosed e heR (ih hsrc)

private theorem exists_slow_growth (f : ℕ → ℕ) (hzero : f 0 = 1)
    {M : ℝ} (hbound : ∀ m, (f m : ℝ) ≤ M) :
    ∃ m : ℕ, f (m + 1) ≤ 2 * f m ∧ (m : ℝ) ≤ Real.log M / Real.log 2 := by
  classical
  have growth (m : ℕ) (h : ∀ j < m, ¬ f (j + 1) ≤ 2 * f j) : 2 ^ m ≤ f m := by
    induction m with
    | zero => simp [hzero]
    | succ m ih =>
      have hm := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
      have hstep := Nat.lt_of_not_ge (h m (Nat.lt_succ_self m))
      rw [pow_succ]
      omega
  have hex : ∃ m, f (m + 1) ≤ 2 * f m := by
    by_contra! hn
    obtain ⟨m, hm⟩ := exists_nat_gt M
    have hlt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast m.lt_two_pow_self
    have hle : (2 : ℝ) ^ m ≤ (f m : ℝ) := by
      exact_mod_cast growth m (fun j _ => not_le_of_gt (hn j))
    exact hm.not_ge (hlt.le.trans (hle.trans (hbound m)))
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hg : (2 : ℝ) ^ Nat.find hex ≤ (f (Nat.find hex) : ℝ) := by
    exact_mod_cast growth (Nat.find hex) (fun _ hj => Nat.find_min hex hj)
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.find hex)
    (hg.trans (hbound (Nat.find hex)))
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog

private theorem next_ball_internal_lower [Fintype E]
    (I : Incidence V E) (R : Finset E) (root : V) (m : ℕ) (D : ℝ)
    (hdeg : ∀ a ∈ ball I R root m, D ≤ ((R.filter (fun e => I.src e = a)).card : ℝ)) :
    (ball I R root m).card * D ≤ (internalRecords I R (ball I R root (m + 1))).card := by
  classical
  let A := ball I R root m
  let B := ball I R root (m + 1)
  let outgoing := R.filter (fun e => I.src e ∈ A)
  have hinternal : outgoing ⊆ internalRecords I R B := by
    intro e he
    obtain ⟨heR, hsrc⟩ := Finset.mem_filter.mp he
    apply Finset.mem_inter.mpr
    refine ⟨heR, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    constructor
    · exact Finset.mem_union_left _ hsrc
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  have hfibers (a : V) (ha : a ∈ A) :
      outgoing.filter (fun e => I.src e = a) = R.filter (fun e => I.src e = a) := by
    ext e
    simp only [outgoing, Finset.mem_filter]
    constructor
    · rintro ⟨⟨he, _⟩, h⟩
      exact ⟨he, h⟩
    · rintro ⟨he, h⟩
      exact ⟨⟨he, h ▸ ha⟩, h⟩
  have hmaps : (outgoing : Set E).MapsTo I.src (A : Set V) := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  calc
    (A.card : ℝ) * D = ∑ _a ∈ A, D := by simp
    _ ≤ ∑ a ∈ A, ((outgoing.filter (fun e => I.src e = a)).card : ℝ) :=
      Finset.sum_le_sum fun a ha => by rw [hfibers a ha]; exact hdeg a ha
    _ = outgoing.card := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps).symm
    _ ≤ (internalRecords I R B).card := by exact_mod_cast Finset.card_le_card hinternal

private theorem card_le_multiplicity_mul_distinct [Fintype E]
    (I : Incidence V E) (F : Finset E) (J : ℕ)
    (hJ : ∀ a p q, multiplicity I a p q ≤ J) :
    F.card ≤ (F.image (recordKey I)).card * J := by
  classical
  rw [Finset.card_eq_sum_card_image (recordKey I) F]
  calc
    _ ≤ ∑ _t ∈ F.image (recordKey I), J := by
      apply Finset.sum_le_sum
      intro t _
      refine le_trans (Finset.card_le_card ?_) (hJ t.1 t.2.2.1 t.2.2.2)
      intro e he
      have hkey := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        congrArg Prod.fst hkey, congrArg (fun x => x.2.2.1) hkey,
        congrArg (fun x => x.2.2.2) hkey⟩
    _ = _ := by simp

private theorem size_of_mixing {n N S b C δ : ℝ}
    (hn : 0 ≤ n) (hN : 0 < N) (hS : 2 ≤ S) (hbudget : 4 * b ^ 2 ≤ S)
    (hC : 0 < C) (hbC : C ≤ b) (hδ : 0 < δ) (hbδ : δ⁻¹ ≤ b)
    (hmix : δ / 4 ≤ C * (n / N + S ^ (-40 : ℤ))) :
    N / (8 * b ^ 2) ≤ n := by
  have hb : 0 < b := hC.trans_le hbC
  have hbδ' : 1 ≤ b * δ := (inv_le_iff_one_le_mul₀ hδ).mp hbδ
  have hSpos : 0 < S := by linarith
  have hpow : 8 * b ^ 2 ≤ S ^ (40 : ℕ) := by
    calc
      8 * b ^ 2 ≤ 2 * S := by linarith
      _ ≤ S ^ (2 : ℕ) := by nlinarith [mul_nonneg hSpos.le (show 0 ≤ S - 2 by linarith)]
      _ ≤ S ^ (40 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hzpow : S ^ (-40 : ℤ) = (S ^ (40 : ℕ))⁻¹ := by
    rw [show (-40 : ℤ) = -(40 : ℤ) from rfl, zpow_neg]
    norm_cast
  rw [hzpow] at hmix
  have heps : (S ^ (40 : ℕ))⁻¹ ≤ (8 * b ^ 2)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr hpow
  have hsum : 0 ≤ n / N + (S ^ (40 : ℕ))⁻¹ := by positivity
  have hmix' := mul_le_mul_of_nonneg_right hbC hsum
  by_contra! hsmall
  have hratio : n / N < (8 * b ^ 2)⁻¹ := by
    apply (div_lt_iff₀ hN).mpr
    simpa only [div_eq_mul_inv, mul_comm N] using hsmall
  have htotal : n / N + (S ^ (40 : ℕ))⁻¹ < 2 * (8 * b ^ 2)⁻¹ := by linarith
  have hlt := mul_lt_mul_of_pos_left htotal hb
  have hcancel : b * (2 * (8 * b ^ 2)⁻¹) = b⁻¹ / 4 := by field_simp; ring
  rw [hcancel] at hlt
  have hle : b⁻¹ ≤ δ := (inv_le_iff_one_le_mul₀ hb).mpr (by simpa [mul_comm] using hbδ')
  linarith

theorem exists_ball : SpBallSpec.ballStatement := by
  classical
  intro V E _ _ L k d X P G R C root C_V C_mix δ b
  dsimp only
  intro hϖ hS hbudget hCV hCmix hδ hC hJ hbδ hbC hroot _ hclosed hdeg hmix
  set N := SpScaleSpec.N G.Y G.windows.length with hNdef
  set S := SpScaleSpec.S G.Y G.windows.length with hSdef
  set ϖ : ℝ := (primeCount G.T : ℝ)
  have hN : 0 < N := div_pos G.Y_pos G.windows.length_pos
  have hSpos : 0 < S := by linarith
  have hb : 0 < b := hCmix.trans_le hbC
  have hcontain (j : ℕ) := ball_subset_component G.incidence R hroot hclosed j
  have hbound (j : ℕ) : ((ball G.incidence R root j).card : ℝ) ≤ C_V * N :=
    le_trans (by exact_mod_cast Finset.card_le_card (hcontain j)) hC
  obtain ⟨m, hslow, hlog⟩ := exists_slow_growth
    (fun j => (ball G.incidence R root j).card) (by simp [ball]) hbound
  let A := ball G.incidence R root m
  let B := ball G.incidence R root (m + 1)
  let F := internalRecords G.incidence R B
  have hcount := next_ball_internal_lower G.incidence R root m (δ * ϖ ^ 2 / 2)
    (fun a ha => hdeg a (hcontain m ha))
  change (A.card : ℝ) * (δ * ϖ ^ 2 / 2) ≤ (F.card : ℝ) at hcount
  have hslow' : (B.card : ℝ) ≤ 2 * A.card := by exact_mod_cast hslow
  have hmass : 0 < (B.card : ℝ) * ϖ ^ 2 := by
    have hrootB (j : ℕ) : root ∈ ball G.incidence R root j := by
      induction j with
      | zero => simp [ball]
      | succ j ih => exact Finset.mem_union_left _ ih
    have hn : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨root, hrootB _⟩
    positivity
  have hdensity : δ / 4 * ((B.card : ℝ) * ϖ ^ 2) ≤ (F.card : ℝ) := by
    have hscale := mul_le_mul_of_nonneg_right hslow' (show 0 ≤ δ * ϖ ^ 2 by positivity)
    linarith only [hscale, hcount]
  have hinternal : (F.card : ℝ) ≤ edgeCount G.incidence B B := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₁ := R) (s₂ := recordsBetween G.incidence B B))
  have hmixB := hmix B B
  rw [Real.sqrt_mul_self (Nat.cast_nonneg B.card)] at hmixB
  have hmix_density : δ / 4 ≤ C_mix * ((B.card : ℝ) / N + S ^ (-40 : ℤ)) := by
    apply le_of_mul_le_mul_right _ hmass
    calc
      _ ≤ (edgeCount G.incidence B B : ℝ) := hdensity.trans hinternal
      _ ≤ _ := hmixB.trans_eq (by ring)
  have hsize := size_of_mixing (Nat.cast_nonneg B.card) hN hS hbudget hCmix hbC hδ hbδ
    hmix_density
  have hdupNat := card_le_multiplicity_mul_distinct G.incidence F G.J₀ G.multiplicity_le
  have hdup : (F.card : ℝ) ≤ (distinctInternalCount G.incidence R B : ℝ) * G.J₀ := by
    exact_mod_cast hdupNat
  have hJscale : (G.J₀ : ℝ) ≤ S * (δ / 4) := by
    have hone : 1 ≤ b * δ := (inv_le_iff_one_le_mul₀ hδ).mp hbδ
    have h₁ := mul_le_mul_of_nonneg_left hone hb.le
    have h₂ := mul_le_mul_of_nonneg_right hbudget hδ.le
    calc
      (G.J₀ : ℝ) ≤ b := hJ
      _ ≤ S * (δ / 4) := by linarith only [h₁, h₂]
  have hdistinct : S⁻¹ * (B.card : ℝ) * ϖ ^ 2 ≤ distinctInternalCount G.incidence R B := by
    have hscaled := mul_le_mul_of_nonneg_left hJscale
      (Nat.cast_nonneg (distinctInternalCount G.incidence R B))
    have hcombine := hdensity.trans (hdup.trans hscaled)
    have hcancel : (B.card : ℝ) * ϖ ^ 2 ≤ S * distinctInternalCount G.incidence R B := by
      apply le_of_mul_le_mul_left _ (show 0 < δ / 4 by positivity)
      convert hcombine using 1
      ring
    calc
      _ = ((B.card : ℝ) * ϖ ^ 2) / S := by ring
      _ ≤ _ := (div_le_iff₀ hSpos).mpr (by simpa only [mul_comm S] using hcancel)
  refine ⟨m + 1, by omega, ?_, hcontain _, ?_, (le_div_iff₀ hmass).mpr hdensity, hsize,
    hdistinct⟩
  · push_cast
    linarith
  · simpa using hslow

/-- The explicit radius bound is uniform in the moving scale and root. -/
theorem radius_le_log_mul {C_V N r : ℝ} (hCV : 0 < C_V) (hN : 0 < N)
    (hS : 1 ≤ Real.log N) (hr : r ≤ 1 + Real.log (C_V * N) / Real.log 2) :
    r ≤ (1 + (|Real.log C_V| + 1) / Real.log 2) * Real.log N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_mul hCV.ne' hN.ne'] at hr
  have h₁ := mul_le_mul_of_nonneg_left hS (abs_nonneg (Real.log C_V))
  have h₂ := le_abs_self (Real.log C_V)
  apply le_of_mul_le_mul_right _ hlog2
  calc
    r * Real.log 2 ≤ (1 + (Real.log C_V + Real.log N) / Real.log 2) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hr hlog2.le
    _ = Real.log 2 + Real.log C_V + Real.log N := by field_simp; ring
    _ ≤ (Real.log 2 + |Real.log C_V| + 1) * Real.log N := by
      nlinarith [mul_le_mul_of_nonneg_left hS hlog2.le]
    _ = _ := by field_simp; ring

open Filter in
/-- The numerical cutoff in the finite ball assertion follows from the source's
subpower bound relative to `S = log N`. -/
theorem eventually_ball_budget {ι : Type*} {l : Filter ι} {N b : ι → ℝ}
    (hN : Tendsto N l atTop) (hb : SpScaleSpec.IsSubpowerBound l N b) :
    ∀ᶠ i in l, 2 ≤ Real.log (N i) ∧ 4 * b i ^ 2 ≤ Real.log (N i) := by
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp (hb (1 / 4) (by norm_num))
  have hlog : Tendsto (fun i => Real.log (N i)) l atTop := Real.tendsto_log_atTop.comp hN
  filter_upwards [hK, hlog.eventually_ge_atTop (max 2 ((2 * |K|) ^ 4))] with i hi hlarge
  have hS : 2 ≤ Real.log (N i) := (le_max_left _ _).trans hlarge
  have hSpos : 0 ≤ Real.log (N i) := by linarith
  have hpow : (2 * |K|) ^ (4 : ℕ) ≤ Real.log (N i) := (le_max_right _ _).trans hlarge
  have hk : 2 * |K| ≤ Real.log (N i) ^ (1 / 4 : ℝ) := by
    have hfourth := Real.rpow_le_rpow (by positivity) hpow (by norm_num : 0 ≤ (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hfourth
    norm_num at hfourth
    simpa using hfourth
  let x := Real.log (N i) ^ (1 / 4 : ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg hSpos _
  have hxi : |b i| ≤ |K| * x := by
    change ‖b i‖ ≤ K * ‖Real.log (N i) ^ (1 / 4 : ℝ)‖ at hi
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hx)
  have hbnd : 2 * |b i| ≤ x ^ 2 := by
    calc
      2 * |b i| ≤ 2 * (|K| * x) := by linarith
      _ = (2 * |K|) * x := by ring
      _ ≤ x ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hk hx
  have hx4 : (x ^ 2) ^ 2 = Real.log (N i) := by
    change ((Real.log (N i) ^ (1 / 4 : ℝ)) ^ (2 : ℕ)) ^ (2 : ℕ) = _
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hSpos]
    norm_num [Real.rpow_one]
  refine ⟨hS, ?_⟩
  calc
    4 * b i ^ 2 = (2 * |b i|) ^ 2 := by rw [mul_pow, sq_abs]; ring
    _ ≤ (x ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hbnd 2
    _ = Real.log (N i) := hx4

/-- The fixed spectral exponent can absorb the explicit loss in the size bound. -/
theorem enlarge_ball_envelope {X b C : ℝ}
    (ht : 3 ≤ SpScaleSpec.tStar X) (hC : 0 ≤ C)
    (hb : |b| ≤ SpScaleSpec.spectralEnvelope C X) :
    8 * b ^ 2 ≤ SpScaleSpec.spectralEnvelope (C + 2) X := by
  let t := SpScaleSpec.tStar X
  have ht0 : 0 ≤ t := by linarith
  have hpow : 1 ≤ t ^ C := Real.one_le_rpow (by linarith) hC
  have ht2 : 9 ≤ t ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  have hlog8 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
  have hmajor : Real.log 8 + 2 * t ^ C ≤ t ^ (C + 2) := by
    rw [Real.rpow_add (by linarith : 0 < t)]
    nlinarith [mul_nonneg (show 0 ≤ t ^ (2 : ℝ) - 9 by linarith) (show 0 ≤ t ^ C by linarith)]
  change |b| ≤ Real.exp (t ^ C) at hb
  change 8 * b ^ 2 ≤ Real.exp (t ^ (C + 2))
  calc
    8 * b ^ 2 = 8 * |b| ^ 2 := by rw [sq_abs]
    _ ≤ 8 * Real.exp (t ^ C) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 2) (by norm_num)
    _ = Real.exp (Real.log 8 + 2 * t ^ C) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 8), two_mul, Real.exp_add, pow_two]
    _ ≤ _ := Real.exp_le_exp.mpr hmajor

end LocalUniformity.SpBall
