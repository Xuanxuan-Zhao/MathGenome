import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpSelect
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gaps
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Pigeonhole

open Filter Set
open scoped Topology Asymptotics Classical

namespace LocalUniformity.SpSelect

open SpGapsSpec

private noncomputable def scaledError (Δ A N T : ℝ) : ℝ :=
  GramSpec.kappa Δ N T * Real.log N ^ (2 * A)

private theorem error_nonneg {Δ A N T : ℝ} (hN : 1 ≤ N) (hT : 0 < T) :
    0 ≤ scaledError Δ A N T := by
  unfold scaledError GramSpec.kappa
  have := Real.log_nonneg hN
  positivity

private theorem error_mono {Δ A x y T : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x)
    (hxy : x ≤ y) (hT : 0 < T) : scaledError Δ A x T ≤ scaledError Δ A y T := by
  have hm := Real.log_le_log (lt_of_lt_of_le zero_lt_one hx) hxy
  have hxlog := Real.log_nonneg hx
  unfold scaledError GramSpec.kappa
  gcongr
  · exact add_nonneg (mul_nonneg (hxlog.trans hm) (by positivity)) (by positivity)

/-- Turn an eventual estimate along every Gram-admissible scale function
into one uniform on a rectangle of large N and small scaled error. -/
private theorem uniform_estimate (Δ A : ℝ) (hA : 0 ≤ A) (P : ℝ → ℝ → Prop)
    (h : ∀ T : ℝ → ℝ, (∀ᶠ N in atTop, 2 ≤ T N) →
      Tendsto (fun N => scaledError Δ A N (T N)) atTop (𝓝 0) →
      ∀ᶠ N in atTop, P N (T N)) :
    ∃ R η : ℝ, 0 < η ∧ ∀ N T : ℝ, R ≤ N → 2 ≤ T →
      scaledError Δ A N T ≤ η → P N T := by
  by_contra! hn
  have witnesses (j : ℕ) (x : ℝ) : ∃ a : ℝ × ℝ,
      max 2 (x + 1) ≤ a.1 ∧ 2 ≤ a.2 ∧
      scaledError Δ A a.1 a.2 ≤ ((j : ℝ) + 1)⁻¹ ∧ ¬ P a.1 a.2 := by
    obtain ⟨N, T, hN, hT, he, hp⟩ :=
      hn (max 2 (x + 1)) (((j : ℝ) + 1)⁻¹) (by positivity)
    exact ⟨(N, T), hN, hT, he, hp⟩
  choose w hw using witnesses
  let v : ℕ → ℝ × ℝ := fun j =>
    Nat.rec (w 0 0) (fun j a => w (j + 1) a.1) j
  have hv (j : ℕ) : 2 ≤ (v j).1 ∧ 2 ≤ (v j).2 ∧
      scaledError Δ A (v j).1 (v j).2 ≤ ((j : ℝ) + 1)⁻¹ ∧ ¬ P (v j).1 (v j).2 := by
    cases j with
    | zero =>
      have ⟨hx, ht, he, hp⟩ := hw 0 0
      exact ⟨(le_max_left _ _).trans hx, ht, he, hp⟩
    | succ j =>
      have ⟨hx, ht, he, hp⟩ := hw (j + 1) (v j).1
      exact ⟨(le_max_left _ _).trans hx, ht, he, hp⟩
  -- Future witnesses control the error at every intervening real scale.
  have hstep (j : ℕ) : (v j).1 + 1 ≤ (v (j + 1)).1 :=
    (le_max_right _ _).trans (hw (j + 1) (v j).1).1
  have hm : StrictMono (fun j => (v j).1) :=
    strictMono_nat_of_lt_succ fun j => (lt_add_one _).trans_le (hstep j)
  have hj (j : ℕ) : (j : ℝ) ≤ (v j).1 := by
    induction j with
    | zero => simpa using (zero_le_two (α := ℝ)).trans (hv 0).1
    | succ j ih => simpa only [Nat.cast_succ] using (add_le_add_left ih 1).trans (hstep j)
  have ht : Tendsto (fun j => (v j).1) atTop atTop :=
    tendsto_atTop_mono hj tendsto_natCast_atTop_atTop
  have hex (N : ℝ) : ∃ j, N ≤ (v j).1 := (ht.eventually_ge_atTop N).exists
  let idx (N : ℝ) : ℕ := Nat.find (hex N)
  have hidx (N : ℝ) : N ≤ (v (idx N)).1 := Nat.find_spec (hex N)
  have hidx_eq (j : ℕ) : idx (v j).1 = j := by
    apply le_antisymm (Nat.find_min' (hex _) le_rfl)
    apply hm.le_iff_le.mp
    exact hidx _
  have hidx_top : Tendsto idx atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop (v j).1] with N hN
    exact hm.le_iff_le.mp (hN.trans (hidx N))
  let T (N : ℝ) := (v (idx N)).2
  have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun N => scaledError Δ A N (T N)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hinv.comp hidx_top) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
      exact error_nonneg hN (lt_of_lt_of_le zero_lt_two (hv (idx N)).2.1)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
      exact (error_mono hA hN (hidx N)
        (lt_of_lt_of_le zero_lt_two (hv (idx N)).2.1)).trans (hv (idx N)).2.2.1
  obtain ⟨j, hjP⟩ := (ht.eventually (h T (.of_forall fun N => (hv (idx N)).2.1) hlim)).exists
  exact (hv j).2.2.2 (by simpa [T, hidx_eq] using hjP)

private theorem gram_scaled {ι : Type*} {l : Filter ι} {D : ℕ} {Δ : ℝ}
    {N T : ι → ℝ} (hN : Tendsto N l atTop)
    (hG : SpScaleSpec.GramRequirement l D Δ (fun i => Real.log (N i)) T) :
    Tendsto (fun i => scaledError Δ (SpScaleSpec.A1 D) (N i) (T i)) l (𝓝 0) := by
  have hh := hG.tendsto_div_nhds_zero
  refine hh.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 1] with i hi
  have hs := Real.log_pos hi
  simp [scaledError, GramSpec.kappa, SpScaleSpec.gramError, Real.rpow_neg hs.le, div_eq_mul_inv]

private theorem eventual_band {ι : Type*} {l : Filter ι} {N T : ι → ℝ} {Δ A : ℝ}
    (hN : Tendsto N l atTop) (hA : 0 ≤ A) (hΔ : 0 < Δ) (hT : ∀ᶠ i in l, 0 < T i)
    (he : Tendsto (fun i => scaledError Δ A (N i) (T i)) l (𝓝 0)) :
    ∀ᶠ i in l, 2 ≤ T i := by
  let m := (2 : ℝ) ^ (-WidthSpec.rho0 Δ)
  have hm : 0 < m := by dsimp [m]; positivity
  have hh := (Real.tendsto_log_atTop.comp hN).eventually_gt_atTop (max 1 m⁻¹)
  filter_upwards [hh, hT, he.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))]
    with i hi ht he'
  by_contra! ht'
  have hr : 0 < WidthSpec.rho0 Δ := by
    unfold WidthSpec.rho0
    exact lt_min (by positivity) (by norm_num)
  have hpow : m ≤ T i ^ (-WidthSpec.rho0 Δ) :=
    Real.rpow_le_rpow_of_nonpos ht ht'.le (neg_nonpos.mpr hr.le)
  have hs : 1 ≤ Real.log (N i) := (le_max_left _ _).trans hi.le
  have hfirst : 1 ≤ Real.log (N i) * T i ^ (-WidthSpec.rho0 Δ) := by
    have hmul := (inv_le_iff_one_le_mul₀ hm).mp ((le_max_right _ _).trans hi.le)
    exact hmul.trans (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hs))
  have hfactor : 1 ≤ Real.log (N i) ^ (2 * A) := Real.one_le_rpow hs (by positivity)
  unfold scaledError GramSpec.kappa at he'
  have hadd : 0 ≤ (T i) ^ (-(1 / 2 : ℝ)) * Real.log (2 * T i) ^ (2 : ℕ) := by positivity
  exact (not_lt_of_ge (one_le_mul_of_one_le_of_one_le
    (hfirst.trans (le_add_of_nonneg_right hadd)) hfactor)) he'


private theorem primeBand_eq (T : ℝ) : primeBand T = GramSpec.primeBand T true false := by
  simp [primeBand, GramSpec.primeBand]

/-- Reverse the logarithmic ratio and translate the centre before counting tuples. -/
private theorem deleted_card_le {n : ℕ} {N T : ℝ} {z : Fin n → ℝ}
    {F : Finset (Record n)} (hF : F ⊆ recordUniverse n T) (hN : 0 < N) (c d : ℝ) :
    (F.filter fun e => |gap N z e - c| ≤ d).card ≤
      GapsSpec.gapCount z (primeBand T) (-c / N) (d / N) := by
  unfold GapsSpec.gapCount
  refine Finset.card_le_card_of_injOn (fun e : Record n => ((e.1, e.2.1), (e.2.2.1, e.2.2.2))) ?_ ?_
  · rintro ⟨v, w, p, q⟩ he
    obtain ⟨heF, heD⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    apply Finset.mem_coe.mpr
    rw [Finset.mem_filter]
    have hmem := hF heF
    simp only [recordUniverse, Finset.mem_product, Finset.mem_univ, true_and] at hmem
    refine ⟨by simp [hmem.1, hmem.2], ?_⟩
    have hlog : Real.log ((q : ℝ) * z w / ((p : ℝ) * z v)) =
        -Real.log ((p : ℝ) * z v / ((q : ℝ) * z w)) := by
      rw [← inv_div, Real.log_inv]
    have he' := heD
    change |N * Real.log ((q : ℝ) * z w / ((p : ℝ) * z v)) - c| ≤ d at he'
    rw [hlog] at he'
    apply (le_div_iff₀ hN).2
    calc
      _ = |(Real.log ((p : ℝ) * z v / ((q : ℝ) * z w)) - -c / N) * N| := by
        rw [abs_mul, abs_of_pos hN]
      _ ≤ d := by
        rw [show (Real.log ((p : ℝ) * z v / ((q : ℝ) * z w)) - -c / N) * N =
            -(N * -Real.log ((p : ℝ) * z v / ((q : ℝ) * z w)) - c) by field_simp; ring]
        rwa [abs_neg]
  · rintro ⟨v, w, p, q⟩ _ ⟨v', w', p', q'⟩ _ hh
    simpa [and_assoc] using hh

private theorem logPower_inv_bound (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, N ^ (-(1 : ℝ)) ≤ Real.log N ^ (-K) ∧
      Real.log N ^ (-K) ≤ 1 := by
  have ho := (isLittleO_log_rpow_rpow_atTop K (s := 1) one_pos).bound
    (c := 1) one_pos
  filter_upwards [ho, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with N hn hs hN
  have hs' := zero_lt_one.trans_le hs
  simp only [one_mul, Real.rpow_one, Real.norm_of_nonneg hN.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hs'.le _)] at hn
  rw [Real.rpow_neg hN.le, Real.rpow_one, Real.rpow_neg hs'.le]
  exact ⟨inv_le_inv₀ hN (Real.rpow_pos_of_pos hs' _)|>.2 hn,
    inv_le_one_of_one_le₀ (Real.one_le_rpow hs hK)⟩

theorem smallGapFraction : SpSelectSpec.smallGapFractionStatement := by
  intro D Δ Cg _ hΔ hΔ' hCg
  let a : ℝ := SpScaleSpec.a0 D
  let A : ℝ := SpScaleSpec.A1 D
  let K : ℝ := SpScaleSpec.K0 D
  have hAeq : A = 100 + 10 * a := by simp [A, a, SpScaleSpec.A1]
  have hKeq : K = a + 2 * A + 20 := by simp [K, a, A, SpScaleSpec.K0]
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hA : 100 ≤ A := by linarith
  have hK : 0 ≤ K := by linarith
  have hCg' : 0 < Cg := one_pos.trans_le hCg
  obtain ⟨C, hC, hG⟩ :=
    Gaps.smallGaps Δ A Cg⁻¹ Cg 1 hΔ hΔ' hA (inv_pos.mpr hCg')
      (le_trans (inv_le_one_of_one_le₀ hCg) hCg) zero_le_one
  let Good (X Y : ℝ) : Prop :=
    ∀ (left right : Bool) (m M : ℕ) (x : Fin m → ℝ) (β ε : ℝ),
      GapsSpec.Positions Cg⁻¹ Cg X M x → X ^ (-(1 : ℝ)) ≤ ε → ε ≤ 1 →
      (GapsSpec.gapCount x (GramSpec.primeBand Y left right) β (ε / X) : ℝ) ≤
        C * ((GramSpec.primeBand Y left right).card : ℝ) ^ 2 *
          (M * m * Real.log X ^ (-2 * A) + ε / X * (m : ℝ) ^ 2 * Real.log X ^ (2 * A))
  obtain ⟨R, η, hη, hunif⟩ := uniform_estimate Δ A (by linarith) Good hG
  let q := Cg ^ 2 + 1
  have hq : 1 ≤ q := by dsimp [q]; linarith [sq_nonneg Cg]
  refine ⟨C * q, mul_pos hC (one_pos.trans_le hq), ?_⟩
  intro ι l N T r n z E hN hGram hgeom
  have hscaled := gram_scaled hN hGram
  have hT := eventual_band hN (show 0 ≤ A by linarith) hΔ
    (hgeom.mono fun _ h => h.2.2.1) hscaled
  constructor
  · change Tendsto (fun i => Real.log (N i) ^ (a + 1 - 2 * A) +
      ((n i : ℝ) / N i) * Real.log (N i) ^ (a + 2 * A - K)) l (𝓝 0)
    have hs := Real.tendsto_log_atTop.comp hN
    have hfirst : a + 1 - 2 * A = -(2 * A - a - 1) := by ring
    have hsecond : a + 2 * A - K = -(20 : ℝ) := by linarith
    rw [hfirst, hsecond]
    have hlim₁ := (tendsto_rpow_neg_atTop (show 0 < 2 * A - a - 1 by linarith)).comp hs
    have hlim₂ := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 20 by norm_num)).comp hs).const_mul Cg
    have hup : Tendsto (fun i => Real.log (N i) ^ (-(2 * A - a - 1)) +
        Cg * Real.log (N i) ^ (-(20 : ℝ))) l (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero, add_zero] using hlim₁.add hlim₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hgeom] with i hi
      have hNi := hi.2.1
      have hlog := Real.log_pos hNi
      positivity
    · filter_upwards [hgeom] with i hi
      have hNi := hi.2.1
      have hlog := Real.log_pos hNi
      have hn : (n i : ℝ) / N i ≤ Cg := (div_le_iff₀ (one_pos.trans hNi)).2 hi.2.2.2.2.2.2.1
      exact add_le_add_right (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hlog.le _)) _
  · filter_upwards [hgeom, hN.eventually (logPower_inv_bound K hK),
      hN.eventually_ge_atTop R, hT, hscaled.eventually (gt_mem_nhds hη),
      (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with i hi hcut hR hTi herr hS
    intro F hFE hF c
    obtain ⟨_, hNi, _, _, hr₁, hr₂, _, hz, hOcc, hE, _⟩ := hi
    let S := Real.log (N i)
    have hS' : 0 < S := Real.log_pos hNi
    have hNN : 0 < N i := one_pos.trans hNi
    let M := ⌈Cg * r i⌉₊
    have hM : (M : ℝ) ≤ q * S := by
      have hceil : (M : ℝ) < Cg * r i + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      calc
        (M : ℝ) ≤ Cg * r i + 1 := hceil.le
        _ ≤ Cg * (Cg * S) + 1 := by gcongr
        _ ≤ q * S := by dsimp [q]; change 1 ≤ S at hS; nlinarith
    have hpos : GapsSpec.Positions Cg⁻¹ Cg (N i) M (z i) := by
      constructor
      · intro v
        simpa only [div_eq_mul_inv, mul_comm (N i)] using hz v
      · intro y
        have hcard : (Finset.univ.filter fun v => z i v ∈ Ico y (y + 1)).card ≤
            unitOccupancy (z i) y := by
          refine Finset.card_le_card ?_
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ico] at hv ⊢
          exact ⟨hv.1, hv.2.le⟩
        exact_mod_cast (show ((Finset.univ.filter fun v => z i v ∈ Ico y (y + 1)).card : ℝ) ≤ M
          from (Nat.cast_le.mpr hcard).trans ((hOcc y).trans (Nat.le_ceil _)))
    have hc := hunif (N i) (T i) hR hTi herr.le true false (n i) M (z i)
      (-c / N i) (S ^ (-K)) hpos hcut.1 hcut.2
    rw [← primeBand_eq] at hc
    have hinj := deleted_card_le (z := z i) (hFE.trans hE) hNN c (smallGapCutoff D (N i))
    have hmul₁ : S ^ (a + 1 - 2 * A) * S ^ (-a) = S * S ^ (-2 * A) := by
      calc
        _ = S ^ ((1 : ℝ) + -2 * A) := by
          rw [← Real.rpow_add hS']
          congr 1
          ring
        _ = _ := by rw [Real.rpow_add hS', Real.rpow_one]
    have hmul₂ : S ^ (a + 2 * A - K) * S ^ (-a) = S ^ (-K) * S ^ (2 * A) := by
      rw [← Real.rpow_add hS', ← Real.rpow_add hS']
      congr 1
      ring
    let P : ℝ := primeCount (T i)
    let er := S ^ (a + 1 - 2 * A) + ((n i : ℝ) / N i) * S ^ (a + 2 * A - K)
    have he : 0 ≤ er := by
      dsimp only [er]
      exact add_nonneg (Real.rpow_nonneg hS'.le _) (by
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hNN.le) (Real.rpow_nonneg hS'.le _))
    change _ ≤ C * q * er * (F.card : ℝ)
    change S ^ (-a) * (n i : ℝ) * P ^ 2 ≤ (F.card : ℝ) at hF
    calc
      _ ≤ (GapsSpec.gapCount (z i) (primeBand (T i)) (-c / N i)
          (S ^ (-K) / N i) : ℝ) := Nat.cast_le.mpr hinj
      _ ≤ C * P ^ 2 * (M * (n i : ℝ) * S ^ (-2 * A) +
            (S ^ (-K) / N i) * (n i : ℝ) ^ 2 * S ^ (2 * A)) := hc
      _ ≤ C * P ^ 2 * ((q * S) * (n i : ℝ) * S ^ (-2 * A) +
            q * ((S ^ (-K) / N i) * (n i : ℝ) ^ 2 * S ^ (2 * A))) := by
        have hterm : 0 ≤ (S ^ (-K) / N i) * (n i : ℝ) ^ 2 * S ^ (2 * A) := by
          positivity
        have hterm' := le_mul_of_one_le_left hterm hq
        exact mul_le_mul_of_nonneg_left
          (add_le_add (by gcongr) hterm') (by positivity)
      _ = C * q * er * (S ^ (-a) * (n i : ℝ) * P ^ 2) := by
        dsimp [er]
        rw [add_mul]
        calc
          _ = C * q * ((S * S ^ (-2 * A)) + ((n i : ℝ) / N i) *
              (S ^ (-K) * S ^ (2 * A))) * ((n i : ℝ) * P ^ 2) := by ring
          _ = _ := by rw [← hmul₁, ← hmul₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hF (by positivity)


/-- Use the sign and the floor of the base-two logarithm as pigeonholes. -/
private theorem signed_dyadic_selection {α : Type*} (F : Finset α) (f : α → ℝ)
    {d R L : ℝ} (hd : 0 < d) (hdR : d ≤ R) (hL : 0 < L)
    (hsize : 2 * (Real.logb 2 (R / d) + 1) ≤ L)
    (hbound : ∀ e ∈ F, |f e| ≤ R)
    (hdeleted : ((F.filter fun e => |f e| ≤ d).card : ℝ) ≤ (F.card : ℝ) / 2) :
    ∃ ε U : ℝ, ∃ G : Finset α, (ε = 1 ∨ ε = -1) ∧ d ≤ U ∧ U ≤ R ∧ G ⊆ F ∧
      (∀ e ∈ G, d < |f e| ∧ ε * f e / U ∈ Icc (1 : ℝ) 2) ∧
      (F.card : ℝ) / (2 * L) ≤ (G.card : ℝ) := by
  let F' := F.filter fun e => ¬ |f e| ≤ d
  have hhalf : (F.card : ℝ) / 2 ≤ (F'.card : ℝ) := by
    have hsum := Finset.card_filter_add_card_filter_not (s := F) (fun e => |f e| ≤ d)
    have hsum' := congrArg (fun k : ℕ => (k : ℝ)) hsum
    push_cast at hsum'
    change _ + (F'.card : ℝ) = _ at hsum'
    linarith
  let J := ⌊Real.logb 2 (R / d)⌋₊
  let k (e : α) := ⌊Real.logb 2 (|f e| / d)⌋₊
  let label (e : α) : Bool × ℕ := (decide (0 ≤ f e), k e)
  let B : Finset (Bool × ℕ) := Finset.univ ×ˢ Finset.range (J + 1)
  have hmaps : ∀ e ∈ F', label e ∈ B := by
    intro e he
    obtain ⟨heF, heD⟩ := Finset.mem_filter.mp he
    have hpos : 0 < |f e| / d := div_pos (hd.trans (lt_of_not_ge heD)) hd
    have hk : k e ≤ J :=
      Nat.floor_le_floor (Real.logb_le_logb_of_le (by norm_num) hpos
        (div_le_div_of_nonneg_right (hbound e heF) hd.le))
    simp only [label, B, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    exact Nat.lt_succ_of_le hk
  have hJR : 0 ≤ Real.logb 2 (R / d) :=
    Real.logb_nonneg (by norm_num) ((le_div_iff₀ hd).2 (by simpa using hdR))
  have hcard : (B.card : ℝ) ≤ L := by
    calc
      (B.card : ℝ) = 2 * ((J : ℝ) + 1) := by simp [B]
      _ ≤ 2 * (Real.logb 2 (R / d) + 1) := by gcongr; exact Nat.floor_le hJR
      _ ≤ L := hsize
  obtain ⟨⟨sgn, j⟩, hb, hj⟩ :=
    Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (b := (F.card : ℝ) / (2 * L))
      hmaps (by exact ⟨(true, 0), by simp [B]⟩) (by
        rw [nsmul_eq_mul]
        calc
          _ ≤ L * ((F.card : ℝ) / (2 * L)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (F.card : ℝ) / 2 := by field_simp
          _ ≤ _ := hhalf)
  have hjJ : j ≤ J := by simpa [B, Nat.lt_succ_iff] using hb
  let ε : ℝ := if sgn then 1 else -1
  let U := d * (2 : ℝ) ^ j
  let G := F'.filter fun e => label e = (sgn, j)
  have hU : d ≤ U := by
    dsimp [U]
    exact le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hUL : U ≤ R := by
    have hj' : (j : ℝ) ≤ Real.logb 2 (R / d) :=
      (Nat.cast_le.mpr hjJ).trans (Nat.floor_le hJR)
    have hn := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
      (div_pos (hd.trans_le hdR) hd)).mp hj'
    rw [Real.rpow_natCast, le_div_iff₀ hd] at hn
    simpa [U, mul_comm] using hn
  refine ⟨ε, U, G, ?_, hU, hUL, (Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _), ?_, hj⟩
  · cases sgn <;> simp [ε]
  · intro e he
    obtain ⟨heF, heL⟩ := Finset.mem_filter.mp he
    have heD := lt_of_not_ge (Finset.mem_filter.mp heF).2
    have heP := hd.trans heD
    have heJ : k e = j := congrArg Prod.snd heL
    have heS : decide (0 ≤ f e) = sgn := congrArg Prod.fst heL
    have heEq : ε * f e = |f e| := by
      dsimp [ε]
      rw [← heS]
      by_cases hsign : 0 ≤ f e
      · simp [hsign, abs_of_nonneg hsign]
      · simp [hsign, abs_of_neg (lt_of_not_ge hsign)]
    have heLog : 0 ≤ Real.logb 2 (|f e| / d) :=
      Real.logb_nonneg (by norm_num) ((le_div_iff₀ hd).2 (by simpa using heD.le))
    have hlow := Nat.floor_le heLog
    have hupp := Nat.lt_floor_add_one (Real.logb 2 (|f e| / d))
    change ((k e : ℕ) : ℝ) ≤ _ at hlow
    change _ < ((k e : ℕ) : ℝ) + 1 at hupp
    rw [heJ, Real.le_logb_iff_rpow_le (by norm_num) (div_pos heP hd),
      Real.rpow_natCast, le_div_iff₀ hd] at hlow
    rw [heJ, Real.logb_lt_iff_lt_rpow (by norm_num) (div_pos heP hd),
      Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one, div_lt_iff₀ hd] at hupp
    refine ⟨heD, ?_, ?_⟩
    · rw [heEq, le_div_iff₀ (hd.trans_le hU), one_mul]
      simpa [U, mul_comm] using hlow
    · rw [heEq, div_le_iff₀ (hd.trans_le hU)]
      dsimp [U]
      linarith only [hupp]

theorem selectScale : SpSelectSpec.selectScaleStatement := by
  intro D Δ Cg C₀ hD hΔ hΔ' hCg hC₀
  obtain ⟨C₁, hC₁, hgapEstimate⟩ := smallGapFraction D Δ Cg hD hΔ hΔ' hCg
  let C := Cg + C₀
  have hC : 1 ≤ C := (le_add_of_nonneg_right hC₀).trans' hCg
  let Q := C * Cg
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hC hCg
  let K : ℝ := SpScaleSpec.K0 D
  have hK : 0 ≤ K := Nat.cast_nonneg _
  let B := 2 * ((Real.log Q + (1 + K)) / Real.log 2 + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C, (2 * B)⁻¹, one_pos.trans_le hC, by positivity, ?_⟩
  intro ι l N T r n z E hN hGram hgeom
  obtain ⟨hlimit, hbound⟩ := hgapEstimate l N T r n z E hN hGram hgeom
  have hdsmall := hN.eventually (logPower_inv_bound K hK)
  have hlog := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hN)
  have hrem := (hlimit.const_mul C₁).eventually (gt_mem_nhds (show C₁ * 0 < 1 / 2 by norm_num))
  filter_upwards [hbound, hgeom, hdsmall, hlog.eventually_ge_atTop 1, hrem]
    with i hi hg hd hl hrem'
  intro F hFE hF c hc
  obtain ⟨_, hNi, _, _, hr, hrS, _, _, _, _, hgap⟩ := hg
  let d := smallGapCutoff D (N i)
  let S := Real.log (N i)
  have hS : 0 < S := Real.log_pos hNi
  change 1 ≤ Real.log S at hl
  have hdpos : 0 < d := Real.rpow_pos_of_pos hS _
  have hR : 1 ≤ C * r i := one_le_mul_of_one_le_of_one_le hC hr
  have hds : d ≤ 1 := hd.2
  have hRpos : 0 < C * r i := one_pos.trans_le hR
  have hlogbound : 2 * (Real.logb 2 (C * r i / d) + 1) ≤ B * Real.log S := by
    have hlogR : Real.log (C * r i) ≤ Real.log (Q * S) :=
      Real.log_le_log hRpos (by dsimp [Q]; linarith only [mul_le_mul_of_nonneg_left hrS (one_pos.trans_le hC).le])
    rw [Real.log_mul (ne_of_gt (one_pos.trans_le hQ)) hS.ne'] at hlogR
    have hlogd : Real.log d = -K * Real.log S := Real.log_rpow hS _
    rw [Real.logb, Real.log_div hRpos.ne' hdpos.ne', hlogd]
    have hupper : Real.log (C * r i) - -K * Real.log S ≤
        (Real.log Q + (1 + K)) * Real.log S := by
      nlinarith only [hlogR, mul_nonneg hlogQ (sub_nonneg.mpr hl)]
    dsimp [B]
    calc
      _ ≤ 2 * (((Real.log Q + (1 + K)) * Real.log S) / Real.log 2 + Real.log S) := by
        gcongr
      _ = _ := by ring
  have hdel := hi F hFE hF c
  have hdel' : ((F.filter fun e => |gap (N i) (z i) e - c| ≤ d).card : ℝ)
      ≤ (F.card : ℝ) / 2 := by
    exact hdel.trans (calc
      _ ≤ (1 / 2 : ℝ) * (F.card : ℝ) :=
        mul_le_mul_of_nonneg_right hrem'.le (Nat.cast_nonneg _)
      _ = (F.card : ℝ) / 2 := by ring)
  obtain ⟨ε, U, G, hε, hu, hu', hGF, hG, hcard⟩ :=
    signed_dyadic_selection F (fun e => gap (N i) (z i) e - c) hdpos (hds.trans hR)
      (mul_pos hB (one_pos.trans_le hl)) hlogbound (fun e he => by
        calc
          |gap (N i) (z i) e - c| ≤ |gap (N i) (z i) e| + |c| := abs_sub _ _
          _ ≤ Cg * r i + C₀ * r i := add_le_add (hgap e (hFE he)) hc
          _ = C * r i := by dsimp [C]; ring) hdel'
  refine ⟨ε, U, G, ⟨?_, hε, ?_, hu'⟩, hGF, hG, ?_⟩
  · exact hc.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (one_pos.trans_le hCg).le)
      (one_pos.trans_le hr).le)
  · linarith
  · change (F.card : ℝ) / (2 * (B * Real.log S)) ≤ _ at hcard
    refine (le_of_eq ?_).trans hcard
    change (2 * B)⁻¹ / Real.log S * (F.card : ℝ) =
      (F.card : ℝ) / (2 * (B * Real.log S))
    have hlogpos : 0 < Real.log S := one_pos.trans_le hl
    field_simp

theorem descentBudget : SpSelectSpec.descentBudgetStatement := by
  intro D B hD hB
  have hlow : ∀ᶠ S : ℝ in atTop, 1 ≤ Real.log S :=
    Real.tendsto_log_atTop.eventually_ge_atTop 1
  have hsmall := Real.isLittleO_log_id_atTop.bound (c := (2 * B)⁻¹) (by positivity)
  filter_upwards [hlow, hsmall, eventually_gt_atTop (1 : ℝ)] with S hlog hsmall' hS
  intro j k hj hk
  have hB' : 0 < B := one_pos.trans_le hB
  have hBp : 0 < 2 * B := by positivity
  have hlog' : 0 ≤ Real.log S := zero_le_one.trans hlog
  simp only [id_eq] at hsmall'
  rw [Real.norm_of_nonneg hlog', Real.norm_of_nonneg (one_pos.trans hS).le, ← div_eq_inv_mul,
    le_div_iff₀ hBp] at hsmall'
  have hsq : Real.sqrt (Real.log S) ≤ Real.log S :=
    (Real.sqrt_le_iff).2 ⟨hlog', by nlinarith only [mul_nonneg hlog' (sub_nonneg.mpr hlog)]⟩
  have h₁ : B * Real.log S ≤ S := by nlinarith only [hsmall', mul_nonneg hB'.le hlog']
  have h₂ : B * (1 + Real.sqrt (Real.log S)) ≤ S := by
    nlinarith only [hsmall', mul_le_mul_of_nonneg_left hsq hB'.le,
      mul_le_mul_of_nonneg_left hlog hB'.le]
  have hprod : (B * Real.log S) ^ j * (B * (1 + Real.sqrt (Real.log S))) ^ k ≤
      S ^ (j + k) := by rw [pow_add]; gcongr
  have hp : 0 < S := one_pos.trans hS
  have hpos : 0 < (B * Real.log S) ^ j * (B * (1 + Real.sqrt (Real.log S))) ^ k := by positivity
  apply (lt_div_iff₀ hpos).2
  have hexp : -(SpScaleSpec.a0 D : ℝ) + ((j + k : ℕ) : ℝ) < -1 := by
    push_cast [SpScaleSpec.a0]
    have hj' : (j : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hj
    have hk' : (k : ℝ) ≤ D := by exact_mod_cast hk
    linarith [Nat.cast_nonneg (α := ℝ) D]
  calc
    _ ≤ S ^ (-(SpScaleSpec.a0 D : ℝ)) * S ^ (j + k) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ < S⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hp, ← Real.rpow_neg_one]
      exact Real.rpow_lt_rpow_of_exponent_lt hS hexp

end LocalUniformity.SpSelect
