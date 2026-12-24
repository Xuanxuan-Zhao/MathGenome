import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiBandRange
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiBandDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios

noncomputable section

namespace YeChenII

open Set
open DiskSpec (S)
open RatdefsSpec (Rat)

private theorem band_step_lower {N : ℕ} {w : Fin (N + 1) → ℝ} {β : ℝ}
    (hpos : ∀ i, 0 < w i)
    (hstep : ∀ i : Fin N, β ≤ w i.succ / w i.castSucc ∧ w i.succ / w i.castSucc ≤ 1)
    (i : Fin N) : β * w i.castSucc ≤ w i.succ :=
  (le_div_iff₀ (hpos i.castSucc)).mp (hstep i).1

private theorem band_scale_pos {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (H : BackwardHistory f U N) {e₀ : ℝ} {h : ℕ}
    (hpos : 0 < historyWidth H 0) (hhalf : historyRadius H 0 / 2 ≤ e₀) :
    0 < historyBandScale e₀ h := by
  change 0 < HistorySpec.historyWidth H 0 at hpos
  rw [historyWidth_zero] at hpos
  exact div_pos ((half_pos hpos).trans_le hhalf) (by positivity)

private theorem band_end_width_gt {N : ℕ} {w : Fin (N + 1) → ℝ} {β A e : ℝ}
    {a l : Fin (N + 1)}
    (hβ : 0 < β) (he : 0 < e) (hA : 2 < A)
    (hpos : ∀ i, 0 < w i)
    (hstep : ∀ i : Fin N, β ≤ w i.succ / w i.castSucc ∧ w i.succ / w i.castSucc ≤ 1)
    (ha : e ≤ w a) (hl : IsLeast {i | a < i ∧ w i ≤ e / A} l) :
    β * (e / A) < w l := by
  have hal : a < l := hl.1.1
  have hl0 : l ≠ 0 := ne_of_gt ((Fin.zero_le a).trans_lt hal)
  let i := l.pred hl0
  have his : i.succ = l := Fin.succ_pred l hl0
  have hil : i.castSucc < l := his ▸ (Fin.castSucc_lt_succ (i := i))
  have hai : a ≤ i.castSucc := by
    have hvals : i.val + 1 = l.val := congrArg Fin.val his
    change a.val ≤ i.val
    have hv : a.val < l.val := hal
    omega
  -- The preceding width is above the threshold, including when it is w_a.
  have hi : e / A < w i.castSucc := by
    rcases hai.eq_or_lt with heq | hlt
    · rw [← heq]
      exact (div_lt_self he (by linarith : 1 < A)).trans_le ha
    · by_contra! hn
      exact (not_le_of_gt hil) (hl.2 (show i.castSucc ∈ _ from ⟨hlt, hn⟩))
  calc
    β * (e / A) < β * w i.castSucc := mul_lt_mul_of_pos_left hi hβ
    _ ≤ w l := his ▸ band_step_lower hpos hstep i

theorem historyBandRange : HiBandRangeSpec.historyBandRange_type := by
  classical
  intro d N f U H β A e₀ h hβ hpos hstep hA hhalf hinit hlast
  let e := historyBandScale e₀ h
  have he : 0 < e := band_scale_pos H (hpos 0) hhalf
  have hApos : 0 < A := by linarith
  have heA : e / A < e := div_lt_self he (by linarith)
  have he₀ : 0 < e₀ := (half_pos ((historyWidth_zero H) ▸ hpos 0)).trans_le hhalf
  have hew : e ≤ historyWidth H 0 := by
    change e ≤ HistorySpec.historyWidth H 0
    rw [historyWidth_zero]
    exact (div_le_self he₀.le (one_le_pow₀ (by norm_num) : 1 ≤ (2 : ℝ) ^ h)).trans hinit
  let starts := Finset.univ.filter (fun i : Fin (N + 1) => e ≤ historyWidth H i)
  have hstarts : starts.Nonempty := ⟨0, by simpa [starts] using hew⟩
  let a := starts.max' hstarts
  have ha : IsGreatest {i | e ≤ historyWidth H i} a := by
    simpa [starts, Finset.coe_filter]
      using starts.isGreatest_max' hstarts
  have halt : a < Fin.last N := by
    refine lt_of_le_of_ne (Fin.le_last _) ?_
    intro heq
    have hau : e ≤ historyWidth H (Fin.last N) := heq ▸ ha.1
    exact (not_le_of_gt heA) (hau.trans hlast)
  let ends := Finset.univ.filter (fun i : Fin (N + 1) => a < i ∧ historyWidth H i ≤ e / A)
  have hends : ends.Nonempty := ⟨Fin.last N, by simpa [ends] using And.intro halt hlast⟩
  let l := ends.min' hends
  have hl : IsLeast {i | a < i ∧ historyWidth H i ≤ e / A} l := by
    simpa [ends, Finset.coe_filter]
      using ends.isLeast_min' hends
  have ha_next : historyWidth H (Fin.succ (a.castLT (Fin.lt_def.mp halt))) < e := by
    let i := a.castLT (Fin.lt_def.mp halt)
    have hic : i.castSucc = a := Fin.ext rfl
    have hlt : a < i.succ := hic ▸ (Fin.castSucc_lt_succ (i := i))
    by_contra! hn
    exact (not_le_of_gt hlt) (ha.2 hn)
  have hE : historyWidth H a ≤ e / β := by
    let i := a.castLT (Fin.lt_def.mp halt)
    have hic : i.castSucc = a := Fin.ext rfl
    have hlow := band_step_lower hpos hstep i
    rw [hic] at hlow
    apply (le_div_iff₀ hβ.1).mpr
    rw [mul_comm]
    exact hlow.trans ha_next.le
  have hlow := band_end_width_gt hβ.1 he hA hpos hstep ha.1 hl
  refine ⟨a, l, ⟨hA, hhalf, hinit, hlast, ha, hl⟩, ?_, hl.1.1, ha.1, hE, ?_, ?_⟩
  · intro a' l' hb
    rcases hb with ⟨_, _, _, _, ha', hl'⟩
    have heq := ha'.unique ha
    exact ⟨heq, (heq ▸ hl').unique hl⟩
  · change β ^ 2 / A * historyWidth H a ≤ historyWidth H l
    calc
      β ^ 2 / A * historyWidth H a ≤ β ^ 2 / A * (e / β) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = β * (e / A) := by field_simp
      _ ≤ historyWidth H l := hlow.le
  · exact hl.1.2.trans (div_le_div_of_nonneg_right ha.1 hApos.le)

theorem historyBandsSeparated : HiBandRangeSpec.historyBandsSeparated_type := by
  intro d N f U H β A e₀ k h h' a l a' l' hβ hpos hstep hk hgap hb hb'
  rcases hb with ⟨hA, hhalf, _, _, ha, hl⟩
  rcases hb' with ⟨_, _, _, hlast', ha', _⟩
  let e := historyBandScale e₀ h
  let e' := historyBandScale e₀ h'
  have he : 0 < e := band_scale_pos H (hpos 0) hhalf
  have hApos : 0 < A := by linarith
  have hE' : e' < β ^ 2 / A * e := by
    have hp : (2 : ℝ) ^ (h + k) ≤ (2 : ℝ) ^ h' :=
      pow_le_pow_right₀ (by norm_num) hgap
    have he₀ : 0 < e₀ := (half_pos ((historyWidth_zero H) ▸ hpos 0)).trans_le hhalf
    calc
      e' ≤ e₀ / (2 : ℝ) ^ (h + k) := div_le_div_of_nonneg_left he₀.le (by positivity) hp
      _ = (1 / (2 : ℝ) ^ k) * e := by
        change e₀ / (2 : ℝ) ^ (h + k) = _ * (e₀ / (2 : ℝ) ^ h)
        rw [pow_add, div_mul_div_comm, one_mul, mul_comm ((2 : ℝ) ^ k)]
      _ < β ^ 2 / A * e := mul_lt_mul_of_pos_right hk he
  have hlow := band_end_width_gt hβ.1 he hA hpos hstep ha.1 hl
  have hscale : β ^ 2 / A * e < β * (e / A) := by
    calc
      β ^ 2 / A * e = β * (β * (e / A)) := by ring
      _ < β * (e / A) := mul_lt_of_lt_one_left (mul_pos hβ.1 (div_pos he hApos)) hβ.2
  have hlastlt : historyWidth H (Fin.last N) < historyWidth H l := calc
    historyWidth H (Fin.last N) ≤ e' / A := hlast'
    _ < e' := div_lt_self (band_scale_pos H (hpos 0) hhalf) (by linarith)
    _ < historyWidth H l := hE'.trans (hscale.trans hlow)
  have hlN : l < Fin.last N := lt_of_le_of_ne (Fin.le_last _) fun heq =>
    (ne_of_lt hlastlt) (congrArg (historyWidth H) heq.symm)
  let i := l.castLT (Fin.lt_def.mp hlN)
  have hic : i.castSucc = l := Fin.ext rfl
  have hnext := band_step_lower hpos hstep i
  rw [hic] at hnext
  have hwidth : e' < historyWidth H i.succ := by
    calc
      e' < β ^ 2 / A * e := hE'
      _ = β * (β * (e / A)) := by ring
      _ < β * historyWidth H l := mul_lt_mul_of_pos_left hlow hβ.1
      _ ≤ historyWidth H i.succ := hnext
  exact ha'.2 hwidth.le

private theorem band_spacing_pos {β A : ℝ} {k : ℕ} (hβ : β ∈ Ioo 0 1)
    (hA : 2 < A) (hk : 1 / (2 : ℝ) ^ k < β ^ 2 / A) : 0 < k := by
  by_contra! hk0
  have hsq : β ^ 2 < 1 := by
    rw [pow_two]
    exact (mul_lt_of_lt_one_left hβ.1 hβ.2).trans hβ.2
  rw [Nat.eq_zero_of_le_zero hk0, pow_zero, div_one] at hk
  have := (lt_div_iff₀ (by linarith : 0 < A)).mp hk
  linarith

private theorem band_gap_of_same_residue {h h' k : ℕ} (hlt : h < h')
    (hres : h % k = h' % k) : h + k ≤ h' := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hres.symm)
  have hqpos : 0 < q := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.mul_zero] at hq
    omega
  have hmul : k ≤ k * q := by simpa using Nat.mul_le_mul_left k hqpos
  omega

private theorem band_status_change {d N : ℕ} {f : Rat d} (m : HistoryCutoffs f)
    {a l : Fin (N + 1)} (hc : ¬ HistoryBandHasConstantStatus m a l) :
    ∃ c : HistoryCriticalPoint f, a.val ≤ (m c).toNat ∧ (m c).toNat ≤ l.val := by
  classical
  by_contra! hn
  apply hc
  intro c
  by_cases hl : (l.val : ℕ∞) < m c
  · exact Or.inl fun i _ hil => (show (i.val : ℕ∞) ≤ l.val by exact_mod_cast hil).trans_lt hl
  · right
    have hml := le_of_not_gt hl
    have htop : m c ≠ ⊤ := (hml.trans_lt (ENat.natCast_lt_top l.val)).ne
    have hcast := ENat.natCast_toNat htop
    have hm : (m c).toNat ≤ l.val := ENat.toNat_le_of_le_natCast hml
    have hma : (m c).toNat < a.val := lt_of_not_ge (fun ha => (not_lt_of_ge hm) (hn c ha))
    intro i hai _
    rw [← hcast]
    exact_mod_cast hma.le.trans hai

theorem historyExceptionalBandsBound : HiBandRangeSpec.historyExceptionalBandsBound_type := by
  classical
  intro d N f U H m β A e₀ k hβ hpos hstep hA hk
  have hkpos := band_spacing_pos hβ hA hk
  obtain ⟨C, hC, hsum⟩ := rat_total_ramification H.degree_ge_two f
  have hcard : C.card ≤ 2 * d - 2 := by
    rw [← hsum]
    calc
      C.card = ∑ _p ∈ C, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp => by
        have hcrit := (hC p).mp hp
        change p ∈ univ ∧ 1 < DegreeDefsSpec.localDegree f.val p at hcrit
        omega
  let labels : HistoryCriticalPoint f ≃ ↥C :=
    { toFun := fun c => ⟨c.val, (hC c.val).mpr c.property⟩
      invFun := fun c => ⟨c.val, (hC c.val).mp c.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Fintype (HistoryCriticalPoint f) := Fintype.ofEquiv ↥C labels.symm
  have hlabels : Fintype.card (HistoryCriticalPoint f) = C.card :=
    (Fintype.card_congr labels).trans (Fintype.card_coe C)
  let eventTime : Option (HistoryCriticalPoint f) → ℕ
    | none => 0
    | some c => (m c).toNat
  let X := {h : ℕ | ∃ a l, IsCompleteHistoryBand H A e₀ h a l ∧
    (a = 0 ∨ ¬ HistoryBandHasConstantStatus m a l)}
  have events (h : X) : ∃ a l tag, IsCompleteHistoryBand H A e₀ h.val a l ∧
      a.val ≤ eventTime tag ∧ eventTime tag ≤ l.val := by
    obtain ⟨a, l, hb, ha | hs⟩ := h.property
    · subst a
      exact ⟨0, l, none, hb, Nat.le_refl _, Nat.zero_le _⟩
    · obtain ⟨c, ha, hl⟩ := band_status_change m hs
      exact ⟨a, l, some c, hb, ha, hl⟩
  choose a l tag hband hstart hend using events
  -- Within one residue class a fixed event time belongs to at most one band.
  let encode : X → Fin k × Option (HistoryCriticalPoint f) :=
    fun h => (⟨h.val % k, Nat.mod_lt _ hkpos⟩, tag h)
  have no_overlap (h h' : X) (hlt : h.val < h'.val) (heq : encode h = encode h') :
      False := by
    have hres : h.val % k = h'.val % k := congrArg (fun e => e.1.val) heq
    have htags : tag h = tag h' := congrArg Prod.snd heq
    have hsep := historyBandsSeparated H hβ hpos hstep hk
      (band_gap_of_same_residue hlt hres) (hband h) (hband h')
    have hi := hend h
    have hj := hstart h'
    rw [← htags] at hj
    omega
  have hinj : Function.Injective encode := by
    intro h h' heq
    rcases lt_trichotomy h.val h'.val with hlt | he | hgt
    · exact (no_overlap h h' hlt heq).elim
    · exact Subtype.ext he
    · exact (no_overlap h' h hgt heq.symm).elim
  change ENat.card X ≤ _
  refine (ENat.card_le_card_of_injective hinj).trans ?_
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_option, hlabels]
  exact_mod_cast Nat.mul_le_mul_left k (by omega : C.card + 1 ≤ 2 * d - 1)

theorem historyExceptionalBandsUniform : HiBandRangeSpec.historyExceptionalBandsUniform_type := by
  intro d f 𝒰 h𝒰 η ε A hη hε hA
  obtain ⟨β, hβ, ratios⟩ := historyWidthRatios f 𝒰 h𝒰 η ε hη hε
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (A / β ^ 2) (by norm_num : (1 : ℝ) < 2)
  have hβ0 := hβ.1
  have hApos : 0 < A := by linarith
  have hspacing : 1 / (2 : ℝ) ^ k < β ^ 2 / A := by
    apply (div_lt_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div₀]
    apply (lt_div_iff₀ hApos).mpr
    rw [one_mul]
    have hmul := (div_lt_iff₀ (pow_pos hβ0 2)).mp hk
    simpa only [mul_comm] using hmul
  refine ⟨k * (2 * d - 1), ?_⟩
  intro N U H hU m s hc e₀
  obtain ⟨hpos, hstep⟩ := ratios H hU m s hc
  exact historyExceptionalBandsBound H m hβ hpos hstep hA hspacing

end YeChenII
