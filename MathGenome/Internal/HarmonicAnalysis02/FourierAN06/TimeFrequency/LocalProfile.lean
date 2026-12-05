import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.LocalVectorWeak
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.LocalProfile
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

noncomputable section

open scoped Classical

/-- The sum of the squared, length-normalized packet coefficients active at a point. -/
abbrev localProfileSq := Specs.FourierAN06.TimeFrequency.localProfileSq

private def tilesIn (T : Finset Tile) (J : DyadicInterval) : Finset Tile :=
  T.filter (fun P => P.time.carrier ⊆ J.carrier)

private theorem mem_tilesIn {T : Finset Tile} {J : DyadicInterval} {P : Tile} :
    P ∈ tilesIn T J ↔ P ∈ T ∧ P.time.carrier ⊆ J.carrier :=
  Finset.mem_filter

private def profileSum (T : Finset Tile) (w : Tile → ℝ) (x : ℝ) : ℝ :=
  ∑ P ∈ T, P.time.carrier.indicator (fun _ => w P) x

private def profileWeight (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) (P : Tile) : ℝ :=
  P.length⁻¹ * ‖coefficient φ f P‖ ^ 2

private theorem profileWeight_nonneg (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) (P : Tile) :
    0 ≤ profileWeight φ f P := by
  unfold profileWeight
  positivity [(Tile.length_pos P)]

private theorem profileSum_integrable (T : Finset Tile) (w : Tile → ℝ) :
    Integrable (profileSum T w) volume := by
  apply integrable_finsetSum
  intro P _
  apply (memLp_one_iff_integrable).mp
  exact memLp_indicator_const 1 P.time.measurableSet_carrier.nullMeasurableSet _
    (Or.inr (by simp))

private theorem profileSum_integral (A : Finset Tile) (w : Tile → ℝ) (J : DyadicInterval)
    (hA : ∀ P ∈ A, P.time.carrier ⊆ J.carrier) :
    (∫ x in J.carrier, profileSum A w x) = ∑ P ∈ A, P.length * w P := by
  unfold profileSum
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro P hP
    rw [integral_indicator_const _ P.time.measurableSet_carrier, smul_eq_mul, measureReal_def,
      Measure.restrict_apply P.time.measurableSet_carrier,
      inter_eq_left.mpr (hA P hP), DyadicInterval.volume_carrier,
      ENNReal.toReal_ofReal P.time.length_pos.le]
    rfl
  · intro P _
    exact ((memLp_one_iff_integrable.mp
      (memLp_indicator_const 1 P.time.measurableSet_carrier.nullMeasurableSet (w P)
        (Or.inr (by simp)))) : Integrable _ volume).integrableOn

/-- The square integral is the coefficient energy of the tiles with time intervals in \(J\). -/
theorem localProfile_integral : Specs.FourierAN06.TimeFrequency.LocalProfileIntegral := by
  intro φ T f J
  change (∫ x in J.carrier, profileSum (tilesIn T J) (profileWeight φ f) x) =
    ∑ P ∈ tilesIn T J, ‖coefficient φ f P‖ ^ 2
  rw [profileSum_integral _ _ _ (fun _ hP => (mem_tilesIn.mp hP).2)]
  apply Finset.sum_congr rfl
  intro P _
  unfold profileWeight
  rw [← mul_assoc, mul_inv_cancel₀ (Tile.length_pos P).ne', one_mul]

private theorem interval_subset_of_overlap {I J : DyadicInterval} {x : ℝ}
    (hxI : x ∈ I.carrier) (hxJ : x ∈ J.carrier) :
    I.carrier ⊆ J.carrier ∨ J.carrier ⊆ I.carrier := by
  rcases le_total I.length J.length with h | h
  · exact Or.inl (DyadicInterval.subset_of_length_le_of_mem h hxI hxJ)
  · exact Or.inr (DyadicInterval.subset_of_length_le_of_mem h hxJ hxI)

private theorem strict_length_of_proper_subset {I J : DyadicInterval}
    (h : I.carrier ⊆ J.carrier) (hne : I ≠ J) : I.length < J.length := by
  refine lt_of_le_of_ne (DyadicInterval.length_le_of_subset h) ?_
  intro he
  have hx : I.lower ∈ I.carrier := ⟨le_rfl, I.lower_lt_upper⟩
  exact hne (DyadicInterval.carrier_injective
    (Subset.antisymm h (DyadicInterval.subset_of_length_le_of_mem he.ge (h hx) hx)))

private def ancestorWeight (A : Finset Tile) (w : Tile → ℝ) (K : DyadicInterval) : ℝ :=
  ∑ P ∈ A.filter (fun P => K.carrier ⊆ P.time.carrier), w P

private def crossingIntervals (A : Finset Tile) (w : Tile → ℝ) (b : ℝ) :
    Finset DyadicInterval :=
  (A.image Tile.time).filter (fun K => b < ancestorWeight A w K)

private def stoppingIntervals (A : Finset Tile) (w : Tile → ℝ) (b : ℝ) :
    Finset DyadicInterval :=
  (crossingIntervals A w b).filter (fun K =>
    ∀ L ∈ crossingIntervals A w b, K.carrier ⊆ L.carrier → K = L)

private theorem crossing_contained_in_stop (A : Finset Tile) (w : Tile → ℝ) (b : ℝ)
    {K : DyadicInterval} (hK : K ∈ crossingIntervals A w b) :
    ∃ L ∈ stoppingIntervals A w b, K.carrier ⊆ L.carrier := by
  let C := (crossingIntervals A w b).filter (fun L => K.carrier ⊆ L.carrier)
  obtain ⟨L, hL, hMax⟩ := Finset.exists_max_image C DyadicInterval.length
    ⟨K, Finset.mem_filter.mpr ⟨hK, Subset.rfl⟩⟩
  have ⟨hL₁, hKL⟩ := Finset.mem_filter.mp hL
  refine ⟨L, Finset.mem_filter.mpr ⟨hL₁, fun M hM hLM => ?_⟩, hKL⟩
  by_contra hne
  exact (not_lt_of_ge (hMax M (Finset.mem_filter.mpr ⟨hM, hKL.trans hLM⟩)))
    (strict_length_of_proper_subset hLM hne)

private theorem stoppingIntervals_disjoint (A : Finset Tile) (w : Tile → ℝ) (b : ℝ) :
    (↑(stoppingIntervals A w b) : Set DyadicInterval).PairwiseDisjoint
      DyadicInterval.carrier := by
  intro K hK L hL hne
  change Disjoint K.carrier L.carrier
  rw [Set.disjoint_left]
  intro x hxK hxL
  have ⟨hK₁, hK₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hK)
  have ⟨hL₁, hL₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
  rcases interval_subset_of_overlap hxK hxL with h | h
  · exact hne (hK₂ L hL₁ h)
  · exact hne (hL₂ K hK₁ h).symm

private theorem profileSum_eq_sum_active (A : Finset Tile) (w : Tile → ℝ) (x : ℝ) :
    profileSum A w x = ∑ P ∈ A.filter (fun P => x ∈ P.time.carrier), w P := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P _
  by_cases hx : x ∈ P.time.carrier <;> simp [hx]

private theorem stop_subset_superlevel {A : Finset Tile} {w : Tile → ℝ} {b : ℝ}
    (hw : ∀ P, 0 ≤ w P) {K : DyadicInterval} (hK : K ∈ stoppingIntervals A w b) :
    K.carrier ⊆ {x | b < profileSum A w x} := by
  have hC : K ∈ crossingIntervals A w b := (Finset.mem_filter.mp hK).1
  have hb := (Finset.mem_filter.mp hC).2
  intro x hx
  change b < profileSum A w x
  rw [profileSum_eq_sum_active]
  apply hb.trans_le
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun P _ _ => hw P)
  intro P hP
  have ⟨hPA, hPK⟩ := Finset.mem_filter.mp hP
  exact Finset.mem_filter.mpr ⟨hPA, hPK hx⟩

private theorem residual_profile_le {A : Finset Tile} {w : Tile → ℝ} {b : ℝ}
    (hw : ∀ P, 0 ≤ w P) (hb : 0 ≤ b) (x : ℝ) :
    profileSum (A \ (stoppingIntervals A w b).biUnion (tilesIn A)) w x ≤ b := by
  classical
  let R := A \ (stoppingIntervals A w b).biUnion (tilesIn A)
  let X := R.filter (fun P => x ∈ P.time.carrier)
  by_contra! h
  change b < profileSum R w x at h
  rw [profileSum_eq_sum_active] at h
  change b < ∑ P ∈ X, w P at h
  have hx : X.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at h
    exact (not_lt_of_ge hb) h
  obtain ⟨P, hP, hMin⟩ := Finset.exists_min_image X (fun P => P.time.length) hx
  have ⟨hPR, hxP⟩ := Finset.mem_filter.mp hP
  have hPA := (Finset.mem_sdiff.mp hPR).1
  have hCross : P.time ∈ crossingIntervals A w b := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hPA, h.trans_le ?_⟩
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun Q _ _ => hw Q)
    intro Q hQ
    have ⟨hQR, hxQ⟩ := Finset.mem_filter.mp hQ
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hQR).1,
      DyadicInterval.subset_of_length_le_of_mem (hMin Q hQ) hxP hxQ⟩
  obtain ⟨K, hK, hPK⟩ := crossing_contained_in_stop A w b hCross
  exact (Finset.mem_sdiff.mp hPR).2
    (Finset.mem_biUnion.mpr ⟨K, hK, mem_tilesIn.mpr ⟨hPA, hPK⟩⟩)

/-- A first-crossing decomposition bounds the largest average of the squared profiles. -/
private theorem profile_energy_of_half_measure (T : Finset Tile) (w : Tile → ℝ)
    (hw : ∀ P, 0 ≤ w P) (b : ℝ) (hb : 0 ≤ b) (J : DyadicInterval)
    (hWeak : ∀ K : DyadicInterval, K.carrier ⊆ J.carrier →
      volume {x ∈ K.carrier | b < profileSum (tilesIn T K) w x} ≤
        ENNReal.ofReal (K.length / 2)) :
    (∫ x in J.carrier, profileSum (tilesIn T J) w x) ≤ 2 * b * J.length := by
  classical
  let energy : DyadicInterval → ℝ := fun K => ∑ P ∈ tilesIn T K, P.length * w P
  let C := insert J ((T.image Tile.time).filter (fun K => K.carrier ⊆ J.carrier))
  obtain ⟨K, hK, hMax⟩ := Finset.exists_max_image C
    (fun L => energy L / L.length) ⟨J, Finset.mem_insert_self _ _⟩
  have hKJ : K.carrier ⊆ J.carrier := by
    rcases Finset.mem_insert.mp hK with h | h
    · rw [h]
    · exact (Finset.mem_filter.mp h).2
  let M := energy K / K.length
  have hM : 0 ≤ M := by
    apply div_nonneg _ K.length_pos.le
    exact Finset.sum_nonneg (fun P _ => mul_nonneg (Tile.length_pos P).le (hw P))
  let A := tilesIn T K
  let S := stoppingIntervals A w b
  have hstop (L : DyadicInterval) (hL : L ∈ S) :
      L ∈ T.image Tile.time ∧ L.carrier ⊆ K.carrier := by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1
    have ⟨hPT, hPK⟩ := mem_tilesIn.mp hP
    exact ⟨Finset.mem_image_of_mem _ hPT, hPK⟩
  have hS : (↑S : Set DyadicInterval).PairwiseDisjoint DyadicInterval.carrier :=
    stoppingIntervals_disjoint A w b
  have hLen : ∑ L ∈ S, L.length ≤ K.length / 2 := by
    have hu : (⋃ L ∈ S, DyadicInterval.carrier L) ⊆
        {x ∈ K.carrier | b < profileSum A w x} := by
      intro x hx
      obtain ⟨L, hL, hxL⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨(hstop L hL).2 hxL, stop_subset_superlevel hw hL hxL⟩
    have hm := (measure_mono hu).trans (hWeak K hKJ)
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [← measureReal_def, measureReal_biUnion_finset hS
        (fun L _ => L.measurableSet_carrier)
        (fun L _ => by simp [DyadicInterval.volume_carrier]),
      ENNReal.toReal_ofReal (div_nonneg K.length_pos.le (by norm_num))] at hr
    simpa [measureReal_def, ENNReal.toReal_ofReal (DyadicInterval.length_pos _).le] using hr
  let U := S.biUnion (tilesIn A)
  let R := A \ U
  have hUA : U ⊆ A := by
    intro P hP
    obtain ⟨L, _, hPL⟩ := Finset.mem_biUnion.mp hP
    exact (mem_tilesIn.mp hPL).1
  have hR : ∑ P ∈ R, P.length * w P ≤ b * K.length := by
    rw [← profileSum_integral R w K (fun P hP =>
      (mem_tilesIn.mp (Finset.mem_sdiff.mp hP).1).2)]
    calc
      _ ≤ ∫ _ in K.carrier, b := integral_mono
        (profileSum_integrable R w).integrableOn
        (integrableOn_const (by simp))
        (residual_profile_le hw hb)
      _ = _ := by
        rw [setIntegral_const, measureReal_def, DyadicInterval.volume_carrier,
          ENNReal.toReal_ofReal K.length_pos.le, smul_eq_mul, mul_comm]
  have hU : ∑ P ∈ U, P.length * w P ≤ M * (K.length / 2) := by
    have hd : (↑S : Set DyadicInterval).PairwiseDisjoint (tilesIn A) := by
      intro L hL L' hL' hne
      change Disjoint (tilesIn A L) (tilesIn A L')
      rw [Finset.disjoint_left]
      intro P hP hP'
      have hx : P.time.lower ∈ P.time.carrier := ⟨le_rfl, P.time.lower_lt_upper⟩
      exact Set.disjoint_left.mp (hS hL hL' hne)
        ((mem_tilesIn.mp hP).2 hx) ((mem_tilesIn.mp hP').2 hx)
    change ∑ P ∈ S.biUnion (tilesIn A), P.length * w P ≤ _
    rw [Finset.sum_biUnion hd]
    calc
      _ ≤ ∑ L ∈ S, M * L.length := by
        apply Finset.sum_le_sum
        intro L hL
        have ⟨hLT, hLK⟩ := hstop L hL
        have hLC : L ∈ C := Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hLT, hLK.trans hKJ⟩)
        have he : tilesIn A L = tilesIn T L := by
          ext P
          simp only [mem_tilesIn, A]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hLK⟩, h.2⟩⟩
        rw [he]
        exact (div_le_iff₀ L.length_pos).mp (hMax L hLC)
      _ = M * (∑ L ∈ S, L.length) := (Finset.mul_sum ..).symm
      _ ≤ M * (K.length / 2) := mul_le_mul_of_nonneg_left hLen hM
  have hEnergy : energy K ≤ b * K.length + M * (K.length / 2) := by
    change ∑ P ∈ A, P.length * w P ≤ _
    rw [← Finset.sum_sdiff hUA]
    exact add_le_add hR hU
  have hEq : energy K = M * K.length := by
    dsimp [M]
    exact (div_mul_cancel₀ _ K.length_pos.ne').symm
  have hMK := (mul_le_mul_iff_left₀ K.length_pos).mp
    (show M * K.length ≤ (2 * b) * K.length by rw [hEq] at hEnergy; linarith)
  rw [profileSum_integral _ _ _ (fun _ hP => (mem_tilesIn.mp hP).2)]
  exact (div_le_iff₀ J.length_pos).mp
    ((hMax J (Finset.mem_insert_self _ _)).trans hMK)

open private abs_sub_center_le tile_eq_of_same_scale_of_mem sum_sub_succ_le_one
  normalizedPacket normalizedPacket_eq modulation modulation_norm
  euclidean_norm_le_sum localVector_eq_integral_kernel localVector_add
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.LocalVectorWeak

open private profile_decay from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.PacketBessel

private theorem active_length_sum {T : Finset Tile} {Q : Tile} (hT : IsUpperTree T Q)
    (J : DyadicInterval) (hJ : ∀ P ∈ T, P.time.carrier ⊆ J.carrier) (x : ℝ) :
    ∑ P ∈ T.filter (fun P => x ∈ P.time.carrier), P.length ≤ 2 * J.length := by
  classical
  let A := T.filter (fun P => x ∈ P.time.carrier)
  let k : Tile → ℤ := fun P => P.time.1
  have hinj : Set.InjOn k (↑A) := by
    intro P hP R hR h
    have ⟨hPT, hxP⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hP)
    have ⟨hRT, hxR⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hR)
    exact tile_eq_of_same_scale_of_mem hT hPT hRT hxP hxR h
  have hd : 0 < 2 * J.length := by linarith [J.length_pos]
  let F : ℤ → ℝ := fun j => min ((2 : ℝ) ^ j / (2 * J.length)) 1
  have hF : ∑ j ∈ A.image k, (F (j + 1) - F j) ≤ 1 :=
    sum_sub_succ_le_one _ F
      (fun j => le_min (div_nonneg (zpow_nonneg (by norm_num) _) hd.le) zero_le_one)
      (fun _ => min_le_right _ _)
      (fun j => min_le_min_right _ (div_le_div_of_nonneg_right
        (zpow_le_zpow_right₀ (by norm_num) (by omega)) hd.le))
  rw [Finset.sum_image hinj] at hF
  have hdiff (P : Tile) (hP : P ∈ A) : F (k P + 1) - F (k P) = P.length / (2 * J.length) := by
    have hPsmall : P.length ≤ J.length :=
      DyadicInterval.length_le_of_subset (hJ P (Finset.mem_filter.mp hP).1)
    have hp : (2 : ℝ) ^ k P = P.length := rfl
    have hh : (2 : ℝ) ^ (k P + 1) = P.length * 2 := by
      rw [zpow_add₀ two_ne_zero, zpow_one, hp]
    simp only [F, hp, hh]
    rw [min_eq_left ((div_le_iff₀ hd).2 (by linarith)),
      min_eq_left ((div_le_iff₀ hd).2 (by linarith [J.length_pos]))]
    ring
  calc
    ∑ P ∈ A, P.length = (2 * J.length) * ∑ P ∈ A, (F (k P + 1) - F (k P)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro P hP
      rw [hdiff P hP, mul_comm, div_mul_cancel₀ _ hd.ne']
    _ ≤ 2 * J.length := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hF hd.le

private def tripleDilate (J : DyadicInterval) (n : ℕ) : Set ℝ :=
  let r := 3 / 2 * J.length * (2 : ℝ) ^ n
  Ioo (J.center - r) (J.center + r)

private theorem mem_tripleDilate {J : DyadicInterval} {n : ℕ} {y : ℝ} :
    y ∈ tripleDilate J n ↔ |y - J.center| < 3 / 2 * J.length * (2 : ℝ) ^ n := by
  change _ ∧ _ ↔ _
  rw [abs_lt]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem carrier_subset_tripleDilate (J : DyadicInterval) (n : ℕ) :
    J.carrier ⊆ tripleDilate J n := by
  intro y hy
  have hpow : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 3 / 2 * J.length by
    linarith [J.length_pos])
  exact mem_tripleDilate.mpr (by linarith [abs_sub_center_le hy, J.length_pos])

private theorem interval_mass_bound {g : ℝ → ℂ} {E : Set ℝ} {τ x a b : ℝ}
    (hτ : intervalMaximal (E.indicator (fun _ => (1 : ℝ))) x ≤ ENNReal.ofReal τ)
    (hg : ∀ y, ‖g y‖ ≤ E.indicator (fun _ => (1 : ℝ)) y) (hx : x ∈ Ioo a b) :
    (∫⁻ y in Ioo a b, ‖g y‖ₑ) ≤ ENNReal.ofReal (τ * (b - a)) := by
  have hle := (intervalAverage_le_intervalMaximal
    (E.indicator (fun _ => (1 : ℝ))) hx).trans hτ
  have hab : 0 < b - a := sub_pos.mpr (hx.1.trans hx.2)
  rw [ENNReal.ofReal_mul' hab.le]
  apply le_trans (lintegral_mono (fun y => ?_))
    ((ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hab) ENNReal.ofReal_ne_top).mp hle)
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal ((hg y).trans (le_abs_self _))

private theorem dilate_mass_bound {g : ℝ → ℂ} {E : Set ℝ} {τ x : ℝ}
    (hτ : intervalMaximal (E.indicator (fun _ => (1 : ℝ))) x ≤ ENNReal.ofReal τ)
    (hg : ∀ y, ‖g y‖ ≤ E.indicator (fun _ => (1 : ℝ)) y)
    {J : DyadicInterval} (hx : x ∈ J.carrier) (n : ℕ) :
    (∫⁻ y in tripleDilate J n, ‖g y‖ₑ) ≤
      ENNReal.ofReal (τ * (3 * J.length * (2 : ℝ) ^ n)) := by
  have h := interval_mass_bound hτ hg (carrier_subset_tripleDilate J n hx)
  rwa [show J.center + 3 / 2 * J.length * (2 : ℝ) ^ n -
    (J.center - 3 / 2 * J.length * (2 : ℝ) ^ n) = 3 * J.length * (2 : ℝ) ^ n by ring] at h

private theorem complement_subset_annuli (J : DyadicInterval) :
    (tripleDilate J 0)ᶜ ⊆ ⋃ n : ℕ, tripleDilate J (n + 1) \ tripleDilate J n := by
  intro y hy
  have hpos : 0 < 3 / 2 * J.length := by linarith [J.length_pos]
  have hex : ∃ n : ℕ, y ∈ tripleDilate J n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
      (|y - J.center| / (3 / 2 * J.length)) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, mem_tripleDilate.mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hpos).mp hn)⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
    intro he
    exact hy (he ▸ Nat.find_spec hex))
  have hnext := Nat.find_spec hex
  rw [hn] at hnext
  exact Set.mem_iUnion.mpr ⟨n, hnext, Nat.find_min hex (by omega)⟩

private theorem kernel_weight_bound {φ : SchwartzMap ℝ ℂ} {A : ℝ} (hA : 0 < A)
    (hDecay : ∀ s : ℝ, ‖φ s‖ ≤ A * (1 + |s|) ^ (-(2 : ℝ)))
    {T : Finset Tile} {Q : Tile} (hT : IsUpperTree T Q)
    (J : DyadicInterval) (hJ : ∀ P ∈ T, P.time.carrier ⊆ J.carrier)
    (x y : ℝ) (n : ℕ) (hy : y ∉ tripleDilate J n) :
    ‖localVectorKernel φ T Q x y‖ ≤ 2 * A / (J.length * ((2 : ℝ) ^ n) ^ 2) := by
  classical
  let R := J.length * (2 : ℝ) ^ n
  have hR : 0 < R := mul_pos J.length_pos (by positivity)
  have hRJ : J.length ≤ R := by
    exact le_mul_of_one_le_right J.length_pos.le (one_le_pow₀ (by norm_num))
  have hdist (P : Tile) (hP : P ∈ T) : R ≤ |y - P.time.center| := by
    have hc := abs_sub_center_le (hJ P hP (P.time.right_subset P.time.center_mem_right))
    have hy' : 3 / 2 * R ≤ |y - J.center| := by
      rw [mem_tripleDilate, not_lt] at hy
      exact le_of_eq_of_le (by dsimp [R]; ring) hy
    have htri := abs_add_le (y - P.time.center) (P.time.center - J.center)
    rw [show y - P.time.center + (P.time.center - J.center) = y - J.center by ring] at htri
    linarith
  have hcoord (P : T) (hx : x ∈ P.val.time.carrier) :
      ‖localVectorKernel φ T Q x y P‖ ≤ (A / R ^ 2) * P.val.length := by
    change ‖P.val.time.carrier.indicator (fun _ =>
      ↑(P.val.length ^ (-(1 / 2 : ℝ))) * (starRingEnd ℂ) (demodulatedPacket φ Q P.val y)) x‖ ≤ _
    rw [indicator_of_mem hx]
    have hc : (starRingEnd ℂ) (normalizedPacket φ Q P.val y) =
        ↑(P.val.length ^ (-(1 / 2 : ℝ))) *
          (starRingEnd ℂ) (demodulatedPacket φ Q P.val y) := by
      rw [normalizedPacket_eq, map_mul, Complex.conj_ofReal]
    rw [← hc, Complex.norm_conj]
    have hp := Tile.length_pos P.val
    simp only [normalizedPacket, norm_mul, modulation_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_of_pos hp]
    have H := hDecay ((y - P.val.time.center) / P.val.length)
    rw [Real.rpow_neg (by positivity), Real.rpow_two, abs_div, abs_of_pos hp] at H
    calc
      _ ≤ P.val.length⁻¹ * (A * ((1 + |y - P.val.time.center| / P.val.length) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hp.le)
      _ ≤ P.val.length⁻¹ * (A * ((R / P.val.length) ^ 2)⁻¹) := by
        gcongr
        exact (div_le_div_of_nonneg_right (hdist P.val P.property) hp.le).trans
          (by linarith)
      _ = _ := by field_simp
  calc
    ‖localVectorKernel φ T Q x y‖ ≤ ∑ P : T, ‖localVectorKernel φ T Q x y P‖ :=
      euclidean_norm_le_sum _
    _ ≤ ∑ P ∈ T, (if x ∈ P.time.carrier then (A / R ^ 2) * P.length else 0) := by
      rw [← Finset.sum_attach T]
      apply Finset.sum_le_sum
      intro P _
      by_cases hx : x ∈ P.val.time.carrier
      · simpa only [ite_eq_left hx] using hcoord P hx
      · change ‖P.val.time.carrier.indicator (fun _ => _) x‖ ≤ _
        simp [hx]
    _ = (A / R ^ 2) * ∑ P ∈ T.filter (fun P => x ∈ P.time.carrier), P.length := by
      rw [Finset.mul_sum, Finset.sum_filter]
    _ ≤ (A / R ^ 2) * (2 * J.length) :=
      mul_le_mul_of_nonneg_left (active_length_sum hT J hJ x) (by positivity)
    _ = _ := by dsimp [R]; field_simp

private theorem localVector_far_bound {φ : SchwartzMap ℝ ℂ} {A : ℝ} (hA : 0 < A)
    (hDecay : ∀ s : ℝ, ‖φ s‖ ≤ A * (1 + |s|) ^ (-(2 : ℝ)))
    {T : Finset Tile} {Q : Tile} (hT : IsUpperTree T Q)
    (J : DyadicInterval) (hJ : ∀ P ∈ T, P.time.carrier ⊆ J.carrier)
    {g : ℝ → ℂ} (hg : Integrable g volume) {E : Set ℝ} {τ x₀ : ℝ} (hτ : 0 < τ)
    (hdom : ∀ y, ‖g y‖ ≤ E.indicator (fun _ => (1 : ℝ)) y)
    (hx₀ : x₀ ∈ J.carrier)
    (hmax : intervalMaximal (E.indicator (fun _ => (1 : ℝ))) x₀ ≤ ENNReal.ofReal τ)
    (x : ℝ) :
    ‖localVector φ T Q ((tripleDilate J 0)ᶜ.indicator g) x‖ ≤ 24 * A * τ := by
  let B := (tripleDilate J 0)ᶜ
  let H : ℝ → EuclideanSpace ℂ T := fun y => g y • localVectorKernel φ T Q x y
  let S : ℕ → Set ℝ := fun n => tripleDilate J (n + 1) \ tripleDilate J n
  have hB : MeasurableSet B := measurableSet_Ioo.compl
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_Ioo.diff measurableSet_Ioo
  have hInt : localVector φ T Q (B.indicator g) x = ∫ y in B, H y := by
    rw [localVector_eq_integral_kernel φ T Q (hg.indicator hB), ← integral_indicator hB]
    apply congrArg (fun f : ℝ → EuclideanSpace ℂ T => ∫ y, f y)
    funext y
    by_cases hy : y ∈ B <;> simp [H, hy]
  have hL (n : ℕ) : (∫⁻ y in S n, ‖H y‖ₑ) ≤
      ENNReal.ofReal (12 * A * τ) * (2⁻¹ : ℝ≥0∞) ^ n := by
    let r := (2 : ℝ) ^ n
    let k := 2 * A / (J.length * r ^ 2)
    have hr : 0 < r := by dsimp [r]; positivity
    have hk : 0 ≤ k := by dsimp [k]; positivity [J.length_pos]
    have hnorm : ∀ᵐ y ∂(volume.restrict (S n)), ‖H y‖ₑ ≤ ENNReal.ofReal k * ‖g y‖ₑ := by
      filter_upwards [ae_restrict_mem (hS n)] with y hy
      change ‖g y • localVectorKernel φ T Q x y‖ₑ ≤ _
      rw [enorm_smul, mul_comm ‖g y‖ₑ, ← ofReal_norm]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (kernel_weight_bound hA hDecay hT J hJ x y n hy.2)) _
    calc
      _ ≤ ∫⁻ y in S n, ENNReal.ofReal k * ‖g y‖ₑ := lintegral_mono_ae hnorm
      _ = ENNReal.ofReal k * ∫⁻ y in S n, ‖g y‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal k * ENNReal.ofReal (τ * (3 * J.length * (2 : ℝ) ^ (n + 1))) :=
        mul_le_mul_right ((lintegral_mono_set sdiff_subset).trans
          (dilate_mass_bound hmax hdom hx₀ (n + 1))) _
      _ = _ := by
        have he : k * (τ * (3 * J.length * (2 : ℝ) ^ (n + 1))) = (12 * A * τ) * (r⁻¹) := by
          rw [pow_succ]
          change (2 * A / (J.length * r ^ 2)) * (τ * (3 * J.length * (r * 2))) = _
          field_simp [J.length_pos.ne', hr.ne']
          norm_num
        rw [← ENNReal.ofReal_mul hk, he, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos hr, show ENNReal.ofReal r = (2 : ℝ≥0∞) ^ n by
            simp [r, ENNReal.ofReal_pow], ENNReal.inv_pow]
  have hbnd : ‖localVector φ T Q (B.indicator g) x‖ₑ ≤ ENNReal.ofReal (24 * A * τ) := by
    calc
      _ ≤ ∫⁻ y in B, ‖H y‖ₑ := hInt ▸ enorm_integral_le_lintegral_enorm H
      _ ≤ ∫⁻ y in ⋃ n, S n, ‖H y‖ₑ := lintegral_mono_set (complement_subset_annuli J)
      _ ≤ ∑' n, ∫⁻ y in S n, ‖H y‖ₑ := lintegral_iUnion_le S _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (12 * A * τ) * (2⁻¹ : ℝ≥0∞) ^ n :=
        ENNReal.tsum_le_tsum hL
      _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by
    simpa only [ofReal_norm] using hbnd)

private def demodulate (Q : Tile) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  Complex.exp ((↑(-(2 * Real.pi * Q.frequency.center * y)) : ℂ) * Complex.I) * f y

private theorem demodulate_norm (Q : Tile) (f : ℝ → ℂ) (y : ℝ) :
    ‖demodulate Q f y‖ = ‖f y‖ := by
  unfold demodulate
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem demodulate_measurable (Q : Tile) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (demodulate Q f) volume := by
  apply AEStronglyMeasurable.mul _ hf
  apply Continuous.aestronglyMeasurable
  fun_prop

private theorem localProfile_sqrt_eq (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (Q : Tile)
    (f : ℝ → ℂ) (J : DyadicInterval) (x : ℝ) :
    Real.sqrt (localProfileSq φ T f J x) = ‖localVector φ (tilesIn T J) Q (demodulate Q f) x‖ := by
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _), localVector_norm_sq]
  congr 1
  change profileSum (tilesIn T J) (profileWeight φ f) x = _
  unfold profileSum
  apply Finset.sum_congr rfl
  intro P _
  have he : demodulatedCoefficient φ Q (demodulate Q f) P = coefficient φ f P :=
    demodulatedCoefficient_demodulate φ Q P f
  rw [he]
  rfl

private theorem localProfile_weak (φ : SchwartzMap ℝ ℂ) (hφ : AdmissibleProfile φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Set ℝ) (f : ℝ → ℂ) (τ : ℝ), MeasurableSet E → volume E < ∞ →
      AEStronglyMeasurable f volume → (∀ x, ‖f x‖ ≤ E.indicator (fun _ => (1 : ℝ)) x) →
      0 < τ → ∀ (T : Finset Tile) (Q : Tile), IsUpperTree T Q →
      (∀ P ∈ T, ∃ x ∈ P.time.carrier,
        intervalMaximal (E.indicator (fun _ => (1 : ℝ))) x ≤ ENNReal.ofReal τ) →
      ∀ (J : DyadicInterval) (t : ℝ), 0 < t →
        volume {x ∈ J.carrier | t < Real.sqrt (localProfileSq φ T f J x)} ≤
          ENNReal.ofReal (C * τ * J.length / t) := by
  obtain ⟨A, hA, hDecay⟩ := profile_decay φ 2
  obtain ⟨C, hC, hWeak⟩ := localVector_weak_one φ hφ
  refine ⟨48 * A + 6 * C, by positivity, ?_⟩
  intro E f τ hE hEfin hf hdom hτ T Q hT hOutside J t ht
  let U := tilesIn T J
  change volume {x ∈ J.carrier | t < Real.sqrt (localProfileSq φ T f J x)} ≤ _
  simp only [localProfile_sqrt_eq φ T Q f J]
  change volume {x ∈ J.carrier | t < ‖localVector φ U Q (demodulate Q f) x‖} ≤ _
  rcases le_or_gt t (48 * A * τ) with hsmall | hbig
  · refine (measure_mono (fun x hx => hx.1)).trans ?_
    rw [DyadicInterval.volume_carrier]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ ht).mpr
    have h := mul_le_mul_of_nonneg_right hsmall J.length_pos.le
    nlinarith only [h, mul_nonneg (mul_nonneg hC.le hτ.le) J.length_pos.le]
  rcases U.eq_empty_or_nonempty with hU | hU
  · have he : {x ∈ J.carrier | t < ‖localVector φ U Q (demodulate Q f) x‖} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hz : ‖localVector φ U Q (demodulate Q f) x‖ ^ 2 = 0 := by
        rw [localVector_norm_sq, hU, Finset.sum_empty]
      exact (ne_of_gt (pow_pos (ht.trans hx.2) 2)) hz
    rw [he, measure_empty]
    exact bot_le
  have hUQ : IsUpperTree U Q :=
    ⟨fun P hP => hT.1 P (mem_tilesIn.mp hP).1, fun P hP => hT.2 P (mem_tilesIn.mp hP).1⟩
  obtain ⟨P, hP⟩ := hU
  obtain ⟨x₀, hx₀, hmax⟩ := hOutside P (mem_tilesIn.mp hP).1
  have hx₀J := (mem_tilesIn.mp hP).2 hx₀
  let g := demodulate Q f
  have hgDom (y : ℝ) : ‖g y‖ ≤ E.indicator (fun _ => (1 : ℝ)) y := by
    simpa only [g, demodulate_norm] using hdom y
  have hgLp (p : ℝ≥0∞) : MemLp g p volume := by
    apply (memLp_indicator_const p hE.nullMeasurableSet (1 : ℝ) (Or.inr hEfin.ne)).of_le
      (demodulate_measurable Q hf)
    exact ae_of_all _ (fun y => (hgDom y).trans (le_abs_self _))
  have hg := memLp_one_iff_integrable.mp (hgLp 1)
  let B := tripleDilate J 0
  let near := B.indicator g
  let far := Bᶜ.indicator g
  have hB : MeasurableSet B := measurableSet_Ioo
  have hNear : Integrable near volume := hg.indicator hB
  have hFar : Integrable far volume := hg.indicator hB.compl
  have hNear₂ : MemLp near 2 volume := (hgLp 2).indicator hB.nullMeasurableSet
  have hNear₁ : eLpNorm near 1 volume ≤ ENNReal.ofReal (τ * (3 * J.length)) := by
    have he : (fun y => ‖near y‖ₑ) = B.indicator (fun y => ‖g y‖ₑ) := by
      funext y
      by_cases hy : y ∈ B <;> simp [near, hy]
    rw [eLpNorm_one_eq_lintegral_enorm hNear.aestronglyMeasurable,
      he, lintegral_indicator hB]
    simpa only [pow_zero, mul_one] using dilate_mass_bound hmax hgDom hx₀J 0
  have hsum : near + far = g := by
    funext y
    by_cases hy : y ∈ B <;> simp [near, far, hy]
  have hlevel : {x ∈ J.carrier | t < ‖localVector φ U Q g x‖} ⊆
      {x | t / 2 < ‖localVector φ U Q near x‖} := by
    intro x hx
    have hgt := hx.2
    rw [← hsum, localVector_add φ U Q hNear hFar] at hgt
    have hb := localVector_far_bound hA hDecay hUQ J (fun _ hp => (mem_tilesIn.mp hp).2)
      hg hτ hgDom hx₀J hmax x
    change ‖localVector φ U Q far x‖ ≤ _ at hb
    have htriangle := norm_add_le (localVector φ U Q near x) (localVector φ U Q far x)
    change t / 2 < ‖localVector φ U Q near x‖
    linarith
  refine (measure_mono hlevel).trans ((hWeak U Q hUQ near hNear hNear₂ _
    (by positivity)).trans ?_)
  refine (mul_le_mul_right hNear₁ _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ ht).mpr
  have he : C / (t / 2) * (τ * (3 * J.length)) * t = 6 * C * τ * J.length := by
    field_simp [ht.ne']
    ring
  rw [he]
  nlinarith only [mul_nonneg (mul_nonneg hA.le hτ.le) J.length_pos.le]

/-- The localized weak and square-integral bounds used in the local size estimate. -/
theorem localProfile_bounds : Specs.FourierAN06.TimeFrequency.LocalProfileBounds := by
  intro φ hφ
  obtain ⟨C, hC, hWeak⟩ := localProfile_weak φ hφ
  refine ⟨C, 8 * C ^ 2, hC, by positivity, ?_⟩
  intro E f τ hE hEfin hf hdom hτ T Q hT hOutside J _
  have hw := hWeak E f τ hE hEfin hf hdom hτ T Q hT hOutside
  refine ⟨hw J, ?_⟩
  let t := 2 * C * τ
  have ht : 0 < t := by positivity
  have hlevel (K : DyadicInterval) :
      volume {x ∈ K.carrier | t ^ 2 < profileSum (tilesIn T K) (profileWeight φ f) x} ≤
        ENNReal.ofReal (K.length / 2) := by
    have he : C * τ * K.length / t = K.length / 2 := by
      dsimp [t]
      field_simp [hC.ne', hτ.ne']
    rw [← he]
    apply (measure_mono ?_).trans (hw K t ht)
    intro y hy
    exact ⟨hy.1, Real.lt_sqrt_of_sq_lt hy.2⟩
  have hBound := profile_energy_of_half_measure T (profileWeight φ f) (profileWeight_nonneg φ f)
    (t ^ 2) (sq_nonneg t) J (fun K _ => hlevel K)
  exact hBound.trans_eq (by dsimp [t]; ring)

end

end FourierAN06.TimeFrequency
