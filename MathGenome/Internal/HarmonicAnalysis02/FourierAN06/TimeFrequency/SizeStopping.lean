import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.SizeForestEnergy
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.SizeStopping
import Batteries.Tactic.OpenPrivate

/-! The minimum-center selection and size packing estimate. -/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate InnerProductSpace

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

noncomputable section

open private dyadic_eq_of_length_eq_of_mem length_le_of_lowerFrequencyNested
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.SizeForestEnergy

/-- At a fixed time scale there is a unique time interval containing the
witness interval, and only finitely many frequency intervals inside its frequency interval. -/
private theorem finite_tops_at_scale (p : Tile) (j : ℤ) :
    {Q : Tile | p ≤ Q ∧ Q.time.1 = j}.Finite := by
  let l : ℝ := (2 : ℝ) ^ (-j)
  have hl : 0 < l := zpow_pos zero_lt_two _
  have hlen (Q : Tile) (h : Q.time.1 = j) : Q.frequency.length = l := by
    change (2 : ℝ) ^ (-Q.time.1) = l
    rw [h]
  apply Set.Finite.of_injOn (f := fun Q : Tile => Q.frequencyIndex)
    (t := Icc ⌈p.frequency.lower / l⌉ ⌊p.frequency.upper / l⌋) _ _ (Set.finite_Icc _ _)
  · intro Q hQ
    have hEnds : Q.frequency.lower ∈ p.frequency.carrier :=
      hQ.1.2 ⟨le_rfl, Q.frequency.lower_lt_upper⟩
    change p.frequency.lower ≤ Q.frequency.lower ∧ Q.frequency.lower < p.frequency.upper at hEnds
    have hLower : Q.frequency.lower = (Q.frequencyIndex : ℝ) * l := by
      change (Q.frequencyIndex : ℝ) * Q.frequency.length = _
      rw [hlen Q hQ.2]
    rw [hLower] at hEnds
    exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hl).mpr hEnds.1),
      Int.le_floor.mpr ((le_div_iff₀ hl).mpr hEnds.2.le)⟩
  · intro Q hQ R hR hIndex
    have hLength : Q.time.length = R.time.length := by
      change (2 : ℝ) ^ Q.time.1 = (2 : ℝ) ^ R.time.1
      rw [hQ.2, hR.2]
    have hp : p.time.lower ∈ p.time.carrier := ⟨le_rfl, p.time.lower_lt_upper⟩
    have hTime := dyadic_eq_of_length_eq_of_mem hLength (hQ.1.1 hp) (hR.1.1 hp)
    cases Q
    cases R
    cases hTime
    cases hIndex
    rfl

private theorem finite_tops_of_length_bound (p : Tile) (B : ℝ) :
    {Q : Tile | p ≤ Q ∧ Q.length ≤ B}.Finite := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  let K : Set ℤ := Icc p.time.1 (n : ℤ)
  have hK : K.Finite := Set.finite_Icc _ _
  refine (hK.biUnion fun j _ => finite_tops_at_scale p j).subset ?_
  intro Q hQ
  have h₁ : p.time.1 ≤ Q.time.1 := by
    by_contra! hlt
    exact (not_lt_of_ge (Tile.length_le hQ.1))
      (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt)
  have h₂ : Q.time.1 ≤ (n : ℤ) := by
    by_contra! hlt
    have hPow : (2 : ℝ) ^ n < Q.length := by
      rw [← zpow_natCast]
      exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt
    exact (not_lt_of_ge hQ.2) (hn.trans hPow)
  exact Set.mem_iUnion₂.mpr ⟨Q.time.1, ⟨h₁, h₂⟩, hQ.1, rfl⟩

private def goodTop (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) (σ : ℝ) (S : Finset Tile)
    (Q : Tile) : Prop :=
  ∃ U ⊆ S, IsUpperTree U Q ∧ σ ^ 2 * Q.length < ∑ p ∈ U, ‖coefficient φ f p‖ ^ 2

private theorem witness_nonempty {φ : SchwartzMap ℝ ℂ} {f : ℝ → ℂ} {σ : ℝ}
    {U : Finset Tile} {Q : Tile}
    (h : σ ^ 2 * Q.length < ∑ p ∈ U, ‖coefficient φ f p‖ ^ 2) : U.Nonempty := by
  by_contra! he
  rw [he, Finset.sum_empty] at h
  exact (not_lt_of_ge (mul_nonneg (sq_nonneg σ) Q.length_pos.le)) h

private theorem finite_goodTops (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) {σ : ℝ}
    (hσ : 0 < σ) (S : Finset Tile) :
    {Q : Tile | goodTop φ f σ S Q}.Finite := by
  let B := (∑ p ∈ S, ‖coefficient φ f p‖ ^ 2) / σ ^ 2
  refine (S.finite_toSet.biUnion fun p _ => finite_tops_of_length_bound p B).subset ?_
  intro Q hQ
  obtain ⟨U, hUS, hU, hE⟩ := hQ
  obtain ⟨p, hp⟩ := witness_nonempty hE
  refine Set.mem_iUnion₂.mpr ⟨p, hUS hp, hU.1 p hp, ?_⟩
  apply (le_div_iff₀ (sq_pos_of_pos hσ)).mpr
  rw [mul_comm]
  exact hE.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hUS fun _ _ _ => sq_nonneg _)

private theorem size_le_of_no_goodTop (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ)
    {σ : ℝ} (hσ : 0 < σ) (S : Finset Tile) (h : ∀ Q, ¬ goodTop φ f σ S Q) :
    size S φ f ≤ σ := by
  apply size_le S φ f hσ.le
  intro U hUS Q hU
  have hE : (∑ p ∈ U, ‖coefficient φ f p‖ ^ 2) ≤ σ ^ 2 * Q.length := by
    by_contra! hh
    exact h Q ⟨U, hUS, hU, hh⟩
  change Real.sqrt ((∑ p ∈ U, ‖coefficient φ f p‖ ^ 2) / Q.length) ≤ σ
  exact (Real.sqrt_le_iff).mpr ⟨hσ.le, (div_le_iff₀ Q.length_pos).mpr hE⟩

private theorem top_center_lt_of_nested {p r Q R : Tile}
    (hp : p ≤ Q) (hr : R.frequency.center ∈ r.frequency.right.carrier)
    (hn : p.frequency.carrier ⊆ r.frequency.left.carrier) :
    Q.frequency.center < R.frequency.center := by
  have hLeft := hn (hp.2 (Q.frequency.right_subset Q.frequency.center_mem_right))
  rw [r.frequency.left_carrier] at hLeft
  rw [r.frequency.right_carrier] at hr
  exact hLeft.2.trans_le hr.1

private theorem time_disjoint_of_nested_of_not_below {p r Q : Tile}
    (hp : p ≤ Q) (hn : p.frequency.carrier ⊆ r.frequency.left.carrier) (hr : ¬ r ≤ Q) :
    Disjoint r.time.carrier Q.time.carrier := by
  by_contra hd
  obtain ⟨x, hx, hxQ⟩ := Set.not_disjoint_iff.mp hd
  have hLength : r.length ≤ p.length := length_le_of_lowerFrequencyNested hn
  exact hr ⟨DyadicInterval.subset_of_length_le_of_mem (hLength.trans (Tile.length_le hp)) hx hxQ,
    hp.2.trans (hn.trans r.frequency.left_subset)⟩

private def remaining (S J : Finset Tile) : Finset Tile := by
  classical
  exact S.filter fun p => ∀ Q ∈ J, ¬ p ≤ Q

@[simp] private theorem mem_remaining {S J : Finset Tile} {p : Tile} :
    p ∈ remaining S J ↔ p ∈ S ∧ ∀ Q ∈ J, ¬ p ≤ Q := by
  classical
  simp [remaining]

private theorem remaining_insert (S J : Finset Tile) (Q : Tile) :
    remaining (remaining S {Q}) J = remaining S (insert Q J) := by
  ext p
  simp [and_assoc]

private structure Selection (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) (σ : ℝ)
    (S J : Finset Tile) (U : Tile → Finset Tile) : Prop where
  witness : ∀ Q ∈ J, U Q ⊆ S ∧ IsUpperTree (U Q) Q ∧
    σ ^ 2 * Q.length < ∑ p ∈ U Q, ‖coefficient φ f p‖ ^ 2
  disjoint : (↑J : Set Tile).PairwiseDisjoint U
  away : ∀ Q ∈ J, ∀ p ∈ U Q, ∀ R ∈ J, ∀ r ∈ U R,
    p.frequency.carrier ⊆ r.frequency.left.carrier → Disjoint r.time.carrier Q.time.carrier
  small : size (remaining S J) φ f ≤ σ

private theorem select_forest (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) {σ : ℝ}
    (hσ : 0 < σ) (P : Finset Tile) :
    ∃ (J : Finset Tile) (U : Tile → Finset Tile), Selection φ f σ P J U := by
  classical
  induction P using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hGood : ∃ Q, goodTop φ f σ S Q
    · obtain ⟨Q, hQ, hMin⟩ :=
        Set.exists_min_image {Q : Tile | goodTop φ f σ S Q}
          (fun Q => Q.frequency.center) (finite_goodTops φ f hσ S) hGood
      obtain ⟨V, hVS, hV, hVE⟩ := hQ
      let S' := remaining S {Q}
      have hRem {r : Tile} (hr : r ∈ S') : r ∈ S ∧ ¬ r ≤ Q := by
        simpa [S'] using hr
      have hProper : S' ⊂ S := by
        obtain ⟨p, hp⟩ := witness_nonempty hVE
        exact Finset.ssubset_iff_subset_ne.mpr
          ⟨fun _ hr => (hRem hr).1, fun he => (hRem (he ▸ hVS hp)).2 (hV.1 p hp)⟩
      obtain ⟨J, U, hSel⟩ := ih S' hProper
      have hRS {R : Tile} (hR : R ∈ J) : U R ⊆ S :=
        fun _ hr => (hRem ((hSel.witness R hR).1 hr)).1
      have hNotBelow {R r : Tile} (hR : R ∈ J) (hr : r ∈ U R) : ¬ r ≤ Q :=
        (hRem ((hSel.witness R hR).1 hr)).2
      have hNeQ {R : Tile} (hR : R ∈ J) : R ≠ Q := by
        intro he
        obtain ⟨r, hr⟩ := witness_nonempty (hSel.witness R hR).2.2
        exact hNotBelow hR hr (he ▸ (hSel.witness R hR).2.1.1 r hr)
      have hMinTail {R : Tile} (hR : R ∈ J) : Q.frequency.center ≤ R.frequency.center :=
        hMin R ⟨U R, hRS hR, (hSel.witness R hR).2⟩
      have hDisj {R : Tile} (hR : R ∈ J) : Disjoint V (U R) := by
        rw [Finset.disjoint_left]
        exact fun p hp hr => hNotBelow hR hr (hV.1 p hp)
      let W := fun R => if R = Q then V else U R
      have hW : W Q = V := ite_eq_left rfl
      have hWU {R : Tile} (hR : R ∈ J) : W R = U R := ite_eq_right (hNeQ hR)
      refine ⟨insert Q J, W, ⟨?_, ?_, ?_, ?_⟩⟩
      · intro R hR
        rcases Finset.mem_insert.mp hR with rfl | hR
        · rw [hW]
          exact ⟨hVS, hV, hVE⟩
        · rw [hWU hR]
          exact ⟨hRS hR, (hSel.witness R hR).2⟩
      · intro A hA B hB hAB
        change A ∈ insert Q J at hA
        change B ∈ insert Q J at hB
        change Disjoint (W A) (W B)
        rcases Finset.mem_insert.mp hA with rfl | hAJ <;>
          rcases Finset.mem_insert.mp hB with rfl | hBJ
        · exact (hAB rfl).elim
        · rw [hW, hWU hBJ]
          exact hDisj hBJ
        · rw [hWU hAJ, hW]
          exact (hDisj hAJ).symm
        · rw [hWU hAJ, hWU hBJ]
          exact hSel.disjoint hAJ hBJ hAB
      · intro A hA p hp B hB r hr hn
        rcases Finset.mem_insert.mp hA with rfl | hAJ <;>
          rcases Finset.mem_insert.mp hB with rfl | hBJ
        · rw [hW] at hp hr
          exact (lt_irrefl _ (top_center_lt_of_nested (hV.1 p hp) (hV.2 r hr) hn)).elim
        · rw [hW] at hp
          rw [hWU hBJ] at hr
          exact time_disjoint_of_nested_of_not_below (hV.1 p hp) hn (hNotBelow hBJ hr)
        · rw [hWU hAJ] at hp
          rw [hW] at hr
          exact ((not_lt_of_ge (hMinTail hAJ))
            (top_center_lt_of_nested ((hSel.witness A hAJ).2.1.1 p hp) (hV.2 r hr) hn)).elim
        · rw [hWU hAJ] at hp
          rw [hWU hBJ] at hr
          exact hSel.away A hAJ p hp B hBJ r hr hn
      · rw [← remaining_insert]
        exact hSel.small
    · refine ⟨∅, fun _ => ∅, ⟨by simp, by simp, by simp, ?_⟩⟩
      have he : remaining S ∅ = S := by ext p; simp
      rw [he]
      exact size_le_of_no_goodTop φ f hσ S (not_exists.mp hGood)

open private DyadicInterval.length_le_right_of_length_lt from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.PacketBessel

private theorem frequency_le_left_of_common_point {I K : DyadicInterval} {x : ℝ}
    (h : I.length < K.length) (hx : x ∈ I.left.carrier) (hy : x ∈ K.left.carrier) :
    I.carrier ⊆ K.left.carrier := by
  have hLen : I.length ≤ K.left.length := by
    simpa only [DyadicInterval.left_length, DyadicInterval.right_length] using
      DyadicInterval.length_le_right_of_length_lt h
  exact DyadicInterval.subset_of_length_le_of_mem hLen (I.left_subset hx) hy

private theorem nested_times_pairwise_disjoint
    (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) {σ : ℝ} {S J : Finset Tile}
    {U : Tile → Finset Tile} (hSel : Selection φ f σ S J U) (p : Tile) :
    {r : Tile | r ∈ J.biUnion U ∧ p.frequency.carrier ⊆ r.frequency.left.carrier}.PairwiseDisjoint
      (fun r => r.time.carrier) := by
  intro r hr s hs hrs
  have hx : p.frequency.lower ∈ p.frequency.carrier := ⟨le_rfl, p.frequency.lower_lt_upper⟩
  have hxr := hr.2 hx
  have hxs := hs.2 hx
  obtain ⟨Q, hQ, hrQ⟩ := Finset.mem_biUnion.mp hr.1
  obtain ⟨R, hR, hsR⟩ := Finset.mem_biUnion.mp hs.1
  rcases lt_trichotomy r.frequency.length s.frequency.length with hlt | heq | hgt
  · exact ((hSel.away Q hQ r hrQ R hR s hsR
      (frequency_le_left_of_common_point hlt hxr hxs)).mono_right
        ((hSel.witness Q hQ).2.1.1 r hrQ).1).symm
  · by_contra hn
    obtain ⟨y, hyr, hys⟩ := Set.not_disjoint_iff.mp hn
    have hFreq := dyadic_eq_of_length_eq_of_mem heq
      (r.frequency.left_subset hxr) (s.frequency.left_subset hxs)
    have hLength : r.length = s.length := by
      apply mul_right_cancel₀ r.frequency.length_pos.ne'
      change r.time.length * r.frequency.length = s.time.length * r.frequency.length
      rw [r.length_mul_frequency_length, hFreq, s.length_mul_frequency_length]
    have hTime := dyadic_eq_of_length_eq_of_mem hLength hyr hys
    apply hrs
    apply le_antisymm
    · change r.time.carrier ⊆ s.time.carrier ∧ s.frequency.carrier ⊆ r.frequency.carrier
      simp [hTime, hFreq]
    · change s.time.carrier ⊆ r.time.carrier ∧ r.frequency.carrier ⊆ s.frequency.carrier
      simp [hTime, hFreq]
  · exact (hSel.away R hR s hsR Q hQ r hrQ
      (frequency_le_left_of_common_point hgt hxs hxr)).mono_right
        ((hSel.witness R hR).2.1.1 s hsR).1

private theorem witness_energy_le_pairing (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ)
    (hf : MemLp f 2 volume) (T : Finset Tile) :
    (∑ p ∈ T, ‖coefficient φ f p‖ ^ 2) ≤
      ‖∑ p ∈ T, coefficient φ f p • packetL2 φ p‖ * ‖hf.toLp f‖ := by
  let b := coefficient φ f
  let E := ∑ p ∈ T, ‖b p‖ ^ 2
  let W := ∑ p ∈ T, b p • packetL2 φ p
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hInner : ⟪W, hf.toLp f⟫_ℂ = (E : ℂ) := by
    simp only [W, sum_inner, inner_smul_left, inner_packetL2_toLp]
    change (∑ p ∈ T, conj (b p) * b p) = (E : ℂ)
    unfold E
    push_cast
    simp only [Complex.conj_mul']
  simpa only [hInner, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE] using
    (norm_inner_le_norm (𝕜 := ℂ) W (hf.toLp f))

private theorem packing_of_energy {B C₀ σ L S W G : ℝ}
    (hB : 0 ≤ B) (hσ : 0 < σ) (hL : 0 ≤ L) (hS : 0 ≤ S) (hSize : S ≤ C₀ * σ)
    (hPair : σ ^ 2 * L ≤ W * G) (hEnergy : W ^ 2 ≤ B * S ^ 2 * L) :
    L ≤ (B * C₀ ^ 2 + 1) * G ^ 2 / σ ^ 2 := by
  rcases hL.eq_or_lt with hL | hL
  · rw [← hL]
    positivity
  have hBound : (σ ^ 2 * L) * (σ ^ 2 * L) ≤
      (σ ^ 2 * L) * (B * C₀ ^ 2 * G ^ 2) := calc
    _ = (σ ^ 2 * L) ^ 2 := by ring
    _ ≤ (W * G) ^ 2 := pow_le_pow_left₀ (by positivity) hPair _
    _ ≤ (B * S ^ 2 * L) * G ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hEnergy (sq_nonneg _)
    _ ≤ (B * (C₀ * σ) ^ 2 * L) * G ^ 2 := by
      gcongr
    _ = _ := by ring
  have hCancel := le_of_mul_le_mul_left hBound (mul_pos (sq_pos_of_pos hσ) hL)
  apply (le_div_iff₀ (sq_pos_of_pos hσ)).mpr
  rw [mul_comm L]
  exact hCancel.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

/-- The size half of the mass and size stopping lemma. -/
theorem sizeStopping : Specs.FourierAN06.TimeFrequency.SizeStopping := by
  classical
  intro φ hφ C₀
  obtain ⟨B, hB, hEnergy⟩ := sizeForestEnergy_L2 φ hφ
  refine ⟨B * C₀ ^ 2 + 1, by positivity, ?_⟩
  intro P f hf σ hσ hSize
  obtain ⟨J, U, hSel⟩ := select_forest φ f hσ P
  let T := J.biUnion U
  let L := ∑ Q ∈ J, Q.length
  have hAway (Q : Tile) (hQ : Q ∈ J) (p : Tile) (hp : p ∈ U Q) (r : Tile) (hr : r ∈ T)
      (hn : p.frequency.carrier ⊆ r.frequency.left.carrier) :
      Disjoint r.time.carrier Q.time.carrier := by
    obtain ⟨R, hR, hrR⟩ := Finset.mem_biUnion.mp hr
    exact hSel.away Q hQ p hp R hR r hrR hn
  have hSyn := hEnergy P f Tile J U id (fun Q hQ => (hSel.witness Q hQ).1)
    (fun Q hQ => (hSel.witness Q hQ).2.1) hSel.disjoint hAway
    (fun p _ => nested_times_pairwise_disjoint φ f hSel p)
  have hCoeff : σ ^ 2 * L ≤ ∑ p ∈ T, ‖coefficient φ f p‖ ^ 2 := by
    rw [Finset.sum_biUnion hSel.disjoint]
    unfold L
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun Q hQ => (hSel.witness Q hQ).2.2.le
  have hLength : 0 ≤ L := Finset.sum_nonneg fun Q _ => Q.length_pos.le
  have hPack := packing_of_energy hB.le hσ hLength (size_nonneg P φ f) hSize
    (hCoeff.trans (witness_energy_le_pairing φ f hf T)) hSyn
  let removed : Tile → Finset Tile := fun Q => P.filter (· ≤ Q)
  refine ⟨J, removed, ?_, ?_, ?_⟩
  · intro Q _
    exact ⟨Finset.filter_subset _ _, fun p hp => (Finset.mem_filter.mp hp).2⟩
  · have he : P \ J.biUnion removed = remaining P J := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, removed, Finset.mem_filter, mem_remaining]
      exact ⟨fun ⟨hp, hn⟩ => ⟨hp, fun Q hQ hle => hn ⟨Q, hQ, hp, hle⟩⟩,
        fun ⟨hp, hn⟩ => ⟨hp, fun ⟨Q, hQ, _, hle⟩ => hn Q hQ hle⟩⟩
    rw [he]
    exact hSel.small
  · rwa [Lp.norm_toLp f hf] at hPack

end

end FourierAN06.TimeFrequency
