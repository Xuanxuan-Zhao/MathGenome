import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRecord
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtTranslations
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFiniteTimes
import Batteries.Tactic.OpenPrivate

namespace YeChenII

open Set Function GermSpec
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private componentwiseNonconstant_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private iterate_sphere_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFiniteTimes

theorem recordedTranslation_neg : RtRecordSpec.recordedTranslation_neg_type := by
  rintro f R Y t w ⟨hw, j, h | h⟩
  · exact ⟨by simpa using hw, j, Or.inr ⟨by omega, by simpa using h.2⟩⟩
  · exact ⟨by simpa using hw, j, Or.inl ⟨by omega, h.2⟩⟩

theorem recordedTranslation_zero : RtRecordSpec.recordedTranslation_zero_type := by
  intro f R Y hR
  refine ⟨by simp, 0, Or.inl ⟨rfl, disk 0 R, Metric.isOpen_ball, ?_, ?_⟩⟩
  · exact ⟨0, Metric.mem_ball_self hR⟩
  · intro z hz
    simpa using hz

private theorem extend_iterate_translation {d : ℕ} (f : Rat d) {R : ℝ} {Y : ℂ → S}
    (hY : PlaneSphereHolomorphicOn (disk 0 R) Y) (j : ℕ) (w : ℂ)
    {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty)
    (he : ∀ z ∈ V, z ∈ disk 0 R ∧ z + w ∈ disk 0 R ∧
      ratIterate f j (Y z) = Y (z + w)) :
    ∀ z ∈ disk 0 R, z + w ∈ disk 0 R → ratIterate f j (Y z) = Y (z + w) := by
  let U := disk 0 R ∩ (fun z : ℂ => z + w) ⁻¹' disk 0 R
  have ho : IsOpen U := Metric.isOpen_ball.inter
    (Metric.isOpen_ball.preimage (continuous_id.add continuous_const))
  have hc : IsPreconnected U :=
    ((convex_ball (0 : ℂ) R).inter ((convex_ball (0 : ℂ) R).translate_preimage_left w)).isPreconnected
  have hY' : Holomorphic (M := .plane) (N := .sphere) (disk 0 R) Y := hY
  have hleft := Germs.holomorphic_comp
    (holomorphic_restrict hY' ho inter_subset_left)
    (iterate_sphere_holomorphic f j) (mapsTo_univ Y U)
  have hshift : Holomorphic (M := .plane) (N := .plane) U (fun z : ℂ => z + w) :=
    ⟨ho, fun z _ => differentiableAt_id.add_const w⟩
  have hright := Germs.holomorphic_comp hshift hY' (fun _ hz => hz.2)
  obtain ⟨a, ha⟩ := hne
  exact fun z hz hzw => Germs.identity hleft hright hc
    (fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩)
    ⟨(he a ha).1, (he a ha).2.1⟩ (hV.preperfect a ha)
    (fun x hx => (he x hx).2.2) (show z ∈ U from ⟨hz, hzw⟩)

theorem recordedTranslation_full : RtRecordSpec.recordedTranslation_full_type := by
  intro d f R Y hY j w h z hz hzw
  rcases h with ⟨_, k, ⟨hk, V, hV, hne, he⟩ | ⟨hk, V, hV, hne, he⟩⟩
  · have hkj : k = j := by omega
    subst k
    exact extend_iterate_translation f hY j w hV hne he z hz hzw
  · have hj : j = 0 := by omega
    have hk' : k = 0 := by omega
    subst j
    subst k
    have hz' : z + w + -w ∈ disk 0 R := by simpa using hz
    have hab := extend_iterate_translation f hY 0 (-w) hV hne he (z + w) hzw hz'
    change f.val^[0] (Y (z + w)) = Y (z + w + -w) at hab
    change f.val^[0] (Y z) = Y (z + w)
    simpa using hab.symm

theorem recordedTranslation_reverse_full : RtRecordSpec.recordedTranslation_reverse_full_type := by
  intro d f R Y hY j w h z hz hzw
  have h' : RecordedTranslation f.val R Y (j : ℤ) (-w) := by
    simpa using recordedTranslation_neg f.val R Y (-(j : ℤ)) w h
  have hz' : z + w + -w ∈ disk 0 R := by simpa using hz
  simpa using recordedTranslation_full f R Y hY j (-w) h' (z + w) hzw hz'

private theorem sqrt_lt_half {R : ℝ} (hR : 16 < R) : Real.sqrt R < R / 2 := by
  have hp : 2 < Real.sqrt R := (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have hprod := mul_lt_mul_of_pos_right hp (show 0 < Real.sqrt R by linarith)
  rw [Real.mul_self_sqrt (by linarith : 0 ≤ R)] at hprod
  linarith

private theorem half_disk_subset {R : ℝ} (hR : 16 < R) :
    disk 0 (R / 2) ⊆ disk 0 R :=
  Metric.ball_subset_ball (by linarith)

private theorem shift_half_disk {R : ℝ} (hR : 16 < R) {z v : ℂ}
    (hz : z ∈ disk 0 (R / 2)) (hv : ‖v‖ ≤ Real.sqrt R) : z + v ∈ disk 0 R := by
  change dist z 0 < R / 2 at hz
  change dist (z + v) 0 < R
  rw [dist_zero_right] at hz ⊢
  have h := norm_add_le z v
  linarith [sqrt_lt_half hR]

private theorem recorded_add_nat {d : ℕ} (f : Rat d) {R : ℝ} {Y : ℂ → S}
    (hR : 16 < R) (hY : PlaneSphereHolomorphicOn (disk 0 R) Y)
    {a b : ℕ} {v w : ℂ}
    (hv : RecordedTranslation f.val R Y (a : ℤ) v)
    (hw : RecordedTranslation f.val R Y (b : ℤ) w) (hs : ‖v + w‖ ≤ Real.sqrt R) :
    RecordedTranslation f.val R Y ((a : ℤ) + (b : ℤ)) (v + w) := by
  refine ⟨hs, a + b, Or.inl ⟨by simp, disk 0 (R / 2), Metric.isOpen_ball,
    ⟨0, Metric.mem_ball_self (by linarith)⟩, ?_⟩⟩
  intro z hz
  have hzR := half_disk_subset hR hz
  have hvR := shift_half_disk hR hz hv.1
  have hsR := shift_half_disk hR hz hs
  refine ⟨hzR, hsR, ?_⟩
  have h₁ := recordedTranslation_full f R Y hY a v hv z hzR hvR
  have h₂ := recordedTranslation_full f R Y hY b w hw (z + v) hvR
    (by simpa only [add_assoc] using hsR)
  change f.val^[a + b] (Y z) = Y (z + (v + w))
  rw [Nat.add_comm, Function.iterate_add_apply, show f.val^[a] (Y z) = Y (z + v) from h₁]
  change f.val^[b] (Y (z + v)) = Y (z + v + w) at h₂
  simpa only [add_assoc] using h₂

private theorem recorded_sub_nat {d : ℕ} (f : Rat d) {R : ℝ} {Y : ℂ → S}
    (hR : 16 < R) (hY : PlaneSphereHolomorphicOn (disk 0 R) Y)
    {a b : ℕ} (hab : b ≤ a) {v w : ℂ}
    (hv : RecordedTranslation f.val R Y (a : ℤ) v)
    (hw : RecordedTranslation f.val R Y (b : ℤ) w) (hs : ‖v - w‖ ≤ Real.sqrt R) :
    RecordedTranslation f.val R Y ((a : ℤ) - (b : ℤ)) (v - w) := by
  refine ⟨hs, a - b, Or.inl ⟨by omega, disk 0 (R / 2), Metric.isOpen_ball,
    ⟨0, Metric.mem_ball_self (by linarith)⟩, ?_⟩⟩
  intro z hz
  have hzR := half_disk_subset hR hz
  have hp : z - w ∈ disk 0 R :=
    shift_half_disk hR hz (v := -w) (by simpa using hw.1)
  have hsR := shift_half_disk hR hz hs
  have he₁ : z - w + v = z + (v - w) := by abel
  have h₁ := recordedTranslation_full f R Y hY a v hv (z - w) hp
    (he₁.symm ▸ hsR)
  have h₂ := recordedTranslation_full f R Y hY b w hw (z - w) hp
    (by simpa using hzR)
  refine ⟨hzR, hsR, ?_⟩
  have he : f.val^[a - b] (f.val^[b] (Y (z - w))) = Y (z - w + v) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]
    exact h₁
  have he₂ : f.val^[b] (Y (z - w)) = Y z := by
    simpa [RatdefsSpec.ratIterate] using h₂
  rw [he₂] at he
  exact he.trans (congrArg Y he₁)

private theorem recorded_signed_difference {d : ℕ} (f : Rat d) {R : ℝ} {Y : ℂ → S}
    (hR : 16 < R) (hY : PlaneSphereHolomorphicOn (disk 0 R) Y)
    {a b : ℕ} {v w : ℂ}
    (hv : RecordedTranslation f.val R Y (a : ℤ) v)
    (hw : RecordedTranslation f.val R Y (b : ℤ) w) (hs : ‖v - w‖ ≤ Real.sqrt R) :
    RecordedTranslation f.val R Y ((a : ℤ) - (b : ℤ)) (v - w) := by
  by_cases hab : b ≤ a
  · exact recorded_sub_nat f hR hY hab hv hw hs
  · have hs' : ‖w - v‖ ≤ Real.sqrt R := by rwa [norm_sub_rev]
    have hr := recorded_sub_nat f hR hY (le_of_not_ge hab) hw hv hs'
    simpa only [neg_sub] using recordedTranslation_neg f.val R Y _ _ hr

theorem recordedTranslation_add : RtRecordSpec.recordedTranslation_add_type := by
  intro d f R Y hR hY t₁ t₂ w₁ w₂ h₁ h₂ hs
  have ht₁ : ∃ a : ℕ, t₁ = (a : ℤ) ∨ t₁ = -(a : ℤ) := by
    obtain ⟨_, a, ha | ha⟩ := h₁
    exacts [⟨a, Or.inl ha.1⟩, ⟨a, Or.inr ha.1⟩]
  have ht₂ : ∃ b : ℕ, t₂ = (b : ℤ) ∨ t₂ = -(b : ℤ) := by
    obtain ⟨_, b, hb | hb⟩ := h₂
    exacts [⟨b, Or.inl hb.1⟩, ⟨b, Or.inr hb.1⟩]
  obtain ⟨a, rfl | rfl⟩ := ht₁
  all_goals obtain ⟨b, rfl | rfl⟩ := ht₂
  · exact recorded_add_nat f hR hY.1 h₁ h₂ hs
  · have hw : RecordedTranslation f.val R Y (b : ℤ) (-w₂) := by
      simpa only [neg_neg] using recordedTranslation_neg f.val R Y _ _ h₂
    have hs' : ‖w₁ - -w₂‖ ≤ Real.sqrt R := by rwa [sub_neg_eq_add]
    simpa only [sub_eq_add_neg, neg_neg] using
      recorded_signed_difference f hR hY.1 h₁ hw hs'
  · have hv : RecordedTranslation f.val R Y (a : ℤ) (-w₁) := by
      simpa only [neg_neg] using recordedTranslation_neg f.val R Y _ _ h₁
    have hs' : ‖w₂ - -w₁‖ ≤ Real.sqrt R := by rwa [sub_neg_eq_add, add_comm]
    simpa only [sub_eq_add_neg, neg_neg, add_comm] using
      recorded_signed_difference f hR hY.1 h₂ hv hs'
  · have hv : RecordedTranslation f.val R Y (a : ℤ) (-w₁) := by
      simpa only [neg_neg] using recordedTranslation_neg f.val R Y _ _ h₁
    have hw : RecordedTranslation f.val R Y (b : ℤ) (-w₂) := by
      simpa only [neg_neg] using recordedTranslation_neg f.val R Y _ _ h₂
    have hs' : ‖-w₁ + -w₂‖ ≤ Real.sqrt R := by
      rw [← neg_add, norm_neg]
      exact hs
    have hr := recordedTranslation_neg f.val R Y _ _ (recorded_add_nat f hR hY.1 hv hw hs')
    have hz : -(-w₁ + -w₂) = w₁ + w₂ := by abel
    rwa [hz, Int.neg_add] at hr

theorem recordedTranslation_sub : RtRecordSpec.recordedTranslation_sub_type := by
  intro d f R Y hR hY t₁ t₂ w₁ w₂ h₁ h₂ hs
  simpa only [sub_eq_add_neg] using
    recordedTranslation_add f R Y hR hY t₁ (-t₂) w₁ (-w₂) h₁
      (recordedTranslation_neg f.val R Y t₂ w₂ h₂) (by simpa only [sub_eq_add_neg] using hs)

private theorem recorded_vector_unique_nat {d : ℕ} (f : Rat d) {R : ℝ} {Y : ℂ → S}
    (hR : 16 < R) (hY : PlaneSphereUnivalentOn (disk 0 R) Y)
    {j : ℕ} {v w : ℂ}
    (hv : RecordedTranslation f.val R Y (j : ℤ) v)
    (hw : RecordedTranslation f.val R Y (j : ℤ) w) : v = w := by
  have h0 : (0 : ℂ) ∈ disk 0 (R / 2) := Metric.mem_ball_self (by linarith)
  have h0R := half_disk_subset hR h0
  have hvR := shift_half_disk hR h0 hv.1
  have hwR := shift_half_disk hR h0 hw.1
  have he := hY.2 hvR hwR
    ((recordedTranslation_full f R Y hY.1 j v hv 0 h0R hvR).symm.trans
      (recordedTranslation_full f R Y hY.1 j w hw 0 h0R hwR))
  simpa using he

theorem recordedTranslation_timeDeterminesVector :
    RtRecordSpec.recordedTranslation_timeDeterminesVector_type := by
  intro d f R Y hR hY t v w hv hw
  by_cases ht : 0 ≤ t
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le ht
    exact recorded_vector_unique_nat f hR hY hv hw
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (a := -t) (by omega)
    have hrec (u : ℂ) (hu : RecordedTranslation f.val R Y t u) :
        RecordedTranslation f.val R Y (j : ℤ) (-u) :=
      hj ▸ recordedTranslation_neg f.val R Y _ _ hu
    exact neg_injective (recorded_vector_unique_nat f hR hY (hrec v hv) (hrec w hw))

private theorem recorded_zero_vector_nat {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    {R : ℝ} {Y : ℂ → S} (hR : 0 < R)
    (hY : PlaneSphereUnivalentOn (disk 0 R) Y) {j : ℕ}
    (h : RecordedTranslation f.val R Y (j : ℤ) 0) : j = 0 := by
  let B := disk (0 : ℂ) R
  have hopen : IsOpen (Y '' B) :=
    Germs.open_image (M := .plane) (N := .sphere) hY.1
      (componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) Metric.isOpen_ball hY.2)
      Metric.isOpen_ball Subset.rfl
  have hmem : Y 0 ∈ Y '' B := ⟨0, Metric.mem_ball_self hR, rfl⟩
  have hfix : EqOn (ratIterate f j) (ratIterate f 0) (Y '' B) := by
    rintro _ ⟨z, hz, rfl⟩
    change f.val^[j] (Y z) = f.val^[0] (Y z)
    have he := recordedTranslation_full f R Y hY.1 j 0 h z hz (by simpa using hz)
    change f.val^[j] (Y z) = Y (z + 0) at he
    simpa using he
  have hall := Germs.identity (iterate_sphere_holomorphic f j)
    (iterate_sphere_holomorphic f 0) isPreconnected_univ (subset_univ _) (mem_univ (Y 0))
    (hopen.preperfect _ hmem) hfix
  obtain ⟨g, hg⟩ := rat_iterate f j
  obtain ⟨i, hi⟩ := rat_iterate f 0
  have hdeg : d ^ j = d ^ 0 :=
    rat_degree_unique g i (hg.trans ((funext fun x => hall (mem_univ x)).trans hi.symm))
  by_contra hj
  have hp : 1 < d ^ j := one_lt_pow₀ (by omega : 1 < d) hj
  simp [hdeg] at hp

private theorem recorded_zero_vector {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    {R : ℝ} {Y : ℂ → S} (hR : 0 < R)
    (hY : PlaneSphereUnivalentOn (disk 0 R) Y) {t : ℤ}
    (h : RecordedTranslation f.val R Y t 0) : t = 0 := by
  rcases h with ⟨hw, j, ⟨rfl, hj⟩ | ⟨rfl, hj⟩⟩
  · simp [recorded_zero_vector_nat f hd hR hY
      (show RecordedTranslation f.val R Y (j : ℤ) 0 from ⟨hw, j, Or.inl ⟨rfl, hj⟩⟩)]
  · have hr : RecordedTranslation f.val R Y (j : ℤ) 0 := by
      refine ⟨hw, j, Or.inl ⟨rfl, ?_⟩⟩
      simpa using hj
    simp [recorded_zero_vector_nat f hd hR hY hr]

theorem recordedTranslation_vectorDeterminesTime :
    RtRecordSpec.recordedTranslation_vectorDeterminesTime_type := by
  intro d f hd R Y hR hY t₁ t₂ w h₁ h₂
  have h := recordedTranslation_sub f R Y hR hY t₁ t₂ w w h₁ h₂ (by simp)
  rw [sub_self] at h
  exact sub_eq_zero.mp (recorded_zero_vector f hd (by linarith) hY h)

theorem recordedTranslation_finite : RtRecordSpec.recordedTranslation_finite_type := by
  intro d f hd R Y hR hY hJ
  let T := {j : ℕ | 0 < j ∧ Set.InjOn (ratIterate f j ∘ Y) (disk 0 (R / 2))}
  have hT : T.Finite := finiteUnivalentIterateTimes_subdisk f hd Y (disk 0 R)
    0 (R / 2) (by linarith) (half_disk_subset hR) hY hJ
  have htime (j : ℕ) (w : ℂ)
      (hw : RecordedTranslation f.val R Y (j : ℤ) w) :
      j ∈ insert 0 T := by
    by_cases hj : j = 0
    · simp [hj]
    · apply mem_insert_of_mem
      refine ⟨Nat.pos_of_ne_zero hj, ?_⟩
      intro z hz z' hz' he
      have hzR := half_disk_subset hR hz
      have hz'R := half_disk_subset hR hz'
      have hzw := shift_half_disk hR hz hw.1
      have hz'w := shift_half_disk hR hz' hw.1
      have h₁ := recordedTranslation_full f R Y hY.1 j w hw z hzR hzw
      have h₂ := recordedTranslation_full f R Y hY.1 j w hw z' hz'R hz'w
      exact add_right_cancel (hY.2 hzw hz'w (h₁.symm.trans (he.trans h₂)))
  have hfin := ((hT.insert 0).image (fun j : ℕ => (j : ℤ))).union
    ((hT.insert 0).image (fun j : ℕ => -(j : ℤ)))
  apply hfin.of_injOn (f := Prod.fst)
  · rintro ⟨t, w⟩ (h : RecordedTranslation f.val R Y t w)
    rcases h with ⟨hw, j, ⟨rfl, hj⟩ | ⟨rfl, hj⟩⟩
    · exact Or.inl ⟨j, htime j w ⟨hw, j, Or.inl ⟨rfl, hj⟩⟩, rfl⟩
    · have hr : RecordedTranslation f.val R Y (j : ℤ) (-w) :=
        ⟨by simpa using hw, j, Or.inl ⟨rfl, hj⟩⟩
      exact Or.inr ⟨j, htime j (-w) hr, rfl⟩
  · rintro ⟨t, v⟩ (hv : RecordedTranslation f.val R Y t v)
      ⟨s, w⟩ (hw : RecordedTranslation f.val R Y s w) (he : t = s)
    subst s
    exact Prod.ext rfl (recordedTranslation_timeDeterminesVector f R Y hR hY t v w hv hw)

end YeChenII
