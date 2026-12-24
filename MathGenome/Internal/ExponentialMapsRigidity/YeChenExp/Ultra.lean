import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Limits
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Ultra
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Compactness.SigmaCompact

open Filter Set
open scoped Topology

namespace YeChenExp

theorem freeUltrafilter_nonempty :
  Nonempty FreeUltrafilter :=
  ⟨⟨Filter.hyperfilter ℕ, Nat.hyperfilter_le_atTop⟩⟩

theorem ultralimit_existsUnique :
  ∀ {ι X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (U : Ultrafilter ι) (f : ι → X), ∃! x, Tendsto f U.toFilter (𝓝 x) := by
  intro ι X _ _ _ U f
  let W := U.map f
  have hW : Tendsto f U.toFilter (𝓝 W.lim) := W.le_nhds_lim

  exact ⟨W.lim, hW, fun x hx => tendsto_nhds_unique hx hW⟩

theorem eventually_le_total :
  ∀ {ι X : Type*} [LinearOrder X] (U : Ultrafilter ι) (a b : ι → X),
    (∀ᶠ n in U.toFilter, a n ≤ b n) ∨ ∀ᶠ n in U.toFilter, b n ≤ a n := by
  intro ι X _ U a b
  have h : ∀ᶠ n in U, a n ≤ b n ∨ b n ≤ a n :=
    Eventually.of_forall fun n => le_total _ _
  exact Ultrafilter.eventually_or.mp h

theorem eventually_forall_iff_sequence :
  ∀ {ι X : Type*} (U : Ultrafilter ι) (S : ι → Set X) (P : ι → X → Prop),
    (∀ᶠ n in U.toFilter, ∀ x ∈ S n, P n x) ↔
      ∀ x : ι → X, (∀ᶠ n in U.toFilter, x n ∈ S n) → ∀ᶠ n in U.toFilter, P n (x n) := by
  classical
  intro ι X U S P
  constructor
  · intro h x hx
    exact (h.and hx).mono fun n hn => hn.1 (x n) hn.2
  · intro h
    by_contra hn
    have bad : ∀ᶠ n in U, ∃ x ∈ S n, ¬ P n x := by
      have hnot : ∀ᶠ n in U, ¬ ∀ x ∈ S n, P n x :=
        Ultrafilter.eventually_not.mpr hn
      exact hnot.mono fun n hbad => by simpa only [not_forall, not_imp, exists_prop] using hbad
    obtain ⟨_, x₀, _, _⟩ := bad.exists
    let x (n : ι) : X :=
      if hn : ∃ x ∈ S n, ¬ P n x then Classical.choose hn else x₀
    have hx : ∀ᶠ n in U, x n ∈ S n ∧ ¬ P n (x n) := bad.mono fun n hn => by
      rw [show x n = Classical.choose hn from dite_eq_left hn]
      exact Classical.choose_spec hn
    have hp := h x (hx.mono fun _ h => h.1)
    obtain ⟨_, hbad, hgood⟩ := (hx.and hp).exists
    exact hbad.2 hgood

noncomputable def diagonalIndex (A : ℕ → Set ℕ) (n : ℕ) : ℕ :=
  Specs.YeChenExp.Ultra.diagonalIndex A n

theorem diagonalIndex_greatest :
  ∀ (A : ℕ → Set ℕ) (n : ℕ),
    IsGreatest {j | j ≤ n ∧ ∀ k, 0 < k → k ≤ j → n ∈ A k} (diagonalIndex A n) := by
  classical
  intro A n
  change IsGreatest {j | j ≤ n ∧ ∀ k, 0 < k → k ≤ j → n ∈ A k}
    (Nat.findGreatest (fun j => ∀ k, 0 < k → k ≤ j → n ∈ A k) n)
  exact ⟨⟨Nat.findGreatest_le _, Nat.findGreatest_spec (P := fun j => ∀ k, 0 < k → k ≤ j → n ∈ A k) (Nat.zero_le n)
    (fun k hk hle => (Nat.not_lt_zero 0 (lt_of_lt_of_le hk hle)).elim)⟩,
    fun _ hj => Nat.le_findGreatest hj.1 hj.2⟩

private theorem freeFilter_neBot (U : FreeUltrafilter) : NeBot (freeFilter U) :=
  inferInstanceAs (NeBot U.1.toFilter)

private theorem eventually_free_ge (U : FreeUltrafilter) (k : ℕ) :
    ∀ᶠ n in freeFilter U, k ≤ n :=
  U.2 (eventually_ge_atTop k)

theorem tendsto_diagonalIndex :
  ∀ (U : FreeUltrafilter) (A : ℕ → Set ℕ),
    (∀ k, 0 < k → A k ∈ freeFilter U) → Tendsto (diagonalIndex A) (freeFilter U) atTop := by
  intro U A hA
  apply tendsto_atTop.mpr
  intro k
  have hprefix : ∀ᶠ n in freeFilter U, ∀ i ∈ Finset.range (k + 1),
      0 < i → n ∈ A i :=
    (eventually_all_finset _).mpr fun i _ => by
      by_cases hi : 0 < i
      · exact (show ∀ᶠ n in freeFilter U, n ∈ A i from hA i hi).mono fun _ hn _ => hn
      · exact Eventually.of_forall fun _ h => (hi h).elim
  exact ((eventually_free_ge U k).and hprefix).mono fun n hn =>
    (diagonalIndex_greatest A n).2
      ⟨hn.1, fun i hi hik => hn.2 i (Finset.mem_range.mpr (Nat.lt_succ_of_le hik)) hi⟩

theorem subsequence_mem_eventually :
  ∀ (U : FreeUltrafilter) (A : ℕ → Set ℕ), (∀ k, 0 < k → A k ∈ freeFilter U) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ k, 0 < k → ∀ᶠ m in atTop, s m ∈ A k := by
  intro U A hA
  let _ := freeFilter_neBot U
  have ht := tendsto_diagonalIndex U A hA
  have hex (k : ℕ) : ∃ n, k ≤ n ∧ k ≤ diagonalIndex A n :=
    ((eventually_free_ge U k).and (ht.eventually_ge_atTop k)).exists
  choose pick hpick using hex
  let s : ℕ → ℕ := Nat.rec (pick 0) fun m last => pick (max (m + 1) (last + 1))
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun m =>
    (Nat.lt_succ_self (s m)).trans_le
      ((le_max_right (m + 1) (s m + 1)).trans (hpick _).1)
  have hj (m : ℕ) : m ≤ diagonalIndex A (s m) := by
    cases m with
    | zero => exact Nat.zero_le _
    | succ m => exact (le_max_left _ _).trans (hpick _).2
  refine ⟨s, hs, fun k hk => (eventually_ge_atTop k).mono fun m hm => ?_⟩
  exact (diagonalIndex_greatest A (s m)).1.2 k hk (hm.trans (hj m))

theorem diagonal_product_rows :
  ∀ (V U : FreeUltrafilter) (A : ℕ → Set (ℕ × ℕ)) (h₀ : ℕ),
    Antitone A →
    (∀ k, 0 < k → A k ∈ jointFilter (freeFilter V) (freeFilter U)) →
    ∃ h : ℕ → ℕ, h 0 = h₀ ∧
      (∀ k, 0 < k → k ≤ h k ∧ {n | (h k, n) ∈ A k} ∈ freeFilter U) ∧
      (let B : ℕ → Set ℕ := fun k => {n | (h k, n) ∈ A k}
       let r : ℕ → ℕ := fun n => h (diagonalIndex B n)
       Tendsto r (freeFilter U) atTop ∧
         ∀ k, 0 < k → ∀ᶠ n in freeFilter U, (r n, n) ∈ A k) := by
  intro V U A h₀ hA hlarge
  let _ := freeFilter_neBot V
  have hex (k : ℕ) : ∃ h : ℕ, (k = 0 → h = h₀) ∧
      (0 < k → k ≤ h ∧ {n | (h, n) ∈ A k} ∈ freeFilter U) := by
    by_cases hk : 0 < k
    · have hr := (mem_jointFilter (freeFilter V) (freeFilter U) (A k)).mp (hlarge k hk)
      obtain ⟨h, hh, hrow⟩ := ((eventually_free_ge V k).and hr).exists
      exact ⟨h, fun he => (Nat.ne_of_gt hk he).elim, fun _ => ⟨hh, hrow⟩⟩
    · exact ⟨h₀, fun _ => rfl, fun he => (hk he).elim⟩
  choose h hh using hex
  refine ⟨h, (hh 0).1 rfl, fun k => (hh k).2, ?_⟩
  let B : ℕ → Set ℕ := fun k => {n | (h k, n) ∈ A k}
  have ht := tendsto_diagonalIndex U B (fun k hk => ((hh k).2 hk).2)
  refine ⟨tendsto_atTop.mpr (fun k => (ht.eventually_ge_atTop (max k 1)).mono
    (fun n hn => ?_)), fun k hk => (ht.eventually_ge_atTop k).mono fun n hn => ?_⟩
  · have hp : 0 < diagonalIndex B n :=
      (Nat.zero_lt_succ 0).trans_le ((le_max_right k 1).trans hn)
    exact ((le_max_left k 1).trans hn).trans (((hh _).2 hp).1)
  · have hp := hk.trans_le hn
    exact hA hn ((diagonalIndex_greatest B n).1.2 _ hp le_rfl)

theorem diagonal_compact_convergence :
  ∀ {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (V U : FreeUltrafilter) (O : ℕ × ℕ → Set X) (D : Set X)
    (F : ℕ × ℕ → X → Y) (f : X → Y) (K : ℕ → Set X)
    (A : ℕ → Set (ℕ × ℕ)),
    (∀ k, IsCompact (K k) ∧ K k ⊆ D) → Monotone K →
    (∀ L : Set X, IsCompact L → L ⊆ D → ∃ k, L ⊆ K k) →
    Antitone A → (∀ k, 0 < k → A k ∈ jointFilter (freeFilter V) (freeFilter U)) →
    CompactConvergesOn (jointFilter (freeFilter V) (freeFilter U)) O D F f →
    ∃ r : ℕ → ℕ, Tendsto r (freeFilter U) atTop ∧
      (∀ k, 0 < k → ∀ᶠ n in freeFilter U, (r n, n) ∈ A k) ∧
      CompactConvergesOn (freeFilter U) (fun n => O (r n, n)) D (fun n => F (r n, n)) f := by
  intro X Y _ _ V U O D F f K A hK hmono hcofinal hA hlarge hconv
  let ε (k : ℕ) : ℝ := 1 / (k + 1)
  have hpos (k : ℕ) : 0 < ε k :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)
  have hε : Antitone ε := fun j k hjk =>
    one_div_le_one_div_of_le
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) zero_lt_one)
      (add_le_add_left (Nat.cast_le.mpr hjk) 1)
  let B (k : ℕ) : Set (ℕ × ℕ) :=
    {p | p ∈ A k ∧ K k ⊆ O p ∧ ∀ x ∈ K k, dist (f x) (F p x) < ε k}
  have hB : Antitone B := by
    intro j k hjk p hp
    exact ⟨hA hjk hp.1, (hmono hjk).trans hp.2.1,
      fun x hx => (hp.2.2 x (hmono hjk hx)).trans_le (hε hjk)⟩
  have hBl (k : ℕ) (hk : 0 < k) : B k ∈ jointFilter (freeFilter V) (freeFilter U) := by
    obtain ⟨hdom, hunif⟩ := hconv (hK k).1 (hK k).2
    exact Eventually.and (hlarge k hk) (hdom.and (Metric.tendstoUniformlyOn_iff.mp hunif _ (hpos k)))
  obtain ⟨h, _, _, ht, hmem⟩ := diagonal_product_rows V U B 0 hB hBl
  let r (n : ℕ) := h (diagonalIndex (fun k => {n | (h k, n) ∈ B k}) n)
  refine ⟨r, ht, fun k hk => (hmem k hk).mono fun _ hn => hn.1, ?_⟩
  intro L hL hLD
  obtain ⟨j, hj⟩ := hcofinal L hL hLD
  have hj' := hj.trans (hmono (Nat.le_succ j))
  refine ⟨(hmem (j + 1) (Nat.succ_pos j)).mono (fun _ hn => hj'.trans hn.2.1),
    Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  let m := max (j + 1) k
  exact (hmem m ((Nat.succ_pos j).trans_le (le_max_left _ _))).mono fun n hn x hx =>
    (hn.2.2 x (hmono (le_max_left _ _) (hj' hx))).trans_le
      ((hε (le_max_right _ _)).trans (le_of_lt hk))

theorem diagonal_holomorphic_convergence :
  ∀ (V U : FreeUltrafilter) (O : ℕ × ℕ → Set ℂ) (D : Set ℂ)
    (F : ℕ × ℕ → ℂ → ℂ) (f : ℂ → ℂ) (A : ℕ → Set (ℕ × ℕ)),
    Antitone A → (∀ k, 0 < k → A k ∈ jointFilter (freeFilter V) (freeFilter U)) →
    HolomorphicConvergesOn (jointFilter (freeFilter V) (freeFilter U)) O D F f →
    ∃ r : ℕ → ℕ, Tendsto r (freeFilter U) atTop ∧
      (∀ k, 0 < k → ∀ᶠ n in freeFilter U, (r n, n) ∈ A k) ∧
      HolomorphicConvergesOn (freeFilter U) (fun n => O (r n, n)) D (fun n => F (r n, n)) f := by
  intro V U O D F f A hA hlarge hconv
  obtain ⟨hf, hhol, hcomp⟩ := hconv
  let _ := hf.1.locallyCompactSpace
  let E := CompactExhaustion.choice D
  let K (k : ℕ) : Set ℂ := Subtype.val '' E k
  have hK (k : ℕ) : IsCompact (K k) ∧ K k ⊆ D :=
    ⟨(E.isCompact k).image continuous_subtype_val, fun _ ⟨z, _, hz⟩ => hz ▸ z.2⟩
  have hmono : Monotone K := fun _ _ h => image_mono (E.subset h)
  have hcofinal (L : Set ℂ) (hL : IsCompact L) (hLD : L ⊆ D) : ∃ k, L ⊆ K k := by
    have himage : (Subtype.val : D → ℂ) '' (Subtype.val ⁻¹' L) = L := by
      rw [Subtype.image_preimage_val, inter_eq_right.mpr hLD]
    have hc : IsCompact ((Subtype.val : D → ℂ) ⁻¹' L) :=
      Subtype.isCompact_iff.mpr (himage.symm ▸ hL)
    obtain ⟨k, hk⟩ := E.exists_superset_of_isCompact hc
    exact ⟨k, himage ▸ image_mono hk⟩
  let B (k : ℕ) : Set (ℕ × ℕ) := A k ∩ {p | D12Complex.HolomorphicOn (O p) (F p)}
  have hB : Antitone B := fun _ _ h _ hp => ⟨hA h hp.1, hp.2⟩
  have hBl (k : ℕ) (hk : 0 < k) : B k ∈ jointFilter (freeFilter V) (freeFilter U) :=
    Eventually.and (hlarge k hk) hhol
  obtain ⟨r, hr, hmem, hc⟩ :=
    diagonal_compact_convergence V U O D F f K B hK hmono hcofinal hB hBl hcomp
  exact ⟨r, hr, fun k hk => (hmem k hk).mono fun _ hn => hn.1,
    hf, (hmem 1 Nat.one_pos).mono (fun _ hn => hn.2), hc⟩

theorem uniform_bound_iff_sequence :
  ∀ {X : Type*} (U : FreeUltrafilter) (S : ℕ → Set X) (a b : ℕ → X → ℝ)
    (_hb : ∀ᶠ n in freeFilter U, ∀ x ∈ S n, 0 ≤ b n x),
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in freeFilter U, ∀ x ∈ S n, a n x ≤ C * b n x) ↔
      ∀ x : ℕ → X, (∀ᶠ n in freeFilter U, x n ∈ S n) →
        EventuallyBoundedBy (freeFilter U) (fun n => a n (x n)) (fun n => b n (x n)) := by
  classical
  intro X U S a b hb
  let _ := freeFilter_neBot U
  constructor
  · rintro ⟨C, hC, hbound⟩ x hx
    exact ⟨C, hC, (hbound.and hx).mono fun n hn => hn.1 (x n) hn.2⟩
  · intro h
    by_contra hn
    let B (k : ℕ) : Set ℕ := {n | ∃ x ∈ S n, (k : ℝ) * b n x < a n x}
    have hB (k : ℕ) (hk : 0 < k) : ∀ᶠ n in freeFilter U, n ∈ B k := by
      have hbad : ∀ᶠ n in U.1, ¬ ∀ x ∈ S n, a n x ≤ (k : ℝ) * b n x :=
        Ultrafilter.eventually_not.mpr fun hall =>
          hn ⟨k, Nat.cast_pos.mpr hk, hall⟩
      exact hbad.mono fun n hv => by simpa [B, not_forall, not_imp, exists_prop] using hv
    have ht := tendsto_diagonalIndex U B hB
    obtain ⟨_, x₀, _, _⟩ := (hB 1 Nat.one_pos).exists
    let j := diagonalIndex B
    let x (n : ℕ) : X :=
      if hv : n ∈ B (j n) then Classical.choose hv else x₀
    have hx : ∀ᶠ n in freeFilter U, x n ∈ S n ∧ (j n : ℝ) * b n (x n) < a n (x n) :=
      (ht.eventually_ge_atTop 1).mono fun n hn => by
        have hv : n ∈ B (j n) :=
          (diagonalIndex_greatest B n).1.2 _ (Nat.one_pos.trans_le hn) le_rfl
        rw [show x n = Classical.choose hv from dite_eq_left hv]
        exact Classical.choose_spec hv
    obtain ⟨C, _, hC⟩ := h x (hx.mono fun _ hn => hn.1)
    obtain ⟨k, hk⟩ := exists_nat_gt C
    obtain ⟨n, hj, hbad, hnonneg, hgood⟩ :=
      ((ht.eventually_ge_atTop k).and (hx.and (hb.and hC))).exists
    have hle : C ≤ (j n : ℝ) := hk.le.trans (Nat.cast_le.mpr hj)
    exact (not_lt_of_ge (hgood.trans (mul_le_mul_of_nonneg_right hle
      (hnonneg _ hbad.1)))) hbad.2

theorem tendsto_joint_of_iterated :
  ∀ {H N X : Type*} [TopologicalSpace X] (V : Filter H) (U : Filter N)
    (f : H × N → X) (g : H → X) (x : X),
    (∀ᶠ h in V, Tendsto (fun n => f (h, n)) U (𝓝 (g h))) →
    Tendsto g V (𝓝 x) → Tendsto f (jointFilter V U) (𝓝 x) := by
  intro H N X _ V U f g x hinner houter s hs
  obtain ⟨t, hts, hto, hxt⟩ := mem_nhds_iff.mp hs
  have hgt := houter.eventually (hto.mem_nhds hxt)
  exact eventually_curry_iff.mpr ((hinner.and hgt).mono fun h hh =>
    hh.1.eventually (mem_of_superset (hto.mem_nhds hh.2) hts))

theorem exists_row_with_radius :
  ∀ {I : Type*} (V U : FreeUltrafilter) (m : ℕ) (s : Finset I)
    (A : I → Set (ℕ × ℕ)) (P : ℕ → ℕ → ℝ → Prop),
    (∀ i ∈ s, A i ∈ jointFilter (freeFilter V) (freeFilter U)) →
    (∀ᶠ h in freeFilter V, ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in freeFilter U, P h n r) →
    ∃ h ≥ m, ∃ r : ℝ, 0 < r ∧
      ∀ᶠ n in freeFilter U, P h n r ∧ ∀ i ∈ s, (h, n) ∈ A i := by
  intro I V U m s A P hA hr
  let _ := freeFilter_neBot V
  have hrows : ∀ᶠ h in freeFilter V, ∀ i ∈ s, ∀ᶠ n in freeFilter U, (h, n) ∈ A i :=
    (eventually_all_finset s).mpr fun i hi => eventually_curry_iff.mp (hA i hi)
  obtain ⟨h, hhm, hrow, r, hrpos, hPr⟩ :=
    ((eventually_free_ge V m).and (hrows.and hr)).exists
  exact ⟨h, hhm, r, hrpos, hPr.and ((eventually_all_finset s).mpr hrow)⟩

end YeChenExp
