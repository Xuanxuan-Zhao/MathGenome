import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.AnchorCover
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.TriangleCompletion
import Mathlib.Algebra.Order.Chebyshev

namespace LocalUniformity.AnchorCover

open SpRelationSpec Finset
open scoped BigOperators

universe u v w

noncomputable section

/-- Select largest remaining clusters, removing their strong neighbours at each step. -/
private theorem greedy {α : Type*} [DecidableEq α]
    (strong : Finset α → Finset α → Prop) (hSym : ∀ ⦃F G⦄, strong F G → strong G F)
    (S : Finset (Finset α)) :
    ∃ B ⊆ S, (∀ F ∈ B, ∀ G ∈ B, F ≠ G → ¬ strong F G) ∧
      ∀ F ∈ S, ∃ G ∈ B, F.card ≤ G.card ∧ (F = G ∨ strong F G) := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨G, hG, hmax⟩ := S.exists_max_image card hS
    let S' := S.filter fun F => F ≠ G ∧ ¬ strong F G
    have hss : S' ⊆ S := filter_subset ..
    have hlt : S'.card < S.card := by
      apply card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hss, fun h => by
        have : G ∈ S' := h ▸ hG
        simp [S'] at this⟩
    obtain ⟨B, hB, hw, hc⟩ := greedy strong hSym S'
    refine ⟨insert G B, insert_subset hG (hB.trans hss), ?_, ?_⟩
    · intro F hF E hE hne
      rcases mem_insert.mp hF with rfl | hFB
      · have hE' : E ∈ B := (mem_insert.mp hE).resolve_left hne.symm
        exact fun h => (mem_filter.mp (hB hE')).2.2 (hSym h)
      · rcases mem_insert.mp hE with rfl | hE
        · exact (mem_filter.mp (hB hFB)).2.2
        · exact hw F hFB E hE hne
    · intro F hF
      by_cases hF' : F ∈ S'
      · obtain ⟨E, hE, h₁, h₂⟩ := hc F hF'
        exact ⟨E, mem_insert_of_mem hE, h₁, h₂⟩
      · refine ⟨G, mem_insert_self .., hmax F hF, ?_⟩
        by_cases hh : F = G
        · exact Or.inl hh
        · exact Or.inr (by by_contra hno; exact hF' (mem_filter.mpr ⟨hF, hh, hno⟩))
  · rw [not_nonempty_iff_eq_empty.mp hS]
    exact ⟨∅, by simp, by simp, by simp⟩
termination_by S.card

private theorem sum_card_fibers {α : Type*} [DecidableEq α]
    (S : Finset α) (P : Finset ℕ) (p : α → ℕ) (hp : ∀ a ∈ S, p a ∈ P) :
    (S.card : ℝ) = ∑ q ∈ P, ((S.filter fun a => p a = q).card : ℝ) := by
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise hp : _)

private theorem window_count {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {F : FilteredLieGroup N k} {V : Type w} [Fintype V]
    (W : WindowFamily F V) (T z R : ℝ) (hT : 0 < T) (hR : 0 ≤ R)
    (P : Finset ℕ) (hP : ∀ p ∈ P, GridDSpec.PrimeInBand T p) :
    letI := Classical.decEq (V × ℕ)
    let U : Finset (V × ℕ) := univ ×ˢ P
    (((U.filter fun a => |(a.2 : ℝ) * position W a.1 - z| ≤ R * T).card : ℕ) : ℝ)
      ≤ (2 * R + 2) * (P.card : ℝ) := by
  classical
  dsimp only
  let U : Finset (V × ℕ) := univ ×ˢ P
  let S := U.filter fun a => |(a.2 : ℝ) * position W a.1 - z| ≤ R * T
  change (S.card : ℝ) ≤ _
  rw [sum_card_fibers S P Prod.snd (fun a ha => (mem_product.mp (mem_filter.mp ha).1).2)]
  calc
    _ ≤ ∑ _q ∈ P, (2 * R + 2) := by
      apply sum_le_sum
      intro q hq
      let l := (z - R * T) / (q : ℝ)
      let r := (z + R * T) / (q : ℝ)
      let f : V × ℕ → ℤ := fun a => ⌊position W a.1⌋
      have hq0 : 0 < (q : ℝ) := hT.trans_le (hP q hq).2.1
      have hmem : ∀ a ∈ S.filter (fun a => a.2 = q), f a ∈ Icc ⌊l⌋ ⌊r⌋ := by
        intro a ha
        obtain ⟨ha, hap⟩ := mem_filter.mp ha
        have h := abs_le.mp (mem_filter.mp ha).2
        rw [hap] at h
        exact mem_Icc.mpr
          ⟨Int.floor_mono ((div_le_iff₀ hq0).2 (by linarith)),
           Int.floor_mono ((le_div_iff₀ hq0).2 (by linarith))⟩
      have hinj : Set.InjOn f ↑(S.filter fun a => a.2 = q) := by
        intro a ha e he h
        apply Prod.ext
        · by_contra hne
          have hs := W.separated a.1 e.1 hne
          change 1 ≤ |position W a.1 - position W e.1| at hs
          have ha₀ := Int.floor_le (position W a.1)
          have ha₁ := Int.lt_floor_add_one (position W a.1)
          change ⌊position W a.1⌋ = ⌊position W e.1⌋ at h
          rw [h] at ha₀ ha₁
          exact (not_lt_of_ge hs) (abs_sub_lt_iff.mpr
            ⟨by linarith [Int.floor_le (position W e.1)],
             by linarith [Int.lt_floor_add_one (position W e.1)]⟩)
        · exact (mem_filter.mp ha).2.trans (mem_filter.mp he).2.symm
      have hc := card_le_card_of_injOn f hmem hinj
      have hlr : l ≤ r := div_le_div_of_nonneg_right
        (by linarith [mul_nonneg hR hT.le]) hq0.le
      have hz : 0 ≤ ⌊r⌋ + 1 - ⌊l⌋ := by have := Int.floor_mono hlr; omega
      rw [Int.card_Icc] at hc
      have hc' : (((S.filter fun a => a.2 = q).card : ℕ) : ℝ) ≤
          ((⌊r⌋ + 1 - ⌊l⌋ : ℤ) : ℝ) := by
        exact_mod_cast (Int.le_toNat hz).mp hc
      have hdiff : r - l ≤ 2 * R := by
        dsimp [l, r]
        rw [← sub_div]
        apply (div_le_iff₀ hq0).2
        nlinarith [mul_le_mul_of_nonneg_left (hP q hq).2.1 (show 0 ≤ 2 * R by positivity)]
      push_cast at hc'
      linarith [Int.floor_le r, Int.lt_floor_add_one l]
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- The two finite incidence identities underlying Cauchy–Schwarz. -/
private theorem incidence {α : Type*} [DecidableEq α] (B : Finset (Finset α))
    (U : Finset α) (hB : ∀ F ∈ B, F ⊆ U) :
    let m : α → ℝ := fun a => ∑ F ∈ B, if a ∈ F then 1 else 0
    (∑ a ∈ U, m a) = ∑ F ∈ B, (F.card : ℝ) ∧
    (∑ a ∈ U, m a ^ 2) = ∑ F ∈ B, ∑ G ∈ B, ((F ∩ G).card : ℝ) := by
  dsimp only
  have eval (F : Finset α) (hF : F ⊆ U) :
      (∑ a ∈ U, if a ∈ F then (1 : ℝ) else 0) = F.card := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hF]
    simp
  constructor
  · rw [sum_comm]
    exact sum_congr rfl fun F hF => eval F (hB F hF)
  · simp_rw [pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun F hF => ?_
    rw [sum_comm]
    refine sum_congr rfl fun G _ => ?_
    convert eval (F ∩ G) (inter_subset_left.trans (hB F hF)) using 1
    exact sum_congr rfl fun a _ => by
      by_cases h₁ : a ∈ F <;> by_cases h₂ : a ∈ G <;> simp [h₁, h₂]

/-- Cauchy–Schwarz bounds the total membership of weakly intersecting bases in one window. -/
private theorem local_count {α : Type*} [DecidableEq α]
    (B : Finset (Finset α)) (U : Finset α) (s L : ℝ)
    (hs : 0 < s) (hL : 0 ≤ L)
    (hB : ∀ F ∈ B, F ⊆ U ∧ s ≤ (F.card : ℝ))
    (hw : ∀ F ∈ B, ∀ G ∈ B, F ≠ G → ((F ∩ G).card : ℝ) ≤ L)
    (hsmall : 2 * (U.card : ℝ) * L ≤ s ^ 2) :
    (B.card : ℝ) * s ≤ 2 * (U.card : ℝ) := by
  classical
  let S : ℝ := ∑ F ∈ B, (F.card : ℝ)
  have hlow : (B.card : ℝ) * s ≤ S := by
    simpa [S] using (sum_le_sum fun F hF => (hB F hF).2 :
      (∑ _F ∈ B, s) ≤ ∑ F ∈ B, (F.card : ℝ))
  refine hlow.trans ?_
  let m : α → ℝ := fun a => ∑ F ∈ B, if a ∈ F then 1 else 0
  have ⟨hi, hii⟩ := incidence B U fun F hF => (hB F hF).1
  change (∑ a ∈ U, m a) = S at hi
  change (∑ a ∈ U, m a ^ 2) = _ at hii
  have hsq := sq_sum_le_card_mul_sum_sq (s := U) (f := m)
  rw [hi, hii] at hsq
  have hupper : (∑ F ∈ B, ∑ G ∈ B, ((F ∩ G).card : ℝ)) ≤
      S + (B.card : ℝ) ^ 2 * L := by
    calc
      _ ≤ ∑ F ∈ B, ((F.card : ℝ) + (B.card : ℝ) * L) := by
        apply sum_le_sum
        intro F hF
        rw [← sum_erase_add _ _ hF]
        have hb : (∑ G ∈ B.erase F, ((F ∩ G).card : ℝ)) ≤ (B.card : ℝ) * L := by
          calc
            _ ≤ ∑ _G ∈ B.erase F, L :=
              sum_le_sum fun G hG => hw F hF G (mem_of_mem_erase hG) (ne_of_mem_erase hG).symm
            _ ≤ _ := by
              simp only [sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset F B)) hL
        simpa [inter_self, add_comm] using add_le_add_right hb (F.card : ℝ)
      _ = _ := by simp only [S, sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  have hmain := hsq.trans (mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg _))
  have h₁ := mul_le_mul_of_nonneg_left hsmall (sq_nonneg (B.card : ℝ))
  have h₂ : ((B.card : ℝ) * s) ^ 2 ≤ S ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlow 2
  by_contra! hbad
  have hSp : 0 < S := lt_of_le_of_lt (by positivity) hbad
  have h₃ := mul_pos hSp (sub_pos.mpr hbad)
  nlinarith only [hmain, h₁, h₂, h₃]


/-- The portions belonging to a single base are disjoint and retain at least half
of the membership of each base. -/
private theorem base_membership {α : Type*} [DecidableEq α]
    (U : Finset α) (B : Finset (Finset α)) (near : Finset α → Finset (Finset α))
    (s M L : ℝ)
    (hB : ∀ F ∈ B, F ⊆ U ∧ s ≤ (F.card : ℝ))
    (hn : ∀ F ∈ B, ((near F).card : ℝ) ≤ M)
    (hinter : ∀ F ∈ B, ∀ G ∈ near F, ((F ∩ G).card : ℝ) ≤ L)
    (hmeet : ∀ F ∈ B, ∀ G ∈ B, F ≠ G → (F ∩ G).Nonempty → G ∈ near F)
    (hL : 0 ≤ L) (hsmall : 2 * M * L ≤ s) :
    (∑ F ∈ B, (F.card : ℝ)) ≤ 2 * (U.card : ℝ) := by
  let lost := fun F => (near F).biUnion fun G => F ∩ G
  let core := fun F => F \ lost F
  have hlost (F) : lost F ⊆ F := by
    intro a ha
    obtain ⟨G, _, h⟩ := mem_biUnion.mp ha
    exact (mem_inter.mp h).1
  have hcore : (B : Set (Finset α)).PairwiseDisjoint core := by
    intro F hF G hG hne
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨ha, hna⟩ := mem_sdiff.mp ha
    have hb := (mem_sdiff.mp hb).1
    have hab := mem_inter.mpr ⟨ha, hb⟩
    exact hna (mem_biUnion.mpr ⟨G, hmeet F hF G hG hne ⟨a, hab⟩, hab⟩)
  have hsub : B.biUnion core ⊆ U := by
    intro a ha
    obtain ⟨F, hF, h⟩ := mem_biUnion.mp ha
    exact (hB F hF).1 (mem_sdiff.mp h).1
  have hcard := card_le_card hsub
  rw [card_biUnion hcore] at hcard
  have hterm (F) (hF : F ∈ B) : (F.card : ℝ) ≤ 2 * ((core F).card : ℝ) := by
    have hl : ((lost F).card : ℝ) ≤ M * L := calc
      _ ≤ ∑ G ∈ near F, ((F ∩ G).card : ℝ) := by
        exact_mod_cast (card_biUnion_le : (lost F).card ≤ ∑ G ∈ near F, (F ∩ G).card)
      _ ≤ ∑ _G ∈ near F, L := sum_le_sum (hinter F hF)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (hn F hF) hL
    have he := card_sdiff_add_card_eq_card (hlost F)
    change (core F).card + (lost F).card = F.card at he
    have he' : ((core F).card : ℝ) + ((lost F).card : ℝ) = (F.card : ℝ) := by
      exact_mod_cast he
    linarith [(hB F hF).2]
  calc
    _ ≤ ∑ F ∈ B, 2 * ((core F).card : ℝ) := sum_le_sum hterm
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)

private theorem image_card_sum {α β : Type*} [DecidableEq β] (B : Finset α)
    (g : α → β) (f : β → ℕ) :
    (∑ G ∈ B.image g, f G) ≤ ∑ F ∈ B, f (g F) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [image_insert, sum_insert ha]
    by_cases hh : g a ∈ B.image g
    · rw [insert_eq_of_mem hh]
      exact ih.trans (Nat.le_add_left ..)
    · rw [sum_insert hh]
      exact Nat.add_le_add_left ih _

private theorem assigned_cover {α : Type*} [DecidableEq α]
    (U : Finset α) (S B : Finset (Finset α)) (E : Finset α → Finset α)
    (hS : ∀ F ∈ S, F ⊆ U) (hbase : ∀ F ∈ B, F ⊆ E F)
    (hcover : ∀ F ∈ S, ∃ G ∈ B, F.card ≤ G.card ∧ F ⊆ E G)
    (hcount : (∑ F ∈ B, (F.card : ℝ)) ≤ 2 * (U.card : ℝ)) :
    ∃ C : Finset (Finset α), (∀ K ∈ C, ∃ G ∈ B, K ⊆ E G) ∧
      (∑ K ∈ C, K.card) ≤ 3 * U.card ∧
      ∀ F ∈ S, ∀ a ∈ F, ∃ K ∈ C, a ∈ K ∧ F.card ≤ K.card := by
  classical
  let A := S.biUnion id
  have hA : A ⊆ U := by
    intro a ha
    obtain ⟨F, hF, ha⟩ := mem_biUnion.mp ha
    exact hS F hF ha
  have pick (a : α) (ha : a ∈ A) : ∃ G ∈ B, a ∈ E G ∧
      ∀ F ∈ S, a ∈ F → F.card ≤ G.card := by
    have hnon : (S.filter fun F => a ∈ F).Nonempty := by
      obtain ⟨F, hF, ha⟩ := mem_biUnion.mp ha
      exact ⟨F, mem_filter.mpr ⟨hF, ha⟩⟩
    obtain ⟨F, hF, hmax⟩ := exists_max_image _ card hnon
    obtain ⟨G, hG, hsize, hsub⟩ := hcover F (mem_filter.mp hF).1
    exact ⟨G, hG, hsub (mem_filter.mp hF).2,
      fun I hI hb => (hmax I (mem_filter.mpr ⟨hI, hb⟩)).trans hsize⟩
  let f := fun a => if h : a ∈ A then (pick a h).choose else ∅
  have hf (a) (ha : a ∈ A) : f a ∈ B ∧ a ∈ E (f a) ∧
      ∀ F ∈ S, a ∈ F → F.card ≤ (f a).card := by
    simpa [f, ha] using (pick a ha).choose_spec
  let C := fun G => G ∪ A.filter (fun a => f a = G)
  refine ⟨B.image C, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨G, hG, rfl⟩ := mem_image.mp hK
    refine ⟨G, hG, union_subset (hbase G hG) ?_⟩
    intro a ha
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    exact he ▸ (hf a ha).2.1
  · have hcount' : (∑ F ∈ B, F.card) ≤ 2 * U.card := by exact_mod_cast hcount
    calc
      _ ≤ ∑ G ∈ B, (C G).card := image_card_sum B C card
      _ ≤ ∑ G ∈ B, (G.card + (A.filter fun a => f a = G).card) :=
        sum_le_sum fun G _ => card_union_le ..
      _ ≤ _ := by
        rw [sum_add_distrib, ← card_eq_sum_card_fiberwise (fun a ha => (hf a ha).1)]
        have := card_le_card hA
        omega
  · intro F hF a ha
    have ha' : a ∈ A := mem_biUnion.mpr ⟨F, hF, ha⟩
    obtain ⟨hG, _, hsize⟩ := hf a ha'
    exact ⟨C (f a), mem_image_of_mem C hG,
      mem_union_right _ (mem_filter.mpr ⟨ha', rfl⟩),
      (hsize F hF ha).trans (card_le_card subset_union_left)⟩


private theorem biUnion_card_bound {α β : Type*} [DecidableEq α]
    (B : Finset β) (f : β → Finset α) (M : ℝ) (h : ∀ b ∈ B, ((f b).card : ℝ) ≤ M) :
    ((B.biUnion f).card : ℝ) ≤ (B.card : ℝ) * M := calc
  _ ≤ ∑ b ∈ B, ((f b).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := B) (t := f))
  _ ≤ ∑ _b ∈ B, M := sum_le_sum h
  _ = _ := by simp

private theorem subcluster {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {F : FilteredLieGroup N k} {V : Type w} {W : WindowFamily F V}
    {b : Module.Basis (Fin d) ℝ N.Algebra} {Λ : Subgroup N.G} {T D D' : ℝ}
    {A B : Finset (V × ℕ)} (h : IsCluster W b Λ T D B) (hsub : A ⊆ B) (hDD : D ≤ D') :
    IsCluster W b Λ T D' A :=
  ⟨h.1.trans hDD, fun a ha c hc => Diam.relatedMono W b Λ T D D' a c hDD
    (h.2 a (hsub ha) c (hsub hc))⟩

private theorem position_gap {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {F : FilteredLieGroup N k} {V : Type w} {W : WindowFamily F V}
    {b : Module.Basis (Fin d) ℝ N.Algebra} {Λ : Subgroup N.G} {T D : ℝ}
    {a c : V × ℕ} (h : Related W b Λ T D a c) :
    |(a.2 : ℝ) * position W a.1 - (c.2 : ℝ) * position W c.1| ≤ D * T := by
  obtain ⟨_, _, _, _, h, _⟩ := h
  exact h

set_option maxHeartbeats 1500000 in
theorem cover : AnchorCoverSpec.anchorCoverStatement.{u,v,w} := by
  classical
  intro k d
  obtain ⟨Ctri, t, ht, htri⟩ := TriangleCompletion.complete.{u,v,w} k d
  let e := (2 * t + 1) * Ctri
  let A := e + 4 * t + 5
  refine ⟨A, 3 * t, A, by omega, ?_⟩
  intro C hAC N X V inst W Λ b H D T ζ P hmodel hD hT hζ hζ₁ hP hlength hdensity
  let K := H ^ t
  let D₁ := K * D
  let R := K * D₁
  let J := H * D
  let τ := J ^ e
  let Q := 4 * R + 2
  let L := (R + 2) * τ
  let s := ζ * (P.card : ℝ)
  let M := 2 * Q / ζ
  have hH := hmodel.1
  have hJ : 4 ≤ J := by dsimp [J]; nlinarith [mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hD)]
  have hK : 1 ≤ K := one_le_pow₀ (by linarith)
  have hD₁ : D ≤ D₁ := le_mul_of_one_le_left (by linarith) hK
  have hR : D₁ ≤ R := le_mul_of_one_le_left (by linarith) hK
  have hR₂ : 2 ≤ R := hD.trans (hD₁.trans hR)
  have hRD : D ≤ R := hD₁.trans hR
  have hHj : H ≤ J := le_mul_of_one_le_right (by linarith) (by linarith)
  have hHR : H * R ≤ J ^ (2 * t + 1) := calc
    H * R = H ^ (2 * t) * J := by dsimp [R, D₁, K, J]; rw [pow_mul, pow_two]; ring
    _ ≤ J ^ (2 * t) * J := by gcongr
    _ = _ := by rw [pow_succ]
  have hτ (r : ℝ) (hr : 2 ≤ r) (hr' : r ≤ R) : (H * r) ^ Ctri ≤ τ := calc
    _ ≤ (H * R) ^ Ctri := by gcongr
    _ ≤ _ := by
      dsimp only [τ, e]
      rw [pow_mul]
      gcongr
  have hτC : τ ≤ J ^ C := by
    apply pow_le_pow_right₀ (by linarith)
    omega
  have hRp : R ≤ J ^ (2 * t + 1) :=
    (le_mul_of_one_le_left (by linarith) (by linarith : 1 ≤ H)).trans hHR
  have hτ₀ : 0 < τ := pow_pos (by linarith) _
  have hQ : 0 ≤ Q := by dsimp [Q]; linarith
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM : 0 ≤ M := by positivity
  have hbudget : 4 * Q * L ≤ J ^ A := calc
    _ ≤ 40 * R ^ 2 * τ := by
      have hq : Q ≤ 5 * R := by dsimp [Q]; linarith
      have hl : L ≤ 2 * R * τ := by
        apply mul_le_mul_of_nonneg_right _ hτ₀.le
        linarith
      calc
        _ ≤ 4 * (5 * R) * (2 * R * τ) := by gcongr
        _ = _ := by ring
    _ ≤ J ^ 3 * (J ^ (2 * t + 1)) ^ 2 * τ := by
      have h40 : (40 : ℝ) ≤ J ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hJ 3
        norm_num at this
        linarith
      gcongr
    _ = _ := by
      dsimp only [A, τ]
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
  have hsmall : 4 * Q * L ≤ ζ ^ 2 * (P.card : ℝ) :=
    hbudget.trans ((pow_le_pow_right₀ (by linarith) hAC).trans hdensity)
  have hP₀ : 0 < (P.card : ℝ) := by
    by_contra! hp
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ζ) hp
    have := pow_pos (show 0 < J by linarith) C
    linarith
  have hs : 0 < s := mul_pos hζ hP₀
  have hsmall' : 2 * M * L ≤ s := by
    dsimp [M, s]
    calc
      2 * (2 * Q / ζ) * L = (4 * Q * L) / ζ := by ring
      _ ≤ ζ * (P.card : ℝ) := (div_le_iff₀ hζ).2 (by nlinarith only [hsmall])
  let U : Finset (V × ℕ) := univ ×ˢ P
  let S := U.powerset.filter fun F => IsCluster W b Λ T D F ∧ s ≤ (F.card : ℝ)
  let labels := fun (F G : Finset (V × ℕ)) => (F ∩ G).image Prod.snd
  let strong := fun F G => τ < ((labels F G).card : ℝ)
  have hSym : ∀ ⦃F G⦄, strong F G → strong G F := by
    intro F G h
    simpa [strong, labels, inter_comm] using h
  have hS (F) (hF : F ∈ S) : F ⊆ U ∧ IsCluster W b Λ T D F ∧ s ≤ (F.card : ℝ) :=
    ⟨mem_powerset.mp (mem_filter.mp hF).1, (mem_filter.mp hF).2⟩
  -- Use the same threshold at each of the three input diameters.
  have join {r : ℝ} (hr : 2 ≤ r) (hr' : r ≤ R) {F G : Finset (V × ℕ)}
      (hstrong : strong F G) (a z : V × ℕ)
      (hleft : ∀ x ∈ F ∩ G, Related W b Λ T r a x)
      (hright : ∀ x ∈ F ∩ G, Related W b Λ T r x z) :
      Related W b Λ T (K * r) a z := by
    apply htri Ctri le_rfl X W Λ b H r T a z (labels F G) hmodel hr hT
    · exact (hτ r hr hr').trans_lt hstrong
    · exact (mul_le_mul_of_nonneg_right ((hτ r hr hr').trans hτC)
        (by positivity)).trans hlength
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      exact ⟨x.1, by simpa using hleft x hx, by simpa using hright x hx⟩
  have weak_bound {F G : Finset (V × ℕ)}
      (hF : IsCluster W b Λ T R F) (hw : ¬ strong F G) :
      ((F ∩ G).card : ℝ) ≤ L := by
    rw [sum_card_fibers (F ∩ G) (labels F G) Prod.snd
      (fun a ha => mem_image_of_mem _ ha)]
    calc
      _ ≤ ∑ _p ∈ labels F G, (R + 2) := by
        apply sum_le_sum
        intro p _
        have hm := card_le_card (filter_subset_filter (fun a : V × ℕ => a.2 = p)
          (inter_subset_left : F ∩ G ⊆ F))
        have hm' : (((F ∩ G).filter fun a => a.2 = p).card : ℝ) ≤
            (labelMultiplicity F p : ℝ) := by exact_mod_cast hm
        exact hm'.trans (Diam.clusterMultiplicity W b Λ T R F hT hF p)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (le_of_not_gt hw) (by linarith)
  obtain ⟨B, hB, hweak, hgreedy⟩ := greedy strong hSym S
  let E := fun F => F ∪ (S.filter fun G => strong G F).biUnion id
  have hbase (F) : F ⊆ E F := subset_union_left
  have hEu (F) (hF : F ∈ B) : E F ⊆ U := by
    apply union_subset (hS F (hB hF)).1
    intro a ha
    obtain ⟨G, hG, ha⟩ := mem_biUnion.mp ha
    exact (hS G (mem_filter.mp hG).1).1 ha
  have hcover (F) (hF : F ∈ S) : ∃ G ∈ B, F.card ≤ G.card ∧ F ⊆ E G := by
    obtain ⟨G, hG, hs, h | h⟩ := hgreedy F hF
    · exact ⟨G, hG, hs, h ▸ hbase G⟩
    · exact ⟨G, hG, hs, fun a ha => mem_union_right _
        (mem_biUnion.mpr ⟨F, mem_filter.mpr ⟨hF, h⟩, ha⟩)⟩
  -- The first completion joins the enlargement to its base. The second joins
  -- two members of the enlargement through the base.
  have first (F) (hF : F ∈ B) (a) (ha : a ∈ E F) (c) (hc : c ∈ F) :
      Related W b Λ T D₁ a c := by
    obtain ha | ha := mem_union.mp ha
    · exact Diam.relatedMono W b Λ T D D₁ a c hD₁ ((hS F (hB hF)).2.1.2 a ha c hc)
    · obtain ⟨G, hG, ha⟩ := mem_biUnion.mp ha
      obtain ⟨hG, hstrong⟩ := mem_filter.mp hG
      exact join hD hRD hstrong a c
        (fun x hx => (hS G hG).2.1.2 a ha x (mem_inter.mp hx).1)
        (fun x hx => (hS F (hB hF)).2.1.2 x (mem_inter.mp hx).2 c hc)
  have hEc (F) (hF : F ∈ B) : IsCluster W b Λ T R (E F) := by
    refine ⟨hR₂, fun a ha c hc => ?_⟩
    obtain hc | hc := mem_union.mp hc
    · exact Diam.relatedMono W b Λ T D₁ R a c hR (first F hF a ha c hc)
    · obtain ⟨G, hG, hc⟩ := mem_biUnion.mp hc
      obtain ⟨hG, hstrong⟩ := mem_filter.mp hG
      exact join (hD.trans hD₁) hR hstrong a c
        (fun x hx => first F hF a ha x (mem_inter.mp hx).2)
        (fun x hx => Diam.relatedMono W b Λ T D D₁ x c hD₁
          ((hS G hG).2.1.2 x (mem_inter.mp hx).1 c hc))
  let near := fun F => B.filter fun G => F ≠ G ∧ (E F ∩ E G).Nonempty
  have near_mem {F G} (hG : G ∈ near F) :
      G ∈ B ∧ F ≠ G ∧ (E F ∩ E G).Nonempty := mem_filter.mp hG
  -- All bases whose enlargements meet this enlargement lie in one window
  -- centred at any member of the original base.
  have hnear (F) (hF : F ∈ B) : ((near F).card : ℝ) ≤ M := by
    have hFn : F.Nonempty := by
      rw [← card_pos]
      exact_mod_cast hs.trans_le (hS F (hB hF)).2.2
    obtain ⟨a, ha⟩ := hFn
    let pos := fun a : V × ℕ => (a.2 : ℝ) * position W a.1
    let U' := U.filter fun x => |pos x - pos a| ≤ (2 * R) * T
    have hU' : (U'.card : ℝ) ≤ Q * (P.card : ℝ) := by
      have h := window_count W T (pos a) (2 * R) hT (by positivity) P hP
      convert h using 1
      dsimp [Q]
      ring
    have hsub (G) (hG : G ∈ near F) : G ⊆ U' ∧ s ≤ (G.card : ℝ) := by
      obtain ⟨hGB, _, y, hy⟩ := near_mem hG
      refine ⟨fun x hx => mem_filter.mpr ⟨(hS G (hB hGB)).1 hx, ?_⟩,
        (hS G (hB hGB)).2.2⟩
      have h₁ := position_gap ((hEc G hGB).2 x (hbase G hx) y (mem_inter.mp hy).2)
      have h₂ := position_gap ((hEc F hF).2 y (mem_inter.mp hy).1 a (hbase F ha))
      change |pos x - pos y| ≤ R * T at h₁
      change |pos y - pos a| ≤ R * T at h₂
      have h := (abs_sub_le (pos x) (pos y) (pos a)).trans (add_le_add h₁ h₂)
      convert h using 1
      ring
    have hloc : 2 * (U'.card : ℝ) * L ≤ s ^ 2 := calc
      _ ≤ 2 * (Q * (P.card : ℝ)) * L := by gcongr
      _ ≤ _ := by
        have hhalf : 2 * Q * L ≤ ζ ^ 2 * (P.card : ℝ) := by
          nlinarith only [hsmall, mul_nonneg hQ hL]
        have h := mul_le_mul_of_nonneg_right hhalf hP₀.le
        dsimp [s]
        nlinarith only [h]
    have hweak' (G) (hG : G ∈ B) (I) (hI : I ∈ B) (hne : G ≠ I) :
        ((G ∩ I).card : ℝ) ≤ L :=
      weak_bound (subcluster (hS G (hB hG)).2.1 Subset.rfl hRD) (hweak G hG I hI hne)
    have h := local_count (near F) U' s L hs hL hsub
      (fun G hG I hI => hweak' G (near_mem hG).1 I (near_mem hI).1) hloc
    apply (le_div_iff₀ hζ).2
    have h' : ((near F).card : ℝ) * s ≤ 2 * (Q * (P.card : ℝ)) :=
      h.trans (by gcongr)
    apply (mul_le_mul_iff_of_pos_right hP₀).mp
    calc
      _ = ((near F).card : ℝ) * s := by dsimp [s]; ring
      _ ≤ _ := by linarith only [h']
  have hBc := base_membership U B near s M L
    (fun F hF => ⟨(hS F (hB hF)).1, (hS F (hB hF)).2.2⟩) hnear
    (fun F hF G hG => weak_bound
      (subcluster (hS F (hB hF)).2.1 Subset.rfl hRD)
      (hweak F hF G (near_mem hG).1 (near_mem hG).2.1))
    (fun F hF G hG hn hm => mem_filter.mpr ⟨hG, hn,
      hm.mono (inter_subset_inter (hbase F) (hbase G))⟩) hL hsmall'
  obtain ⟨cover, hcoverE, hcoverCount, hcoverEach⟩ :=
    assigned_cover U S B E (fun F hF => (hS F hF).1) (fun F _ => hbase F) hcover hBc
  let bad := fun F G => if strong (E F) (E G) then ∅ else E F ∩ E G
  let exc := B.biUnion fun F => (near F).biUnion (bad F)
  have hbad (F) (hF : F ∈ B) (G) (hG : G ∈ near F) : ((bad F G).card : ℝ) ≤ L := by
    by_cases h : strong (E F) (E G)
    · simpa [bad, h] using hL
    · simpa [bad, h] using weak_bound (hEc F hF) h
  have hexc : ((exc.card : ℝ)) ≤ (B.card : ℝ) * (M * L) := by
    apply biUnion_card_bound
    intro F hF
    exact (biUnion_card_bound (near F) (bad F) L (hbad F hF)).trans
      (mul_le_mul_of_nonneg_right (hnear F hF) hL)
  have hU : (U.card : ℝ) = (Fintype.card V : ℝ) * (P.card : ℝ) := by simp [U]
  have hBn : (B.card : ℝ) * ζ ≤ 2 * (Fintype.card V : ℝ) := by
    have h : (B.card : ℝ) * s ≤ ∑ F ∈ B, (F.card : ℝ) := by
      simpa using (sum_le_sum fun F hF => (hS F (hB hF)).2.2 :
        (∑ _F ∈ B, s) ≤ ∑ F ∈ B, (F.card : ℝ))
    apply (mul_le_mul_iff_of_pos_right hP₀).mp
    have h' := h.trans hBc
    rw [hU] at h'
    dsimp [s] at h'
    nlinarith only [h']
  have hexc' : (exc.card : ℝ) ≤ J ^ A * (Fintype.card V : ℝ) / ζ ^ 3 := calc
    _ ≤ (B.card : ℝ) * (M * L) := hexc
    _ ≤ (2 * (Fintype.card V : ℝ) / ζ) * (M * L) := by
      gcongr
      exact (le_div_iff₀ hζ).2 hBn
    _ = (4 * Q * L) * (Fintype.card V : ℝ) / ζ ^ 2 := by dsimp [M]; ring
    _ ≤ J ^ A * (Fintype.card V : ℝ) / ζ ^ 2 := by gcongr
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have h := mul_le_mul_of_nonneg_left hζ₁ (sq_nonneg ζ)
      simpa only [pow_succ, mul_one] using
        (show ζ ^ 2 * ζ ≤ ζ ^ 2 from by simpa using h)
  have hout : K * R = H ^ (3 * t) * D := by
    dsimp [K, R, D₁]
    rw [pow_mul, pow_succ, pow_two]
    ring
  have hRR : R ≤ K * R := le_mul_of_one_le_left (by linarith) hK
  refine ⟨cover, exc, ?_, ?_, hcoverEach, ?_, hexc', ?_⟩
  · intro G hG
    obtain ⟨F, hF, hsub⟩ := hcoverE G hG
    exact ⟨hsub.trans (hEu F hF), hout ▸ subcluster (hEc F hF) hsub hRR⟩
  · have hcount : ((∑ G ∈ cover, G.card : ℕ) : ℝ) ≤ 3 * (U.card : ℝ) := by
      exact_mod_cast hcoverCount
    rw [hU] at hcount
    have hnn : 0 ≤ J ^ A * (Fintype.card V : ℝ) / ζ ^ 3 := by positivity
    linarith only [hcount, hnn]
  · intro a ha
    obtain ⟨F, hF, ha⟩ := mem_biUnion.mp ha
    obtain ⟨G, _, ha⟩ := mem_biUnion.mp ha
    by_cases h : strong (E F) (E G)
    · simp [bad, h] at ha
    · exact hEu F hF (mem_inter.mp (by simpa [bad, h] using ha)).1
  · intro a _ hna
    rw [← hout]
    refine ⟨hR₂.trans hRR, ?_⟩
    intro x hx z hz
    obtain ⟨F, hF, hx⟩ := mem_biUnion.mp hx
    obtain ⟨G, hG, hz⟩ := mem_biUnion.mp hz
    obtain ⟨I, hI, _, hsubI⟩ := hcover F (mem_filter.mp hF).1
    obtain ⟨J', hJ', _, hsubJ⟩ := hcover G (mem_filter.mp hG).1
    have haI := hsubI (mem_filter.mp hF).2
    have haJ := hsubJ (mem_filter.mp hG).2
    by_cases h : I = J'
    · subst J'
      exact Diam.relatedMono W b Λ T R (K * R) x z hRR
        ((hEc I hI).2 x (hsubI hx) z (hsubJ hz))
    · have hin : J' ∈ near I := mem_filter.mpr ⟨hJ', h, a, mem_inter.mpr ⟨haI, haJ⟩⟩
      have hstr : strong (E I) (E J') := by
        by_contra hno
        exact hna (mem_biUnion.mpr ⟨I, hI, mem_biUnion.mpr ⟨J', hin,
          by simpa [bad, hno] using mem_inter.mpr ⟨haI, haJ⟩⟩⟩)
      exact join hR₂ le_rfl hstr x z
        (fun y hy => (hEc I hI).2 x (hsubI hx) y (mem_inter.mp hy).1)
        (fun y hy => (hEc J' hJ').2 y (mem_inter.mp hy).2 z (hsubJ hz))

end

end LocalUniformity.AnchorCover
