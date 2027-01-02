import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_13
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CylinderWeight
import Mathlib.Analysis.SpecificLimits.Basic

namespace PC2D1.FND05.D02_13
open BinaryTrees WordWeight PrefixMachine Enumeration CylinderWeight FND04 PairData
open SequenceTrees (Cantor)
open scoped ENNReal
noncomputable section
open Classical

private abbrev Stage := ℕ × ℕ × ℕ
private def seen (u : BitWord) (a : Stage) : Prop :=
  pairT a.2.1 (code u) ∈ WStage a.1 a.2.2

private def words (a : Stage) : List BitWord :=
  ((List.range (a.2.2 + 1)).filterMap (Encodable.decode₂ BitWord)).filter
    (fun u => decide (seen u a))

private lemma mem_words (u : BitWord) (a : Stage) :
    u ∈ words a ↔ Encodable.encode u ≤ a.2.2 ∧ seen u a := by
  simp only [words, List.mem_filter, List.mem_filterMap, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k,hk,h⟩,hu⟩
    exact ⟨by rw [Encodable.decode₂_eq_some.mp h]; omega,hu⟩
  · exact fun h => ⟨⟨_,Nat.lt_succ_of_le h.1,Encodable.decode₂_eq_some.mpr rfl⟩,h.2⟩

private lemma prCode : Primrec code :=
  StringCodes.code_pr.comp (Primrec.list_map .id ((Primrec.dom_finite Bool.toNat).comp Primrec.snd).to₂)

private lemma prWords : Primrec words := by
  have hs : PrimrecRel seen :=
    EnumConversions.stagesProof.1.comp (.pair (.comp .fst .snd)
      (.pair (.comp .snd (.comp .snd .snd))
        (Pair.pairT_pr.comp (.comp .fst (.comp .snd .snd)) (prCode.comp .fst))))
  exact hs.listFilter.comp (Primrec.listFilterMap
    (Primrec.list_range.comp (Primrec.succ.comp (.comp .snd .snd)))
    (Primrec.decode₂.comp Primrec.snd).to₂) .id

private def Good (a : Stage) : Prop :=
  openWeight (⋃ u ∈ words a, cylinder u) ≤ lengthWeight a.2.1

private lemma budget (k d n : ℕ) :
    k * 2 ^ n ≤ 2 ^ d ↔ (k : ℝ≥0∞) * lengthWeight d ≤ lengthWeight n := by
  unfold lengthWeight
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow, ← div_eq_mul_inv]
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  norm_cast

private lemma prGood : PrimrecPred Good := by
  have pow : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have d := effective.1.comp prWords
  apply (Primrec.nat_le.comp (Primrec.nat_mul.comp (.comp .fst d)
    (pow.comp (.const 2) (.comp .fst .snd))) (pow.comp (.const 2) (.comp .snd d))).of_eq
  intro a
  unfold Good
  rw [effective.2.2]
  exact budget _ _ _

private abbrev Ticket := Stage × BitWord
private def shift (a : Stage) : Stage := (a.1, a.2.1 + a.1 + 1, a.2.2)
private def valid (t : Ticket) : Prop :=
  Good (shift t.1) ∧ t.2 ∈ words (shift t.1)

private lemma prValid : PrimrecPred valid := by
  have p : Primrec shift := .pair .fst (.pair
    (Primrec.succ.comp (Primrec.nat_add.comp (.comp .fst .snd) .fst)) (.comp .snd .snd))
  refine (prGood.comp (p.comp .fst)).and ?_
  have eq : PrimrecRel (fun x y : BitWord => x = y) := Primrec.eq
  apply (eq.exists_mem_list.comp (prWords.comp (p.comp .fst)) .snd).of_eq
  intro t
  simp

private def ticket (s : ℕ) : Ticket := (Encodable.decode s).getD default
private def stream : RequestStream := fun s =>
  if valid (ticket s) then some ((ticket s).1.2.1, (ticket s).2) else none

private lemma computableStream : ComputableRequests stream := by
  have t : Primrec ticket := Primrec.option_getD_default.comp Primrec.decode
  apply Primrec.to_comp
  apply (Primrec.ite (prValid.comp t) (Primrec.succ.comp (Pair.pairT_pr.comp
    (.comp .fst (.comp .snd (.comp .fst t))) (prCode.comp (.comp .snd t)))) (.const 0)).of_eq
  intro s
  simp only [requestOutput, stream]
  split <;> rfl

private abbrev Released (e n : ℕ) :=
  {p : ℕ × BitWord // Good (e,n,p.1) ∧ p.2 ∈ words (e,n,p.1)}

private def trimmed (e n : ℕ) : Set Cantor :=
  ⋃ p : Released e n, cylinder p.val.2

private lemma trimmed_le (e n : ℕ) : openWeight (trimmed e n) ≤ lengthWeight n := by
  unfold trimmed
  rw [presentation (Released e n) (fun p => p.val.2)]
  refine iSup_le fun F => ?_
  rcases F.eq_empty_or_nonempty with h|h
  · subst F
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    refine (openWeight_mono (Set.empty_subset (cylinder (List.replicate n false)))).trans ?_
    simp [single, wordWeight]
  obtain ⟨p,_,hp⟩ := F.exists_max_image (fun p => p.val.1) h
  refine le_trans (openWeight_mono ?_) (show openWeight _ ≤ lengthWeight n from p.property.1)
  refine Set.iUnion₂_subset fun q hq => Set.subset_biUnion_of_mem ?_
  obtain ⟨hl,hs⟩ := (mem_words _ _).mp q.property.2
  exact (mem_words _ _).mpr ⟨hl.trans (hp q hq),
    (EnumConversions.stagesProof.2 e).2.1 (hp q hq) hs⟩

private lemma row_eq (n : ℕ) :
    row stream n = ⋃ e, trimmed e (n + e + 1) := by
  ext x
  constructor
  · rintro ⟨s,u,h,hx⟩
    unfold stream at h
    split at h
    · next hv =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact Set.mem_iUnion.mpr ⟨(ticket s).1.1, Set.mem_iUnion.mpr
        ⟨⟨((ticket s).1.2.2, (ticket s).2),hv⟩,hx⟩⟩
    · contradiction
  · intro hx
    obtain ⟨e,he⟩ := Set.mem_iUnion.mp hx
    obtain ⟨⟨⟨s,u⟩,h⟩,hu⟩ := Set.mem_iUnion.mp he
    let t : Ticket := ((e,n,s),u)
    have ht : ticket (Encodable.encode t) = t := by simp [ticket]
    refine ⟨Encodable.encode t,u,?_,hu⟩
    rw [stream, ht, ite_eq_left (show valid t from h)]

private lemma isTest : MartinLofTest (row stream) := by
  refine ⟨⟨stream,computableStream,rfl⟩,fun n => ?_⟩
  rw [row_eq]
  refine (subadditive ℕ (fun e => trimmed e (n+e+1)) (fun e => isOpen_iUnion fun p : Released e (n+e+1) =>
    cylinder_basis.isOpen ⟨p.val.2,rfl⟩)).trans ?_
  refine (ENNReal.tsum_le_tsum (fun e => trimmed_le e (n+e+1))).trans ?_
  simp_rw [show ∀ e : ℕ, n + e + 1 = n + 1 + e by intro e; omega, lengthWeight, pow_add]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, pow_one, mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]

private lemma contains {r : RequestStream} {e : ℕ}
    (he : W e = entries (requestOutput r)) (n : ℕ)
    (hb : openWeight (row r n) ≤ lengthWeight n) :
    row r n ⊆ trimmed e n := by
  obtain ⟨_,mono,allStages⟩ := EnumConversions.stagesProof.2 e
  have good : ∀ s, Good (e,n,s) := by
    intro s
    apply le_trans _ hb
    apply openWeight_mono
    refine Set.iUnion₂_subset fun u hu => ?_
    have hw : pairT n (code u) ∈ entries (requestOutput r) := by
      rw [← he, ← allStages]
      exact Set.mem_iUnion.mpr ⟨s, ((mem_words _ _).mp hu).2⟩
    obtain ⟨k,hk⟩ := hw
    unfold requestOutput at hk
    cases h : r k with
    | none => simp [h] at hk
    | some p =>
      simp only [h, Option.elim_some, Nat.add_right_cancel_iff] at hk
      have h₁ := congrArg fstT hk
      have h₂ := congrArg sndT hk
      rw [(Pair.projections _ _).1, (Pair.projections _ _).1] at h₁
      rw [(Pair.projections _ _).2, (Pair.projections _ _).2] at h₂
      exact fun _ hx => ⟨k,u,h.trans (congrArg some (Prod.ext h₁ (code_injective h₂))),hx⟩
  rintro x ⟨k,u,hk,hx⟩
  have hw : pairT n (code u) ∈ ⋃ s, WStage e s := by
    rw [allStages,he]
    exact ⟨k,by simp [requestOutput,hk]⟩
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hw
  let t := max s (Encodable.encode u)
  have hu : u ∈ words (e,n,t) :=
    (mem_words _ _).mpr ⟨le_max_right _ _,mono (le_max_left _ _) hs⟩
  exact Set.mem_iUnion.mpr ⟨⟨(t,u),good t,hu⟩,hx⟩

theorem universalTest : ∃ G : ℕ → Set Cantor, MartinLofTest G ∧
    ∀ x, Captures G x ↔ ∃ V, MartinLofTest V ∧ Captures V x := by
  refine ⟨row stream,isTest,fun x => ⟨fun hx => ⟨_,isTest,hx⟩,?_⟩⟩
  rintro ⟨_,⟨⟨r,hr,rfl⟩,hb⟩,hx⟩
  obtain ⟨e,he⟩ := (C02_01.presentations (entries (requestOutput r))).2.2.1.mpr
    ⟨requestOutput r,hr,rfl⟩
  intro n
  rw [row_eq]
  exact Set.mem_iUnion.mpr ⟨e,contains he _ (hb _) (hx _)⟩

end
end PC2D1.FND05.D02_13
