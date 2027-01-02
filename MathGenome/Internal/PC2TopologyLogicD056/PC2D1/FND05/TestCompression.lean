import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.TestCompression
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_13
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Kraft
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.TestCompression
open BinaryTrees WordWeight PrefixMachine Enumeration CylinderWeight FND04 PairData
open SequenceTrees (Cantor initial length_initial)
open scoped ENNReal
noncomputable section
open Classical
open private prCode from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_13
open private take_initial from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CylinderWeight

private def hit (e k : ℕ) (u : BitWord) (n : ℕ) : Prop :=
  2*k ≤ n ∧ ∃ m < n+1, pairT (2*k) (code (u.take m)) ∈ WStage e n

private def valid (e : ℕ) (p : Request) : Prop :=
  1 ≤ p.1 ∧ hit e p.1 p.2 p.2.length ∧ ¬ ∃ n < p.2.length, hit e p.1 p.2 n

private def ticket (i : ℕ) : Request := (Encodable.decode i).getD default
private def ok (e i : ℕ) : Prop := Encodable.encode (ticket i) = i ∧ valid e (ticket i)
private def emit (e : ℕ) : RequestStream := fun i =>
  if ok e i then some (ticket i) else none
private def shorten (p : Request) : Request := (p.2.length - p.1,p.2)
private def requests (e : ℕ) : RequestStream := fun i => (emit e i).map shorten

open Primrec in
private lemma valid_pr (e : ℕ) : PrimrecPred (valid e) := by
  have h : PrimrecRel (fun m : ℕ => fun a : ℕ × Request =>
      pairT (2*a.2.1) (code (a.2.2.take m)) ∈ WStage e a.1) :=
    EnumConversions.stagesProof.1.comp (.pair (.const e) (.pair (.comp .fst .snd)
      (Pair.pairT_pr.comp (nat_mul.comp (.const 2) (.comp .fst (.comp .snd .snd)))
        (prCode.comp (list_take.comp fst (.comp .snd (.comp .snd .snd)))))))
  have g : PrimrecRel (fun n : ℕ => fun p : Request => hit e p.1 p.2 n) := by
    apply PrimrecPred.and (nat_le.comp (nat_mul.comp (.const 2) (.comp .fst .snd)) fst)
    apply (h.exists_mem_list.comp (list_range.comp (Primrec.succ.comp fst)) Primrec.id).of_eq
    intro a
    simp
  have l : Primrec (fun p : Request => p.2.length) := list_length.comp snd
  refine (nat_le.comp (.const 1) fst).and ((g.comp l Primrec.id).and (.not ?_))
  apply (g.exists_mem_list.comp (list_range.comp l) Primrec.id).of_eq
  intro a
  simp

private lemma effectiveStreams (e : ℕ) :
    ComputableRequests (emit e) ∧ ComputableRequests (requests e) := by
  have t : Primrec ticket := Primrec.option_getD_default.comp Primrec.decode
  have h : PrimrecPred (ok e) :=
    (Primrec.eq.comp (Primrec.encode.comp t) .id).and ((valid_pr e).comp t)
  have w := prCode.comp (Primrec.snd.comp t)
  have k := Primrec.fst.comp t
  constructor
  · apply Primrec.to_comp
    apply (Primrec.ite h (Primrec.succ.comp (Pair.pairT_pr.comp k w)) (.const 0)).of_eq
    intro i
    simp only [requestOutput, emit]
    split <;> rfl
  · apply Primrec.to_comp
    apply (Primrec.ite h (Primrec.succ.comp (Pair.pairT_pr.comp
      (Primrec.nat_sub.comp (Primrec.list_length.comp (.comp .snd t)) k) w)) (.const 0)).of_eq
    intro i
    simp only [requestOutput, requests, emit]
    split <;> rfl

private lemma emitted (e i k : ℕ) (u : BitWord) :
    emit e i = some (k,u) ↔ valid e (k,u) ∧ Encodable.encode (k,u) = i := by
  constructor
  · unfold emit
    split
    · next h =>
      intro eq
      rw [← Option.some.inj eq]
      exact ⟨h.2,h.1⟩
    · simp
  · rintro ⟨h,rfl⟩
    simp [emit,ok,ticket,h]


private def reached (e k : ℕ) (x : Cantor) (n : ℕ) : Prop :=
  2*k ≤ n ∧ ∃ m < n+1, pairT (2*k) (code (initial x m)) ∈ WStage e n

private lemma hit_iff {x : Cantor} {u : BitWord} (hx : x ∈ cylinder u)
    (e k n : ℕ) (hn : n ≤ u.length) : hit e k u n ↔ reached e k x n := by
  change initial x u.length = u at hx
  have h (m : ℕ) (hm : m < n+1) : u.take m = initial x m := by
    exact (congrArg (List.take m) hx.symm).trans (take_initial x (by omega))
  unfold hit reached
  constructor <;> rintro ⟨hl,m,hm,hw⟩ <;> refine ⟨hl,m,hm,?_⟩
  · rwa [← h m hm]
  · rwa [h m hm]

private lemma first {e k : ℕ} {x : Cantor} {u : BitWord}
    (h : valid e (k,u)) (hx : x ∈ cylinder u) :
    reached e k x u.length ∧ ∀ n, reached e k x n → u.length ≤ n := by
  refine ⟨(hit_iff hx e k _ le_rfl).mp h.2.1,fun n hn => le_of_not_gt fun lt =>
    h.2.2 ⟨n,lt,(hit_iff hx e k n lt.le).mpr hn⟩⟩

private lemma apart (e i j k : ℕ) (u v : BitWord)
    (hi : emit e i = some (k,u)) (hj : emit e j = some (k,v)) (hne : i ≠ j) :
    Disjoint (cylinder u) (cylinder v) := by
  obtain ⟨hu,rfl⟩ := (emitted ..).mp hi
  obtain ⟨hv,rfl⟩ := (emitted ..).mp hj
  apply Set.disjoint_left.mpr
  intro x hx hy
  have a := first hu hx
  have b := first hv hy
  have eq := le_antisymm (a.2 _ b.1) (b.2 _ a.1)
  change initial x u.length = u at hx
  change initial x v.length = v at hy
  rw [eq, hy] at hx
  exact hne (by rw [hx])


private lemma entry {r : RequestStream} (n : ℕ) (u : BitWord) :
    pairT n (code u) ∈ entries (requestOutput r) ↔ ∃ i, r i = some (n,u) := by
  constructor
  · rintro ⟨i,h⟩
    refine ⟨i,?_⟩
    unfold requestOutput at h
    cases h' : r i with
    | none => simp [h'] at h
    | some p =>
      simp only [h', Option.elim_some, Nat.add_right_cancel_iff] at h
      have a := congrArg fstT h
      have b := congrArg sndT h
      rw [(Pair.projections _ _).1, (Pair.projections _ _).1] at a
      rw [(Pair.projections _ _).2, (Pair.projections _ _).2] at b
      exact congrArg some (Prod.ext a (code_injective b))
  · rintro ⟨i,hi⟩
    exact ⟨i,by simp [requestOutput,hi]⟩

private lemma rows {r : RequestStream} {e : ℕ}
    (he : W e = entries (requestOutput r)) (k : ℕ) (hk : 1 ≤ k) :
    row (emit e) k = row r (2*k) := by
  obtain ⟨_,mono,allStages⟩ := EnumConversions.stagesProof.2 e
  rw [he] at allStages
  ext x
  constructor
  · rintro ⟨i,u,hi,hx⟩
    obtain ⟨_,m,_,hw⟩ := (first ((emitted ..).mp hi).1 hx).1
    have h : pairT (2*k) (code (initial x m)) ∈ ⋃ s, WStage e s := Set.mem_iUnion.mpr ⟨u.length,hw⟩
    rw [allStages] at h
    obtain ⟨j,hj⟩ := (entry ..).mp h
    exact ⟨j,_,hj,by change initial x _ = _; rw [length_initial]⟩
  · rintro ⟨i,u,hi,hx⟩
    have h := (entry (r := r) _ _).mpr ⟨i,hi⟩
    rw [← allStages] at h
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp h
    change initial x u.length = u at hx
    have ex : ∃ n, reached e k x n :=
      ⟨s + u.length + 2*k,by omega,u.length,by omega,by rw [hx]; exact mono (by omega) hs⟩
    let n := Nat.find ex
    let v := initial x n
    have len : v.length = n := length_initial _ _
    have hv : x ∈ cylinder v := by change initial x v.length = v; rw [len]
    refine ⟨Encodable.encode (k,v),v,(emitted ..).mpr ⟨⟨hk,?_,?_⟩,rfl⟩,hv⟩
    · exact (hit_iff hv e k _ le_rfl).mpr (by rw [len]; exact Nat.find_spec ex)
    · rintro ⟨m,hm,h'⟩
      have hh := (hit_iff hv e k m (Nat.le_of_lt hm)).mp h'
      exact Nat.find_min ex (show m < n from lt_of_lt_of_eq hm len) hh


private def indices (e k : ℕ) : Set ℕ :=
  {i | emit e i = some (k,(ticket i).2)}

private def charge (e k i : ℕ) : ℝ≥0∞ :=
  2^k * (indices e k).indicator (fun j => wordWeight (ticket j).2) i

private lemma scale {n k : ℕ} (h : k ≤ n) :
    (2 : ℝ≥0∞)^k * lengthWeight n = lengthWeight (n-k) := by
  unfold lengthWeight
  conv_lhs => arg 2; rw [← Nat.add_sub_of_le h, pow_add]
  rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_pow, one_mul]

private lemma rowCharge (e k : ℕ)
    (hb : openWeight (row (emit e) k) ≤ lengthWeight (2*k)) :
    ∑' i, charge e k i ≤ lengthWeight k := by
  let w : indices e k → BitWord := fun i => (ticket i.val).2
  have hd : Pairwise (fun i j => Disjoint (cylinder (w i)) (cylinder (w j))) :=
    fun i j h => apart e i.val j.val k _ _ i.property j.property (fun eq => h (Subtype.ext eq))
  have sub : (⋃ i, cylinder (w i)) ⊆ row (emit e) k :=
    Set.iUnion_subset fun i _ hx => ⟨i.val,w i,i.property,hx⟩
  have b := (openWeight_mono sub).trans hb
  rw [disjointSum _ w hd] at b
  unfold charge
  rw [ENNReal.tsum_mul_left, ← tsum_subtype]
  apply le_trans (b := (2 : ℝ≥0∞)^k * lengthWeight (2*k))
  · exact mul_le_mul_of_nonneg_left b zero_le
  rw [scale (by omega),show 2*k-k = k by omega]


private lemma bound (e : ℕ)
    (hb : ∀ k, 1 ≤ k → openWeight (row (emit e) k) ≤ lengthWeight (2*k)) :
    KraftBound (requests e) := by
  have total : ∑' i, ∑' j, charge e (j+1) i ≤ 1 := by
    rw [ENNReal.tsum_comm]
    refine (ENNReal.tsum_le_tsum (fun j => rowCharge e (j+1) (hb _ (by omega)))).trans ?_
    simp_rw [lengthWeight, pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two,
      ENNReal.mul_inv_cancel (by norm_num) (by simp)]
  refine iSup_le fun N => le_trans ?_ ((ENNReal.sum_le_tsum (Finset.range N)).trans total)
  apply Finset.sum_le_sum
  intro i _
  unfold requests
  by_cases h : ok e i
  · let k := (ticket i).1
    have hk : 1 ≤ k := h.2.1
    have hl : 2*k ≤ (ticket i).2.length := h.2.2.1.1
    have hi : i ∈ indices e k := by
      change emit e i = _
      rw [emit, ite_eq_left h]
    refine le_trans ?_ (ENNReal.le_tsum (k-1))
    rw [Nat.sub_add_cancel hk,charge,Set.indicator_of_mem hi,emit,ite_eq_left h]
    exact (scale (n := (ticket i).2.length) (k := k) (by omega)).symm.le
  · simp [emit,h]


theorem compression : Spec := by
  rintro _ ⟨⟨r,hr,rfl⟩,hb⟩
  obtain ⟨e,he⟩ := (C02_01.presentations (entries (requestOutput r))).2.2.1.mpr
    ⟨requestOutput r,hr,rfl⟩
  have b := bound e (fun k hk => by rw [rows he k hk]; exact hb _)
  obtain ⟨ha,hc⟩ := effectiveStreams e
  obtain ⟨p,_,M,_,_,_,hp,_,_⟩ := Kraft.allocation _ hc b
  refine ⟨emit e,requests e,M,ha,rows he,?_,apart e,fun _ => rfl,hc,b,
    fun i n u h => ⟨p i,hp i n u h⟩,?_⟩
  · intro i k u h
    have hv := ((emitted ..).mp h).1
    exact ⟨hv.1,hv.2.1.1⟩
  · intro x hx k hk
    have h : x ∈ row (emit e) k := by rw [rows he k hk]; exact hx _
    obtain ⟨i,u,hi,hu⟩ := h
    have hl : 2*k ≤ u.length := ((emitted ..).mp hi).1.2.1.1
    obtain ⟨hlen,hout⟩ := hp i (u.length-k) u (by rw [requests,hi]; rfl)
    change initial x u.length = u at hu
    exact ⟨u.length,p i,hl,by omega,by rw [hu]; exact hout⟩

end
end PC2D1.FND05.TestCompression

