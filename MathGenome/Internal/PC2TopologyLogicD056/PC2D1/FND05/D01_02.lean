import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D01_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.StageApprox
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_04
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.D01_02
open Enumeration Oracle StageApprox FND04.Pair FND04.PairData
noncomputable section
open scoped Classical

/- At stage pair t (pair e x) offer x to requirement e. Each pair gets
arbitrarily late offers. The history records one entry per successful owner,
even when the number already belongs to the set. We recompute the flags
and uses at every stage. After the cutoff for i, transfer preserves every
successful test for i through each subsequent update. -/
abbrev History := List (ℕ × ℕ)
def contents (l : History) : Set ℕ := {x | ∃ p ∈ l, p.2 = x}
def done (l : History) (e : ℕ) := ∃ p ∈ l, p.1 = e
def owner (s : ℕ) := s.unpair.2.unpair.1
def candidate (s : ℕ) := s.unpair.2.unpair.2
def test (i : ℕ) (l : History) (s : ℕ) := phiStage i (contents l) i s
def bound (i : ℕ) (l : History) (s : ℕ) :=
  if (test i l s).isSome then use (stage i (full (contents l)) i s).log else 0

def allow (s : ℕ) (l : History) : Prop :=
  ¬ done l (owner s) ∧ 2 * owner s < candidate s ∧
  candidate s ∈ WStage (owner s) s ∧
  ∀ i < owner s + 1, bound i l s ≤ candidate s

def update (s : ℕ) (l : History) : History :=
  if allow s l then (owner s, candidate s) :: l else l
def hist : ℕ → History := Nat.rec [] update
def S (s : ℕ) := contents (hist s)
def A := ⋃ s, S s

private theorem bitPR : Primrec₂ (fun l x => bit (contents l) x) := by
  have h : PrimrecRel (fun p : ℕ × ℕ => fun x => p.2 = x) :=
    Primrec.eq.comp (.comp .snd .fst) .snd
  exact (PrimrecPred.decide (p := fun z : History × ℕ => z.2 ∈ contents z.1)
    h.exists_mem_list)

private theorem simPR : Primrec (fun z : ℕ × History × ℕ =>
    simulate z.1 (full (contents z.2.1)) z.1 z.2.2) :=
  (uniform (fun l => full (contents l)) (Primrec.option_some.comp bitPR)).2.comp
    (.pair .fst (.pair (.comp .fst .snd) (.pair .fst (.comp .snd .snd))))

private theorem testPR : Primrec (fun z : ℕ × History × ℕ => test z.1 z.2.1 z.2.2) :=
  (output_pr.comp simPR).of_eq fun _ => (correspondence ..).2

private theorem usePR : Primrec use := by
  refine (Primrec.list_foldr (h := fun (_ : Log) (q : (ℕ × Bool) × ℕ) =>
    max (q.1.1+1) q.2) .id (.const 0) (Primrec.nat_max.comp
      (.comp .succ (.comp .fst (.comp .fst .snd))) (.comp .snd .snd))).of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons q l ih => cases q; simp [use]; exact congrArg (max _) ih

private theorem boundPR : Primrec (fun z : ℕ × History × ℕ => bound z.1 z.2.1 z.2.2) := by
  have hl : Primrec (fun z : ℕ × History × ℕ =>
      (stage z.1 (full (contents z.2.1)) z.1 z.2.2).log) :=
    (Primrec.snd.comp simPR).of_eq fun _ => congrArg Prod.snd (correspondence ..).1
  exact Primrec.ite (Primrec.eq.comp (Primrec.option_isSome.comp testPR) (.const true))
    (usePR.comp hl) (.const 0)

private theorem ho : Primrec owner := Primrec.fst.comp (.comp .unpair (.comp .snd .unpair))
private theorem hc : Primrec candidate := Primrec.snd.comp (.comp .unpair (.comp .snd .unpair))
private theorem hd : PrimrecRel (fun p : ℕ × ℕ => fun e => p.1 = e) :=
  Primrec.eq.comp (.comp .fst .fst) .snd
private theorem checkPR (b : ℕ → History → ℕ → ℕ)
    (h : Primrec (fun z : ℕ × History × ℕ => b z.1 z.2.1 z.2.2)) :
    PrimrecRel (fun i (z : ℕ × History) => b i z.2 z.1 ≤ candidate z.1) :=
  Primrec.nat_le.comp (h.comp (.pair .fst (.pair (.comp .snd .snd)
    (.comp .fst .snd)))) (hc.comp (.comp .fst .snd))
private theorem hb : PrimrecPred (fun z : ℕ × History => ∀ i < owner z.1 + 1,
    bound i z.2 z.1 ≤ candidate z.1) := by
  refine ((checkPR bound boundPR).forall_mem_list.comp (Primrec.list_range.comp
    (Primrec.succ.comp (ho.comp Primrec.fst))) Primrec.id).of_eq ?_
  intro z
  simp
private theorem ha : PrimrecPred (fun z : ℕ × History => allow z.1 z.2) := by
  unfold allow
  refine PrimrecPred.and ?_ (PrimrecPred.and ?_ (PrimrecPred.and ?_ hb))
  · exact (hd.exists_mem_list.comp .snd (ho.comp .fst)).not
  · exact Primrec.nat_lt.comp (Primrec.nat_mul.comp (.const 2) (ho.comp .fst)) (hc.comp .fst)
  · exact EnumConversions.stagesProof.1.comp (.pair (ho.comp .fst) (.pair .fst (hc.comp .fst)))

private theorem updatePR : Primrec₂ update := by
  exact Primrec.ite ha
    (Primrec.list_cons.comp (.pair (ho.comp .fst) (hc.comp .fst)) .snd) .snd

private theorem histPR : Primrec hist := Primrec.nat_rec₁ [] updatePR

private theorem step (s : ℕ) (p : ℕ × ℕ) :
    p ∈ hist (s+1) ↔ p ∈ hist s ∨ allow s (hist s) ∧ p = (owner s,candidate s) := by
  change p ∈ update s (hist s) ↔ _
  by_cases h : allow s (hist s) <;> simp [update,h,or_comm]

private theorem grows {s t : ℕ} (h : s ≤ t) {p} (hp : p ∈ hist s) : p ∈ hist t := by
  induction h with
  | refl => exact hp
  | step _ ih => exact (step ..).mpr (.inl ih)

private theorem pres : Presentation S A := by
  refine ⟨(bitPR.comp (histPR.comp .fst) .snd).to_comp, ?_, ?_, rfl⟩
  · intro s
    exact (List.finite_toSet (hist s)).image Prod.snd
  · rintro s t h x ⟨p,hp,rfl⟩
    exact ⟨p,grows h hp,rfl⟩

private theorem valid {s p} (hp : p ∈ hist s) : 2*p.1 < p.2 ∧ p.2 ∈ W p.1 := by
  induction s with
  | zero => exact False.elim (List.not_mem_nil hp)
  | succ s ih =>
    rcases (step ..).mp hp with h | ⟨h,rfl⟩
    · exact ih h
    refine ⟨h.2.1, ?_⟩
    rw [← (EnumConversions.stagesProof.2 (owner s)).2.2]
    exact Set.mem_iUnion.mpr ⟨s,h.2.2.1⟩

private theorem unique {s p q} (hp : p ∈ hist s) (hq : q ∈ hist s)
    (eq : p.1 = q.1) : p = q := by
  induction s with
  | zero => exact False.elim (List.not_mem_nil hp)
  | succ s ih =>
    rcases (step ..).mp hp with hp | ⟨h,rfl⟩ <;>
      rcases (step ..).mp hq with hq | ⟨k,rfl⟩
    · exact ih hp hq
    · exact (k.1 ⟨_,hp,eq⟩).elim
    · exact (h.1 ⟨_,hq,eq.symm⟩).elim
    · rfl

/-- Each owner eventually either has a permanent entry or never acts. -/
private theorem cutoff (i : ℕ) :
    ∃ n, ∀ s ≥ n, allow s (hist s) → i ≤ owner s := by
  induction i with
  | zero => exact ⟨0, fun _ _ _ => Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases h : ∃ t, done (hist t) i
    · obtain ⟨t,p,hp,he⟩ := h
      refine ⟨max n t, fun s hs ha => ?_⟩
      have hi := hn s (by omega) ha
      exact Nat.lt_of_le_of_ne hi (fun eq => ha.1 ⟨p,grows (by omega : t ≤ s) hp,he.trans eq⟩)
    · refine ⟨n, fun s hs ha => Nat.lt_of_le_of_ne (hn s hs ha) ?_⟩
      intro eq
      exact h ⟨s+1,_,(step ..).mpr (.inr ⟨ha,rfl⟩),eq.symm⟩

private theorem saved {s i y u} (h : Seen (S s) i i s y u) :
    bound i (hist s) s = u ∧ (test i (hist s) s).isSome = true := by
  have ht : test i (hist s) s = some y := h.1
  simp [bound,ht]
  exact h.2

private theorem survives {s i y u} (hs : ∀ t ≥ s, allow t (hist t) → i ≤ owner t)
    (h : Seen (S s) i i s y u) :
    ∀ t ≥ s, ∀ x < u, x ∈ S t → x ∈ S s := by
  intro t ht
  induction ht with
  | refl => exact fun _ _ a => a
  | @step t ht ih =>
    have hr : Seen (S t) i i t y u :=
      h.transfer (fun x hx => ⟨fun a => pres.2.2.1 ht a,ih x hx⟩) ht
    rintro x hx ⟨p,hp,rfl⟩
    rcases (step ..).mp hp with hp | ⟨ha,rfl⟩
    · exact ih _ hx ⟨_,hp,rfl⟩
    · have hb := ha.2.2.2 i (Nat.lt_succ_of_le (hs t ht ha))
      rw [(saved hr).1] at hb
      exact (Nat.not_lt_of_le hb hx).elim

private theorem stable (i : ℕ) :
    ∃ n u : ℕ, ∀ s ≥ n, bound i (hist s) s ≤ u ∧
      (test i (hist s) s).isSome = bit (jump A) i := by
  obtain ⟨n,hn⟩ := cutoff i
  by_cases hi : i ∈ jump A
  · obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (show (phi i A i).Dom from hi)
    obtain ⟨u,_,m,hm⟩ := eventual S A pres i i y hy
    refine ⟨m,u,fun s hs => ?_⟩
    obtain ⟨a,b⟩ := saved (hm s hs)
    exact ⟨a.le, by simp [b,bit,hi]⟩
  · refine ⟨n,0,fun s hs => ?_⟩
    cases ht : test i (hist s) s with
    | none => simp [bound,ht,bit,hi]
    | some y =>
      let u := use (stage i (full (S s)) i s).log
      have h : Seen (S s) i i s y u := ⟨ht,rfl⟩
      have hp := survives (fun t hts => hn t (hs.trans hts)) h
      exact (hi (Part.dom_iff_mem.mpr
        ⟨y,(restraint S A pres s u hp i i y u h le_rfl).2.2.1⟩)).elim

private theorem bounds (e : ℕ) :
    ∃ n u : ℕ, ∀ s ≥ n, ∀ i < e, bound i (hist s) s ≤ u := by
  induction e with
  | zero => exact ⟨0,0,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ e ih =>
    obtain ⟨m,v,hv⟩ := ih
    obtain ⟨n,u,hu⟩ := stable e
    refine ⟨max m n,max v u,fun s hs i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
    · exact le_trans (hu s (by omega)).1 (le_max_right _ _)
    · exact le_trans (hv s (by omega) i h) (le_max_left _ _)

private theorem meets (e : ℕ) (he : (W e).Infinite) : (A ∩ W e).Nonempty := by
  suffices h : ∃ s, done (hist s) e by
    obtain ⟨s,p,hp,rfl⟩ := h
    exact ⟨p.2,(pres.mem _).mpr ⟨s,p,hp,rfl⟩,(valid hp).2⟩
  obtain ⟨n,u,hu⟩ := bounds (e+1)
  obtain ⟨x,hx,hbig⟩ := not_bddAbove_iff.mp (mt BddAbove.finite he) (max (2*e) u)
  obtain ⟨_,mono,eq⟩ := EnumConversions.stagesProof.2 e
  rw [← eq] at hx
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hx
  let s := Nat.pair (max n t) (Nat.pair e x)
  have hs : max n t ≤ s := Nat.left_le_pair ..
  have ho : owner s = e := by simp [owner,s]
  have hc : candidate s = x := by simp [candidate,s]
  by_cases hd : done (hist s) e
  · exact ⟨s,hd⟩
  have ha : allow s (hist s) := by
    unfold allow
    rw [ho,hc]
    exact ⟨hd,by omega,mono (by omega : t ≤ s) ht,
      fun i hi => le_trans (hu s (by omega) i hi) (by omega)⟩
  exact ⟨s+1,_,(step ..).mpr (.inr ⟨ha,rfl⟩),ho⟩

private theorem coinfinite : Aᶜ.Infinite := by
  intro hf
  let c := hf.toFinset
  let n := c.card
  let t := Finset.range (2*n+1) \ c
  have witness (x : ℕ) (hx : x ∈ t) : ∃ e, ∃ s, (e,x) ∈ hist s := by
    have hm : x ∈ A := by simpa [c] using (Finset.mem_sdiff.mp hx).2
    obtain ⟨s,⟨e,y⟩,hp,rfl⟩ := (pres.mem x).mp hm
    exact ⟨e,s,hp⟩
  choose! f st h using witness
  have upper : t.card ≤ n := by
    rw [← Finset.card_range n]
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      have h₁ := Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1
      have h₂ : 2*f x < x := (valid (h x hx)).1
      exact Finset.mem_range.mpr (by omega)
    · intro x hx y hy he
      exact congrArg Prod.snd (unique
        (grows (le_max_left (st x) (st y)) (h x hx))
        (grows (le_max_right (st x) (st y)) (h y hy)) he)
  have lower := Finset.le_card_sdiff c (Finset.range (2*n+1))
  rw [Finset.card_range] at lower
  change 2*n+1 - n ≤ t.card at lower
  omega

private theorem low : turingLE (jump A) Oracle.K := by
  let g := fun i s => (test i (hist s) s).isSome.toNat
  have hg : Primrec₂ g := by
    have h := Primrec.option_isSome.comp (testPR.comp
      (Primrec.fst.pair ((histPR.comp Primrec.snd).pair Primrec.snd)))
    refine (Primrec.cond h (.const 1) (.const 0)).of_eq ?_
    intro z
    simp only [g]
    cases (test z.1 (hist z.2) z.2).isSome <;> rfl
  obtain ⟨d,hd⟩ := OracleBlocks.basic.1 _ (hg.comp fstT_pr sndT_pr)
  apply (C03_04.limitLemma.1 ∅ _).mpr
  refine ⟨g,⟨d,fun i s => ?_⟩,?_⟩
  · simp only [hd,(projections i s).1,(projections i s).2]
    exact Part.mem_some _
  · intro i
    obtain ⟨n,_,h⟩ := stable i
    exact ⟨n,fun s hs => congrArg Bool.toNat (h s hs).2⟩

open private queryAt from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DegreeOrder

private theorem reverseLow : turingLE Oracle.K (jump A) := by
  obtain ⟨d,hd⟩ := OracleBlocks.basic.1 _ (Primrec.const 0)
  have hd' : computes d A (characteristic ∅) := by
    intro x
    simp [hd,characteristic,bit]
  obtain ⟨u,hu⟩ := C03_02.diagonalIndex
  obtain ⟨f,hf,_,he⟩ := C03_02.freezeInput
  obtain ⟨k,_,hk⟩ := OraclePrograms.substitution
  apply queryAt (hf.comp (.const (k d u)) .id)
  intro x
  change (phi (f (k d u) x) A (f (k d u) x)).Dom ↔ (phi x ∅ x).Dom
  rw [he,hk d u A ∅ hd',hu]

theorem lowSimple : Expected.lowSimple := by
  have h : Simple A := ⟨enumerableUnion S A pres,coinfinite,meets⟩
  exact ⟨A,h,⟨low,reverseLow⟩,(C02_08.simpleSet.2 A h).1⟩

end
end PC2D1.FND05.D01_02
