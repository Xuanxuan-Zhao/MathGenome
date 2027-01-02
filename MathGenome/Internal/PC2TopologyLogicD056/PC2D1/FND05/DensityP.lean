import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DensityP
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DensityStages
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.Density
open Oracle TrueStages StageApprox OracleBlocks FND04 PairData Pair
open private ordinaryGen from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D01_07
noncomputable section
open Classical

variable {S T B : Approx} {D C A : Set ℕ} {i s t y : ℕ}

theorem trueP_run (hs : s ∈ chain S D) (hy : y < k S B s i) :
    characteristic (B s) y ∈ phi i D y := by
  unfold k at hy
  have h := longest_ok hy
  obtain ⟨v,a⟩ := (verify_iff _ _ _ _ _ _).mpr ⟨h,rfl⟩
  apply (mem_eval_iff ..).mpr
  refine ⟨s, ((verify_iff _ _ _ _ _ _).mp ⟨v,?_⟩).1⟩
  intro q hq
  have e := a q hq
  unfold cut at e
  split at e
  · rename_i l
    simpa only [full,bit,hs q.1 l] using e
  · contradiction

private def LongP (S B : Approx) (D : Set ℕ) (i : ℕ) :=
  ∀ n, ∃ s ∈ chain S D, n < k S B s i

private theorem finalP (g : Presentation B A) (r : Stages S T B)
    (h : LongP S B D i) : computes i D (characteristic A) := by
  intro x
  obtain ⟨n,hn⟩ := settles B A g (x+1)
  obtain ⟨s,hs,l⟩ := h (max x n)
  have z := (r.bounds s i).2.1
  have m := trueP_run hs (show x < k S B s i by omega)
  simpa only [characteristic,bit,hn s (by omega) x (by omega)] using m

private theorem ownerPositive (g : Presentation T C) (r : Stages S T B)
    (m : marked S (k S B) t i y) (e : pos t i y ∈ B s) : y ∈ T s := by
  induction s with
  | zero => simp [r.initial] at e
  | succ s ih =>
    rcases (r.entries _ _).mp e with old | ⟨u,_,_,j,_,z,_,m',eq,p,_⟩
    · exact g.2.2.1 (Nat.le_succ _) (ih old)
    · have yz := ((r.fresh t i y m).2.2.2.2 u j z m').2 eq.symm
      exact yz.2.2 ▸ p

private theorem fixedQuestion (d : Presentation S D) (g : Presentation T C)
    (a : Presentation B A) (r : Stages S T B) (f : computes i D (characteristic A))
    {b : ℕ} (hb : ∀ v ∈ chain S D, ∀ j < i+1, restraint S T B v j ≤ b)
    (by' : b < y) (hs : s ∈ chain S D) (ts : t < s) (anc : ancestor S t s)
    (m : marked S (k S B) t i y) (l : pos t i y < k S B s i)
    (cy : y ∈ C) : y ∈ T s := by
  by_contra no
  obtain ⟨v,hv⟩ := (g.mem y).mp cy
  have ex : ∃ u, u ∈ chain S D ∧ y ∈ T u := by
    obtain ⟨u,vu,hu⟩ := unbounded d v
    exact ⟨u,hu,g.2.2.1 vu hv⟩
  let u := Nat.find ex
  obtain ⟨hu,pu⟩ : u ∈ chain S D ∧ y ∈ T u := Nat.find_spec ex
  have su : s < u := lt_of_not_ge fun h => no (g.2.2.1 h pu)
  obtain ⟨lt,pa,_⟩ := parent_spec S u (by omega)
  have neg : y ∉ T (parent S u) :=
    fun p => Nat.find_min ex lt ⟨down d pa hu,p⟩
  obtain ⟨it,yt,_,yp,_⟩ := r.fresh _ _ _ m
  have perm : permitted S T (k S B) (restraint S T B) u (pos t i y) :=
    ⟨t,ts.trans su,TrueStages.trans anc ((iff_later d s).mp hs u su.le),
      i,it,y,yt,m,rfl,pu,neg,fun w _ aw j hj =>
        (hb w (down d aw hu) j hj).trans (by omega)⟩
  have inA : pos t i y ∈ A := by
    apply (a.mem _).mpr
    refine ⟨u,?_⟩
    have ep : u - 1 + 1 = u := Nat.sub_add_cancel (by omega)
    rw [← ep]
    exact (r.entries (u-1) _).mpr (.inr (by rwa [ep]))
  have out : pos t i y ∉ B s := fun e => no (ownerPositive g r m e)
  have bad := Part.mem_unique (trueP_run hs l) (f _)
  simp [characteristic,bit,inA,out] at bad

theorem searchTrue {X : Set ℕ} (g : Presentation T C) (P : ℕ → ℕ → Prop)
    (eff : E fun z => P (fstT z) (sndT z))
    (existsGood : ∀ y, ∃ s, s ∈ X ∧ P y s)
    (sound : ∀ y s, s ∈ X → P y s → (y ∈ T s ↔ y ∈ C)) :
    turingLE C X := by
  let test := fun z : ℕ =>
    if P (fstT (fstT z)) (sndT (fstT z)) ∧ sndT z = 1 then (0 : ℕ) else 1
  have ct : Computable test := by
    have ec : E (fun z => P (fstT (fstT z)) (sndT (fstT z))) :=
      Computable.comp eff fstT_pr.to_comp
    have w := ec.and (E.eq sndT_pr.to_comp (.const 1))
    apply (Computable.cond w (.const 0) (.const 1)).of_eq
    intro z
    simp [test]
  let q : Family := fun Y z =>
    Part.some (test (pairT z (characteristic Y (sndT z))))
  have cq : Generated q := by
    simpa [q] using (((Generated.pr _ Primrec.id).pair
      ((Generated.pr _ sndT_pr).bind .ask)).bind (ordinaryGen ct))
  have ans : Computable fun z => characteristic (T (sndT z)) (fstT z) := by
    apply (Computable.cond (g.1.comp sndT_pr.to_comp fstT_pr.to_comp)
      (.const 1) (.const 0)).of_eq
    intro z
    unfold characteristic
    cases bit _ _ <;> rfl
  obtain ⟨e,he⟩ := (((Generated.pr _ Primrec.id).pair
    (generatedSearch q cq)).bind (ordinaryGen ans)).uniform
  refine ⟨e,fun y => ?_⟩
  let s := Nat.find (existsGood y)
  obtain ⟨hs,ps⟩ : s ∈ X ∧ P y s := Nat.find_spec (existsGood y)
  have found : s ∈ search q X y := by
    apply Nat.mem_rfind.mpr
    constructor
    · simp [q,test,Machine.left,Machine.right,characteristic,bit,ps,hs]
    · intro m hm
      have no : ¬ (m ∈ X ∧ P y m) := Nat.find_min (existsGood y) hm
      by_cases h : m ∈ X
      · have np : ¬ P y m := fun p => no ⟨h,p⟩
        simp [q,test,Machine.left,Machine.right,np]
      · simp [q,test,Machine.left,Machine.right,characteristic,bit,h]
  rw [he]
  simp only [Part.bind_some,Part.eq_some_iff.mpr found,Part.map_some,id_eq,
    Machine.left,Machine.right,characteristic,bit,sound y s hs ps]
  exact Part.mem_some _

private theorem reduceP (d : Presentation S D) (g : Presentation T C)
    (a : Presentation B A) (r : Stages S T B) (h : LongP S B D i)
    {b : ℕ} (hb : ∀ v ∈ chain S D, ∀ j < i+1, restraint S T B v j ≤ b) :
    turingLE C D := by
  obtain ⟨n,hn⟩ := settles T C g (b+1)
  let P := fun y s => n ≤ s ∧ ∃ t < s, ancestor S t s ∧
    marked S (k S B) t i y ∧ pos t i y < k S B s i
  apply turingLE.trans _ (decideChain d)
  apply searchTrue g P
  · unfold P
    apply E.and (E.le (.const n) sndT_pr.to_comp)
    apply E.ex (p := fun z t => ancestor S t (sndT z) ∧ marked S (k S B) t i (fstT z) ∧
      pos t i (fstT z) < k S B (sndT z) i) sndT_pr.to_comp
    have cs := sndT_pr.to_comp.comp (Computable.fst (α := ℕ) (β := ℕ))
    have cy := fstT_pr.to_comp.comp (Computable.fst (α := ℕ) (β := ℕ))
    apply E.and (cAnc d .snd cs)
    apply E.and
    · exact mkE (r.effectiveM.comp (Computable.snd.pair ((Computable.const i).pair cy)))
        (by simp [bit])
    · exact E.lt (cPos .snd (.const i) cy) (r.effectiveP.comp cs (.const i))
  · intro y
    obtain ⟨v,hv,l⟩ := h y
    obtain ⟨t,ht,m⟩ := r.coverage v i y l
    obtain ⟨s,hs,ls⟩ := h (max n (pos t i y))
    have z := (r.bounds s i).2.1
    have tp := (r.fresh _ _ _ m).2.2.1
    have ts : t < s := by omega
    exact ⟨s,hs,by omega,t,ts,(iff_later d t).mp (down d ht hv) s ts.le,m,by omega⟩
  · rintro y s hs ⟨ns,t,ts,anc,m,l⟩
    by_cases small : y < b+1
    · exact hn s ns y small
    exact ⟨fun p => (g.mem y).mpr ⟨s,p⟩,
      fixedQuestion d g a r (finalP a r h) hb (by omega) hs ts anc m l⟩

theorem boundedP : ExpectedP := by
  rintro S T B D C A d g a r ne i ⟨b,hb⟩
  have bound : ∃ n, ∀ s ∈ chain S D, k S B s i ≤ n := by
    by_contra no
    apply ne
    apply reduceP d g a r _ hb
    intro n
    by_contra bad
    exact no ⟨n,fun s hs => le_of_not_gt fun l => bad ⟨s,hs,l⟩⟩
  obtain ⟨n,hn⟩ := bound
  have fin : {p : ℕ × ℕ | p.1 ∈ chain S D ∧ marked S (k S B) p.1 i p.2}.Finite := by
    apply Set.Finite.of_injOn (f := Prod.snd) _ _ (Set.finite_lt_nat n)
    · exact fun p hp => lt_of_lt_of_le hp.2.1 (hn _ hp.1)
    · rintro ⟨s,y⟩ ⟨hs,ms⟩ ⟨t,z⟩ ⟨ht,mt⟩ (e : y = z)
      subst z
      have eq : s = t := by
        rcases le_total s t with st|ts
        · exact r.unique s t i y ((iff_later d s).mp hs t st) ms mt
        · exact (r.unique t s i y ((iff_later d t).mp ht s ts) mt ms).symm
      rw [eq]
  refine ⟨⟨n,hn⟩,fin,(fin.image (fun p => pos p.1 i p.2)).subset ?_⟩
  rintro x ⟨s,hs,y,m,rfl⟩
  exact ⟨(s,y),⟨hs,m⟩,rfl⟩

end
end PC2D1.FND05.Density
