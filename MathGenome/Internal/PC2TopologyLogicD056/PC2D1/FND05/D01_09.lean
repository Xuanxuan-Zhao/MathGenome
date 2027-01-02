import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D01_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DensityN
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DensityP
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DensityUpper

namespace PC2D1.FND05.D01_09
open Density TrueStages StageApprox Oracle
open Classical
variable {S T B : Approx} {D C A : Set ℕ}

private theorem boundsBoth (d : Presentation S D) (c : Presentation T C)
    (a : Presentation B A) (w : Stages S T B) (nc : ¬ turingLE C D) (i : ℕ) :
    (∃ l, ∀ s ∈ chain S D, ell S T B s i ≤ l) ∧
    (∃ l, ∀ s ∈ chain S D, k S B s i ≤ l) := by
  let R := fun n : ℕ => ∃ b, ∀ s ∈ chain S D, ∀ j < n, restraint S T B s j ≤ b
  have step (n) (h : finiteHigher S B D n) (r : R n) : R (n+1) := by
    obtain ⟨b,hb⟩ := r
    obtain ⟨v,hv⟩ := (negative S T B D C A d c a w nc n h).2.2
    refine ⟨max b v, fun s hs j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
    · exact le_trans (hb s hs j lt) (le_max_left ..)
    · exact le_trans (hv s hs) (le_max_right ..)
  have prior (n) : finiteHigher S B D n ∧ R n := by
    induction n with
    | zero =>
      exact ⟨fun _ h => by omega, 0, fun _ _ _ h => by omega⟩
    | succ n ih =>
      have r := step n ih.1 ih.2
      refine ⟨?_,r⟩
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
      · exact ih.1 j lt
      obtain ⟨v,hv⟩ := (boundedP S T B D C A d c a w nc j r).2.2.bddAbove
      exact ⟨v,fun t ht y hy => hv (show pos t j y ∈
        {x | ∃ s ∈ chain S D, ∃ z, marked S (k S B) s j z ∧ x = pos s j z}
        from ⟨t,ht,y,hy,rfl⟩)⟩
  obtain ⟨h,r⟩ := prior i
  exact ⟨(negative S T B D C A d c a w nc i h).2.1,
    (boundedP S T B D C A d c a w nc i (step i h r)).1⟩

private def approximates (F : ℕ → Answers) (X : Set ℕ) : Prop :=
  ∀ u : ℕ, ∃ n : ℕ, ∀ s ≥ n, ∀ q < u, full X q = F s q

private theorem cutApprox (d : Presentation S D) (l : ℕ → ℕ)
    (hl : ∀ u, ∃ n, ∀ s ≥ n, u ≤ l s) :
    approximates (fun s => cut (S s) (l s)) D := by
  intro u
  obtain ⟨n,hn⟩ := hl u
  obtain ⟨m,hm⟩ := settles S D d u
  refine ⟨max n m,fun s hs q hq => ?_⟩
  have lt := lt_of_lt_of_le hq (hn s (by omega))
  simp [full,cut,lt,bit,hm s (by omega) q hq]

private theorem splitApprox {F G : ℕ → Answers}
    (a : approximates F A) (d : approximates G D) :
    approximates (fun s => split (F s) (G s)) (Oracle.join A D) := by
  intro u
  obtain ⟨n,hn⟩ := a u
  obtain ⟨m,hm⟩ := d u
  refine ⟨max n m,fun s hs q hq => ?_⟩
  rw [fullJoin]
  simp only [split,hn s (by omega) (q/2) (by omega),hm s (by omega) (q/2) (by omega)]

private theorem longest_gt {s b : ℕ} {P : ℕ → Prop} (hs : b < s)
    (hp : ∀ j ≤ b, P j) : b < longest s P := by
  unfold longest
  apply (Nat.lt_find_iff _ _).mpr
  intro j hj
  exact fun bad => bad.elim (by omega) (fun h => h (hp j hj))

private theorem exceeds {X Y : Set ℕ} {F : ℕ → Answers} {i : ℕ}
    (d : Presentation S D) (a : approximates F X) (c : Presentation T Y)
    (h : computes i X (characteristic Y)) (p b : ℕ) :
    ∃ s ∈ chain S D, b < longest (if p ≤ s then s else 0) (fun j =>
      bounded i (F s) j s = some (characteristic (T s) j)) := by
  have one (j : ℕ) : ∃ n : ℕ, ∀ s ≥ n,
      bounded i (F s) j s = some (characteristic (T s) j) := by
    obtain ⟨t,ht⟩ := (mem_eval_iff ..).mp (h j)
    obtain ⟨hh,hy⟩ := (bounded_iff ..).mp ht
    obtain ⟨m,hm⟩ := a (use (stage i (full X) j t).log)
    obtain ⟨n,hn⟩ := settles T Y c (j+1)
    refine ⟨max t (max m n), fun s hs => ?_⟩
    have eq := ((persistence i (full X) (F s) j t hh (hm s (by omega))).1 s).symm.trans
      (frozen i (full X) j t hh s (by omega))
    apply (bounded_iff ..).mpr
    unfold haltsAt
    rw [eq]
    refine ⟨hh,hy.trans ?_⟩
    simp [characteristic,bit,hn s (by omega) j (Nat.lt_succ_self _)]
  choose n hn using one
  obtain ⟨s,hs,ht⟩ := unbounded d (max p (max (b+1) (peak n (b+1))))
  refine ⟨s,ht,?_⟩
  rw [ite_eq_left (show p ≤ s by omega)]
  apply longest_gt (by omega)
  intro j hj
  exact hn j s (le_trans (lePeak (by omega : j < b+1)) (by omega))

theorem joinCE (a : Presentation B A) (d : Presentation S D) :
    Enumeration.CE (Oracle.join A D) := by
  apply enumerableUnion (fun s => Oracle.join (B s) (S s))
  refine ⟨?_,fun s => ((a.2.1 s).image _).union ((d.2.1 s).image _),?_,?_⟩
  · have cr := Primrec.nat_mod.comp (Primrec.snd (α := ℕ) (β := ℕ)) (.const 2)
    have cq := Primrec.nat_div.comp (Primrec.snd (α := ℕ) (β := ℕ)) (.const 2)
    apply Computable₂.mk
    apply (Computable.cond (Primrec.eq.decide.comp cr (.const 0)).to_comp
      (a.1.comp Computable.fst cq.to_comp) (d.1.comp Computable.fst cq.to_comp)).of_eq
    intro p
    have eq := congrFun (fullJoin (B p.1) (S p.1)) p.2
    by_cases e : p.2 % 2 = 0 <;> simpa [full,split,e] using eq.symm
  · intro s t h
    exact Set.union_subset_union (Set.image_mono (a.2.2.1 h)) (Set.image_mono (d.2.2.1 h))
  · ext x
    simp only [Oracle.join,Set.mem_iUnion,Set.mem_union,Set.mem_image]
    constructor
    · rintro (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
      · obtain ⟨s,m⟩ := (a.mem y).mp hy
        exact ⟨s,.inl ⟨y,m,rfl⟩⟩
      · obtain ⟨s,m⟩ := (d.mem y).mp hy
        exact ⟨s,.inr ⟨y,m,rfl⟩⟩
    · rintro ⟨s,⟨y,hy,rfl⟩|⟨y,hy,rfl⟩⟩
      · exact .inl ⟨y,(a.mem y).mpr ⟨s,hy⟩,rfl⟩
      · exact .inr ⟨y,(d.mem y).mpr ⟨s,hy⟩,rfl⟩

theorem sacksDensity : expectedDensity := by
  intro D C hd hc dc nc
  obtain ⟨S,T,B,A,d,c,a,_,w⟩ := construct D C hd hc
  have ad := cutApprox d (lengthAt S) (truth S D d).1
  have aa := cutApprox a id (fun u => ⟨u,fun _ h => h⟩)
  have ac := (upper S T B D C A d c a w).trans (joinLE (turingLE.refl C) dc)
  refine ⟨Oracle.join A D, joinCE a d, ⟨leJoinRight A D,?_⟩, joinLE ac dc, ?_⟩
  · intro ed
    obtain ⟨i,hi⟩ := (leJoinLeft A D).trans ed
    obtain ⟨b,hb⟩ := (boundsBoth d c a w nc i).2
    obtain ⟨s,hs,lt⟩ := exceeds d ad a hi (2*i+1) b
    exact (Nat.not_lt_of_ge (hb s hs)) lt
  · rintro ⟨i,hi⟩
    obtain ⟨b,hb⟩ := (boundsBoth d c a w nc i).1
    obtain ⟨s,hs,lt⟩ := exceeds d (splitApprox aa ad) c hi (2*i) b
    exact (Nat.not_lt_of_ge (hb s hs)) lt

end PC2D1.FND05.D01_09
