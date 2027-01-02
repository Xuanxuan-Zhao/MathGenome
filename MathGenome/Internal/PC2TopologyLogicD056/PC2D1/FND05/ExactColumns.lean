import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ExactColumns
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DegreeOrder

namespace PC2D1.FND05.Oracle.ExactColumns
open FND04.PairData FND04.Pair OracleBlocks StringCodes
noncomputable section
open Classical

private theorem stable {e x y : ℕ} {X : Set ℕ} (h : y ∈ phi e X x) :
    ∃ u, ∀ Y : Set ℕ, (∀ k < u, k ∈ Y ↔ k ∈ X) → y ∈ phi e Y x := by
  obtain ⟨s,hs⟩ := (mem_eval_iff ..).mp h
  have hh := ((bounded_iff ..).mp hs).1
  refine ⟨use (stage e (full X) x s).log, fun Y hy => ?_⟩
  have hp := persistence e _ (full Y) _ _ hh (by
    intro k hk
    simp [full,bit,hy k hk])
  unfold phi at *
  rwa [← hp.2.2.1]

private structure StatePair where
  b : ℕ
  L : Set ℕ
  R : Set ℕ

private def Next (D : Set ℕ) (n : ℕ) (p q : StatePair) :=
  p.b ≤ q.b ∧ Extends n p.b p.L q.L ∧ Extends n p.b p.R q.R ∧
  (∀ k, fstT k = n → q.b ≤ k →
    (k ∈ q.L ↔ sndT k ∈ D) ∧ (k ∈ q.R ↔ sndT k ∈ D)) ∧
  Decision n q.b q.L q.R

private theorem stepExists (D : Set ℕ) (n : ℕ) (p : StatePair) :
    ∃ q, Next D n p q := by
  suffices ∃ b L R, p.b ≤ b ∧ Extends n p.b p.L L ∧ Extends n p.b p.R R ∧
      Decision n b L R by
    obtain ⟨b,L,R,hb,hl,hr,hd⟩ := this
    let fill := fun X : Set ℕ => {k | if fstT k = n ∧ b ≤ k then sndT k ∈ D else k ∈ X}
    have keep : ∀ X, Extends n b X (fill X) := by
      intro X k hk
      simp [fill, show ¬(fstT k = n ∧ b ≤ k) by omega]
    have transfer : ∀ X Y, Extends n b (fill X) Y → Extends n b X Y :=
      fun X Y h k hk => (h k hk).trans (keep X k hk)
    refine ⟨⟨b,fill L,fill R⟩,hb,?_,?_,?_,?_⟩
    · exact fun k hk => (keep L k (by omega)).trans (hl k hk)
    · exact fun k hk => (keep R k (by omega)).trans (hr k hk)
    · intro k hk h
      change b ≤ k at h
      simp [fill,hk,h]
    · rcases hd with ⟨x,y,z,h,a,c⟩ | h
      · exact Or.inl ⟨x,y,z,h,fun Y t => a Y (transfer L Y t),
          fun Z t => c Z (transfer R Z t)⟩
      · exact Or.inr fun Y Z t u => h Y Z (transfer L Y t) (transfer R Z u)
  by_cases h : ∀ Y Z, Extends n p.b p.L Y → Extends n p.b p.R Z →
      ∀ x y z, y ∈ phi (fstT n) Y x → z ∈ phi (sndT n) Z x → y = z
  · exact ⟨p.b,p.L,p.R,le_rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,Or.inr h⟩
  push Not at h
  obtain ⟨L,R,hl,hr,x,y,z,a,c,ne⟩ := h
  obtain ⟨u,hu⟩ := stable a
  obtain ⟨v,hv⟩ := stable c
  exact ⟨p.b+u+v,L,R,by omega,hl,hr,Or.inl ⟨x,y,z,ne,
    fun Y t => hu Y fun k hk => t k (Or.inr (by omega)),
    fun Z t => hv Z fun k hk => t k (Or.inr (by omega))⟩⟩

private def Correct (A : ℕ → Set ℕ) (B : Set ℕ) :=
  ∀ i, ∃ b, ∀ x ≥ b, pairT i x ∈ B ↔ x ∈ A i

private theorem build (A : ℕ → Set ℕ) :
    ∃ B C, Correct A B ∧ Correct A C ∧ ∀ n, ∃ b, Decision n b B C := by
  choose nextP hn using fun n => stepExists (A n) n
  let p : ℕ → StatePair := Nat.rec ⟨0,∅,∅⟩ nextP
  have step : ∀ n, Next (A n) n (p n) (p (n+1)) := fun n => hn n (p n)
  let lim := fun F : StatePair → Set ℕ => {k | k ∈ F (p (fstT k + 1))}
  have fixed : ∀ F : StatePair → Set ℕ,
      (∀ n, Extends n (p n).b (F (p n)) (F (p (n+1)))) →
      ∀ n, Extends n (p n).b (F (p n)) (lim F) := by
    intro F h n k hk
    have mono : Monotone (fun i => (p i).b) := monotone_nat_of_le_succ fun i => (step i).1
    have chain : ∀ i j, i ≤ j → (fstT k < i ∨ k < (p i).b) →
        (k ∈ F (p j) ↔ k ∈ F (p i)) := by
      intro i j hij hi
      induction j, hij using Nat.le_induction with
      | base => rfl
      | succ j ij ih =>
        have hb : (p i).b ≤ (p j).b := mono ij
        exact (h j k (by omega)).trans ih
    rcases le_total n (fstT k+1) with a|a
    · exact chain _ _ a hk
    · exact (chain _ _ a (Or.inl (by omega))).symm
  have l := fixed StatePair.L fun i => (step i).2.1
  have r := fixed StatePair.R fun i => (step i).2.2.1
  have corr : ∀ i x, (p (i+1)).b ≤ x →
      (pairT i x ∈ lim StatePair.L ↔ x ∈ A i) ∧
      (pairT i x ∈ lim StatePair.R ↔ x ∈ A i) := by
    intro i x hx
    have t := (step i).2.2.2.1 (pairT i x) (by simp)
      (hx.trans (by unfold pairT; omega))
    simpa [lim] using t
  refine ⟨_,_,fun i => ⟨_,fun x hx => (corr i x hx).1⟩,
    fun i => ⟨_,fun x hx => (corr i x hx).2⟩,fun i => ⟨(p (i+1)).b,?_⟩⟩
  have tr : ∀ X Y Z, Extends (i+1) (p (i+1)).b X Y →
      Extends i (p (i+1)).b Y Z → Extends i (p (i+1)).b X Z :=
    fun _ _ _ h g k hk => (g k hk).trans (h k (by omega))
  rcases (step i).2.2.2.2 with ⟨x,y,z,h,a,c⟩|h
  · exact Or.inl ⟨x,y,z,h,fun Y t => a Y (tr _ _ _ (l _) t),
      fun Z t => c Z (tr _ _ _ (r _) t)⟩
  · exact Or.inr fun Y Z t u => h Y Z (tr _ _ _ (l _) t) (tr _ _ _ (r _) u)

private def table (f : ℕ → ℕ) (n : ℕ) := code ((List.range n).map f)

private theorem lookup (f : ℕ → ℕ) {n i : ℕ} (hi : i < n) :
    read (table f n) i = f i := by
  simp [table,read_code,List.getD_eq_getElem?_getD,hi]

private theorem charEq {X Y : Set ℕ} {i j : ℕ} (h : i ∈ X ↔ j ∈ Y) :
    characteristic X i = characteristic Y j := by simp [characteristic,bit,h]

private theorem pre {X : Set ℕ} {f g : ℕ → ℕ} (h : functionReducible f X)
    (hg : Primrec g) : functionReducible (fun i => f (g i)) X := by
  obtain ⟨e,he⟩ := h
  obtain ⟨a,ha⟩ := basic.1 _ hg
  obtain ⟨c,_,hc⟩ := OraclePrograms.strictComposition
  exact ⟨c a e, fun i => by rw [hc,ha,Part.bind_some]; exact he _⟩

private theorem patch {X Y : Set ℕ} {f : ℕ → ℕ} {b : ℕ}
    (h : functionReducible f X) (ha : ∀ i ≥ b, characteristic Y i = f i) :
    turingLE Y X := by
  obtain ⟨e,he⟩ := h
  let t := table (characteristic Y) b
  have pr : Primrec (fun z => if fstT z < b then read t (fstT z) else sndT z) :=
    Primrec.ite (Primrec.nat_lt.comp fstT_pr (.const b))
      (read_pr.comp (.const t) fstT_pr) sndT_pr
  have ge : Generated (phi e) := Uniform.generated ⟨e, fun _ _ => rfl⟩
  obtain ⟨d,hd⟩ := (((Generated.pr _ Primrec.id).pair ge).bind (.pr _ pr)).uniform
  refine ⟨d,fun i => ?_⟩
  simp only [hd,Part.bind_some,Part.eq_some_iff.mpr (he i),Part.map_some,Part.bind_some]
  by_cases hi : i < b
  · simp [t,hi,lookup _ hi]
  · simp [hi,ha i (by omega)]

private theorem columns {A : ℕ → Set ℕ} {X : Set ℕ} (h : Correct A X) :
    Columns A X := by
  intro i
  refine ⟨?_,h i⟩
  obtain ⟨b,hb⟩ := h i
  exact patch (b := b) (pre (turingLE.refl X) (pairT_pr.comp (.const i) .id))
    fun x hx => charEq (hb x hx).symm

private def col (X : Set ℕ) (i : ℕ) : Set ℕ := {x | pairT i x ∈ X}

private theorem earlier {A : ℕ → Set ℕ} {X : Set ℕ} (h : Correct A X)
    (inc : ∀ i, turingLE (A i) (A (i+1))) (n : ℕ) :
    ∀ i < n, turingLE (col X i) (A n) := by
  intro i hi
  obtain ⟨b,hb⟩ := h i
  have t : turingLE (col X i) (A i) :=
    patch (b := b) (turingLE.refl _) fun x hx => charEq (hb x hx)
  have le : i ≤ n := hi.le
  clear hi
  induction n, le using Nat.le_induction with
  | base => exact t
  | succ j _ ih => exact ih.trans (inc j)

-- Only the first n program numbers are stored. Elsewhere use a total default.
private theorem partialColumns {X D : Set ℕ} {n : ℕ}
    (h : ∀ i < n, turingLE (col X i) D) :
    ∃ f, functionReducible f D ∧ ∀ k, fstT k < n → f k = characteristic X k := by
  obtain ⟨a,ha⟩ := basic.2
  have all : ∀ i, ∃ e, ∀ x, (phi e D x).Dom ∧
      (i < n → characteristic (col X i) x ∈ phi e D x) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨e,he⟩ := h i hi
      exact ⟨e,fun x => ⟨Part.dom_iff_mem.mpr ⟨_,he x⟩, fun _ => he x⟩⟩
    · exact ⟨a,fun x => ⟨by rw [ha]; trivial,fun t => (hi t).elim⟩⟩
  choose e he using all
  let idx := fun i => if i < n then read (table e n) i else a
  have ip : Primrec idx := Primrec.ite (Primrec.nat_lt.comp .id (.const n))
    (read_pr.comp (.const _) .id) (.const _)
  have dom : ∀ k, (phi (idx (fstT k)) D (sndT k)).Dom := by
    intro k
    by_cases hk : fstT k < n
    · simpa [idx,hk,lookup e hk] using (he (fstT k) (sndT k)).1
    · simp [idx,hk,ha]
  obtain ⟨u,hu⟩ := OraclePrograms.universal
  let f := fun k => (phi (idx (fstT k)) D (sndT k)).get (dom k)
  have mem : ∀ k, f k ∈ phi (idx (fstT k)) D (sndT k) := fun k => ⟨dom k,rfl⟩
  obtain ⟨d,hd⟩ := basic.1 _ (pairT_pr.comp (ip.comp fstT_pr) sndT_pr)
  obtain ⟨c,_,hc⟩ := OraclePrograms.strictComposition
  refine ⟨f,⟨c d u,fun k => by rw [hc,hd,Part.bind_some,hu]; exact mem k⟩,?_⟩
  intro k hk
  have m := mem k
  simp only [idx,ite_eq_left hk,lookup e hk] at m
  exact (Part.mem_unique m ((he _ _).2 hk)).trans
    (charEq (by change pairT (fstT k) (sndT k) ∈ X ↔ _; rw [(reconstruction k).1]))

-- On unrestricted positions read a proposed finite string, padded by zeros.
private def candidate (n b : ℕ) (X : Set ℕ) (v : ℕ) : Set ℕ :=
  {k | if k < b then k ∈ X else if fstT k < n then k ∈ X else read v k = 1}

private theorem compatible (n b : ℕ) (X : Set ℕ) (v : ℕ) :
    Extends n b X (candidate n b X v) := by
  intro k hk
  by_cases t : k < b
  · simp [candidate,t]
  · simp [candidate,t,hk.resolve_right t]

private theorem cover {n b e x y : ℕ} {X Y : Set ℕ} (h : Extends n b X Y)
    (hy : y ∈ phi e Y x) : ∃ v, y ∈ phi e (candidate n b X v) x := by
  obtain ⟨u,hu⟩ := stable hy
  refine ⟨table (characteristic Y) u,hu _ ?_⟩
  intro k hk
  by_cases t : fstT k < n ∨ k < b
  · exact (compatible _ _ _ _ _ t).trans (h _ t).symm
  · simp [candidate,show ¬ k < b by omega,show ¬ fstT k < n by omega,
      lookup _ hk,characteristic,bit]

private theorem candidatePrograms {n : ℕ} {X D : Set ℕ} (b : ℕ)
    (h : ∀ i < n, turingLE (col X i) D) :
    ∃ d : ℕ → ℕ, Primrec d ∧ ∀ v, computes (d v) D (characteristic (candidate n b X v)) := by
  obtain ⟨f,⟨e,he⟩,hf⟩ := partialColumns h
  let t := table (characteristic X) b
  let key := fun z => sndT (fstT z)
  let out := fun z => if key z < b then read t (key z)
    else if fstT (key z) < n then sndT z
    else if read (fstT (fstT z)) (key z) = 1 then 1 else 0
  have kp : Primrec key := sndT_pr.comp fstT_pr
  have op : Primrec out :=
    Primrec.ite (Primrec.nat_lt.comp kp (.const b)) (read_pr.comp (.const t) kp)
      (Primrec.ite (Primrec.nat_lt.comp (fstT_pr.comp kp) (.const n)) sndT_pr
        (Primrec.ite (Primrec.eq.comp (read_pr.comp (fstT_pr.comp fstT_pr) kp)
          (.const 1)) (.const 1) (.const 0)))
  have ge : Generated (phi e) := Uniform.generated ⟨e,fun _ _ => rfl⟩
  have g := (Generated.pr _ sndT_pr).bind ge
  obtain ⟨d,dp,hd⟩ := (((Generated.pr _ Primrec.id).pair g).bind (.pr _ op)).uniform.parameters
  refine ⟨d,dp,fun v k => ?_⟩
  simp only [hd,id_eq,Part.bind_some,Machine.left,Machine.right,
    Part.eq_some_iff.mpr (he k),Part.map_some,out,key]
  by_cases a : k < b
  · simp [a,t,lookup _ a,characteristic,bit,candidate]
  by_cases c : fstT k < n
  · simp [a,c,hf k c,characteristic,bit,candidate]
  by_cases r : read v k = 1 <;> simp [a,c,r,characteristic,bit,candidate]

private theorem branches {n : ℕ} {X D : Set ℕ} (b : ℕ)
    (h : ∀ i < n, turingLE (col X i) D) :
    ∃ i, ∀ x v, phi i D (pairT x v) = phi (fstT n) (candidate n b X v) x := by
  obtain ⟨d,dp,hd⟩ := candidatePrograms b h
  obtain ⟨sub,sp,hs⟩ := OraclePrograms.substitution
  obtain ⟨u,hu⟩ := OraclePrograms.universal
  obtain ⟨a,ha⟩ := basic.1 _ (pairT_pr.comp
    (sp.comp (dp.comp sndT_pr) (.const (fstT n))) fstT_pr)
  obtain ⟨c,_,hc⟩ := OraclePrograms.strictComposition
  refine ⟨c a u,fun x v => ?_⟩
  rw [hc,ha,Part.bind_some,hu,Machine.right,Machine.left,hs _ _ _ _ (hd v)]

private theorem searchExists {n : ℕ} {X D : Set ℕ} (b : ℕ)
    (h : ∀ i < n, turingLE (col X i) D) : Search n b X D := by
  obtain ⟨i,hi⟩ := branches b h
  obtain ⟨race,_,hr⟩ := OraclePrograms.dovetail
  obtain ⟨a,ha⟩ := basic.1 _ sndT_pr
  obtain ⟨c,_,hc⟩ := OraclePrograms.strictComposition
  refine ⟨c (race i) a,fun x => ?_⟩
  have ok : ∀ y ∈ phi (c (race i) a) D x, ∃ Y, Extends n b X Y ∧ y ∈ phi (fstT n) Y x := by
    intro y hy
    rw [hc] at hy
    obtain ⟨z,hz,hy⟩ := Part.mem_bind_iff.mp hy
    have eq : y = sndT z := by simpa [ha] using hy
    have run := (hr i D x).2 z hz
    rw [hi] at run
    exact ⟨_,compatible n b X (fstT z),eq.symm ▸ run⟩
  refine ⟨⟨?_,?_⟩,ok⟩
  · intro hd
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨Y,t,r⟩ := ok y hy
    exact ⟨Y,t,Part.dom_iff_mem.mpr ⟨_,r⟩⟩
  · rintro ⟨Y,t,r⟩
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp r
    obtain ⟨v,hv⟩ := cover t hy
    have rd := (hr i D x).1.mpr ⟨v,by rw [hi]; exact Part.dom_iff_mem.mpr ⟨_,hv⟩⟩
    obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp rd
    rw [hc]
    exact Part.dom_iff_mem.mpr ⟨sndT z,Part.mem_bind_iff.mpr
      ⟨z,hz,by rw [ha]; exact Part.mem_some _⟩⟩

private theorem common {n b : ℕ} {B C D : Set ℕ} {f : ℕ → ℕ}
    (dec : Decision n b B C) (s : Search n b B D)
    (hb : computes (fstT n) B f) (hc : computes (sndT n) C f) :
    functionReducible f D := by
  have l : Extends n b B B := fun _ _ => Iff.rfl
  have r : Extends n b C C := fun _ _ => Iff.rfl
  rcases dec with ⟨x,y,z,ne,a,c⟩|agree
  · exact (ne ((Part.mem_unique (a B l) (hb x)).trans
      (Part.mem_unique (hc x) (c C r)))).elim
  obtain ⟨d,hd⟩ := s
  refine ⟨d,fun x => ?_⟩
  have dom := (hd x).1.mpr ⟨B,l,Part.dom_iff_mem.mpr ⟨_,hb x⟩⟩
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp dom
  obtain ⟨Y,t,h⟩ := (hd x).2 y hy
  exact (agree Y C t r x y (f x) h (hc x)) ▸ hy

end
end PC2D1.FND05.Oracle.ExactColumns

namespace PC2D1.FND05.Oracle
open FND04.PairData ExactColumns

theorem exactColumns : ExactColumns.statement := by
  intro A inc
  obtain ⟨B,C,l,r,h⟩ := build A
  have stages : ∀ n, ∃ b, Decision n b B C ∧ Search n b B (A n) := by
    intro n
    obtain ⟨b,d⟩ := h n
    exact ⟨b,d,searchExists b (earlier l inc n)⟩
  refine ⟨B,C,columns l,columns r,stages,?_⟩
  intro e j f he hj
  obtain ⟨b,d,s⟩ := stages (pairT e j)
  exact common d s (by simpa using he) (by simpa using hj)

end PC2D1.FND05.Oracle
