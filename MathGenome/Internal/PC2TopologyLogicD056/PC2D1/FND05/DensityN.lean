import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DensityN
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DensityStages

namespace PC2D1.FND05.Density
open TrueStages StageApprox Oracle
noncomputable section
open Classical
variable {S T B : Approx} {D C A : Set ℕ} {i s : ℕ}

theorem lePeak {f : ℕ → ℕ} {x n : ℕ} (h : x < n) : f x ≤ peak f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [peak]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with a|a
    · exact le_trans (ih a) (le_max_left _ _)
    · subst x
      exact le_max_right _ _

private theorem protect (h : Presentation S D) (a : Presentation B A)
    (w : Stages S T B) (p : finiteHigher S B D i) :
    ∃ n, ∀ s > n, s ∈ chain S D →
      ∀ t ≥ s, ∀ x < restraint S T B s i, x ∈ B t ↔ x ∈ B s := by
  have ex (j : ℕ) : ∃ b, j < i → ∀ t, t ∈ chain S D → ∀ y,
      marked S (k S B) t j y → pos t j y ≤ b := by
    by_cases hj : j < i
    · obtain ⟨b,hb⟩ := p j hj
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0,fun m => (hj m).elim⟩
  choose b hb using ex
  obtain ⟨n,hn⟩ := settles B A a (peak b i + 1)
  refine ⟨n,fun s ns hs t st x hx => ⟨?_,fun m => a.2.2.1 st m⟩⟩
  induction t, st using Nat.le_induction with
  | base => exact id
  | succ t st ih =>
    intro m
    rcases (w.entries t x).mp m with old|new
    · exact ih old
    obtain ⟨u,_,hu,j,_,y,_,mark,rfl,_,_,respect⟩ := new
    have anc := (iff_later h s).mp hs (t+1) (by omega)
    by_cases ji : j < i
    · have us : u ≤ s := le_trans (posGt u j y).le
        (le_trans hx.le (w.bounds s i).2.2)
      have tru := down h (TrueStages.restrict hu us (by omega : s ≤ t+1)) hs
      have small := le_trans (hb j ji u tru y mark) (lePeak ji)
      exact (hn s ns.le _ (Nat.lt_succ_of_le small)).mpr
        ((hn (t+1) (by omega) _ (Nat.lt_succ_of_le small)).mp m)
    · exact (Nat.not_le_of_lt hx (respect s (by omega) anc i (by omega))).elim

private theorem useQuery {l : Log} {q : ℕ × Bool} (m : q ∈ l)
    (e : q.1 % 2 = 0) : q.1 / 2 < aUse l := by
  induction l with
  | nil => simp at m
  | cons z l ih =>
    rcases List.mem_cons.mp m with rfl|m
    · simp [aUse,e]
    · exact lt_of_lt_of_le (ih m) (le_max_right _ _)

theorem fullJoin (A D : Set ℕ) : full (Oracle.join A D) = split (full A) (full D) := by
  funext n
  by_cases e : n % 2 = 0
  · have a : n ∈ Oracle.join A D ↔ n/2 ∈ A := by
      simp only [Oracle.join,Set.mem_union,Set.mem_image]
      constructor
      · rintro (⟨x,hx,eq⟩|⟨x,_,eq⟩)
        · rwa [show n/2 = x by omega]
        · omega
      · exact fun m => Or.inl ⟨_,m,by omega⟩
    simp [full,split,e,bit,a]
  · have d : n ∈ Oracle.join A D ↔ n/2 ∈ D := by
      simp only [Oracle.join,Set.mem_union,Set.mem_image]
      constructor
      · rintro (⟨x,_,eq⟩|⟨x,hx,eq⟩)
        · omega
        · rwa [show n/2 = x by omega]
      · exact fun m => Or.inr ⟨_,m,by omega⟩
    simp [full,split,e,bit,d]

private theorem permanent (hs : s ∈ chain S D)
    (a : ∀ x < restraint S T B s i, x ∈ A ↔ x ∈ B s)
    (x : ℕ) (hx : x < ell S T B s i) :
    characteristic (T s) x ∈ phi i (Oracle.join A D) x ∧
    stage i (testN S B s) x s ∈ finish i (full (Oracle.join A D)) x := by
  have run : bounded i (testN S B s) x s = some (characteristic (T s) x) :=
    longest_ok (p := fun j => bounded i (testN S B s) j s =
      some (characteristic (T s) j)) (b := if 2*i ≤ s then s else 0) hx
  obtain ⟨halt,out⟩ := (bounded_iff _ _ _ _ _).mp run
  have ok : agrees (full (Oracle.join A D)) (stage i (testN S B s) x s).log := by
    rw [fullJoin]
    intro q m
    have v := stage_agrees i (testN S B s) x s q m
    by_cases e : q.1 % 2 = 0
    · have r : aUse (stage i (testN S B s) x s).log ≤ restraint S T B s i :=
        lePeak (f := fun j => aUse (stage i (testN S B s) j s).log) hx
      have lt := lt_of_lt_of_le (useQuery m e) r
      have b : q.1 / 2 < s := by
        by_contra bad
        simp [testN,split,cut,e,bad] at v
      simpa [testN,split,cut,e,b,full,bit,a _ lt] using v
    · have b : q.1 / 2 < lengthAt S s := by
        by_contra bad
        simp [testN,split,cut,e,bad] at v
      simpa [testN,split,cut,e,b,full,bit,hs _ b] using v
  have eq := replay_halt _ _ _ _ _ halt ok s
  have fin := (mem_finish_iff _ _ _ _).mpr ⟨s,by unfold haltsAt; rw [← eq]; exact halt,eq.symm⟩
  exact ⟨(Part.mem_map_iff _).mpr ⟨_,fin,out⟩,fin⟩

open OracleBlocks FND04 PairData Pair
open private ordinaryGen from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D01_07

/-- Search a decidable chain for a witness and read a uniformly computable bit. -/
theorem chainSearch {U : Set ℕ} {P : ℕ → ℕ → Prop}
    (g : Presentation T C) (p : E fun z : ℕ × ℕ => P z.1 z.2)
    (ex : ∀ x, ∃ s, s ∈ U ∧ P x s)
    (ok : ∀ x s, s ∈ U → P x s → characteristic (T s) x = characteristic C x) :
    turingLE C U := by
  let good := fun z => sndT z = 1 ∧ P (fstT (fstT z)) (sndT (fstT z))
  have cg : E good := by
    unfold E at p
    refine (E.eq sndT_pr.to_comp (.const 1)).and ?_
    unfold E
    have cp := p.comp (((fstT_pr.comp fstT_pr).to_comp).pair (sndT_pr.comp fstT_pr).to_comp)
    exact cp
  let check := fun z => if good z then (0 : ℕ) else 1
  have cc : Computable check := by
    unfold E at cg
    exact (Computable.cond cg (.const 0) (.const 1)).of_eq fun z => by
      by_cases m : good z <;> simp [check,m]
  have read : Computable fun z => characteristic (T (sndT z)) (fstT z) :=
    (Computable.cond (g.1.comp sndT_pr.to_comp fstT_pr.to_comp)
      (.const 1) (.const 0)).of_eq fun z => by unfold characteristic; cases bit _ _ <;> rfl
  have trial := ((Generated.pr _ Primrec.id).pair
    ((Generated.pr _ sndT_pr).bind .ask)).bind (ordinaryGen cc)
  obtain ⟨e,he⟩ := (((Generated.pr _ Primrec.id).pair (generatedSearch _ trial)).bind
    (ordinaryGen read)).uniform
  refine ⟨e,fun x => ?_⟩
  let f := fun s => Part.some (decide (s ∈ U ∧ P x s))
  have eq : phi e U x = (Nat.rfind f).bind fun s => Part.some (characteristic (T s) x) := by
    rw [he]
    have test (s : ℕ) : (Part.some (check (pairT (pairT x s) (characteristic U s)))).map
        (fun v => decide (v = 0)) = f s := by
      by_cases a : s ∈ U <;> by_cases b : P x s <;>
        simp [f,check,good,characteristic,bit,a,b]
    simp only [search,Part.bind_some,Part.map_some,id_eq,Machine.right]
    have t := fun s => (show Part.some (decide
      (check (pairT (pairT x s) (characteristic U s)) = 0)) = f s from test s)
    simp only [t]
    simp only [Part.bind_map,Machine.left,Machine.right]
  rw [eq]
  obtain ⟨s,hs⟩ := ex x
  have dom : (Nat.rfind f).Dom := Nat.rfind_dom.mpr
    ⟨s,by simp [f,hs],fun {_} _ => trivial⟩
  obtain ⟨m,hm⟩ := Part.dom_iff_mem.mp dom
  have goodm : m ∈ U ∧ P x m := by simpa [f] using (Nat.mem_rfind.mp hm).1
  exact Part.mem_bind_iff.mpr ⟨m,hm,by rw [ok x m goodm.1 goodm.2]; exact Part.mem_some _⟩

theorem negative : expectedN := by
  intro S T B D C A h g a w nonred i p
  obtain ⟨n,hn⟩ := protect h a w p
  have fixed (s) (ns : n < s) (hs : s ∈ chain S D) :
      ∀ x < restraint S T B s i, x ∈ A ↔ x ∈ B s := by
    intro x hx
    rw [a.mem]
    constructor
    · rintro ⟨t,ht⟩
      exact (hn s ns hs (max s t) (le_max_left _ _) x hx).mp
        (a.2.2.1 (le_max_right _ _) ht)
    · exact fun m => ⟨s,m⟩
  have runs (s) (ns : n < s) (hs : s ∈ chain S D) := permanent hs (fixed s ns hs)
  refine ⟨⟨n,fun s ns hs => ⟨hn s ns hs,fixed s ns hs,runs s ns hs⟩⟩,?_⟩
  have lengths : ∃ l, ∀ s, s ∈ chain S D → ell S T B s i ≤ l := by
    by_contra bad
    have big (b : ℕ) : ∃ s, s ∈ chain S D ∧ b < ell S T B s i := by
      by_contra no
      exact bad ⟨b,fun s hs => le_of_not_gt fun m => no ⟨s,hs,m⟩⟩
    apply nonred
    refine turingLE.trans ?_ (decideChain h)
    apply chainSearch (P := fun x s => n < s ∧ x < ell S T B s i) g
    · exact (E.lt (.const n) Computable.snd).and
        (E.lt Computable.fst (w.effectiveN.comp Computable.snd (.const i)))
    · intro x
      obtain ⟨s,hs,m⟩ := big (max n x)
      have b := (w.bounds s i).1
      exact ⟨s,hs,by omega,by omega⟩
    · rintro x s hs ⟨ns,hx⟩
      obtain ⟨u,hu⟩ := settles T C g (x+1)
      obtain ⟨t,ht,m⟩ := big (max u (max n x))
      have b := (w.bounds t i).1
      have eq := Part.mem_unique (runs s ns hs x hx).1
        (runs t (by omega) ht x (by omega)).1
      rw [eq]
      simp [characteristic,bit,hu t (by omega) x (by omega)]
  obtain ⟨l,hl⟩ := lengths
  have uses (x : ℕ) : ∃ b, ∀ z ∈ finish i (full (Oracle.join A D)) x, aUse z.log ≤ b := by
    by_cases ex : ∃ z, z ∈ finish i (full (Oracle.join A D)) x
    · obtain ⟨z,hz⟩ := ex
      exact ⟨aUse z.log,fun y hy => by rw [Part.mem_unique hy hz]⟩
    · exact ⟨0,fun z hz => (ex ⟨z,hz⟩).elim⟩
  choose b hb using uses
  refine ⟨⟨l,hl⟩,max n (peak b l),fun s hs => ?_⟩
  rcases le_or_gt s n with sn|ns
  · exact le_trans (w.bounds s i).2.2 (le_trans sn (le_max_left _ _))
  · apply le_trans _ (le_max_right _ _)
    unfold restraint
    apply peak_le
    intro x hx
    exact le_trans (hb x _ (runs s ns hs x hx).2) (lePeak (lt_of_lt_of_le hx (hl s hs)))

end
end PC2D1.FND05.Density
