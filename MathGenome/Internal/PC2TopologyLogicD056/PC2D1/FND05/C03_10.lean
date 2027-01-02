import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_10
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.SplitTree

namespace PC2D1.FND05.C03_10
open SequenceTrees BinaryTrees SplitTree
open scoped List
noncomputable section

def Proper (s t : BitWord) := s <+: t ∧ s.length < t.length

theorem reflectAux (T : Embedding) (u s t : BitWord)
    (h : T.node (u ++ s) <+: T.node (u ++ t)) : s <+: t := by
  induction s generalizing u t with
  | nil => exact List.nil_prefix
  | cons a s ih =>
    cases t with
    | nil =>
      rw [List.append_nil] at h
      have g := (T.mono (List.prefix_append u (a :: s))).2
      have l := h.length_le
      simp at g
      omega
    | cons b t =>
      have p : T.node (u ++ [a]) <+: T.node (u ++ a :: s) :=
        (T.mono ⟨s, by simp⟩).1
      have q : T.node (u ++ [b]) <+: T.node (u ++ b :: t) :=
        (T.mono ⟨t, by simp⟩).1
      have c := List.prefix_or_prefix_of_prefix (p.trans h) q
      have e : a = b := by
        cases a <;> cases b
        · rfl
        · exact (c.elim (T.separates u).1 (T.separates u).2).elim
        · exact (c.elim (T.separates u).2 (T.separates u).1).elim
        · rfl
      subst b
      exact List.cons_prefix_cons.mpr ⟨rfl,ih (u ++ [a]) t (by simpa using h)⟩

theorem reflectStep (T : Embedding) {s t : BitWord}
    (h : Proper (T.node s) (T.node t)) : Proper s t := by
  have p := reflectAux T [] s t h.1
  refine ⟨p,lt_of_not_ge fun l => ?_⟩
  exact (Nat.ne_of_lt h.2) (congrArg (fun v => (T.node v).length) (p.eq_of_length_le l))

theorem chainLimit (w : ℕ → BitWord) (hw : ∀ n, Proper (w n) (w (n+1))) :
    ∃ P : Cantor, ∀ n, P ∈ SequenceTrees.cylinder (w n) := by
  have len (n) : n ≤ (w n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (hw n).2
  let P : Cantor := fun i => (w (i+1))[i]'(len (i+1))
  refine ⟨P,fun n => ?_⟩
  change initial P (w n).length = w n
  apply List.ext_getElem (by simp)
  intro i hi hj
  have m := @monoChain w (fun j => (hw j).1)
  rcases Nat.le_total (i+1) n with h | h
  · simpa [initial,P] using (m h).getElem (len (i+1))
  · simpa [initial,P] using ((m h).getElem hj).symm

theorem fusion (T : ℕ → Embedding)
    (sub : ∀ n, Subtree (T (n+1)) (T n))
    (grow : ∀ n, Proper ((T n).node []) ((T (n+1)).node [])) :
    ∃ P : Cantor, ∀ k, Path (T k) P := by
  obtain ⟨P,hP⟩ := chainLimit (fun n => (T n).node []) grow
  refine ⟨P,fun k => ?_⟩
  have nested (n) : Set.range (T (k+n)).node ⊆ Set.range (T k).node := by
    induction n with
    | zero => exact Set.Subset.rfl
    | succ n ih => exact Set.Subset.trans (sub (k+n)).1 ih
  have ex (n) : ∃ s, (T k).node s = (T (k+n)).node [] := nested n ⟨[],rfl⟩
  choose w ew using ex
  have hw (n) : Proper (w n) (w (n+1)) := by
    apply reflectStep (T k)
    rw [ew,ew]
    exact grow (k+n)
  obtain ⟨a,ha⟩ := chainLimit w hw
  refine ⟨a,fun n => ?_⟩
  have len : n ≤ (w n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (hw n).2
  have p : initial a n <+: w n := by
    have e : initial a (w n).length = w n := ha n
    exact e ▸ (show initial a n <+: initial a (w n).length from
      monoChain (initial a) (fun j => by rw [initStep]; simp) len)
  apply below ((T k).mono p).1
  rw [ew]
  exact hP _

def Listed (e : ℕ) (P : Cantor) :=
  Oracle.computes e ∅ (Oracle.characteristic (asSet P))

theorem uniqueListed {e P Q} (hp : Listed e P) (hq : Listed e Q) : P = Q := by
  funext i
  have h := Part.mem_unique (hp i) (hq i)
  have c := (charZero (asSet P) i).symm.trans
    ((congrArg (· = 0) h).to_iff.trans (charZero (asSet Q) i))
  exact Bool.eq_iff_iff.mpr (not_iff_not.mp c)

theorem avoid (S : Embedding) (e : ℕ) :
    ∃ b : Bool, ∀ P : Cantor, P ∈ SequenceTrees.cylinder (S.node [b]) → ¬ Listed e P := by
  by_cases h : ∃ P : Cantor, P ∈ SequenceTrees.cylinder (S.node [false]) ∧ Listed e P
  · obtain ⟨P,hp,l⟩ := h
    refine ⟨true,fun Q hq r => ?_⟩
    have eq := uniqueListed l r
    subst Q
    have a : initial P (S.node [false]).length = S.node [false] := hp
    have b : initial P (S.node [true]).length = S.node [true] := hq
    have m := @monoChain (initial P) (fun j => by rw [initStep]; simp)
    rcases Nat.le_total (S.node [false]).length (S.node [true]).length with p | p
    · apply (S.separates []).1
      have u := m p
      rw [a,b] at u
      exact u
    · apply (S.separates []).2
      have u := m p
      rw [a,b] at u
      exact u
  · exact ⟨false,fun P hp l => h ⟨P,hp,l⟩⟩

def Meets (e : ℕ) (P : Cantor) : Prop :=
  ¬ Listed e P ∧ ∀ f, Oracle.computes e (asSet P) f →
    Computable f ∨ Oracle.turingLE (asSet P) (OracleBlocks.graph f)

theorem stage (e : ℕ) (T : Embedding) :
    ∃ U : Embedding, Subtree U T ∧ Proper (T.node []) (U.node []) ∧
      ∀ P, Path U P → Meets e P := by
  obtain ⟨S,st,d⟩ := thinning T e
  obtain ⟨b,hb⟩ := avoid S e
  obtain ⟨U,us,hu⟩ := cone S [b]
  refine ⟨U,⟨Set.Subset.trans us.1 st.1,fun P p => st.2 P (us.2 P p)⟩,?_,?_⟩
  · obtain ⟨s,hs⟩ := st.1 (Set.mem_range_self (f := S.node) [])
    have p := (T.mono (List.nil_prefix : [] <+: s)).1
    rw [hs] at p
    rw [hu,List.append_nil]
    exact ⟨p.trans (S.grows [] b).1,lt_of_le_of_lt p.length_le (S.grows [] b).2⟩
  · intro P hp
    refine ⟨hb P ?_,fun f => d P f (us.2 P hp)⟩
    obtain ⟨a,ha⟩ := hp
    simpa [hu,initial] using ha 0

def fullTree : Embedding where
  node := id
  effective := Computable.id
  grows := fun s b => ⟨List.prefix_append _ _,by simp⟩
  separates := fun s => by simp

theorem allStages : ∃ P : Cantor, ∀ e, Meets e P := by
  choose step h using stage
  let T : ℕ → Embedding := Nat.rec fullTree step
  obtain ⟨P,hp⟩ := fusion T (fun n => (h n (T n)).1) (fun n => (h n (T n)).2.1)
  exact ⟨P,fun n => (h n (T n)).2.2 P (hp (n+1))⟩

theorem fromGraph {A B : Set ℕ}
    (h : Oracle.turingLE A (OracleBlocks.graph (Oracle.characteristic B))) :
    Oracle.turingLE A B := by
  obtain ⟨e,he⟩ := h
  obtain ⟨q,hq⟩ := OracleBlocks.basic.2
  have self : Oracle.computes q B (Oracle.characteristic B) := by
    intro i
    rw [hq]
    exact Part.mem_some _
  obtain ⟨g,_,hg⟩ := OracleBlocks.sequences.2.2.2
  obtain ⟨sub,_,hs⟩ := OraclePrograms.substitution
  refine ⟨sub (g q) e,fun i => ?_⟩
  rw [hs _ _ _ _ (hg _ _ _ self)]
  exact he i

theorem minimalNonzeroDegree : Expected.minimalNonzeroDegree := by
  obtain ⟨P,h⟩ := allStages
  refine ⟨asSet P,?_,?_⟩
  · intro c
    obtain ⟨e,he⟩ := Rel.ofComp (X := ∅) c
    exact (h e).1 he
  · rintro B ⟨e,he⟩
    exact ((h e).2 _ he).imp_right fromGraph

end
end PC2D1.FND05.C03_10
