import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BlockClosure
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01

namespace PC2D1.FND05.BlockClosure
open FND04 PairData Pair Oracle OracleBlocks Hierarchy
noncomputable section
variable {X D : Set ℕ} {f g : ℕ → ℕ}

private theorem liftF (h : functionReducible f X) :
    ∃ F : Family, Uniform F ∧ ∀ x, F X x = Part.some (f x) := by
  obtain ⟨e, he⟩ := h
  exact ⟨phi e, ⟨e, fun _ _ => rfl⟩, fun x => Part.eq_some_iff.mpr (he x)⟩

private theorem lowerF {F : Family} (h : Uniform F)
    (e : ∀ x, F X x = Part.some (f x)) : functionReducible f X := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun x => Part.eq_some_iff.mp ((hd X x).trans (e x))⟩

private theorem pr (h : Primrec f) : functionReducible f X :=
  lowerF (basic.1 _ h) fun _ => rfl

private theorem comp (h : functionReducible g X) (a : functionReducible f X) :
    functionReducible (fun x => g (f x)) X := by
  obtain ⟨F,hF,eF⟩ := liftF a
  obtain ⟨G,hG,eG⟩ := liftF h
  exact lowerF (composition _ _ hF hG).1 fun x => by rw [eF, Part.bind_some, eG]

private theorem joinF {u : ℕ → ℕ → ℕ} (hu : Primrec₂ u)
    (a : functionReducible f X) (h : functionReducible g X) :
    functionReducible (fun x => u (f x) (g x)) X := by
  obtain ⟨F,hF,eF⟩ := liftF a
  obtain ⟨G,hG,eG⟩ := liftF h
  have t : functionReducible (fun x => pairT (f x) (g x)) X :=
    lowerF (composition _ _ hF hG).2 fun x => by simp [eF, eG]
  simpa using comp (pr (hu.comp fstT_pr sndT_pr)) t

private theorem boundedAll {L : ℕ → ℕ} (hl : functionReducible L X)
    (hd : turingLE D X) :
    turingLE {x | ∀ i < L x, pairT x i ∈ D} X := by
  let B := fun n => {x | ∀ i < n, pairT x i ∈ D}
  have hs := joinF Primrec.nat_mul (pr (sndT_pr.comp sndT_pr))
    (comp hd (pr (pairT_pr.comp fstT_pr (fstT_pr.comp sndT_pr))))
  obtain ⟨H,hH,eH⟩ := liftF hs
  let G : Family := fun _ _ => Part.some 1
  have it := recursion G H (basic.1 _ (.const 1)) hH
  have eq (x n : ℕ) : iteration G H X x n = Part.some (characteristic (B n) x) := by
    induction n with
    | zero => simp [iteration, G, characteristic, bit, B]
    | succ n ih =>
      have iffB : x ∈ B (n+1) ↔ x ∈ B n ∧ pairT x n ∈ D := by
        simp only [B, Set.mem_ofPred_eq, Nat.forall_lt_succ_right]
      rw [iteration, ih, Part.bind_some, eH]
      by_cases a : x ∈ B n <;> by_cases b : pairT x n ∈ D <;>
        simp [characteristic, bit, iffB, a, b]
  have r : functionReducible (fun z => characteristic (B (sndT z)) (fstT z)) X :=
    lowerF it fun _ => eq _ _
  have q := comp r (joinF pairT_pr (pr Primrec.id) hl)
  simp only [id_eq, Machine.left, Machine.right] at q
  obtain ⟨d, hd'⟩ := q
  exact ⟨d, fun x => hd' x⟩

private theorem complement (hd : turingLE D X) : turingLE Dᶜ X := by
  have q := joinF Primrec.nat_sub (pr (.const 1)) hd
  obtain ⟨e, he⟩ := q
  refine ⟨e, fun x => ?_⟩
  have a := he x
  by_cases b : x ∈ D <;> simpa [characteristic, bit, b] using a
-- Recode a right-nested fixed tuple when one more block is appended.
private theorem snocCodes (k : ℕ) :
    ∃ (a : ℕ → ℕ → ℕ) (c d : ℕ → ℕ), Primrec₂ a ∧ Primrec c ∧ Primrec d ∧
      ∀ xs : List ℕ, xs.length = k → ∀ y,
        a (tupleT xs) y = tupleT (xs ++ [y]) ∧
        c (tupleT (xs ++ [y])) = tupleT xs ∧ d (tupleT (xs ++ [y])) = y := by
  induction k with
  | zero =>
    refine ⟨fun _ y => y, fun _ => 0, id, Primrec.snd.to₂, .const _, .id, ?_⟩
    intro xs h y
    simp [List.length_eq_zero_iff.mp h, tupleT]
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨pairT, fstT, sndT, pairT_pr, fstT_pr, sndT_pr, ?_⟩
      rintro (_|⟨x,xs⟩) h y
      · simp at h
      simp at h
      simp [h, tupleT]
    | succ k =>
      obtain ⟨a,c,d,ha,hc,hd,e⟩ := ih
      refine ⟨fun u y => pairT (fstT u) (a (sndT u) y),
        fun z => pairT (fstT z) (c (sndT z)), fun z => d (sndT z),
        (pairT_pr.comp (fstT_pr.comp Primrec.fst)
          (ha.comp (sndT_pr.comp Primrec.fst) Primrec.snd)).to₂,
        pairT_pr.comp fstT_pr (hc.comp sndT_pr), hd.comp sndT_pr, ?_⟩
      rintro (_|⟨x,_|⟨v,xs⟩⟩) h y
      · simp at h
      · simp at h
      obtain ⟨e1,e2,e3⟩ := e (v :: xs) (Nat.succ.inj h) y
      simp only [List.cons_append] at e1 e2 e3
      simp only [List.cons_append, tupleT, Machine.left, Machine.right, e1, e2, e3,
        and_self]

private theorem repack (m : ℕ) (u : ℕ) :
    tupleT (List.ofFn (PartialTree.unpackTuple m u)) = if m = 0 then 0 else u := by
  induction m generalizing u with
  | zero => simp [tupleT]
  | succ m ih =>
    cases m with
    | zero => simp [List.ofFn_succ, tupleT, PartialTree.unpackTuple]
    | succ m =>
      have h := ih (sndT u)
      rw [List.ofFn_succ] at h
      simp only [Nat.succ_ne_zero, ↓reduceIte] at h
      rw [List.ofFn_succ, PartialTree.unpackTuple]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [List.ofFn_succ, tupleT, h, (reconstruction u).1]
      simp

private theorem vector (l : ℕ) (v : Fin l → ℕ) :
    ∃ z, ∀ i (h : i < l), StringCodes.read z i = v ⟨i,h⟩ := by
  refine ⟨StringCodes.code (List.ofFn v), fun i h => ?_⟩
  simp [StringCodes.read_code, List.getD_eq_getElem?_getD, h]

private theorem vectorEx (l : ℕ) (R : ℕ → ℕ → Prop) :
    (∃ z, ∀ i < l, R i (StringCodes.read z i)) ↔ ∀ i < l, ∃ v, R i v := by
  constructor
  · rintro ⟨z,h⟩ i hi
    exact ⟨_,h i hi⟩
  · intro h
    choose v hv using fun i : Fin l => h i i.isLt
    obtain ⟨z,hz⟩ := vector l v
    refine ⟨z, fun i hi => ?_⟩
    rw [hz i hi]
    exact hv ⟨i,hi⟩

private theorem vectorAll (l : ℕ) (R : ℕ → ℕ → Prop) :
    (∀ z i, i < l → R i (StringCodes.read z i)) ↔ ∀ i < l, ∀ v, R i v := by
  constructor
  · intro h i hi v
    obtain ⟨z,hz⟩ := vector l (fun _ => v)
    simpa only [hz i hi] using h z i hi
  · exact fun h _ i hi => h i hi _


-- The argument lists at a recursive call contain all previous local moves.
private theorem combine (hd : turingLE D X) (n : ℕ) (b : Bool) (k m : ℕ)
    (L : ℕ → ℕ) (p : ℕ → List ℕ) (hl : functionReducible L X)
    (hp : functionReducible (fun u => tupleT (p u)) X) (hm : ∀ u, (p u).length = m) :
    ∃ E, turingLE E X ∧ ∀ xs : List ℕ, xs.length = k →
      (Hierarchy.search E n b xs ↔ ∀ i < L (tupleT xs),
        Hierarchy.search D n b (p (pairT (tupleT xs) i))) := by
  induction n generalizing b k m L p with
  | zero =>
    have h : turingLE {u | tupleT (p u) ∈ D} X := by
      obtain ⟨e, he⟩ := comp hd hp
      exact ⟨e, fun x => he x⟩
    exact ⟨_, boundedAll hl h, fun xs _ => by simp [Hierarchy.search]⟩
  | succ n ih =>
    obtain ⟨_,c,d,_,hc,hd',split⟩ := snocCodes k
    obtain ⟨a,_,_,ha,_,_,push⟩ := snocCodes m
    let q := fun u => pairT (c (fstT u)) (sndT u)
    let v := fun u => StringCodes.read (d (fstT u)) (sndT u)
    let r := fun u => p (q u) ++ [v u]
    have hr : functionReducible (fun u => tupleT (r u)) X := by
      have hq : Primrec q := pairT_pr.comp (hc.comp fstT_pr) sndT_pr
      have hv : Primrec v := StringCodes.read_pr.comp (hd'.comp fstT_pr) sndT_pr
      have e : (fun u => tupleT (r u)) = fun u => a (tupleT (p (q u))) (v u) :=
        funext fun u => (push _ (hm (q u)) _).1.symm
      rw [e]
      exact joinF ha (comp hp (pr hq)) (pr hv)
    obtain ⟨E,hE,e⟩ := ih (!b) (k+1) (m+1) _ r (comp hl (pr hc)) hr
      (fun u => by simp [r,hm])
    refine ⟨E,hE,fun xs hx => ?_⟩
    have step (z : ℕ) : Hierarchy.search E n (!b) (xs ++ [z]) ↔
        ∀ i < L (tupleT xs), Hierarchy.search D n (!b)
          (p (pairT (tupleT xs) i) ++ [StringCodes.read z i]) := by
      obtain ⟨_,h1,h2⟩ := split xs hx z
      simpa only [r,q,v,Machine.left,Machine.right,h1,h2] using
        e (xs ++ [z]) (by simp [hx])
    cases b
    · simp only [Bool.not_false] at step
      simp only [Hierarchy.search,step]
      exact vectorAll _ (fun i y => Hierarchy.search D n true (p (pairT (tupleT xs) i) ++ [y]))
    · simp only [Bool.not_true] at step
      simp only [Hierarchy.search,step]
      exact vectorEx _ (fun i y => Hierarchy.search D n false (p (pairT (tupleT xs) i) ++ [y]))

private theorem dual (D : Set ℕ) (n : ℕ) (b : Bool) (xs : List ℕ) :
    Hierarchy.search Dᶜ n (!b) xs ↔ ¬ Hierarchy.search D n b xs := by
  induction n generalizing b xs with
  | zero => simp [Hierarchy.search]
  | succ n ih =>
    cases b
    · simpa only [Bool.not_true, Bool.not_false, Hierarchy.search, not_forall] using
        exists_congr (fun y => ih true (xs ++ [y]))
    · simpa only [Bool.not_false, Bool.not_true, Hierarchy.search, not_exists] using
        forall_congr' (fun y => ih false (xs ++ [y]))

theorem closure : Expected.closure := by
  rintro X b n k m A L p ⟨hn,D,hD,hA⟩ hl hp
  let P := fun u => List.ofFn (PartialTree.unpackTuple m (p u))
  have hm : ∀ u, (P u).length = m := fun u => List.length_ofFn
  have hP : functionReducible (fun u => tupleT (P u)) X := by
    simp only [P, repack]
    by_cases h : m = 0
    · simp only [if_pos h]
      exact pr (.const 0)
    · simpa only [if_neg h] using hp
  constructor
  · obtain ⟨E,hE,e⟩ := combine hD n b k m L P hl hP hm
    refine ⟨hn,E,hE,fun x => ?_⟩
    rw [e _ List.length_ofFn]
    simp only [Set.mem_ofPred_eq,hA,P]
  · obtain ⟨E,hE,e⟩ := combine (complement hD) n (!b) k m L P hl hP hm
    refine ⟨hn,Eᶜ,complement hE,fun x => ?_⟩
    have t := dual E n (!b) (List.ofFn x)
    rw [Bool.not_not, e _ List.length_ofFn] at t
    rw [t]
    simp only [Set.mem_ofPred_eq,hA,P,dual,not_forall,exists_prop,not_not]

end
end PC2D1.FND05.BlockClosure
