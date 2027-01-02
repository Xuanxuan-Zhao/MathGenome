import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RelativeEnumeration
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Finite.Lattice

namespace PC2D1.FND05.C03_06
open Enumeration Hierarchy FND04 PairData Pair EnumConversions
noncomputable section

private theorem bound {P : ℕ → ℕ → Prop} (m : ℕ) (h : ∀ n < m, ∃ t, P n t) :
    ∃ s, ∀ n < m, ∃ t < s, P n t := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨s,hs⟩ := ih (fun n hn => h n (by omega))
    obtain ⟨t,ht⟩ := h m (by omega)
    refine ⟨s+t+1, fun n hn => ?_⟩
    by_cases e : n = m
    · subst n; exact ⟨t,by omega,ht⟩
    obtain ⟨u,hu,hp⟩ := hs n (by omega)
    exact ⟨u,by omega,hp⟩

private def reached (R : ℕ → ℕ → ℕ → Prop) (j m s : ℕ) :=
  ∃ i < j+1, ∀ n < m, ∃ t < s, R i n t

-- Position (j,m,s) is reserved when s first witnesses level m for column j.
private def printAt (R : ℕ → ℕ → ℕ → Prop) (j m s u : ℕ) :=
  ¬ reached R j m s ∨ reached R j (m+1) u ∨ (u < s ∧ reached R j m u)

private def printed (R : ℕ → ℕ → ℕ → Prop) : Set ℕ :=
  {y | ∃ u, printAt R (fstT y) (fstT (sndT y)) (sndT (sndT y)) u}

variable {R : ℕ → ℕ → ℕ → Prop}

private theorem uniqueHole {j m s l t : ℕ}
    (a : ¬ ∃ u, printAt R j m s u) (b : ¬ ∃ u, printAt R j l t u) :
    m = l ∧ s = t := by
  have aux {m s l t : ℕ} (h : ¬ ∃ u, printAt R j m s u)
      (g : ¬ ∃ u, printAt R j l t u) : l ≤ m ∧ (m = l → s ≤ t) := by
    have r : reached R j l t := by
      by_contra hn
      exact g ⟨0,Or.inl hn⟩
    constructor
    · by_contra! e
      obtain ⟨i,hi,hr⟩ := r
      exact h ⟨t,Or.inr (Or.inl ⟨i,hi,fun n hn => hr n (by omega)⟩)⟩
    · rintro rfl
      by_contra! e
      exact h ⟨t,Or.inr (Or.inr ⟨e,r⟩)⟩
  have e := le_antisymm (aux b a).1 (aux a b).1
  exact ⟨e,le_antisymm ((aux a b).2 e) ((aux b a).2 e.symm)⟩

private theorem positive {i : ℕ} (hi : ∀ n, ∃ t, R i n t) :
    (printed R)ᶜ.Finite := by
  apply Set.Finite.of_injOn (f := fstT) (t := Set.Iio i) _ _ (Set.finite_Iio i)
  · intro y hy
    change fstT y < i
    by_contra! e
    obtain ⟨u,hu⟩ := bound (fstT (sndT y)+1) (P := R i) (fun n _ => hi n)
    exact hy ⟨u, Or.inr (Or.inl ⟨i,by omega,hu⟩)⟩
  · intro y hy z hz he
    change ¬ ∃ u, printAt R (fstT y) (fstT (sndT y)) (sndT (sndT y)) u at hy
    rw [he] at hy
    obtain ⟨a,b⟩ := uniqueHole hy (show ¬ ∃ u, printAt R (fstT z)
      (fstT (sndT z)) (sndT (sndT z)) u from hz)
    have eq : sndT y = sndT z := (reconstruction _).1.symm.trans
      ((congrArg₂ pairT a b).trans (reconstruction _).1)
    exact (reconstruction _).1.symm.trans ((congrArg₂ pairT he eq).trans (reconstruction _).1)

private theorem negative (h : ¬ ∃ i, ∀ n, ∃ t, R i n t) :
    (printed R)ᶜ.Infinite := by
  classical
  push Not at h
  intro hf
  have all : Set.univ ⊆ fstT '' (printed R)ᶜ := by
    intro j _
    obtain ⟨b,hb⟩ := bound (j+1) (P := fun i n => ∀ t, ¬ R i n t) (fun i _ => h i)
    have ex : ∃ m, ¬ ∃ s, reached R j m s := by
      refine ⟨b,?_⟩
      rintro ⟨s,i,hi,hr⟩
      obtain ⟨n,hn,hn'⟩ := hb i hi
      obtain ⟨t,_,ht⟩ := hr n hn
      exact hn' t ht
    have last := Nat.find_spec ex
    have earlier := fun {m} (hm : m < Nat.find ex) => Nat.find_min ex hm
    cases e : Nat.find ex with
    | zero =>
      rw [e] at last
      exact False.elim (last ⟨0,0,by omega,by simp⟩)
    | succ m =>
      rw [e] at last earlier
      have r : ∃ s, reached R j m s := not_not.mp (earlier (Nat.lt_succ_self m))
      let s := Nat.find r
      refine ⟨pairT j (pairT m s),?_,(projections _ _).1⟩
      simp only [Set.mem_compl_iff,printed,Set.mem_ofPred_eq,(projections _ _).1,
        (projections _ _).2]
      rintro ⟨u,hn | hn | ⟨hu,hn⟩⟩
      · exact hn (Nat.find_spec r)
      · exact last ⟨u,hn⟩
      · exact Nat.find_min r hu hn
  exact Set.infinite_univ ((hf.image fstT).subset all)

private def test (e x i n t : ℕ) :=
  BoundedRun.H e (tupleT (((Encodable.decode (α := List ℕ) x).getD []) ++
    [i,n,fstT t])) (sndT t) = 1

variable {α : Type} [Primcodable α]

private theorem someBelow {f : α → ℕ} {P : α → ℕ → Prop} (hf : Primrec f)
    (hp : PrimrecRel fun n x => P x n) : PrimrecPred fun x => ∃ n < f x, P x n :=
  (hp.exists_mem_list.comp (Primrec.list_range.comp hf) .id).of_eq fun x => by simp

private theorem allBelow {f : α → ℕ} {P : α → ℕ → Prop} (hf : Primrec f)
    (hp : PrimrecRel fun n x => P x n) : PrimrecPred fun x => ∀ n < f x, P x n :=
  (hp.forall_mem_list.comp (Primrec.list_range.comp hf) .id).of_eq fun x => by simp

private theorem reached_pr (e : ℕ) {x j m s : α → ℕ}
    (hx : Primrec x) (hj : Primrec j) (hm : Primrec m) (hs : Primrec s) :
    PrimrecPred fun a => reached (test e (x a)) (j a) (m a) (s a) := by
  unfold reached
  apply someBelow (Primrec.succ.comp hj)
  unfold PrimrecRel
  apply allBelow (hm.comp .snd)
  unfold PrimrecRel
  apply someBelow (hs.comp (.comp .snd .snd))
  unfold PrimrecRel test
  exact Primrec.eq.comp (BoundedRun.H_pr.comp (.pair (.const e) (.pair
    (Pair.primitive.2.2.2.2.2.1.comp (Primrec.list_append.comp
      (Primrec.option_getD.comp (Primrec.decode.comp
        (hx.comp (.comp .snd (.comp .snd .snd)))) (.const []))
      (Primrec.list_cons.comp (.comp .fst (.comp .snd .snd))
        (Primrec.list_cons.comp (.comp .fst .snd)
          (Primrec.list_cons.comp (fstT_pr.comp .fst) (.const []))))))
    (sndT_pr.comp .fst)))) (.const 1)

private def emit (e x v : ℕ) : ℕ := by
  classical
  exact if printAt (test e x) (fstT (fstT v)) (fstT (sndT (fstT v)))
    (sndT (sndT (fstT v))) (sndT v) then fstT v + 1 else 0

private theorem emit_pr (e : ℕ) : Primrec₂ (emit e) := by
  classical
  have j : Primrec fun a : ℕ × ℕ => fstT (fstT a.2) := fstT_pr.comp (fstT_pr.comp .snd)
  have m : Primrec fun a : ℕ × ℕ => fstT (sndT (fstT a.2)) :=
    fstT_pr.comp (sndT_pr.comp (fstT_pr.comp .snd))
  have s : Primrec fun a : ℕ × ℕ => sndT (sndT (fstT a.2)) :=
    sndT_pr.comp (sndT_pr.comp (fstT_pr.comp .snd))
  have u : Primrec fun a : ℕ × ℕ => sndT a.2 := sndT_pr.comp .snd
  exact Primrec.ite ((reached_pr e .fst j m s).not.or
    ((reached_pr e .fst j (Primrec.succ.comp m) u).or
      ((Primrec.nat_lt.comp u s).and (reached_pr e .fst j m u))))
    (Primrec.succ.comp (fstT_pr.comp .snd)) (.const 0)

private theorem entries_emit (e x : ℕ) : entries (emit e x) = printed (test e x) := by
  ext y
  constructor
  · rintro ⟨v,hv⟩
    unfold emit at hv
    split at hv
    · rename_i h
      rw [← Nat.succ.inj hv]
      exact ⟨_,h⟩
    · omega
  · rintro ⟨u,hu⟩
    refine ⟨pairT y u,?_⟩
    unfold emit
    split
    · rw [(projections _ _).1]
    · rename_i h
      rw [(projections _ _).1,(projections _ _).2] at h
      exact False.elim (h hu)

private theorem emptyCE {D : Set ℕ} (hd : Oracle.turingLE D ∅) : CE D := by
  obtain ⟨e,he⟩ := (RelativeEnumeration.presentations D ∅).1.mp
    ((RelativeEnumeration.decisions.2.2 D ∅).mp hd).1
  obtain ⟨f,hf,h⟩ := RelativeEnumeration.diagonal.2.1
  obtain ⟨d,hd'⟩ := C01_06.acceptable.1 _ (C01_06.universal.comp (hf.comp (.const e) .id) .id)
  refine ⟨d,?_⟩
  rw [← he]
  ext x
  change (Register.phi d x).Dom ↔ (Oracle.phi e ∅ x).Dom
  simp only [hd',id_eq,h]

private theorem asTest (e : ℕ) (xs : List ℕ) (i n : ℕ) :
    (∃ t, tupleT (xs ++ [i,n,t]) ∈ W e) ↔ ∃ t, test e (Encodable.encode xs) i n t := by
  simp only [test,Encodable.encodek,Option.getD_some,memW]
  constructor
  · rintro ⟨t,s,h⟩
    exact ⟨pairT t s,by rw [(projections _ _).1,(projections _ _).2]; exact h⟩
  · rintro ⟨t,h⟩
    exact ⟨_,_,h⟩

theorem movingHoles : Spec.movingHoles := by
  rintro k A ⟨_,D,hd,ha⟩
  obtain ⟨e,rfl⟩ := emptyCE hd
  let code := fun x : Fin k → ℕ => Encodable.encode (List.ofFn x)
  have hc : Computable code := (Primrec.encode.comp
    (Primrec.list_ofFn (fun i => Primrec.fin_app.comp .id (.const i)))).to_comp
  have eq (x) : x ∈ A ↔ ∃ i, ∀ n, ∃ t, test e (code x) i n t := by
    rw [ha]
    simp only [search,List.append_assoc,List.cons_append,List.nil_append,code,asTest]
  obtain ⟨d,cd,hd'⟩ := uniformIndex (f := fun x v => Part.some (emit e x v))
    (emit_pr e).to_comp
  obtain ⟨b,cb,hb⟩ := streamToDomainProof
  refine ⟨fun x => b (d (code x)),cb.comp (cd.comp hc),fun x => emit e (code x),
    (emit_pr e).to_comp.comp (hc.comp .fst) .snd,fun x => ?_⟩
  rw [hb _ _ (hd' (code x)),entries_emit]
  refine ⟨⟨(emit_pr e).to_comp.comp (.const _) .id,entries_emit _ _⟩,?_,?_⟩
  · intro hx
    obtain ⟨i,hi⟩ := (eq x).mp hx
    exact positive hi
  · intro hx
    exact negative (mt (eq x).mpr hx)

private theorem oracleDecision {D : Set ℕ} (hd : PrimrecPred fun x => x ∈ D) :
    Oracle.turingLE D ∅ := by
  obtain ⟨b,cb,hb⟩ := (decisionBridgeProof D).mpr hd.computablePred
  obtain ⟨e,he⟩ := C01_06.acceptable.1 _ cb
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  refine ⟨k e,fun x => ?_⟩
  unfold Oracle.phi
  rw [(hk e).2,he]
  change Oracle.characteristic D x ∈ Part.some (b x)
  by_cases hx : x ∈ D
  · simp [Oracle.characteristic,Oracle.bit,hx,(hb x).1 hx]
  · simp [Oracle.characteristic,Oracle.bit,hx,(hb x).2 hx]

private def threshold : Set ℕ :=
  {u | fstT (sndT (sndT u)) ≤ fstT (sndT u) ∨
    BoundedRun.H (fstT u) (fstT (sndT (sndT u))) (sndT (sndT (sndT u))) = 1}

private theorem checkH {f g h : ℕ → ℕ} (a : Primrec f) (b : Primrec g) (c : Primrec h) :
    PrimrecPred fun x => BoundedRun.H (f x) (g x) (h x) = 1 :=
  Primrec.eq.comp (BoundedRun.H_pr.comp (.pair a (.pair b c))) (.const 1)

private theorem upper : sigma 3 ∅ (unary COF) := by
  have hd : PrimrecPred fun x => x ∈ threshold := by
    unfold threshold
    simp only [Set.mem_ofPred_eq]
    apply PrimrecPred.or
    · exact Primrec.nat_le.comp (fstT_pr.comp (sndT_pr.comp sndT_pr)) (fstT_pr.comp sndT_pr)
    · exact checkH fstT_pr (fstT_pr.comp (sndT_pr.comp sndT_pr)) (sndT_pr.comp (sndT_pr.comp sndT_pr))
  refine ⟨by decide,threshold,oracleDecision hd,fun x => ?_⟩
  change (W (x 0))ᶜ.Finite ↔ _
  simp only [search,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,
    tupleT,threshold,Set.mem_ofPred_eq,(projections _ _).1,(projections _ _).2]
  constructor
  · intro hf
    obtain ⟨b,hb⟩ := hf.bddAbove
    refine ⟨b,fun y => ?_⟩
    by_cases hy : y ∈ W (x 0)
    · obtain ⟨s,hs⟩ := (memW _ _).mp hy
      exact ⟨s,Or.inr hs⟩
    exact ⟨0,Or.inl (hb hy)⟩
  · rintro ⟨b,hb⟩
    apply (Set.finite_Iic b).subset
    intro y hy
    obtain ⟨s,hs | hs⟩ := hb y
    · exact hs
    exact False.elim (hy ((memW _ _).mpr ⟨s,hs⟩))

theorem complete : Spec.complete := by
  refine ⟨upper,fun A ha => ?_⟩
  obtain ⟨f,cf,g,_,h⟩ := movingHoles (unary A) ha
  have c : Primrec (fun x : ℕ => fun _ : Fin 1 => x) := by
    exact Primrec.fin_curry.mpr .fst
  refine ⟨fun x => f (fun _ => x),cf.comp c.to_comp,fun x => ?_⟩
  have hx := (h (fun _ => x)).2
  exact ⟨hx.1, fun hf => by by_contra hn; exact hx.2 hn hf⟩

end
end PC2D1.FND05.C03_06
