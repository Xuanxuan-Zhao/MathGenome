import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Kraft
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BinaryTrees
namespace PC2D1.FND05.Kraft
open BinaryTrees WordWeight PrefixMachine FND04 PairData
open scoped ENNReal
noncomputable section
private abbrev Pool := List BitWord
private abbrev State := BitWord × Pool
private def desc (L : Pool) := L.Pairwise fun a b => b.length < a.length
private def fork (s : State) : State := (s.1 ++ [false], (s.1 ++ [true]) :: s.2)
private def divide (s : State) (k : ℕ) : State := Nat.rec s (fun _ t => fork t) k
private def pick (n : ℕ) (L : Pool) : State :=
  List.recOn L ([],[]) fun w l t =>
    if w.length ≤ n then divide (w,l) (n-w.length) else (t.1,w::t.2)

private theorem half (n : ℕ) :
    lengthWeight (n+1) + lengthWeight (n+1) = lengthWeight n := by
  unfold lengthWeight
  rw [← mul_two, pow_succ, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

private theorem children (x : SequenceTrees.Cantor) (w : BitWord) :
    hits x (w ++ [false]) + hits x (w ++ [true]) = hits x w := by
  classical
  have e : SequenceTrees.initial x (w.length+1) =
      SequenceTrees.initial x w.length ++ [x w.length] := by
    unfold SequenceTrees.initial
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  simp only [hits, cylinder, SequenceTrees.cylinder, Set.mem_ofPred_eq, List.length_append,
    List.length_cons, List.length_nil, e]
  cases h : x w.length <;> by_cases a : SequenceTrees.initial x w.length = w <;> simp [a]

private theorem divide_sum {A : Type} [AddCommMonoid A] (f : BitWord → A)
    (hf : ∀ w, f (w ++ [false]) + f (w ++ [true]) = f w) (s : State) (k : ℕ) :
    f (divide s k).1 + ((divide s k).2.map f).sum = f s.1 + (s.2.map f).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (fork (divide s k)).1 + ((fork (divide s k)).2.map f).sum = _
    simp only [fork,List.map_cons,List.sum_cons,← add_assoc,hf,ih]

private theorem divide_ok (w : BitWord) (l : Pool) (h : desc (w::l)) (k : ℕ) :
    let t := divide (w,l) k
    t.1.length = w.length+k ∧ desc t.2 ∧ ∀ v ∈ t.2, v.length ≤ w.length+k := by
  induction k with
  | zero =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    exact ⟨rfl,b,fun v hv => (a v hv).le⟩
  | succ k ih =>
    obtain ⟨e,d,a⟩ := ih
    let t := divide (w,l) k
    change (t.1 ++ [false]).length = _ ∧ desc ((t.1 ++ [true])::t.2) ∧
      ∀ v ∈ (t.1 ++ [true])::t.2, v.length ≤ _
    change t.1.length = _ at e
    simp only [List.length_append,List.length_singleton,e,desc,List.pairwise_cons,
      List.forall_mem_cons]
    exact ⟨rfl,⟨fun v hv => Nat.lt_succ_of_le (a v hv),d⟩,le_rfl,
      fun v hv => Nat.le_succ_of_le (a v hv)⟩

private theorem pick_ok (n : ℕ) (L : Pool) (d : desc L) (ex : ∃ v ∈ L, v.length ≤ n) :
    (pick n L).1.length = n ∧ desc (pick n L).2 ∧
    (∀ m, n ≤ m → (∀ v ∈ L, v.length ≤ m) → ∀ v ∈ (pick n L).2, v.length ≤ m) ∧
    ∀ {A : Type} [AddCommMonoid A] (f : BitWord → A),
      (∀ w, f (w ++ [false]) + f (w ++ [true]) = f w) →
      f (pick n L).1 + ((pick n L).2.map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp at ex
  | cons w l ih =>
    change (let s := if w.length ≤ n then divide (w,l) (n-w.length)
                     else ((pick n l).1,w::(pick n l).2)
            s.1.length = n ∧ desc s.2 ∧ (∀ m, n ≤ m → (∀ v ∈ w::l, v.length ≤ m) →
              ∀ v ∈ s.2, v.length ≤ m) ∧ ∀ {A : Type} [AddCommMonoid A] (f : BitWord → A),
              (∀ w, f (w ++ [false]) + f (w ++ [true]) = f w) →
              f s.1 + (s.2.map f).sum = ((w::l).map f).sum)
    by_cases h : w.length ≤ n
    · rw [ite_eq_left h]
      obtain ⟨e,b,c⟩ := divide_ok w l d (n-w.length)
      rw [Nat.add_sub_of_le h] at e c
      refine ⟨e,b,fun m hm _ v hv => (c v hv).trans hm,?_⟩
      intro A _ f hf
      simpa only [List.map_cons,List.sum_cons] using divide_sum f hf (w,l) (n-w.length)
    · rw [ite_eq_right h]
      obtain ⟨a,b⟩ := List.pairwise_cons.mp d
      obtain ⟨e,g,c,z⟩ := ih b (by simpa [h] using ex)
      refine ⟨e,List.pairwise_cons.mpr ⟨?_,g⟩,?_,?_⟩
      · intro v hv
        have := c (w.length-1) (by omega) (fun u hu => by have := a u hu; omega) v hv
        omega
      · intro m hm hm'
        exact List.forall_mem_cons.mpr ⟨hm' _ (by simp),c m hm (fun u hu => hm' u (by simp [hu]))⟩
      · intro A _ f hf
        simp only [List.map_cons,List.sum_cons,add_left_comm (f (pick n l).1) (f w),z f hf]


private theorem small (L : Pool) (d : L.Pairwise fun a b => a.length < b.length)
    (n : ℕ) (h : ∀ w ∈ L, n < w.length) : (L.map wordWeight).sum < lengthWeight n := by
  induction L generalizing n with
  | nil => simp [lengthWeight]; exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))
  | cons w l ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp d
    have hw := h w (by simp)
    have mono : Antitone lengthWeight := antitone_nat_of_succ_le fun i =>
      calc
        _ ≤ lengthWeight (i+1) + lengthWeight (i+1) := le_self_add
        _ = _ := half i
    simp only [List.map_cons,List.sum_cons,wordWeight]
    apply lt_of_lt_of_le (ENNReal.add_lt_add_left (by
      unfold lengthWeight
      exact ENNReal.pow_ne_top (by simp)) (ih b w.length a))
    exact (add_le_add (mono hw) (mono hw)).trans_eq (half n)

private def step (u : ℕ) (l : Pool) : Pool :=
  Nat.casesOn u l fun a => (pick (fstT a) l).2
private def pool (r : RequestStream) (i : ℕ) : Pool :=
  Nat.rec [[]] (fun j l => step (requestOutput r j) l) i
private def prog (r : RequestStream) (i : ℕ) : BitWord :=
  (pick (fstT (requestOutput r i - 1)) (pool r i)).1

private theorem state (r : RequestStream) (b : KraftBound r) (i : ℕ) :
    desc (pool r i) ∧
    requestPartialWeight r i + ((pool r i).map wordWeight).sum = 1 ∧
    (∀ x, ((pool r i).map (hits x)).sum +
      (∑ j ∈ Finset.range i, if (r j).isSome then hits x (prog r j) else 0) = 1) ∧
    (∀ n u, r i = some (n,u) → (prog r i).length = n) := by
  have aux (j : ℕ) (d : desc (pool r j))
      (e : requestPartialWeight r j + ((pool r j).map wordWeight).sum = 1)
      (n : ℕ) (u : BitWord) (h : r j = some (n,u)) :
      ∃ w ∈ pool r j, w.length ≤ n := by
    have le : requestPartialWeight r (j+1) ≤ 1 :=
      (le_iSup (requestPartialWeight r) (j+1)).trans b
    rw [requestPartialWeight,Finset.sum_range_succ,h] at le
    change requestPartialWeight r j + lengthWeight n ≤ 1 at le
    have fin : requestPartialWeight r j ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans le)
    have ge := (ENNReal.add_le_add_iff_left fin).mp (le.trans_eq e.symm)
    by_contra! bad
    have t := small (pool r j).reverse (List.pairwise_reverse.mpr d) n
      (by simpa using bad)
    rw [List.map_reverse,List.sum_reverse] at t
    exact t.not_ge ge
  suffices main : desc (pool r i) ∧
      requestPartialWeight r i + ((pool r i).map wordWeight).sum = 1 ∧
      (∀ x, ((pool r i).map (hits x)).sum +
        (∑ j ∈ Finset.range i, if (r j).isSome then hits x (prog r j) else 0) = 1) by
    obtain ⟨d,e,c⟩ := main
    refine ⟨d,e,c,fun n u h => ?_⟩
    simpa [prog,requestOutput,h,(Pair.projections n (code u)).1] using
      (pick_ok n _ d (aux i d e n u h)).1
  induction i with
  | zero =>
    simp [pool,desc,requestPartialWeight,wordWeight,lengthWeight,hits,cylinder,
      SequenceTrees.cylinder,SequenceTrees.initial]
  | succ i ih =>
    obtain ⟨d,e,c⟩ := ih
    have eq : pool r (i+1) = step (requestOutput r i) (pool r i) := rfl
    rw [eq,requestPartialWeight,Finset.sum_range_succ]
    cases h : r i with
    | none =>
      have s : step (requestOutput r i) (pool r i) = pool r i := by
        rw [requestOutput,h]; rfl
      rw [s]
      exact ⟨d,by simpa [requestPartialWeight] using e, fun x => by simpa [Finset.sum_range_succ,h] using c x⟩
    | some a =>
      obtain ⟨n,u⟩ := a
      obtain ⟨len,dd,_,cons⟩ := pick_ok n _ d (aux i d e n u h)
      have o : requestOutput r i = pairT n (code u)+1 := by rw [requestOutput,h]; rfl
      have s : step (requestOutput r i) (pool r i) = (pick n (pool r i)).2 := by
        simp [o,step,(Pair.projections n (code u)).1]
      rw [s]
      refine ⟨dd,?_,fun x => ?_⟩
      · have z := cons wordWeight (by intro w; simp [wordWeight,half])
        unfold wordWeight at z
        rw [len] at z
        rw [add_assoc]
        exact (congrArg (requestPartialWeight r i + ·) z).trans e
      · rw [Finset.sum_range_succ,h]
        have p : prog r i = (pick n (pool r i)).1 := by
          simp [prog,o,(Pair.projections n (code u)).1]
        simp only [p,Option.isSome_some,ite_true]
        rw [add_comm _ (hits x _),← add_assoc,add_comm _ (hits x _),cons _ (children x)]
        exact c x


private theorem fork_pr : Primrec fork :=
  (Primrec.list_concat.comp .fst (.const false)).pair
    (Primrec.list_cons.comp (Primrec.list_concat.comp .fst (.const true)) .snd)

private theorem div_pr : Primrec₂ divide := by
  have h : Primrec₂ (fun (_ : State) (s : ℕ × State) => fork s.2) :=
    (fork_pr.comp (Primrec.snd.comp .snd)).to₂
  exact Primrec.nat_rec .id h

private theorem pick_pr : Primrec₂ pick := by
  let go (a : ℕ × Pool) (b : BitWord × Pool × State) :=
    if b.1.length ≤ a.1 then divide (b.1,b.2.1) (a.1-b.1.length)
    else (b.2.2.1,b.1::b.2.2.2)
  have hg : Primrec₂ go := by
    have n : Primrec (fun x : (ℕ × Pool) × BitWord × Pool × State => x.1.1) :=
      Primrec.fst.comp .fst
    have w : Primrec (fun x : (ℕ × Pool) × BitWord × Pool × State => x.2.1) :=
      Primrec.fst.comp .snd
    have t : Primrec (fun x : (ℕ × Pool) × BitWord × Pool × State => x.2.2) :=
      Primrec.snd.comp .snd
    exact (Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp w) n)
      (div_pr.comp (w.pair (Primrec.fst.comp t)) (Primrec.nat_sub.comp n (Primrec.list_length.comp w)))
      ((Primrec.fst.comp (Primrec.snd.comp t)).pair
        (Primrec.list_cons.comp w (Primrec.snd.comp (Primrec.snd.comp t))))).to₂
  exact (Primrec.list_rec .snd (.const ([],[])) hg).to₂

private theorem step_pr : Primrec₂ step := by
  have h : Primrec₂ (fun (a : ℕ × Pool) (u : ℕ) => (pick (fstT u) a.2).2) :=
    (Primrec.snd.comp (pick_pr.comp (Pair.fstT_pr.comp .snd) (Primrec.snd.comp .fst))).to₂
  exact (Primrec.nat_casesOn .fst .snd h).to₂

private theorem effective (r : RequestStream) (hr : ComputableRequests r) :
    Computable (prog r) ∧ Computable (pool r) := by
  change Computable (requestOutput r) at hr
  have h : Computable₂ (fun (_ : ℕ) (s : ℕ × Pool) => step (requestOutput r s.1) s.2) :=
    (step_pr.to_comp.comp (hr.comp (Computable.fst.comp .snd)) (Computable.snd.comp .snd)).to₂
  have c : Computable (pool r) := Computable.nat_rec .id (.const [[]]) h
  exact ⟨Computable.fst.comp (pick_pr.to_comp.comp
    (Pair.fstT_pr.to_comp.comp (Primrec.nat_sub.to_comp.comp hr (.const 1))) c),c⟩

private theorem shared {w v : BitWord} (h : List.IsPrefix w v) :
    ∃ x, hits x w = 1 ∧ hits x v = 1 := by
  obtain ⟨l,rfl⟩ := h
  let x : SequenceTrees.Cantor := fun i => (w++l)[i]?.getD false
  classical
  refine ⟨x,ite_eq_left ?_,ite_eq_left ?_⟩
  · change SequenceTrees.initial x w.length = w
    apply List.ext_getElem (by simp [SequenceTrees.initial])
    intro i _ hi
    simp [SequenceTrees.initial,x,List.getElem?_eq_getElem (show i < (w++l).length by simp; omega),
      List.getElem_append_left hi]
  · change SequenceTrees.initial x (w++l).length = w++l
    apply List.ext_getElem (by simp [SequenceTrees.initial])
    intro i _ hi
    simp only [SequenceTrees.initial,List.getElem_ofFn,x,List.getElem?_eq_getElem hi,Option.getD_some]

private theorem unique (r : RequestStream) (b : KraftBound r) (i j : ℕ)
    (a : (r i).isSome) (c : (r j).isSome) (h : List.IsPrefix (prog r i) (prog r j)) : i = j := by
  obtain ⟨x,u,v⟩ := shared h
  by_contra ne
  let f (k : ℕ) := if (r k).isSome then hits x (prog r k) else 0
  have le : ∑ k ∈ ({i,j} : Finset ℕ), f k ≤ ∑ k ∈ Finset.range (i+j+1), f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (by intro k hk; simp at hk; simp; omega) (by intros; omega)
  have eq : ((pool r (i+j+1)).map (hits x)).sum + (∑ k ∈ Finset.range (i+j+1), f k) = 1 :=
    (state r b _).2.2.1 x
  rw [Finset.sum_pair ne] at le
  have fi : f i = 1 := by simp [f,a,u]
  have fj : f j = 1 := by simp [f,c,v]
  omega


private def issued (r : RequestStream) (w u : BitWord) : Prop :=
  ∃ i n, r i = some (n,u) ∧ prog r i = w

private theorem single (r : RequestStream) (b : KraftBound r) {w u v : BitWord}
    (hu : issued r w u) (hv : issued r w v) : u = v := by
  obtain ⟨i,n,hi,ei⟩ := hu
  obtain ⟨j,m,hj,ej⟩ := hv
  have ij := unique r b i j (by simp [hi]) (by simp [hj]) (by rw [ei,ej])
  subst j
  exact (Prod.mk.inj (Option.some.inj (hi.symm.trans hj))).2

private def dec (r : RequestStream) : WordMap :=
  fun w => ⟨∃ u, issued r w u, fun h => Classical.choose h⟩

private theorem dec_iff (r : RequestStream) (b : KraftBound r) (w u : BitWord) :
    u ∈ dec r w ↔ issued r w u := by
  constructor
  · rintro ⟨h,rfl⟩
    exact Classical.choose_spec h
  · intro hu
    have h : ∃ v, issued r w v := ⟨u,hu⟩
    exact ⟨h,single r b (Classical.choose_spec h) hu⟩

private def out (p u : ℕ) : ℕ :=
  Nat.casesOn u 0 fun a => pairT p (sndT a) + 1

private theorem out_pr : Primrec₂ out := by
  have h : Primrec₂ (fun (x : ℕ × ℕ) (a : ℕ) => pairT x.1 (sndT a) + 1) :=
    (Primrec.succ.comp (Pair.pairT_pr.comp (Primrec.fst.comp .fst) (Pair.sndT_pr.comp .snd))).to₂
  exact (Primrec.nat_casesOn .snd (.const 0) h).to₂

private theorem bits_pr : Primrec code := by
  have h : Primrec₂ (fun (_ : BitWord) (b : Bool) => b.toNat) :=
    ((Primrec.dom_finite Bool.toNat).comp .snd).to₂
  exact StringCodes.code_pr.comp (Primrec.list_map .id h)

private def transcript (r : RequestStream) (i : ℕ) :=
  out (code (prog r i)) (requestOutput r i)

private theorem entries_iff (r : RequestStream) (w : BitWord) (y : ℕ) :
    pairT (code w) y ∈ Enumeration.entries (transcript r) ↔
      ∃ u, issued r w u ∧ code u = y := by
  have e (i n u) (h : r i = some (n,u)) :
      transcript r i = pairT (code (prog r i)) (code u) + 1 := by
    simp [transcript,out,requestOutput,h,(Pair.projections n (code u)).2]
  constructor
  · rintro ⟨i,hi⟩
    cases h : r i with
    | none => simp [transcript,out,requestOutput,h] at hi
    | some a =>
      obtain ⟨n,u⟩ := a
      rw [e i n u h] at hi
      have eq := Nat.succ.inj hi
      have a := congrArg fstT eq
      have c := congrArg sndT eq
      rw [(Pair.projections _ _).1,(Pair.projections _ _).1] at a
      rw [(Pair.projections _ _).2,(Pair.projections _ _).2] at c
      exact ⟨u,⟨i,n,h,code_injective a⟩,c⟩
  · rintro ⟨u,⟨i,n,h,rfl⟩,rfl⟩
    exact ⟨i,e i n u h⟩

private theorem decoder (r : RequestStream) (hr : ComputableRequests r) (b : KraftBound r) :
    PartialComputable (dec r) := by
  have c : Computable (transcript r) :=
    out_pr.to_comp.comp (bits_pr.to_comp.comp (effective r hr).1) hr
  obtain ⟨e,he⟩ := (C02_01.presentations (Enumeration.entries (transcript r))).2.2.1.mpr
    ⟨transcript r,c,rfl⟩
  obtain ⟨t,_,ht⟩ := C02_01.dovetail
  refine ⟨t e,fun w => ?_⟩
  obtain ⟨dom,sound⟩ := ht e (code w)
  rw [he] at dom sound
  have sub (y) (hy : y ∈ Register.phi (t e) (code w)) : y ∈ Part.map code (dec r w) := by
    obtain ⟨u,hu,eq⟩ := (entries_iff r w y).mp (sound y hy)
    exact (Part.mem_map_iff code).mpr ⟨u,(dec_iff r b w u).mpr hu,eq⟩
  apply Part.ext
  intro y
  refine ⟨sub y,fun hy => ?_⟩
  obtain ⟨u,hu,eq⟩ := (Part.mem_map_iff code).mp hy
  have h := dom.mpr ⟨y,(entries_iff r w y).mpr ⟨u,(dec_iff r b w u).mp hu,eq⟩⟩
  obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp h
  rwa [Part.mem_unique hy (sub z hz)]

theorem allocation : Spec := by
  intro r hr b
  have pf : PrefixFree {w | (dec r w).Dom} := by
    intro w hw v hv h
    obtain ⟨u,hu⟩ := Part.dom_iff_mem.mp (show (dec r w).Dom from hw)
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (show (dec r v).Dom from hv)
    obtain ⟨i,n,hi,rfl⟩ := (dec_iff r b w u).mp hu
    obtain ⟨j,m,hj,rfl⟩ := (dec_iff r b v y).mp hy
    exact congrArg (prog r) (unique r b i j (by simp [hi]) (by simp [hj]) h)
  refine ⟨prog r,pool r,⟨dec r,decoder r hr b,pf⟩,(effective r hr).1,(effective r hr).2,
    ?_,?_,unique r b,dec_iff r b⟩
  · intro i
    refine ⟨?_,(state r b i).2.2.1⟩
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp (fun h => ne_of_gt h) (state r b i).1
  · intro i n u h
    exact ⟨(state r b i).2.2.2 n u h,(dec_iff r b _ u).mpr ⟨i,n,h,rfl⟩⟩

end
end PC2D1.FND05.Kraft
