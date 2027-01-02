import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D01_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.StageApprox
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_02

namespace PC2D1.FND05.TrueStages
open StageApprox Oracle
noncomputable section
open Classical
variable {S T : ℕ → Set ℕ} {D : Set ℕ} {s t v i : ℕ}

theorem length_le (S : ℕ → Set ℕ) (s) : lengthAt S s ≤ s :=
  Nat.find_min' _ (Or.inl rfl)

theorem entry (h : i ∈ S s \ S (s-1)) : lengthAt S s ≤ i :=
  Nat.find_min' _ (Or.inr h)

theorem lower (hs : i ≤ s) (h : ∀ j, j ∈ S s \ S (s-1) → i ≤ j) :
    i ≤ lengthAt S s := by
  unfold lengthAt
  generalize_proofs p
  exact (Nat.find_spec p).elim (fun e => e.symm ▸ hs) (h _)

theorem root (S : ℕ → Set ℕ) (t) : ancestor S 0 t :=
  ⟨Nat.zero_le _, fun _ _ _ => (length_le S 0).trans (Nat.zero_le _)⟩

theorem restrict (h : ancestor S s v) (a : s ≤ t) (b : t ≤ v) : ancestor S s t :=
  ⟨a,fun _ x y => h.2 _ x (y.trans b)⟩

theorem trans (h : ancestor S s t) (k : ancestor S t v) : ancestor S s v := by
  refine ⟨h.1.trans k.1, fun w a b => ?_⟩
  rcases le_or_gt w t with c|c
  · exact h.2 w a c
  have l : lengthAt S s ≤ lengthAt S t := by
    rcases h.1.eq_or_lt with rfl|d
    · exact le_rfl
    exact h.2 _ d le_rfl
  exact l.trans (k.2 w c b)

theorem parent_spec (S : ℕ → Set ℕ) (t) (ht : 0 < t) :
    parent S t < t ∧ ancestor S (parent S t) t ∧
    ∀ s, s < t → ancestor S s t → ancestor S s (parent S t) := by
  unfold parent
  generalize_proofs p
  have a : ancestor S (t-1-Nat.find p) t := by
    rcases Nat.find_spec p with e|e
    · rw [e, show t-1-t = 0 by omega]
      exact root _ _
    exact e
  refine ⟨by omega,a,fun s hs h => restrict h ?_ (by omega)⟩
  have : Nat.find p ≤ t-1-s := Nat.find_min' p (Or.inr (by
    rwa [show t-1-(t-1-s) = s by omega]))
  omega

theorem agreement (h : Presentation S D) (a : ancestor S s t) (hi : i < lengthAt S s) :
    i ∈ S s ↔ i ∈ S t := by
  refine ⟨fun m => h.2.2.1 a.1 m, ?_⟩
  induction t, a.1 using Nat.le_induction with
  | base => exact id
  | succ t ht ih =>
    intro m
    apply ih (restrict a ht (by omega))
    by_contra n
    exact (not_le_of_gt hi) ((a.2 _ (by omega) le_rfl).trans
      (entry (s := t+1) ⟨m,n⟩))

theorem tree : Expected.tree := by
  intro S D h
  refine ⟨root S, fun t => ⟨le_rfl,fun _ a b => by omega⟩,
    fun _ _ a b => le_antisymm a.1 b.1, fun _ _ _ => trans, ?_,
    parent_spec S, fun _ _ a _ => agreement h a⟩
  intro s t v a b
  exact (le_total s t).imp (fun e => restrict a e b.1) (fun e => restrict b e a.1)

theorem iff_later (h : Presentation S D) (s) :
    s ∈ chain S D ↔ ∀ t ≥ s, ancestor S s t := by
  constructor
  · intro m t ht
    refine ⟨ht, fun v hv _ => lower ((length_le S s).trans hv.le) ?_⟩
    intro j hj
    by_contra! lt
    exact hj.2 (h.2.2.1 (show s ≤ v-1 by omega)
      ((m j lt).mpr ((h.mem j).mpr ⟨v,hj.1⟩)))
  · intro a i hi
    refine ⟨fun m => (h.mem i).mpr ⟨s,m⟩,fun m => ?_⟩
    obtain ⟨t,mt⟩ := (h.mem i).mp m
    exact (agreement h (a (max s t) (le_max_left ..)) hi).mpr (h.2.2.1 (le_max_right ..) mt)

theorem down (h : Presentation S D) (a : ancestor S s t) (m : t ∈ chain S D) :
    s ∈ chain S D := by
  apply (iff_later h s).mpr
  intro v hv
  rcases le_total v t with e|e
  · exact restrict a hv e
  exact trans a ((iff_later h t).mp m v e)

theorem unbounded (h : Presentation S D) (b : ℕ) : ∃ t ≥ b, t ∈ chain S D := by
  have p : ∃ n, ∃ t ≥ b, lengthAt S t = n := ⟨_,b,le_rfl,rfl⟩
  obtain ⟨t,ht,e⟩ := Nat.find_spec p
  refine ⟨t,ht,(iff_later h t).mpr fun v hv => ⟨hv,fun w hw _ => ?_⟩⟩
  rw [e]
  exact Nat.find_min' p ⟨w,ht.trans hw.le,rfl⟩

theorem adjacent (h : Presentation S D) (c : consecutive S D s t) : parent S t = s := by
  obtain ⟨m,n,l,r⟩ := c
  obtain ⟨a,b,k⟩ := parent_spec S t (by omega)
  exact le_antisymm (le_of_not_gt fun e => r _ e a (down h b n))
    (k s l ((iff_later h s).mp m t l.le)).1

theorem truth : Expected.truth := by
  intro S D h
  refine ⟨?_,iff_later h,(iff_later h 0).mpr (fun t _ => root S t),unbounded h,
    fun s t m n => (le_total s t).imp ((iff_later h s).mp m t) ((iff_later h t).mp n s),
    fun _ _ => down h, fun _ _ => adjacent h⟩
  intro b
  obtain ⟨n,hn⟩ := settles S D h b
  refine ⟨n+b+1,fun s hs => lower (by omega) ?_⟩
  intro j hj
  by_contra! lt
  exact hj.2 ((hn (s-1) (by omega) j lt).mpr ((hn s (by omega) j lt).mp hj.1))

theorem detect (h : Presentation S D) (k : Monotone T) {u y : ℕ}
    (a : s < u) (b : u < t) (c : consecutive S D s t) (m : y ∈ T u \ T (u-1)) :
    missed S T D s u t y := by
  have e := adjacent h c
  have n := k (show u ≤ t-1 by omega) m.1
  exact ⟨a,b,c,e,⟨k b.le m.1, fun l => m.2 (k (show parent S t ≤ u-1 by omega) l)⟩,
    n,fun l => l.2 n⟩

theorem comparison : Expected.comparison := by
  intro S D h T k u y hu f m
  have p := unbounded h u
  obtain ⟨a,b⟩ := Nat.find_spec p
  let t := Nat.find p
  have l : u < t := lt_of_le_of_ne a (fun e => f (e.symm ▸ b))
  obtain ⟨r,q,_⟩ := parent_spec S t (by omega)
  have n := down h q b
  have z (v) (hv : v ∈ chain S D) (vt : v < t) : v < u :=
    lt_of_not_ge fun g => Nat.find_min p vt ⟨g,hv⟩
  refine ⟨_,t,detect h k (z _ n r) l ⟨n,b,r,?_⟩ m⟩
  intro v av vt mv
  have w := (parent_spec S t (by omega)).2.2 v vt ((iff_later h v).mp mv t vt.le)
  exact (not_le_of_gt av) w.1

private theorem cfind {α : Type} [Primcodable α] (P : α → ℕ → Prop)
    [∀ x, DecidablePred (P x)] (p : ∀ x, ∃ i, P x i)
    {f : α → ℕ → Bool} (hf : Computable₂ f) (e : ∀ x i, f x i = true ↔ P x i) :
    Computable (fun x => Nat.find (p x)) := by
  apply (Partrec.rfind hf.partrec₂).of_eq_tot
  intro x
  apply Nat.mem_rfind.mpr
  constructor
  · simp [e,Nat.find_spec]
  · intro i hi
    have n := mt (e x i).mp (Nat.find_min (p x) hi)
    simp [Bool.eq_false_iff.mpr n]

private theorem cAll {α : Type} [Primcodable α] {f : α → ℕ → Bool}
    {b : α → ℕ} (hf : Computable₂ f) (hb : Computable b) :
    Computable fun x => decide (∀ i < b x, f x i = true) := by
  let step := fun (x : α) (q : ℕ × Bool) => q.2 && f x q.1
  have hs : Computable₂ step := Primrec.and.to_comp.comp (Computable.snd.comp .snd)
    (hf.comp .fst (Computable.fst.comp .snd))
  apply (Computable.nat_rec hb (.const true) hs).of_eq
  intro x
  induction b x with
  | zero => simp
  | succ n ih =>
    simp only [step,ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.forall_lt_succ_right]

theorem cLength (h : Presentation S D) : Computable (lengthAt S) := by
  let f := fun s i : ℕ => (i == s) || (bit (S s) i && !bit (S (s-1)) i)
  have hf : Computable₂ f := Primrec.or.to_comp.comp (Primrec.beq.to_comp.comp .snd .fst)
    (Primrec.and.to_comp.comp h.1 (Primrec.not.to_comp.comp
      (h.1.comp (Primrec.nat_sub.to_comp.comp .fst (.const 1)) .snd)))
  exact cfind (fun s i => i = s ∨ i ∈ S s \ S (s-1)) (fun s => ⟨s,.inl rfl⟩)
    hf (by simp [f,bit])

theorem cAncestor (h : Presentation S D) :
    Computable₂ (fun s => bit {t | ancestor S s t}) := by
  let f := fun (p : ℕ × ℕ) (v : ℕ) =>
    decide (v ≤ p.1) || decide (lengthAt S p.1 ≤ lengthAt S v)
  have hf : Computable₂ f := Primrec.or.to_comp.comp
    (Primrec.nat_le.decide.to_comp.comp .snd (Computable.fst.comp .fst))
    (Primrec.nat_le.decide.to_comp.comp ((cLength h).comp (Computable.fst.comp .fst))
      ((cLength h).comp .snd))
  apply Computable₂.mk
  apply (Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp
    (Computable.fst (β := ℕ)) .snd) (cAll hf (Computable.succ.comp .snd))).of_eq
  intro p
  apply Bool.eq_iff_iff.mpr
  simp only [bit,Set.mem_setOf_eq,decide_eq_true_eq,Bool.and_eq_true,ancestor,
    f,Bool.or_eq_true,Nat.lt_succ_iff]
  exact and_congr_right fun _ => ⟨fun a v l r => (a v r).resolve_left (not_le.mpr l),
    fun a v r => or_iff_not_imp_left.mpr fun n => a v (lt_of_not_ge n) r⟩

theorem cParent (h : Presentation S D) : Computable (parent S) := by
  let f := fun t i : ℕ => (i == t) || bit {v | ancestor S (t-1-i) v} t
  have hf : Computable₂ f := Primrec.or.to_comp.comp (Primrec.beq.to_comp.comp .snd .fst)
    ((cAncestor h).comp (Primrec.nat_sub.to_comp.comp
      (Primrec.nat_sub.to_comp.comp .fst (.const 1)) .snd) .fst)
  exact Primrec.nat_sub.to_comp.comp (Primrec.nat_sub.to_comp.comp .id (.const 1))
    (cfind (fun t i => i = t ∨ ancestor S (t-1-i) t) (fun t => ⟨t,.inl rfl⟩)
      hf (by simp [f,bit]))

open OracleBlocks FND04 PairData Pair

private theorem ordinaryGen {f : ℕ → ℕ} (hf : Computable f) :
    Generated (fun _ x => Part.some (f x)) := by
  obtain ⟨e,he⟩ := C01_06.acceptable.1 _ hf.partrec
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  apply Uniform.generated
  exact ⟨k e, fun X x => ((hk e).2 _ _).trans (congrFun he x)⟩

theorem decideChain (h : Presentation S D) : turingLE (chain S D) D := by
  let test := fun z : ℕ =>
    if characteristic (S (fstT (fstT z))) (fstT (sndT (fstT z))) = sndT z then
      sndT (sndT (fstT z)) else 0
  have c : Computable test := by
    have b := h.1.comp (fstT_pr.comp fstT_pr).to_comp
      (fstT_pr.comp (sndT_pr.comp fstT_pr)).to_comp
    have d : Computable (fun z => (bit (S (fstT (fstT z))) (fstT (sndT (fstT z)))).toNat) :=
      (Computable.cond b (.const 1) (.const 0)).of_eq fun z => by cases bit _ _ <;> rfl
    apply (Computable.cond (Primrec.eq.decide.to_comp.comp d sndT_pr.to_comp)
      (sndT_pr.comp (sndT_pr.comp fstT_pr)).to_comp (.const 0)).of_eq
    intro z
    by_cases a : (bit (S (fstT (fstT z))) (fstT (sndT (fstT z)))).toNat = sndT z <;> simp [test,characteristic,a]
  let g : Family := fun _ _ => Part.some 1
  let j : Family := fun X z => Part.some (test (pairT z (characteristic X (fstT (sndT z)))))
  have gj : Generated j := by
    have a := ((Generated.pr _ Primrec.id).pair
      ((Generated.pr _ (fstT_pr.comp sndT_pr)).bind .ask)).bind (ordinaryGen c)
    simpa [j] using a
  have recG := generatedIteration g j (.pr _ (.const _)) gj
  have input := ordinaryGen (pairT_pr.to_comp.comp Computable.id (cLength h))
  obtain ⟨e,he⟩ := (input.bind recG).uniform
  refine ⟨e,fun s => ?_⟩
  have loop (n : ℕ) : iteration g j D s n =
      Part.some (if ∀ i < n, i ∈ S s ↔ i ∈ D then 1 else 0) := by
    induction n with
    | zero => simp [iteration,g]
    | succ n ih =>
      rw [iteration,ih,Part.bind_some]
      simp only [j,test,Machine.left,Machine.right,
        Nat.forall_lt_succ_right]
      by_cases a : n ∈ S s <;> by_cases b : n ∈ D <;> simp [characteristic,bit,a,b]
  simp only [he,Part.bind_some,Machine.left,Machine.right,id_eq]
  rw [loop]
  simp only [characteristic,bit,chain,Set.mem_setOf_eq]
  split
  · rename_i m; rw [decide_eq_true m]; exact Part.mem_some _
  · rename_i m; rw [decide_eq_false m]; exact Part.mem_some _ 

theorem effective : Expected.effective := fun S D h =>
  ⟨Nat.eq_zero_of_le_zero (length_le S 0),cLength h,cAncestor h,cParent h,decideChain h⟩

namespace Example

def mark (n : ℕ) := (n+1)*(n+1)

theorem mark_pr : Primrec mark :=
  Primrec.nat_mul.comp Primrec.succ Primrec.succ

theorem growth (n) : mark (n+1) = mark n + 2*n + 3 := by
  unfold mark
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
  omega

theorem increasing : StrictMono mark :=
  strictMono_nat_of_lt_succ fun n => by rw [growth]; omega

theorem big (n) : n < mark n := by
  induction n with
  | zero => decide
  | succ n ih => rw [growth]; omega

def slow (s : ℕ) : Set ℕ := {i | mark i ≤ s}

theorem slowPres : Presentation slow Set.univ := by
  refine ⟨?_,fun s => (Set.finite_Iic s).subset ?_,?_,?_⟩
  · apply Computable₂.mk
    apply (Primrec.nat_le.decide.comp (mark_pr.comp .snd) .fst).to_comp.of_eq
    intro p
    apply Bool.eq_iff_iff.mpr
    simp only [bit,decide_eq_true_eq]; rfl
  · intro x hx
    exact (big x).le.trans hx
  · intro a b ab i hi
    exact le_trans hi ab
  · ext i
    exact iff_of_true (Set.mem_univ _) (Set.mem_iUnion.mpr ⟨mark i,le_refl (mark i)⟩)

theorem good (n) : mark n ∈ chain slow Set.univ := by
  have e : lengthAt slow (mark n) ≤ n :=
    entry ⟨le_refl (mark n),show ¬ mark n ≤ mark n - 1 by have := big n; omega⟩
  intro i hi
  exact iff_of_true (increasing.monotone (hi.le.trans e)) (Set.mem_univ _)

theorem apart (n) : consecutive slow Set.univ (mark n) (mark (n+1)) := by
  refine ⟨good n,good _,increasing (Nat.lt_succ_self _),?_⟩
  intro v a b m
  have l : v ≤ lengthAt slow v := by
    apply lower le_rfl
    intro i hi
    have x : mark i ≤ v := hi.1
    have y : ¬ mark i ≤ v-1 := hi.2
    rcases le_or_gt i n with k|k
    · have := increasing.monotone k
      omega
    · have : mark (n+1) ≤ mark i := increasing.monotone k
      omega
  have := big n
  exact (not_le_of_gt b) ((m (n+1) (by omega)).mpr (Set.mem_univ _))

def stops (e s : ℕ) : Bool := (phiStage e Set.univ e s).isSome

theorem stops_pr : Primrec₂ stops := by
  have yes : Primrec₂ (fun (_ : ℕ) => full Set.univ) := by
    have eq : full Set.univ = fun _ => some true := by funext i; simp [full,bit]
    rw [eq]
    exact Primrec.const _
  have p : Primrec₂ (fun e s => output (simulate e (full Set.univ) e s)) :=
    output_pr.comp ((Oracle.uniform _ yes).2.comp
      (Primrec.fst.pair ((Primrec.const 0).pair (Primrec.fst.pair .snd))))
  apply Primrec₂.mk
  apply (Primrec.option_isSome.comp p).of_eq
  intro z
  exact congrArg Option.isSome (correspondence _ _ _ _).2

theorem stays {e a b} (h : a ≤ b) (m : stops e a = true) : stops e b = true := by
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp m
  have hh := ((bounded_iff _ _ _ _ _).mp hy).1
  apply Option.isSome_iff_exists.mpr
  refine ⟨y,?_⟩
  unfold phiStage bounded
  rw [frozen _ _ _ _ hh _ h]
  exact hy

def upper (s : ℕ) : Set ℕ := {i |
  (i % 2 = 0 ∧ mark (i/2) < s) ∨
  (i % 2 = 1 ∧ i ≤ s ∧ stops (i/2) s = true)}

theorem upperMon : Monotone upper := by
  intro a b l i m
  rcases m with ⟨e,k⟩|⟨e,k,r⟩
  · exact .inl ⟨e,lt_of_lt_of_le k l⟩
  exact .inr ⟨e,k.trans l,stays l r⟩

theorem upperPres : Presentation upper (Oracle.join Set.univ (jump Set.univ)) := by
  refine ⟨?_,?_,upperMon,?_⟩
  · let r := fun p : ℕ × ℕ => p.2 % 2
    let q := fun p : ℕ × ℕ => p.2 / 2
    have cr : Primrec r := Primrec.nat_mod.comp .snd (.const _)
    have cq : Primrec q := Primrec.nat_div.comp .snd (.const _)
    have a := Primrec.and.comp (Primrec.eq.decide.comp cr (.const 0))
      (Primrec.nat_lt.decide.comp (mark_pr.comp cq) .fst)
    have b := Primrec.and.comp (Primrec.eq.decide.comp cr (.const 1))
      (Primrec.and.comp (Primrec.nat_le.decide.comp .snd .fst) (stops_pr.comp cq .fst))
    apply Computable₂.mk
    apply (Primrec.or.comp a b).to_comp.of_eq
    intro p
    apply Bool.eq_iff_iff.mpr
    simp only [bit,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true]
    rfl
  · intro s
    apply (Set.finite_Iic (2*s)).subset
    intro i m
    change i ≤ 2*s
    rcases m with ⟨_,l⟩|⟨_,l,_⟩
    · have := big (i/2)
      omega
    omega
  · ext i
    rw [Set.mem_iUnion]
    simp only [Oracle.join,Set.mem_union,Set.mem_image]
    constructor
    · rintro (⟨e,_,rfl⟩|⟨e,m,rfl⟩)
      · refine ⟨mark e + 1,Or.inl ⟨by omega,?_⟩⟩
        rw [show 2*e/2 = e by omega]
        exact Nat.lt_succ_self _
      · obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp m
        obtain ⟨s,hs⟩ := (mem_eval_iff ..).mp hy
        refine ⟨max s (2*e+1),Or.inr ⟨by omega,le_max_right ..,?_⟩⟩
        rw [show (2*e+1)/2 = e by omega]
        exact stays (le_max_left ..) (Option.isSome_iff_exists.mpr ⟨y,hs⟩)
    · rintro ⟨s,⟨a,_⟩|⟨a,_,b⟩⟩
      · exact Or.inl ⟨i/2,Set.mem_univ _,by omega⟩
      · obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp b
        exact Or.inr ⟨i/2,Part.dom_iff_mem.mpr ⟨y,(mem_eval_iff ..).mpr ⟨s,hy⟩⟩,by omega⟩

theorem changeAt (n) : 2*n ∈ upper (mark n+1) \ upper (mark n+1-1) := by
  simp [upper,show 2*n/2 = n by omega]

end Example

open Example in
theorem gaps : Expected.gaps := by
  refine ⟨_,_,_,_,slowPres,upperPres,enumerableUnion _ _ slowPres,
    enumerableUnion _ _ upperPres,leJoinLeft _ _,fun h =>
    C03_02.jumpNotBelow _ ((leJoinRight _ _).trans h),?_⟩
  intro n
  have c := apart n
  have a := Nat.lt_succ_self (mark n)
  have b : mark n + 1 < mark (n+1) := by rw [growth]; omega
  refine ⟨mark n,mark n+1,mark (n+1),2*n,by omega,c.2.2.2 _ a b,changeAt n,
    detect slowPres upperMon a b c (changeAt n),?_⟩
  rw [adjacent slowPres c,growth]
  omega

end
end PC2D1.FND05.TrueStages
