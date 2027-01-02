import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Records
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Pack
import Mathlib.Data.Nat.ChineseRemainder

namespace PC2D1.FND04.Records

private theorem ordered (L K i j : ℕ) (h : i < j) (hj : j < L) :
    Nat.Coprime (modulus (stride L K) i) (modulus (stride L K) j) := by
  let d := stride L K
  have hd : j-i ∣ d := dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) (by omega)) _
  have hc : Nat.Coprime (modulus d i) d := by
    simp [modulus, Nat.coprime_add_mul_right_left]
  have e : modulus d j = modulus d i + (j-i)*d := by
    unfold modulus
    rw [Nat.add_assoc, ← Nat.add_mul, show i+1+(j-i) = j+1 by omega]
  change Nat.Coprime (modulus d i) (modulus d j)
  rw [e, Nat.coprime_self_add_right]
  exact (hc.of_dvd_right hd).mul_right hc

theorem coprime : Spec.coprime := by
  intro L K i j hi hj ne
  rcases ne.lt_or_gt with h|h
  · exact ordered L K i j h hj
  · exact (ordered L K j i h hi).symm

theorem solution : Spec.solution := by
  intro L K u hu
  let d := stride L K
  have nz : ∀ i ∈ Finset.range L, modulus d i ≠ 0 := by simp [modulus]
  have pp : Set.Pairwise (↑(Finset.range L) : Set ℕ)
      (fun i j => Nat.Coprime (modulus d i) (modulus d j)) :=
    fun i hi j hj => coprime L K i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  let z := Nat.chineseRemainderOfFinset u (modulus d) (Finset.range L) nz pp
  have hz : z.val < bound L d := Nat.chineseRemainderOfFinset_lt_prod u (modulus d) nz pp
  have ok : ∀ i < L, beta z.val d i = u i := by
    intro i hi
    have big : K+1 ≤ d := Nat.le_mul_of_pos_right _ (Nat.factorial_pos L)
    have lt : u i < modulus d i := by
      have := hu i hi
      unfold modulus
      rw [Nat.succ_mul]
      omega
    exact Eq.trans (show z.val % modulus d i = u i % modulus d i from z.property i (Finset.mem_range.mpr hi)) (Nat.mod_eq_of_lt lt)
  let p := fun b => ∀ i < L, beta b d i = u i
  let b := solve L d u
  have s := PRScheme.least (fun _ : Unit => bound L d) (fun _ c => decide (p c)) ()
  change b ≤ bound L d ∧ (b < bound L d → decide (p b) = true) ∧
    (∀ c < b, decide (p c) = false) ∧ _ at s
  have least : ∀ c, p c → b ≤ c := fun c hc =>
    le_of_not_gt fun lt => (decide_eq_false_iff_not.mp (s.2.2.1 c lt)) hc
  have lt := lt_of_le_of_lt (least _ ok) hz
  exact ⟨lt, of_decide_eq_true (s.2.1 lt), least⟩

theorem access : Spec.access := by
  intro L b d
  simp [mk, length, num, step, read, (Pack.decode _ _).1, (Pack.decode _ _).2]
  intro i hi
  simp [hi]

theorem outside : Spec.outside := by
  intro r i h
  simp [read, Nat.not_lt.mpr h]

theorem initial : Spec.initial := (access 0 0 0).1

theorem restriction : Spec.restriction := by
  intro r n
  have h := access (min n (length r)) (num r) (step r)
  refine ⟨h.1, ?_⟩
  intro i hi
  by_cases e : i < length r
  · exact (h.2.2.2 i (lt_min hi e)).trans (by simp [read,e])
  · rw [outside r i (le_of_not_gt e), outside _ i]
    exact h.1.symm ▸ (le_trans (min_le_right n (length r)) (le_of_not_gt e))

theorem extension : Spec.extension := by
  intro r x
  let L := length r + 1
  let K := num r + x
  let d := stride L K
  have hu : ∀ i < L, desired r x i ≤ K := by
    intro i _
    unfold desired K
    split
    · rename_i hi
      simp only [read, if_pos hi, beta]
      exact le_trans (Nat.mod_le _ _) (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _
  have sol := (solution L K (desired r x) hu).2.1
  have a := access L (solve L d (desired r x)) d
  refine ⟨a.1, ?_, ?_⟩
  · intro i hi
    have hi' : i < L := Nat.lt_succ_of_lt hi
    exact (a.2.2.2 i hi').trans ((sol i hi').trans (by simp [desired,hi]))
  · have hi : length r < L := Nat.lt_succ_self _
    exact (a.2.2.2 _ hi).trans ((sol _ hi).trans (by simp [desired]))

theorem represent : Spec.represent := by
  intro xs
  let u := fun i => xs.getD i 0
  have hu : ∀ i < xs.length, u i ≤ Pack.payload xs := by
    intro i hi
    simpa [u, List.getD_eq_getElem?_getD, hi] using
      (Pack.smaller xs xs[i] (List.getElem_mem hi)).le
  let d := stride xs.length (Pack.payload xs)
  let b := solve xs.length d u
  have a := access xs.length b d
  refine ⟨mk xs.length b d, a.1, ?_⟩
  intro i
  by_cases hi : i < xs.length
  · exact (a.2.2.2 i hi).trans ((solution _ _ u hu).2.1 i hi)
  · rw [outside _ i (a.1.le.trans (le_of_not_gt hi))]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt hi)]

private theorem modPR : Primrec₂ modulus :=
  (Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.succ.comp .snd) .fst)).to₂

private theorem factPR : Primrec Nat.factorial := by
  apply (Primrec.nat_rec₁ (f := fun n v : ℕ => (n+1)*v) 1
    (Primrec.nat_mul.comp (Primrec.succ.comp .fst) .snd).to₂).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.factorial_succ, ih]

private theorem prodPR : Primrec₂ bound := by
  have h := Primrec.nat_rec (g := fun d p => p.2 * modulus d p.1) (.const (1 : ℕ))
    (Primrec.nat_mul.comp (Primrec.snd.comp .snd)
      (modPR.comp .fst (Primrec.fst.comp .snd))).to₂
  apply (h.comp (Primrec.snd (α := ℕ) (β := ℕ)) Primrec.fst).to₂.of_eq
  intro L d
  unfold bound
  induction L with
  | zero => simp
  | succ n ih =>
    simp only [Finset.prod_range_succ]
    exact congrArg (· * modulus d n) ih

theorem arithmeticPR : Spec.arithmeticPR :=
  ⟨Primrec.nat_mod.comp .fst (modPR.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)),
    (Primrec.nat_mul.comp (Primrec.succ.comp .snd) (factPR.comp .fst)).to₂, prodPR⟩

theorem solvePR : Spec.solvePR := by
  intro α _ L d u hL hd hu
  have test : PrimrecRel (fun p : α × ℕ => fun i => beta p.2 (d p.1) i = u p.1 i) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp .fst)
      (modPR.comp (hd.comp (Primrec.fst.comp .fst)) .snd))
      (hu.comp (Primrec.fst.comp .fst) .snd)
  have all := (PRScheme.bounded (hL.comp Primrec.fst) test).1
  exact PRScheme.search (b := fun a => bound (L a) (d a))
    (p := fun a b => decide (∀ i < L a, beta b (d a) i = u a i))
    (prodPR.comp hL hd) all.decide.to₂

theorem operationsPR : Spec.operationsPR := by
  have mkPR : Primrec (fun p : ℕ × ℕ × ℕ => mk p.1 p.2.1 p.2.2) :=
    Pack.packPR.comp .fst (Pack.packPR.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
  have l : Primrec length := Pack.decodePR.1
  have n : Primrec num := Pack.decodePR.1.comp Pack.decodePR.2
  have s : Primrec step := Pack.decodePR.2.comp Pack.decodePR.2
  have r : Primrec₂ read :=
    (Primrec.ite (Primrec.nat_lt.comp .snd (l.comp .fst))
      (Primrec.nat_mod.comp (n.comp .fst) (modPR.comp (s.comp .fst) .snd)) (.const 0)).to₂
  refine ⟨mkPR,l,n,s,r,?_,?_⟩
  · exact (mkPR.comp ((Primrec.nat_min.comp .snd (l.comp .fst)).pair
      ((n.comp .fst).pair (s.comp .fst)))).to₂
  · have hL : Primrec (fun p : ℕ × ℕ => length p.1 + 1) := Primrec.succ.comp (l.comp .fst)
    have hd := arithmeticPR.2.1.comp hL (Primrec.nat_add.comp (n.comp .fst) .snd)
    have hu : Primrec₂ (fun p : ℕ × ℕ => desired p.1 p.2) :=
      (Primrec.ite (Primrec.nat_lt.comp .snd (l.comp (Primrec.fst.comp .fst)))
        (r.comp (Primrec.fst.comp .fst) .snd) (Primrec.snd.comp .fst)).to₂
    exact (mkPR.comp (hL.pair ((solvePR hL hd hu).pair hd))).to₂

end PC2D1.FND04.Records
