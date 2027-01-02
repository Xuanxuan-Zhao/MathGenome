import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.LeastGraph
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.QFinite
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.LeastGraph
open Arithmetic HilbertSyntax Function FirstOrder
open private Sat N S Laws LEq Below laws prove en es neg imp eqn ex sle bounded
  strictBound splitAtN addN ns transfer stdLaws stdN belowN from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.QFinite

attribute [local instance] standard
variable {D : Fm []} {ws : List Nat} {y t n : Nat}

private def Test (D : Fm []) (n : Nat) : List Nat → (Nat → Nat) → Prop
  | [], a => TrueInNat D a
  | w :: l, a => ∃ i ≤ n, Test D n l (update a w i)

private theorem testGraph (a : Nat → Nat) :
    Test D n ws a → TrueInNat (exBlock ws D) a := by
  induction ws generalizing a with
  | nil => exact id
  | cons w l ih =>
    rintro ⟨i,_,hi⟩
    exact (ex a w (exBlock l D)).mpr ⟨i,ih _ hi⟩

private theorem eventual (a : Nat → Nat) :
    TrueInNat (exBlock ws D) a → ∃ k, ∀ m ≥ k, Test D m ws a := by
  induction ws generalizing a with
  | nil => exact fun h => ⟨0,fun _ _ => h⟩
  | cons w l ih =>
    intro h
    obtain ⟨i,hi⟩ := (ex a w (exBlock l D)).mp h
    obtain ⟨k,hk⟩ := ih _ hi
    exact ⟨max i k,fun m hm => ⟨i,by omega,hk m (by omega)⟩⟩

private def New (D : Fm []) (ws : List Nat) (y t : Nat) :=
  y < t ∧ (∀ i ∈ D.fv, i < t) ∧ ∀ i ∈ ws, i < t

private theorem newFresh : New D ws y (fresh D ws y) := by
  have b (i : Nat) (hi : i ∈ insert y (D.fv ∪ ws.toFinset)) : i < fresh D ws y :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  exact ⟨b y (by simp),fun i hi => b i (by simp [hi]),fun i hi => b i (by simp [hi])⟩

private theorem newer (h : New D ws y t) : New D ws y (t+1) :=
  ⟨Nat.lt_succ_of_lt h.1,fun i hi => Nat.lt_succ_of_lt (h.2.1 i hi),
    fun i hi => Nat.lt_succ_of_lt (h.2.2 i hi)⟩

private theorem de (hd : Delta0 D) (h : New D ws y t) : Delta0 (E D ws y t) := by
  refine .neg (.imp (.cmp false _ _) (.neg ?_))
  have hw := h.2.2
  clear h
  induction ws with
  | nil => exact hd
  | cons w l ih =>
    have e := (hw w (by simp)).ne
    exact .ex false w (.var t) (by simp [e]) (ih fun i hi => hw i (by simp [hi]))

private theorem dm (hd : Delta0 D) (h : New D ws y t) : Delta0 (matrix D ws y t) := by
  have e := (newer h).1.ne
  exact .neg (.imp (de hd h) (.neg (.all true _ (.var t) (by simp)
    (.all false y (.var (t+1)) (by simp [e]) (.neg (de hd (newer h)))))))

variable {M : Type} [(lang []).Structure M] [Nonempty M]
private theorem conjSat (ρ : Nat → M) (p q : Fm []) :
    Sat ρ (p.conj q) ↔ Sat ρ p ∧ Sat ρ q := by
  simp only [Formula.conj,neg,imp,not_imp,not_not]

private theorem leSat (ρ : Nat → M) (x z : Nat) :
    Sat ρ (le (.var x) (.var z)) ↔ LEq (ρ x) (ρ z) := sle _ _ _

private theorem guard (h : Laws M) (x : M) (m : Nat) :
    LEq x (N M m) ↔ ∃ i ≤ m, x = N M i := by
  simpa only [Below,Nat.lt_succ_iff] using bounded h x m

private def Agree (D : Fm []) (a : Nat → Nat) (ρ : Nat → M) :=
  ∀ i ∈ D.fv, ρ i = N M (a i)

private theorem wit (h : Laws M) (hd : Delta0 D) (hw : ∀ i ∈ ws, i < t)
    (a : Nat → Nat) (ρ : Nat → M) (ha : Agree D a ρ) (ht : ρ t = N M n) :
    Sat ρ (witnesses D ws t) ↔ Test D n ws a := by
  induction ws generalizing a ρ with
  | nil =>
    exact (FOL.SubProof.dep D.toFOL ρ (N M ∘ a) ha).trans (transfer h hd a)
  | cons w l ih =>
    have e := (hw w (by simp)).ne'
    change Sat ρ (.ex w ((le (.var w) (.var t)).conj (witnesses D l t))) ↔ _
    simp only [ex,conjSat,leSat,update_self,update_of_ne e,ht,guard h,Test]
    have step (i : Nat) : Sat (update ρ w (N M i)) (witnesses D l t) ↔
        Test D n l (update a w i) := by
      apply ih (fun j hj => hw j (by simp [hj]))
      · intro j hj
        by_cases hjw : j = w
        · simp [hjw]
        · simp [hjw,ha j hj]
      · simp [e,ht]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,hs⟩
      exact ⟨i,hi,(step i).mp hs⟩
    · rintro ⟨i,hi,hs⟩
      exact ⟨_,⟨i,hi,rfl⟩,(step i).mpr hs⟩

private def NoEarlier (D : Fm []) (ws : List Nat) (y t : Nat) (ρ : Nat → M) :=
  ∀ u : M, LEq (S u) (ρ t) → ∀ v : M, LEq v u →
    ¬ Sat (update (update ρ (t+1) u) y v) (E D ws y (t+1))

private theorem mat (h : New D ws y t) (ρ : Nat → M) :
    Sat ρ (matrix D ws y t) ↔ Sat ρ (E D ws y t) ∧ NoEarlier D ws y t ρ := by
  rw [matrix,conjSat]
  apply and_congr_right
  intro _
  change (∀ u, Sat (update ρ (t+1) u) (le (succ (.var (t+1))) (.var t)) →
    ∀ v, Sat (update (update ρ (t+1) u) y v) (le (.var y) (.var (t+1))) →
    ¬ Sat _ (E D ws y (t+1))) ↔ _
  simp only [sle,es,Language.Term.realize_var,update_self,
    update_of_ne (Nat.lt_succ_self t).ne,update_of_ne (newer h).1.ne',NoEarlier]

private theorem success (h : Laws M) (hd : Delta0 D) (ht : New D ws y t)
    (a : Nat → Nat) (ρ : Nat → M) (ha : ∀ i ∈ D.fv, i ≠ y → ρ i = N M (a i))
    (m c : Nat) (hm : ρ t = N M m) (hc : ρ y = N M c) :
    Sat ρ (E D ws y t) ↔ c ≤ m ∧ Test D m ws (update a y c) := by
  have ag : Agree D (update a y c) ρ := by
    intro i hi
    by_cases e : i = y
    · simp [e,hc]
    · simp [e,ha i hi e]
  rw [E,conjSat,leSat,hm,hc,bounded h,belowN h,Nat.lt_succ_iff,wit h hd ht.2.2 _ _ ag hm]

private theorem inner (h : Laws M) (hd : Delta0 D) (ht : New D ws y t)
    (a : Nat → Nat) (ρ : Nat → M) (ha : ∀ i ∈ D.fv, i ≠ y → ρ i = N M (a i))
    (m c : Nat) :
    Sat (update (update ρ (t+1) (N M m)) y (N M c)) (E D ws y (t+1)) ↔
      c ≤ m ∧ Test D m ws (update a y c) := by
  apply success h hd (newer ht) a
  · intro i hi e
    simp [e,((newer ht).2.1 i hi).ne,ha i hi e]
  · simp [(newer ht).1.ne']
  · simp

private theorem atOutput (h : Laws M) (hd : Delta0 D) (a : Nat → Nat) (c : Nat)
    (hg : TrueInNat (exBlock ws D) (update a y c)) (hs : Single (exBlock ws D) y)
    (x : M) : Sat (update (N M ∘ a) y x) (F D ws y) ↔ x = N M c := by
  classical
  let t := fresh D ws y
  have ht : New D ws y t := newFresh
  let P := fun m => c ≤ m ∧ Test D m ws (update a y c)
  have hp : ∃ m, P m := by
    obtain ⟨k,hk⟩ := eventual _ hg
    exact ⟨max k c,le_max_right _ _,hk _ (le_max_left _ _)⟩
  let m := Nat.find hp
  have ok : P m := Nat.find_spec hp
  let r := fun x z : M => update (update (N M ∘ a) y x) t z
  have ag (v z : M) : ∀ i ∈ D.fv, i ≠ y → r v z i = N M (a i) := by
    intro i hi e
    simp [r,e,(ht.2.1 i hi).ne]
  have rt (v z : M) : r v z t = z := update_self ..
  have ry (v z : M) : r v z y = v := by simp [r,ht.1.ne]
  change Sat _ (.ex t (matrix D ws y t)) ↔ _
  rw [ex]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨he,hn⟩ := (mat ht (r x z)).mp hz
    rcases splitAtN h z (m+1) with ⟨j,_,rfl⟩ | ⟨b,rfl⟩
    · have hy := (leSat _ y t).mp ((conjSat _ _ _).mp he).1
      rw [ry,rt,guard h] at hy
      obtain ⟨d,_,rfl⟩ := hy
      have hd' := (success h hd ht a _ (ag _ _) j d (rt _ _) (ry _ _)).mp he
      rw [hs a d c (testGraph _ hd'.2) hg]
    · exfalso
      apply hn (N M m) _ (N M c) ((guard h _ _).mpr ⟨c,ok.1,rfl⟩)
      · exact (inner h hd ht a _ (ag _ _) m c).mpr ok
      · rw [rt,← ns]
        exact ⟨b,addN h b (m+1)⟩
  · rintro rfl
    refine ⟨N M m,(mat ht _).mpr ⟨(success h hd ht a _ (ag _ _) m c (rt _ _) (ry _ _)).mpr ok,?_⟩⟩
    intro u hu v hv he
    change LEq (S u) (r (N M c) (N M m) t) at hu
    rw [rt,strictBound h] at hu
    obtain ⟨j,hj,rfl⟩ := hu
    obtain ⟨d,_,rfl⟩ := (guard h _ _).mp hv
    have hjd := (inner h hd ht a _ (ag _ _) j d).mp he
    have e := hs a d c (testGraph _ hjd.2) hg
    subst d
    exact Nat.find_min hp hj hjd

private theorem agreement (hd : Delta0 D) (hs : Single (exBlock ws D) y) (a : Nat → Nat) :
    TrueInNat (F D ws y) a ↔ TrueInNat (exBlock ws D) a := by
  constructor
  · intro hf
    let t := fresh D ws y
    have ht : New D ws y t := newFresh
    obtain ⟨m,hm⟩ := (ex a t (matrix D ws y t)).mp hf
    have he := ((mat ht _).mp hm).1
    have ag : ∀ i ∈ D.fv, i ≠ y → update a t m i = N Nat (a i) := by
      intro i hi _
      simp [(ht.2.1 i hi).ne,stdN]
    have hw := (success stdLaws hd ht a _ ag m (a y) (by simp [stdN])
      (by simp [ht.1.ne,stdN])).mp he
    simpa using testGraph _ hw.2
  · intro hg
    have hc : TrueInNat (exBlock ws D) (update a y (a y)) := by simpa
    have h := (atOutput stdLaws hd a (a y) hc hs (a y)).mpr (stdN _).symm
    rw [show N Nat ∘ a = a from funext fun i => stdN _,update_eq_self] at h
    exact h

private theorem substAt (g : Fm []) (ρ : Nat → M) (a : Nat → Nat) (y : Nat) :
    Sat ρ (g.subst (update (numeral ∘ a) y (.var y))) ↔
    Sat (update (N M ∘ a) y (ρ y)) g := by
  unfold Sat
  rw [Hilbert.toSub,FOL.SubProof.sat]
  apply FOL.SubProof.dep
  intro i _
  by_cases e : i = y
  · simp [e]
  · simp [e,en]

theorem represent : Expected.represent := by
  intro D ws y hd hs
  refine ⟨⟨[fresh D ws y],_,dm hd newFresh,rfl⟩,agreement hd hs,?_⟩
  intro a c hg
  apply prove
  intro M _ _ H ρ
  let p := (F D ws y).subst (update (numeral ∘ a) y (.var y))
  let q : Fm [] := .equal (.var y) (numeral c)
  change ∀ x, Sat (update ρ y x) ((p.imp q).conj (q.imp p))
  intro x
  have eq : Sat (update ρ y x) p ↔ Sat (update ρ y x) q := by
    unfold p q
    rw [substAt,eqn,Language.Term.realize_var,update_self,en]
    exact atOutput (laws H) hd a c hg hs x
  exact (conjSat _ _ _).mpr ⟨eq.mp,eq.mpr⟩

end PC2D1.FND04.LeastGraph
