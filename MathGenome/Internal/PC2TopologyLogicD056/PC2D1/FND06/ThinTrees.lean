import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ThinTrees
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Bernstein
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.ThinTrees
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Codes
open Core.Truth hiding holds
open Core.Recursion Bernstein Bernstein.Trees ThinGraph ThinArithmetic Bernstein.Test
open private naturalFacts noLoop comparable voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private relationOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
universe u
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

local macro "thinSolveDef" : tactic => `(tactic|
  (repeat' first
    | with_reducible apply Reflection.D.and
    | with_reducible apply Reflection.D.ex
    | with_reducible apply Reflection.D.all
    | with_reducible apply Reflection.D.neg
    | with_reducible apply Reflection.D.imp
    | with_reducible apply Reflection.D.mem
    | with_reducible apply eqD
    | with_reducible apply graphOnD
    | with_reducible apply Reflection.graphD
    | with_reducible apply inclD
    | with_reducible apply pairD
    | dsimp only [Function.comp_apply]))

section Definability
variable (E : M → M → Prop) {α : Type}

theorem hfD (o x : α) : Reflection.D E (fun s => HF E (s o) (s x)) := by
  unfold HF injectsInto
  thinSolveDef

theorem binaryD (o x : α) : Reflection.D E (fun s => Binary E (s o) (s x)) := by
  unfold Binary
  thinSolveDef

theorem packD (d f g a z : α) :
    Reflection.D E (fun s => Pack E (s d) (s f) (s g) (s a) (s z)) := by
  unfold Pack
  thinSolveDef

theorem holdsD (t : Bernstein.Test) (o r x d f g a y : α) (v : ℕ → α) :
    Reflection.D E (fun s => Bernstein.Test.holds E (s o)
      (Bernstein.Test.oracles E (s r) (s x) (s d) (s f) (s g) (s a) (s y)) (s ∘ v) t) := by
  induction t generalizing α with
  | eq i j => exact eqD E (v i) (v j)
  | mem i j => exact Reflection.D.mem E (v i) (v j)
  | neg _ ih => exact (ih o r x d f g a y v).neg
  | conj _ _ ih jh => exact (ih o r x d f g a y v).and (jh o r x d f g a y v)
  | bit l i j =>
    simp only [Bernstein.Test.holds,Function.comp_apply]
    apply Reflection.D.and (Reflection.D.mem E (v i) o)
    apply Reflection.D.and (Reflection.D.mem E (v j) o)
    fin_cases l
    · exact Reflection.D.mem E (v i) r
    · exact Reflection.D.mem E (v i) x
    · exact Reflection.graphD E d (v i) (v j)
    · exact Reflection.graphD E f (v i) (v j)
    · exact Reflection.graphD E g (v i) (v j)
    · exact Reflection.graphD E a (v i) (v j)
    · exact Reflection.D.mem E (v i) y
  | ex t ih =>
    simp only [Bernstein.Test.holds]
    apply Reflection.D.ex
    apply Reflection.D.and (hfD E (some o) none)
    apply (ih (some o) (some r) (some x) (some d) (some f) (some g) (some a) (some y)
      (fun i => Nat.casesOn i none (some ∘ v))).cong
    intro s
    apply iff_of_eq
    congr 1
    funext i
    cases i <;> rfl
end Definability

variable (H : modelsZF E) (ho : leastInductive E o)
include H ho
section Tests
variable {V : Fin 7 → M → M → Prop}
def tag : ℕ → ℕ → ℕ → Bernstein.Test
  | 0,w,i => allNat w (.neg (.mem 0 (i+1)))
  | n+1,w,i => someNat w (.conj (tag n (w+1) 0)
      (allNat (w+1) (iffTest (.mem 0 (i+2)) (implies (.neg (.mem 0 1)) (.eq 0 1)))))

theorem tagIff (base : Codes.Grid.Base E o) (n : ℕ)
    (V : Fin 7 → M → M → Prop) (v : ℕ → M) (w i : ℕ) (hw : v w = o) (hi : E (v i) o) :
    Bernstein.Test.holds E o V v (tag n w i) ↔ v i = (base.num n).val := by
  have ext := (extensionalitySemantics E).mp (H _ (by simp [memZF]))
  induction n generalizing v w i with
  | zero =>
    rw [tag,holds_allNat H ho hw]
    change (∀ j, E j o → ¬ E j (v i)) ↔ v i = base.z.val
    exact ⟨fun h => ext _ _ fun j => iff_of_false
      (fun e => h j ((naturalFacts H ho _ hi).1 j e) e) (base.hz j),
      fun e j _ => e.symm ▸ base.hz j⟩
  | succ n ih =>
    rw [tag,holds_someNat H ho hw]
    let a := base.num n
    let b := base.s a
    have eq (j) (hj : E j o) :
        Bernstein.Test.holds E o V (push v j) ((tag n (w+1) 0).conj
          (allNat (w+1) (iffTest (.mem 0 (i+2)) (implies (.neg (.mem 0 1)) (.eq 0 1))))) ↔
        j = a.val ∧ ∀ k, E k o → (E k (v i) ↔ E k j ∨ k = j) := by
      rw [Bernstein.Test.holds]
      refine and_congr (ih (push v j) (w+1) 0 hw hj) ?_
      rw [holds_allNat H ho (show push v j (w+1) = o from hw)]
      apply forall_congr'
      intro k
      apply forall_congr'
      intro _
      rw [holds_iff,holds_imp]
      change (E k (v i) ↔ (¬ E k j → k = j)) ↔ _
      tauto
    constructor
    · rintro ⟨j,hj,p⟩
      obtain ⟨rfl,h⟩ := (eq j hj).mp p
      apply ext
      intro k
      have t := base.hs a k
      exact ⟨fun l => t.mpr ((h k ((naturalFacts H ho _ hi).1 k l)).mp l),
        fun l => (h k ((naturalFacts H ho _ b.property).1 k l)).mpr (t.mp l)⟩
    · intro e
      exact ⟨a.val,a.property,(eq _ a.property).mpr ⟨rfl,fun k _ => by rw [e]; exact base.hs a k⟩⟩

omit H ho [Nonempty M] in
theorem down {x y : M} (h : HF E o x) (p : E y x) : HF E o y := by
  obtain ⟨D,n,a,tr,b,c⟩ := h
  exact ⟨D,n,tr x a y p,tr,b,c⟩

def twoT (a b z : ℕ) : Bernstein.Test :=
  .conj (.mem a z) (.conj (.mem b z)
    (.neg (.ex (.conj (.mem 0 (z+1)) (.conj (.neg (.eq 0 (a+1))) (.neg (.eq 0 (b+1))))))))

omit H ho [Nonempty M] in
theorem twoIff (v : ℕ → M) (a b z : ℕ) (hz : HF E o (v z)) :
    Bernstein.Test.holds E o V v (twoT a b z) ↔ twoSet E (v a) (v b) (v z) := by
  change (E (v a) (v z) ∧ E (v b) (v z) ∧ ¬ ∃ x, HF E o x ∧ E x (v z) ∧
    ¬ x = v a ∧ ¬ x = v b) ↔ _
  constructor
  · rintro ⟨l,r,h⟩ x
    exact ⟨fun t => Classical.byContradiction fun e =>
      h ⟨x,down hz t,t,fun k => e (.inl k),fun k => e (.inr k)⟩,
      fun t => t.elim (fun k => k.symm ▸ l) (fun k => k.symm ▸ r)⟩
  intro h
  refine ⟨(h _).mpr (.inl rfl),(h _).mpr (.inr rfl),?_⟩
  rintro ⟨x,_,p,l,r⟩
  exact ((h x).mp p).elim l r

def pairT (a b z : ℕ) : Bernstein.Test :=
  .ex (.conj (twoT (a+1) (a+1) 0)
    (.ex (.conj (twoT (a+2) (b+2) 0) (twoT 1 0 (z+2)))))

omit H ho [Nonempty M] in
theorem pairIff (v : ℕ → M) (a b z : ℕ) (hz : HF E o (v z)) :
    Bernstein.Test.holds E o V v (pairT a b z) ↔ kuratowski E (v a) (v b) (v z) := by
  constructor
  · rintro ⟨x,hx,p,y,hy,q,t⟩
    exact ⟨x,(twoIff (V := V) (push v x) (a+1) (a+1) 0 hx).mp p,y,
      (twoIff (V := V) (push (push v x) y) (a+2) (b+2) 0 hy).mp q,
      (twoIff (V := V) (push (push v x) y) 1 0 (z+2) hz).mp t⟩
  rintro ⟨x,p,y,q,t⟩
  have hx := down hz ((t x).mpr (.inl rfl))
  have hy := down hz ((t y).mpr (.inr rfl))
  exact ⟨x,hx,(twoIff (V := V) (push v x) (a+1) (a+1) 0 hx).mpr p,y,hy,
    (twoIff (V := V) (push (push v x) y) (a+2) (b+2) 0 hy).mpr q,
    (twoIff (V := V) (push (push v x) y) 1 0 (z+2) hz).mpr t⟩

def nextT (w i j : ℕ) : Bernstein.Test :=
  allNat w (iffTest (.mem 0 (j+1)) (implies (.neg (.mem 0 (i+1))) (.eq 0 (i+1))))

theorem nextIff (v : ℕ → M) (w i j : ℕ) (hw : v w = o) (hi : E (v i) o) (hj : E (v j) o) :
    Bernstein.Test.holds E o V v (nextT w i j) ↔ Next E (v i) (v j) := by
  rw [nextT,holds_allNat H ho hw]
  suffices h : (∀ k, E k o → Bernstein.Test.holds E o V (push v k)
      (iffTest (.mem 0 (j+1)) (implies (.neg (.mem 0 (i+1))) (.eq 0 (i+1))))) ↔
      ∀ k, E k o → (E k (v j) ↔ E k (v i) ∨ k = v i) by
    refine h.trans ⟨fun p k => ⟨fun t => (p k ((naturalFacts H ho _ hj).1 k t)).mp t,?_⟩,fun p k _ => p k⟩
    intro t
    exact (p k (t.elim ((naturalFacts H ho _ hi).1 k) (fun e => e.symm ▸ hi))).mpr t
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  rw [holds_iff,holds_imp]
  change (E k (v j) ↔ (¬ E k (v i) → k = v i)) ↔ _
  tauto

end Tests
omit H ho

structure Coding (E : M → M → Prop) (o : M) [Nonempty M] where
  base : Grid.Base E o
  N : M → M → Prop
  G : GridReader
  R : Reader
  names : Names E o N R
  res : Resources E o G R
  model : modelsZF E
  omega : leastInductive E o

variable (C : Coding E o)

def Code (l : ℕ) (i n h u : M) :=
  ∃ k, E k o ∧ Next E k i ∧ ∃ b, HF E o b ∧ ∃ c, HF E o c ∧ ∃ z, HF E o z ∧
    kuratowski E h u b ∧ kuratowski E n b c ∧ kuratowski E (C.base.num l).val c z ∧ C.N k z

theorem codeTotal (l : ℕ) {n h u : M} (hn : E n o) (hh : E h o) (hu : HF E o u) :
    ∃ i, E i o ∧ Code C l i n h u := by
  obtain ⟨b,p,_⟩ := pairExists E C.model h u
  obtain ⟨c,q,_⟩ := pairExists E C.model n b
  obtain ⟨z,r,_⟩ := pairExists E C.model (C.base.num l).val c
  have hb := C.res.pairHF (natHF C.model C.omega hh) hu p
  have hc := C.res.pairHF (natHF C.model C.omega hn) hb q
  have hz := C.res.pairHF (natHF C.model C.omega (C.base.num l).property) hc r
  obtain ⟨k,t⟩ := C.names.total z hz
  have hk := (C.names.valid k z t).1
  obtain ⟨i,hi,ki⟩ := C.omega.1.2 k hk
  exact ⟨i,hi,k,hk,ki,b,hb,c,hc,z,hz,p,q,r,t⟩

variable {C}
theorem nonzero {l i n h u} (c : Code C l i n h u) : i ≠ C.base.z.val := by
  obtain ⟨k,_,p,_⟩ := c
  intro e
  exact C.base.hz k (e ▸ (p k).mpr (.inr rfl))

theorem decode {l l' i n h u m b v} (p : Code C l i n h u) (q : Code C l' i m b v) :
    l = l' ∧ n = m ∧ h = b ∧ u = v := by
  obtain ⟨k,hk,s,a,_,c,_,z,_,p₁,p₂,p₃,t⟩ := p
  obtain ⟨j,hj,r,d,_,f,_,y,_,q₁,q₂,q₃,w⟩ := q
  have e : k = j := by
    rcases (r k).mp ((s k).mpr (.inr rfl)) with x|x
    · rcases (s j).mp ((r j).mpr (.inr rfl)) with g|g
      · exact (noLoop C.model k ((naturalFacts C.model C.omega k hk).2.1 j g k x)).elim
      exact g.symm
    exact x
  subst j
  obtain ⟨eq,rfl⟩ := (pairEquality E C.model _ _ _ _ _ _ p₃ q₃).mp (C.names.unique k z y t w)
  obtain ⟨rfl,rfl⟩ := (pairEquality E C.model _ _ _ _ _ _ p₂ q₂).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E C.model _ _ _ _ _ _ p₁ q₁).mp rfl
  exact ⟨C.base.num_inj (Subtype.ext eq),rfl,rfl,rfl⟩

def codeT (R : Reader) (l w i n h u : ℕ) : Bernstein.Test :=
  someNat w (.conj (nextT (w+1) 0 (i+1))
    (.ex (.ex (.ex (.conj (pairT (h+4) (u+4) 2)
      (.conj (pairT (n+4) 2 1) (.conj
        (someNat (w+4) (.conj (tag l (w+5) 0) (pairT 0 2 1))) (R (w+4) 3 0))))))))

variable (C)
theorem codeIff (V : Fin 7 → M → M → Prop) (v : ℕ → M) (l w i n h u : ℕ)
    (hw : v w = o) (hi : E (v i) o) :
    holds E o V v (codeT C.R l w i n h u) ↔ Code C l (v i) (v n) (v h) (v u) := by
  rw [codeT,holds_someNat C.model C.omega hw]
  unfold Code
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  rw [holds,nextIff C.model C.omega (push v k) (w+1) 0 (i+1) hw hk hi]
  apply and_congr_right'
  rw [holds]
  apply exists_congr
  intro b
  apply and_congr_right
  intro hb
  rw [holds]
  apply exists_congr
  intro c
  apply and_congr_right
  intro hc
  rw [holds]
  apply exists_congr
  intro z
  apply and_congr_right
  intro hz
  let s := push (push (push (push v k) b) c) z
  erw [holds,pairIff s (h+4) (u+4) 2 hb,holds,pairIff s (n+4) 2 1 hc,holds,
    C.names.reads V s (w+4) 3 0 hw hk hz,holds_someNat C.model C.omega (show s (w+4) = o from hw)]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  have aux (a : M) (ha : E a o) :
      holds E o V (push s a) (.conj (tag l (w+5) 0) (pairT 0 2 1)) ↔
        a = (C.base.num l).val ∧ kuratowski E a c z := by
    rw [holds,tagIff C.model C.omega C.base l V (push s a) (w+5) 0 hw ha,
      pairIff (push s a) 0 2 1 hz]
    rfl
  constructor
  · rintro ⟨a,ha,p⟩
    obtain ⟨rfl,q⟩ := (aux a ha).mp p
    exact q
  exact fun q => ⟨_,(C.base.num l).property,(aux _ (C.base.num l).property).mpr ⟨rfl,q⟩⟩

def Block (l : ℕ) (i : M) (p : M → M → M → Prop) :=
  ∃ n, E n o ∧ ∃ h, E h o ∧ ∃ u, HF E o u ∧ Code C l i n h u ∧ p n h u

def blockT (R : Reader) (l w i : ℕ) (p : Bernstein.Test) :=
  someNat w (someNat (w+1) (.ex (.conj (codeT R l (w+3) (i+3) 2 1 0) p)))

def bind3 (s : ℕ → M) (n h u : M) := push (push (push s n) h) u

theorem blockIff {V : Fin 7 → M → M → Prop} (v : ℕ → M) (w i : ℕ) (hw : v w = o)
    (hi : E (v i) o) {l : ℕ} {t : Bernstein.Test} {p : M → M → M → Prop}
    (e : ∀ n h u, E n o → E h o → HF E o u → (holds E o V (bind3 v n h u) t ↔ p n h u)) :
    holds E o V v (blockT C.R l w i t) ↔ Block C l (v i) p := by
  rw [blockT,holds_someNat C.model C.omega hw]
  unfold Block
  apply exists_congr
  intro n
  apply and_congr_right
  intro hn
  rw [holds_someNat C.model C.omega (show push v n (w+1) = o from hw)]
  apply exists_congr
  intro h
  apply and_congr_right
  intro hh
  rw [holds]
  apply exists_congr
  intro u
  apply and_congr_right
  intro hu
  erw [holds,codeIff C V (bind3 v n h u) l (w+3) (i+3) 2 1 0 hw hi]
  exact and_congr Iff.rfl (e n h u hn hh hu)

def Valid (T : M → M → M → Prop) (n h u : M) :=
  E n h ∧ setIncl E u h ∧ T n h u

def StepEdge (T : M → M → M → Prop) (i j : M) :=
  Block C 4 j fun n h u => Valid (E := E) T n h u ∧
    Block C 4 i fun m b v => Valid (E := E) T m b v ∧ E n m ∧ E h b ∧ Nearby E v u h

def Marker (A : Fin 4 → M → M → Prop) (j : M) :=
  ∃ l : Fin 4, Block C l.val j fun n h _ => A l n h

def Edge (T : M → M → M → Prop) (A : Fin 4 → M → M → Prop) (i j : M) :=
  (j = C.base.z.val ∧ i ≠ j) ∨
  (Block C 5 i (fun _ _ _ => True) ∧ Marker C A j) ∨ StepEdge C T i j

def validT (Q : StageReader) (w : ℕ) : Bernstein.Test :=
  .conj (.mem 2 1) (.conj (.neg (.ex (.conj (.mem 0 1) (.neg (.mem 0 2))))) (Q w 2 1 0))

def stepT (R : Reader) (Q : StageReader) (w i j : ℕ) :=
  blockT R 4 w j (.conj (validT Q (w+3))
    (blockT R 4 (w+3) (i+3) (.conj (validT Q (w+6)) (.conj (.mem 5 2)
      (.conj (.mem 4 1) (allNat (w+6) (implies (.mem 0 5) (iffTest (.mem 0 1) (.mem 0 4)))))))))

def either (p q : Bernstein.Test) := implies (.neg p) q

def markT (R : Reader) (w j : ℕ) (l : Fin 4) :=
  blockT R l.val w j (.bit (![2,3,4,5] l) 2 1)

def reader (R : Reader) (Q : StageReader) : Reader := fun w i j =>
  let m := markT R w j
  either (.conj (tag 0 w j) (.neg (.eq i j)))
    (either (.conj (blockT R 5 w i (.eq 0 0))
      (either (m 0) (either (m 1) (either (m 2) (m 3))))) (stepT R Q w i j))

variable {t : Bernstein.Test} {Q : StageReader} {r x d f g a y : M}
local notation "T₀" => Sat E o Q r x d f g a
local notation "V₀" => oracles E r x d f g a y
def slots (E : M → M → Prop) (d f g a : M) (l : Fin 4) := graphValue E (![d,f,g,a] l)

theorem validIff (st : StageAt E o t Q r x d f g a) (hy : setIncl E y o)
    (v : ℕ → M) (w : ℕ) (hw : v w = o) (hn : E (v 2) o) (hh : E (v 1) o) (hu : HF E o (v 0)) :
    holds E o V₀ v (validT Q w) ↔ Valid (E := E) T₀ (v 2) (v 1) (v 0) := by
  have s : (¬ ∃ i, HF E o i ∧ E i (v 0) ∧ ¬ E i (v 1)) ↔ setIncl E (v 0) (v 1) :=
    ⟨fun p i h => Classical.byContradiction fun q => p ⟨i,down hu h,h,q⟩,
     fun p ⟨i,_,h,q⟩ => q (p i h)⟩
  change (E (v 2) (v 1) ∧ (¬ ∃ i, HF E o i ∧ E i (v 0) ∧ ¬ E i (v 1)) ∧
    holds E o V₀ v (Q w 2 1 0)) ↔ _
  rw [s]
  exact and_congr Iff.rfl (and_congr_right fun h => st.stable y hy v w 2 1 0 hw hn hh h)

include C in
theorem nearIff {V : Fin 7 → M → M → Prop} (v : ℕ → M) (w : ℕ) (hw : v w = o)
    (hh : E (v 4) o) :
    holds E o V v (allNat w (implies (.mem 0 5) (iffTest (.mem 0 1) (.mem 0 4)))) ↔
      Nearby E (v 0) (v 3) (v 4) := by
  rw [holds_allNat C.model C.omega hw]
  simp only [holds_imp,holds_iff,holds]
  exact ⟨fun p i h => p i ((naturalFacts C.model C.omega _ hh).1 i h) h,fun p i _ => p i⟩

theorem stepIff (st : StageAt E o t Q r x d f g a) (hy : setIncl E y o)
    (v : ℕ → M) (w i j : ℕ) (hw : v w = o) (hi : E (v i) o) (hj : E (v j) o) :
    holds E o V₀ v (stepT C.R Q w i j) ↔ StepEdge C T₀ (v i) (v j) := by
  unfold stepT StepEdge
  apply blockIff C v w j hw hj
  intro n h u hn hh hu
  let s := bind3 v n h u
  rw [holds,validIff st hy s (w+3) hw hn hh hu]
  apply and_congr_right'
  apply blockIff C s (w+3) (i+3) hw hi
  intro m b z hm hb hz
  let q := bind3 s m b z
  rw [holds,validIff st hy q (w+6) hw hm hb hz,holds,holds,holds,holds,nearIff C q (w+6) hw hh]
  rfl

theorem eitherIff {V : Fin 7 → M → M → Prop} {v : ℕ → M} {p q : Bernstein.Test} :
    holds E o V v (either p q) ↔ holds E o V v p ∨ holds E o V v q := by
  rw [either,holds_imp,holds]
  tauto

theorem readerIff (st : StageAt E o t Q r x d f g a) (hy : setIncl E y o)
    (v : ℕ → M) (w i j : ℕ) (hw : v w = o) (hi : E (v i) o) (hj : E (v j) o) :
    holds E o V₀ v (reader C.R Q w i j) ↔ Edge C T₀ (slots E d f g a) (v i) (v j) := by
  let P := fun l : Fin 4 => Block C l.val (v j) (fun n h _ => slots E d f g a l n h)
  have mk (l : Fin 4) : holds E o V₀ v (markT C.R w j l) ↔ P l := by
    apply blockIff C v w j hw hj
    intro n h u hn hh _
    fin_cases l <;> exact ⟨fun p => p.2.2,fun p => ⟨hn,hh,p⟩⟩
  unfold reader Edge
  dsimp only
  rw [eitherIff,holds,tagIff C.model C.omega C.base 0 V₀ v w j hw hj,holds,holds,
    eitherIff,stepIff C st hy v w i j hw hi hj,holds,eitherIff,eitherIff,eitherIff,mk,mk,mk,mk]
  refine or_congr Iff.rfl (or_congr (and_congr ?_ ?_) Iff.rfl)
  · apply blockIff C v w i hw hi
    intros
    exact iff_of_true rfl trivial
  · change _ ↔ ∃ l, P l
    exact ⟨fun h => h.elim (fun p => ⟨0,p⟩) fun h =>
      h.elim (fun p => ⟨1,p⟩) fun h => h.elim (fun p => ⟨2,p⟩) (fun p => ⟨3,p⟩),
      by rintro ⟨l,p⟩; fin_cases l <;> simp_all only [Fin.zero_eta] <;> tauto⟩

section D
variable {α : Type}
theorem memD (E : M → M → Prop) (o : M) (i : α) :
    Reflection.D E (fun s => E (s i) o) :=
  (Reflection.D.mem E true false).sub fun b => if b then .inl i else .inr o

theorem hfParam (E : M → M → Prop) (o : M) (i : α) :
    Reflection.D E (fun s => HF E o (s i)) :=
  (hfD E false true).sub fun b => if b then .inl i else .inr o

theorem pairParam (E : M → M → Prop) (x : M) (i j : α) :
    Reflection.D E (fun s => kuratowski E x (s i) (s j)) :=
  (pairD E (0 : Fin 3) 1 2).sub ![.inr x,.inl i,.inl j]

theorem nameD (i j : α) : Reflection.D E (fun s => C.N (s i) (s j)) :=
  C.names.defn.sub fun b => if b then .inl i else .inl j

theorem codeD (l : ℕ) (i n h u : α) :
    Reflection.D E (fun s => Code C l (s i) (s n) (s h) (s u)) := by
  unfold Code
  thinSolveDef
  all_goals first | apply memD | apply nextD | apply hfParam | apply pairParam | apply nameD

theorem satD (E : M → M → Prop) (Q : StageReader) (o r x d f g a n h u : α) :
    Reflection.D E (fun s => Sat E (s o) Q (s r) (s x) (s d) (s f) (s g) (s a) (s n) (s h) (s u)) := by
  unfold Sat
  apply Reflection.D.ex
  apply Reflection.D.and (voidD E none)
  apply (holdsD E (Q 3 2 1 0) (some o) (some r) (some x) (some d) (some f) (some g)
    (some a) none (push (init (some o) (some n) (some h)) (some u))).cong
  intro s
  apply iff_of_eq
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | _+3 => rfl

theorem satParam (E : M → M → Prop) (Q : StageReader) (o r x d f g a : M) (n h u : α) :
    Reflection.D E (fun s => Sat E o Q r x d f g a (s n) (s h) (s u)) :=
  (satD E Q (0 : Fin 10) 1 2 3 4 5 6 7 8 9).sub
    ![.inr o,.inr r,.inr x,.inr d,.inr f,.inr g,.inr a,.inl n,.inl h,.inl u]

theorem nearParam (E : M → M → Prop) (W : M) (u h : α) :
    Reflection.D E (fun s => Nearby E W (s u) (s h)) :=
  (nearbyD E (0 : Fin 3) 1 2).sub ![.inr W,.inl u,.inl h]

end D

def Link (C : Coding E o) (g i n h u : M) :=
  ∃ k, graphValue E g i k ∧ Code C 4 k n h u

theorem linkD (g : M) {α : Type} (i n h u : α) :
    Reflection.D E (fun s => Link C g (s i) (s n) (s h) (s u)) := by
  unfold Link
  thinSolveDef
  all_goals first | apply graphDef | apply codeD

variable {C} {T : M → M → M → Prop} {A : Fin 4 → M → M → Prop} {S : M}

def Represents (C : Coding E o) (T : M → M → M → Prop) (A : Fin 4 → M → M → Prop) (S : M) :=
  ∀ i j, E i o → E j o → (graphValue E S i j ↔ Edge C T A i j)

theorem mark (rep : Represents C T A S) {l : Fin 4} {k n h u}
    (hk : E k o) (hn : E n o) (hh : E h o) (hu : HF E o u) (c : Code C l.val k n h u) :
    A l n h ↔ ∃ i, E i o ∧ graphValue E S i k := by
  constructor
  · intro p
    obtain ⟨i,hi,b⟩ := codeTotal C 5 hn hh hu
    exact ⟨i,hi,(rep i k hi hk).mpr (.inr (.inl
      ⟨⟨n,hn,h,hh,u,hu,b,trivial⟩,l,n,hn,h,hh,u,hu,c,p⟩))⟩
  rintro ⟨i,hi,e⟩
  rcases (rep i k hi hk).mp e with ⟨q,_⟩|⟨_,j,m,_,b,_,v,_,p,w⟩|⟨_,_,_,_,_,_,p,_⟩
  · exact (nonzero c q).elim
  · obtain ⟨eq,rfl,rfl,rfl⟩ := decode c p
    exact (Fin.ext eq : l = j).symm ▸ w
  · have := (decode c p).1
    omega

theorem follow (rep : Represents C T A S) {i j n h u}
    (hi : E i o) (hj : E j o) (e : graphValue E S i j) (c : Code C 4 j n h u) :
    Valid (E := E) T n h u ∧ Block C 4 i (fun m b v =>
      Valid (E := E) T m b v ∧ E n m ∧ E h b ∧ Nearby E v u h) := by
  rcases (rep i j hi hj).mp e with ⟨q,_⟩|⟨_,l,_,_,_,_,_,_,p,_⟩|⟨_,_,_,_,_,_,p,w⟩
  · exact (nonzero c q).elim
  · have := (decode c p).1
    omega
  obtain ⟨_,rfl,rfl,rfl⟩ := decode c p
  exact w

structure Run (C : Coding E o) (T : M → M → M → Prop) (g : M) : Prop where
  graph : graphOn E g o
  total : ∀ i, E i o → ∃ n h u, Link C g i n h u ∧ E n o ∧ E h o ∧ Valid (E := E) T n h u
  step : ∀ i j n h u m b v, E i o → Next E i j → Link C g i n h u → Link C g j m b v →
    E n m ∧ Narrows E u h v b

theorem runOfBad (rep : Represents C T A S) (ac : Core.satisfies E Core.choiceAx default)
    (bad : ¬ minimalProperty E o S) : ∃ g, Run C T g := by
  unfold minimalProperty at bad
  push Not at bad
  obtain ⟨X,sub,⟨x,hx⟩,serial⟩ := bad
  have ne : ∃ j, E j X ∧ j ≠ C.base.z.val := by
    obtain ⟨y,hy,e⟩ := serial x hx
    rcases (rep y x (sub y hy) (sub x hx)).mp e with ⟨rfl,h⟩|⟨_,_,_,_,_,_,_,_,p,_⟩|⟨_,_,_,_,_,_,p,_⟩
    · exact ⟨y,hy,h⟩
    · exact ⟨x,hx,nonzero p⟩
    · exact ⟨x,hx,nonzero p⟩
  let node := fun j => ∃ n h u, E n o ∧ E h o ∧ Code C 4 j n h u
  have dd : Reflection.D E (fun s : Unit → M => node (s ())) := by
    unfold node
    thinSolveDef
    all_goals first | apply memD | apply codeD
  obtain ⟨Y,hy⟩ := separate C.model X node dd
  have nonempty : ∃ j, E j Y := by
    obtain ⟨j,hj,nz⟩ := ne
    obtain ⟨i,hi,e⟩ := serial j hj
    rcases (rep i j (sub i hi) (sub j hj)).mp e with ⟨q,_⟩|⟨⟨_,_,_,_,_,_,p,_⟩,_⟩|⟨n,hn,h,hh,u,_,p,_⟩
    · exact (nz q).elim
    · obtain ⟨k,hk,w⟩ := serial i hi
      rcases (rep k i (sub k hk) (sub i hi)).mp w with ⟨q,_⟩|⟨_,l,_,_,_,_,_,_,c,_⟩|⟨_,_,_,_,_,_,c,_⟩
      · exact (nonzero p q).elim
      · have := (decode p c).1
        omega
      · have := (decode p c).1
        omega
    exact ⟨j,(hy j).mpr ⟨hj,n, h,u,hn,hh,p⟩⟩
  have adv (i) (_ : E i o) (j) (hj : E j Y) : ∃ k, E k Y ∧ graphValue E S k j := by
    obtain ⟨a,n,h,u,_,_,p⟩ := (hy j).mp hj
    obtain ⟨k,hk,e⟩ := serial j a
    obtain ⟨m,hm,b,hb,v,_,c,_⟩ := (follow rep (sub k hk) (sub j a) e p).2
    exact ⟨k,(hy k).mpr ⟨hk,m,b,v,hm,hb,c⟩,e⟩
  obtain ⟨g,gg,into,step⟩ := indexedChoice C.model C.omega ac
    (fun _ j k => graphValue E S k j) (graphDef E S 2 1) nonempty adv
  refine ⟨g,gg,?_,?_⟩
  · intro i hi
    obtain ⟨k,hk⟩ := (gg.1.1 i).mp hi
    obtain ⟨a,n,h,u,hn,hh,c⟩ := (hy k).mp (into i k hk)
    obtain ⟨j,hj,e⟩ := serial k a
    exact ⟨n,h,u,⟨k,hk,c⟩,hn,hh,(follow rep (sub j hj) (sub k a) e c).1⟩
  rintro i j n h u m b v hi ij ⟨k,hk,c⟩ ⟨l,hl,p⟩
  have a := sub k ((hy k).mp (into i k hk)).1
  have d := sub l ((hy l).mp (into j l hl)).1
  obtain ⟨_,_,_,hb,_,_,q,_,nm,hb',near⟩ := (follow rep d a (step i j k l hi ij hk hl) c).2
  obtain ⟨_,rfl,rfl,rfl⟩ := decode p q
  exact ⟨nm,(naturalFacts C.model C.omega _ hb).2.1 _ hb',near⟩

variable {g' : M}
theorem Run.unique (s : Run C T g') {i n h u m b v} (hi : E i o)
    (p : Link C g' i n h u) (q : Link C g' i m b v) : n = m ∧ h = b ∧ u = v := by
  obtain ⟨k,hk,c⟩ := p
  obtain ⟨l,hl,d⟩ := q
  obtain rfl := (s.graph.1.2 i hi).unique hk hl
  exact (decode c d).2

theorem Run.nested (s : Run C T g') :
    ∀ j, E j o → ∀ i n h u m b v, E i j → Link C g' i n h u → Link C g' j m b v →
      E i m ∧ Narrows E u h v b := by
  apply natInd C.model C.omega
  · thinSolveDef
    all_goals first | apply linkD | apply narrowsD
  · intro j hj i _ _ _ _ _ _ e
    exact (hj i e).elim
  intro j k hj jk ih i n h u m b v ik p q
  obtain ⟨l,a,z,t,hl,_⟩ := s.total j hj
  obtain ⟨lm,nr⟩ := s.step j k l a z m b v hj jk t q
  have hm : E m o := by
    obtain ⟨_,_,_,w,hm,_⟩ := s.total k ((s.graph.1.1 k).mpr (by
      obtain ⟨r,e,_⟩ := q
      exact ⟨r,e⟩))
    obtain ⟨rfl,_,_⟩ := s.unique ((s.graph.1.1 k).mpr (by
      obtain ⟨r,e,_⟩ := q
      exact ⟨r,e⟩)) q w
    exact hm
  rcases (jk i).mp ik with ij|rfl
  · obtain ⟨il,e⟩ := ih i n h u l a z ij p t
    exact ⟨(naturalFacts C.model C.omega _ hm).2.1 l lm i il,e.trans nr⟩
  obtain ⟨rfl,rfl,rfl⟩ := s.unique hj p t
  refine ⟨?_,nr⟩
  rcases comparable C.model C.omega i hj n hl with e|e|e
  · obtain ⟨l,a,z,w,_⟩ := s.total n hl
    exact (noLoop C.model n (ih n l a z n h u e w p).1).elim
  · exact e ▸ lm
  exact (naturalFacts C.model C.omega _ hm).2.1 n lm i e

theorem matrixOfMinimal (st : StageAt E o t Q r x d f g a)
    (rep : Represents C T₀ A S) (wf : minimalProperty E o S) :
    Matrix E o t r x d f g a := by
  by_contra bad
  obtain ⟨W,_,get⟩ := st.projection.mp bad
  let P := fun k => ∃ n h u, E n o ∧ E h o ∧ HF E o u ∧ Code C 4 k n h u ∧
    Valid (E := E) T₀ n h u ∧ Nearby E W u h
  have defn : Reflection.D E (fun s : Unit → M => P (s ())) := by
    unfold P Valid
    thinSolveDef
    all_goals first | apply memD | apply hfParam | apply codeD | apply satParam | apply nearParam
  obtain ⟨X,hX⟩ := separate C.model o P defn
  have supply (n b) (hn : E n o) (hb : E b o) :
      ∃ i h u, E i X ∧ E h o ∧ HF E o u ∧ Code C 4 i n h u ∧ Valid (E := E) T₀ n h u ∧
        E b h ∧ Nearby E W u h := by
    obtain ⟨j,hj,bj,nj⟩ := commonNat C.model C.omega hb hn
    obtain ⟨l,hl,jl,b'⟩ := commonNat C.model C.omega hj hb
    obtain ⟨h,hh,lh,u,sub,near,p⟩ := get n l hn hl
    have tr := (naturalFacts C.model C.omega h hh).2.1 l lh
    have hu := C.res.subsetHF hh sub
    obtain ⟨i,hi,c⟩ := codeTotal C 4 hn hh hu
    have w : Valid (E := E) T₀ n h u := ⟨tr n (jl n nj),sub,p⟩
    exact ⟨i,h,u,(hX i).mpr ⟨hi,n,h,u,hn,hh,hu,c,w,near⟩,hh,hu,c,w,tr b b',near⟩
  obtain ⟨z,hz,_⟩ := C.omega.1.1
  obtain ⟨i,_,_,hi,_⟩ := supply z z hz hz
  obtain ⟨k,hk,least⟩ := wf X (fun j hj => ((hX j).mp hj).1) ⟨i,hi⟩
  obtain ⟨kω,n,h,u,hn,hh,hu,c,p,q⟩ := (hX k).mp hk
  obtain ⟨m,hm,nm⟩ := C.omega.1.2 n hn
  obtain ⟨l,b,v,hl,hb,hv,e,w,hb',t'⟩ := supply m h hm hh
  apply least l hl
  apply (rep l k ((hX l).mp hl).1 kω).mpr
  exact .inr (.inr ⟨n,hn,h,hh,u,hu,c,p,m,hm,b,hb,v,hv,e,w,(nm n).mpr (.inr rfl),hb',
    fun j hj => (t' j ((naturalFacts C.model C.omega _ hb).2.1 h hb' j hj)).symm.trans (q j hj)⟩)

theorem minimalOfMatrix (st : StageAt E o t Q r x d f g a)
    (ac : Core.satisfies E Core.choiceAx default)
    (rep : Represents C T₀ A S) (mat : Matrix E o t r x d f g a) :
    minimalProperty E o S := by
  by_contra bad
  obtain ⟨G,s⟩ := runOfBad rep ac bad
  let bit := fun l => ∃ i n h u, Link C G i n h u ∧ E l h ∧ E l u
  have defn : Reflection.D E (fun v : Unit → M => bit (v ())) := by
    unfold bit
    thinSolveDef
    all_goals apply linkD
  obtain ⟨W,hW⟩ := separate C.model o bit defn
  apply st.projection.mpr _ mat
  refine ⟨W,fun l hl => ((hW l).mp hl).1,?_⟩
  intro n b hn hb
  obtain ⟨j,hj,bj,nj⟩ := commonNat C.model C.omega hb hn
  obtain ⟨k,hk,jk⟩ := C.omega.1.2 j hj
  obtain ⟨m,h,u,p,hm,hh,mh,sub,sat⟩ := s.total k hk
  obtain ⟨l,a',v,q,_⟩ := s.total j hj
  have jm := (s.nested k hk j l a' v m h u ((jk j).mpr (.inr rfl)) q p).1
  have bh : E b h := by
    have bm : E b m := by
      rcases comparable C.model C.omega b hb m hm with mb|mb|bm
      · exact (noLoop C.model m (bj m mb |> (naturalFacts C.model C.omega m hm).2.1 j jm m)).elim
      · subst m
        exact (noLoop C.model j (bj j jm)).elim
      exact bm
    exact (naturalFacts C.model C.omega _ hh).2.1 m mh b bm
  refine ⟨h,hh,bh,u,sub,?_,st.down m h u hm hh sub sat n
    ((naturalFacts C.model C.omega m hm).2.1 j jm n nj)⟩
  intro z zh
  constructor
  · intro zw
    obtain ⟨_,i,l',b',v',e,zb,zv⟩ := (hW z).mp zw
    have hi : E i o := by
      obtain ⟨w,t',_⟩ := e
      exact (s.graph.1.1 i).mpr ⟨w,t'⟩
    rcases comparable C.model C.omega k hk i hi with ik|rfl|ki
    · exact ((s.nested k hk i l' b' v' m h u ik e p).2.2 z zb).mpr zv
    · exact (s.unique hi e p).2.2 ▸ zv
    exact ((s.nested i hi k m h u l' b' v' ki p e).2.2 z zh).mp zv
  exact fun zu => (hW z).mpr ⟨(naturalFacts C.model C.omega _ hh).1 z zh,k,m,h,u,p,zh,zu⟩

def Obs (E : M → M → Prop) (o : M) (s : Reader) (r x d f g a i j : M) :=
  holds E o (oracles E r x d f g a o) (init o i j) (s 2 1 0)

def Table (E : M → M → Prop) (o : M) (s : Reader) (r x d f g a S : M) :=
  Binary E o S ∧ ∀ i j, E i o → E j o →
    (graphValue E S i j ↔ Obs E o s r x d f g a i j)

def Assignment (E : M → M → Prop) (o : M) (s : Reader) (r x z S : M) :=
  ∃ d f g a, Binary E o d ∧ Binary E o f ∧ Binary E o g ∧ Binary E o a ∧
    Pack E d f g a z ∧ Table E o s r x d f g a S

theorem obsD (E : M → M → Prop) (s : Reader) {α : Type} (o r x d f g a i j : α) :
    Reflection.D E (fun v => Obs E (v o) s (v r) (v x) (v d) (v f) (v g) (v a) (v i) (v j)) := by
  apply (holdsD E (s 2 1 0) o r x d f g a o (init o i j)).cong
  intro v
  unfold Obs
  apply iff_of_eq
  congr 1
  funext k
  match k with
  | 0 | 1 | _+2 => rfl

theorem iffD {α : Type} {p q : (α → M) → Prop} (hp : Reflection.D E p) (hq : Reflection.D E q) :
    Reflection.D E (fun v => p v ↔ q v) :=
  ((hp.imp hq).and (hq.imp hp)).cong fun _ => iff_iff_implies_and_implies.symm

theorem assignD' (E : M → M → Prop) (o : M) (s : Reader) (r x : M) :
    Reflection.D E (fun v : Bool → M => Assignment E o s r x (v true) (v false)) := by
  suffices h : Reflection.D E (fun v : Fin 5 → M => Assignment E (v 0) s (v 1) (v 2) (v 3) (v 4)) from
    h.sub ![.inr o,.inr r,.inr x,.inl true,.inl false]
  unfold Assignment Table
  thinSolveDef
  all_goals first | apply binaryD | apply packD | exact iffD (Reflection.graphD _ _ _ _) (obsD _ _ _ _ _ _ _ _ _ _ _)

include H in
theorem tableExists (s : Reader) (o r x d f g a : M) :
    ∃ S, Table E o s r x d f g a S := by
  have defn : Reflection.D E (fun v : Bool → M => Obs E o s r x d f g a (v true) (v false)) :=
    (obsD E s (0 : Fin 9) 1 2 3 4 5 6 7 8).sub
      ![.inr o,.inr r,.inr x,.inr d,.inr f,.inr g,.inr a,.inl true,.inl false]
  obtain ⟨_,p,v,hp⟩ := Reflection.D.binary (R := Obs E o s r x d f g a) defn
  obtain ⟨S,typed,eq⟩ := relationOf H o o _ p v hp
  refine ⟨S,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,j,hj,c⟩ := typed z hz
    exact ⟨i,j,hi,hj,c⟩
  intro i j hi hj
  exact (eq i j).trans ⟨fun h => h.2.2,fun h => ⟨hi,hj,h⟩⟩

theorem represent (st : StageAt E o t Q r x d f g a)
    (tab : Table E o (reader C.R Q) r x d f g a S) :
    Represents C T₀ (slots E d f g a) S := by
  intro i j hi hj
  exact (tab.2 i j hi hj).trans (readerIff C st (y := o) (fun _ => id) (init o i j) 2 1 0 rfl hi hj)

include H in
theorem unpack {z d' f' g'' a' : M} (p : Pack E d f g a z) (q : Pack E d' f' g'' a' z) :
    d = d' ∧ f = f' ∧ g = g'' ∧ a = a' := by
  obtain ⟨u,v,e,k,m⟩ := p
  obtain ⟨w,b,c,l,t'⟩ := q
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ m t').mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ e c).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k l).mp rfl
  exact ⟨rfl,rfl,rfl,rfl⟩

include H in
theorem bitOfPack {z : M} (p : Pack E d f g a z) (l i j) :
    Bit E l z i j ↔ slots E d f g a l i j := by
  refine ⟨?_,fun e => ⟨d,f,g,a,p,e⟩⟩
  rintro ⟨_,_,_,_,q,e⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := unpack H p q
  exact e

include H in
theorem tableExt {d f : M} (hd : Binary E o d) (hf : Binary E o f)
    (eq : ∀ i j, E i o → E j o → (graphValue E d i j ↔ graphValue E f i j)) :
    d = f := by
  have sub (a b : M) (ha : Binary E o a)
      (l : ∀ i j, E i o → E j o → graphValue E a i j → graphValue E b i j) : setIncl E a b := by
    intro z hz
    obtain ⟨i,j,hi,hj,k⟩ := ha z hz
    obtain ⟨w,hw,p⟩ := l i j hi hj ⟨z,hz,k⟩
    exact (pairEquality E H i j i j w z p k).mpr ⟨rfl,rfl⟩ ▸ hw
  exact (extensionalitySemantics E).mp (H _ (by simp [memZF])) d f fun z =>
    ⟨sub d f hd (fun i j hi hj => (eq i j hi hj).mp) z,
      sub f d hf (fun i j hi hj => (eq i j hi hj).mpr) z⟩


include H ho in
theorem bound {i j : M} (hi : E i o) (hj : E j o) :
    ∃ b, E b o ∧ E i b ∧ E j b := by
  obtain ⟨k,hk,_,ik⟩ := commonNat H ho hj hi
  obtain ⟨b,hb,kb,jb⟩ := commonNat H ho hk hj
  exact ⟨b,hb,kb i ik,jb⟩

theorem persist (st : StageAt E o t Q r x d f g a) {i j}
    (e : Edge C T₀ (slots E d f g a) i j) :
    ∃ b, E b o ∧ ∀ D F G A, Binary E o D → Binary E o F → Binary E o G → Binary E o A →
      (∀ l p q, E p b → E q b → (slots E d f g a l p q ↔ slots E D F G A l p q)) →
      Edge C (Sat E o Q r x D F G A) (slots E D F G A) i j := by
  rcases e with root|⟨leaf,l,n,hn,h,hh,u,hu,c,p⟩|
    ⟨n,hn,h,hh,u,hu,c,⟨nh,su,p⟩,m,hm,b,hb,v,hv,w,⟨mb,sv,q⟩,rest⟩
  · exact ⟨_,C.base.z.property,fun _ _ _ _ _ _ _ _ _ => .inl root⟩
  · obtain ⟨b,hb,nb,hb'⟩ := bound C.model C.omega hn hh
    exact ⟨b,hb,fun _ _ _ _ _ _ _ _ eq =>
      .inr (.inl ⟨leaf,l,n,hn,h,hh,u,hu,c,(eq l n h nb hb').mp p⟩)⟩
  obtain ⟨l,hl,pl⟩ := st.persist n h u hn hh su p
  obtain ⟨k,hk,qk⟩ := st.persist m b v hm hb sv q
  obtain ⟨z,hz,lz,kz⟩ := bound C.model C.omega hl hk
  refine ⟨z,hz,?_⟩
  intro D F G A bd bf bg ba eq
  have sq (a' : M) (az : E a' z) (l : Fin 4) :
      Square E a' (![d,f,g,a] l) (![D,F,G,A] l) :=
    fun i j hi hj => eq l i j ((naturalFacts C.model C.omega z hz).2.1 a' az i hi)
      ((naturalFacts C.model C.omega z hz).2.1 a' az j hj)
  exact .inr (.inr ⟨n,hn,h,hh,u,hu,c,⟨nh,su,pl D F G A bd bf bg ba
    (sq l lz 0) (sq l lz 1) (sq l lz 2) (sq l lz 3)⟩,
    m,hm,b,hb,v,hv,w,⟨mb,sv,qk D F G A bd bf bg ba
    (sq k kz 0) (sq k kz 1) (sq k kz 2) (sq k kz 3)⟩,rest⟩)

theorem build (C : Coding E o) (ac : Core.satisfies E Core.choiceAx default)
    (st : ∀ d f g a, Binary E o d → Binary E o f → Binary E o g → Binary E o a →
      StageAt E o t Q r x d f g a)
    {B : M} (hB : ∀ z, E z B ↔ Accept E o t r x z) :
    Family E o r x B (reader C.R Q) (Assignment E o (reader C.R Q) r x) := by
  have H := C.model
  refine ⟨assignD' E o _ r x,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro z U V ⟨_,_,_,_,_,_,_,_,p,u⟩ ⟨_,_,_,_,_,_,_,_,q,v⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := unpack H p q
    exact tableExt H u.1 v.1 fun i j hi hj => (u.2 i j hi hj).trans (v.2 i j hi hj).symm
  · intro z
    constructor
    · rintro ⟨d,f,g,a,bd,bf,bg,ba,p⟩
      obtain ⟨U,u⟩ := tableExists H (reader C.R Q) o r x d f g a
      exact ⟨U,d,f,g,a,bd,bf,bg,ba,p,u⟩
    rintro ⟨_,d,f,g,a,bd,bf,bg,ba,p,_⟩
    exact ⟨d,f,g,a,bd,bf,bg,ba,p⟩
  · intro z
    rw [hB]
    constructor
    · rintro ⟨d,f,g,a,bd,bf,bg,ba,p,mat⟩
      obtain ⟨U,u⟩ := tableExists H (reader C.R Q) o r x d f g a
      have s := st d f g a bd bf bg ba
      exact ⟨U,⟨d,f,g,a,bd,bf,bg,ba,p,u⟩,minimalOfMatrix s ac (represent (C := C) s u) mat⟩
    rintro ⟨U,⟨d,f,g,a,bd,bf,bg,ba,p,u⟩,wf⟩
    have s := st d f g a bd bf bg ba
    exact ⟨d,f,g,a,bd,bf,bg,ba,p,matrixOfMinimal s (represent (C := C) s u) wf⟩
  · rintro z U ⟨d,f,g,a,bd,bf,bg,ba,_,u⟩ k hk i hi ne
    have rep := represent (C := C) (st d f g a bd bf bg ba) u
    obtain rfl := voidEq H hk C.base.hz
    exact (rep i _ hi C.base.z.property).mpr (.inl ⟨rfl,ne⟩)
  · intro l i j hi hj
    have hu := natHF H C.omega hi
    obtain ⟨k,hk,c⟩ := codeTotal C l.val hi hj hu
    refine ⟨k,hk,?_⟩
    rintro z U ⟨d,f,g,a,bd,bf,bg,ba,p,u⟩
    have rep := represent (C := C) (st d f g a bd bf bg ba) u
    exact (bitOfPack H p l i j).trans (mark rep hk hi hj hu c)
  · rintro z U i j ⟨d,f,g,a,bd,bf,bg,ba,p,u⟩ hi hj e
    have s := st d f g a bd bf bg ba
    obtain ⟨b,hb,h⟩ := persist s ((represent (C := C) s u i j hi hj).mp e)
    refine ⟨b,hb,?_⟩
    rintro z' V ⟨D,F,G,A,bD,bF,bG,bA,q,v⟩ eq
    apply (represent (C := C) (st D F G A bD bF bG bA) v i j hi hj).mpr
    apply h D F G A bD bF bG bA
    exact fun l m n hm hn => (bitOfPack H p l m n).symm.trans
      ((eq l m n hm hn).trans (bitOfPack H q l m n))
  rintro d f g a z U bd bf bg ba p ⟨_,_,_,_,_,_,_,_,q,u⟩ y hy v w i j hw hi hj
  obtain ⟨rfl,rfl,rfl,rfl⟩ := unpack H p q
  have s := st d f g a bd bf bg ba
  exact (readerIff C s hy v w i j hw hi hj).trans (represent (C := C) s u _ _ hi hj).symm

theorem trees_conditional : Expected.trees.{u} := by
  intro t Q G R st
  refine ⟨reader R Q,?_⟩
  intro M inst E H ac o ho res r x hr hx B hB
  obtain ⟨base⟩ := Grid.baseExists H ho
  obtain ⟨N,hN⟩ := res.names
  let C : Coding E o := ⟨base,N,G,R,hN,res,H,ho⟩
  exact ⟨_,build C ac (fun d f g a => st E H ac o ho res r x d f g a hr hx) hB⟩

end PC2D1.FND06.ThinTrees

theorem _root_.«PC2D1».«FND06».«ThinTrees».«trees» : _root_.«PC2D1».«FND06».«ThinTrees».«Expected».«trees» :=
  @_root_.«PC2D1».«FND06».«ThinTrees».«trees_conditional»
