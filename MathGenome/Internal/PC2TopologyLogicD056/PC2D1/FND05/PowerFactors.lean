import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PowerFactors
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_01

namespace PC2D1.FND05.PowerFactors
open PC2D1.FND04 Arithmetic HilbertSyntax PABase Graph FiniteRecords PAUnits PACollect PARecordExist Function
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
attribute [local instance] PAUnits.modelRing
attribute [local simp] ez es ea eb ev eqn impn alln exn conjn len ltn
noncomputable section
variable {N : Model}

def Power (x n y : N) := Runs (N := N) (fun u => u = 1) (fun _ u w => w = u*x) n y

def history (x n y : Nat) : F :=
  .ex 30 (.ex 31 (Formula.conj
    (.ex 33 ((rd (v 30) (v 31) zero (v 33)).conj (.equal (v 33) (succ zero))))
    ((boundedAll true 32 (v n) (.ex 33 (.ex 34 (Formula.conj
      (rd (v 30) (v 31) (v 32) (v 33))
      ((rd (v 30) (v 31) (succ (v 32)) (v 34)).conj
        (.equal (v 34) (mul (v 33) (v x)))))))).conj (rd (v 30) (v 31) (v n) (v y)))))

theorem historySat (x n y : Nat) (hx : x < 30) (hn : n < 30) (hy : y < 30)
    (ρ : Nat → N) : sat ρ (history x n y) ↔ Power (ρ x) (ρ n) (ρ y) := by
  simp (disch := omega) [history,rd,boundedAll,boundedEx,comparison,Power,Runs,Read,
    PABase.Div,ModM,-and_imp]
  rfl

theorem functionalPower (x : N) : ∀ n, ∃! y, Power x n y := by
  let a : F := .ex 1 ((history 3 0 1).conj (.all 2 ((history 3 0 2).imp (.equal (v 2) (v 1)))))
  refine ind a 0 (fun _ => x) (fun n => ∃! y, Power x n y) ?_ ?_ ?_
  · intro n
    simp (disch := decide) [a,historySat,ExistsUnique]
  · simp [Power,runZero]
  intro n ih
  obtain ⟨u,h,k⟩ := ih
  refine ⟨u*x,runSucc.mpr ⟨u,h,rfl⟩,?_⟩
  intro y hy
  obtain ⟨w,hw,e⟩ := runSucc.mp hy
  exact e.trans (by rw [k w hw])

def powM (x n : N) := (functionalPower x n).choose

theorem powerIff (x n y : N) : Power x n y ↔ y = powM x n :=
  ⟨(functionalPower x n).choose_spec.2 y, by rintro rfl; exact (functionalPower x n).choose_spec.1⟩

@[simp] theorem powZ (x : N) : powM x Z = 1 :=
  ((powerIff x Z 1).mp (runZero.mpr rfl)).symm

@[simp] theorem powS (x n : N) : powM x (S n) = powM x n * x :=
  ((powerIff _ _ _).mp (runSucc.mpr ⟨_,(powerIff x n _).mpr rfl,rfl⟩)).symm

def expFn : BinaryFn := fun _ => powM

theorem powerGraph : ∃ p, binary p (fun x n => x ^ n) ∧ V expFn p := by
  apply binaryGraph
  · intro x n
    change powM (N := naturals) x n = x ^ n
    induction n with
    | zero => exact powZ (N := naturals) x
    | succ n ih =>
      rw [pow_succ, ← ih]
      exact powS (N := naturals) x n
  refine ⟨history 1 2 0,?_,fun N ρ =>
    (historySat 1 2 0 (by decide) (by decide) (by decide) ρ).trans (powerIff _ _ _)⟩
  exact .ex 30 (.ex 31 (.conj (.ex 33 (.bounded (both (rdDelta _ _ _ _ (by decide)) (.equal _ _))))
    (.conj (.all true 32 _ (by decide) (.ex 33 (.ex 34 (.bounded
      (both (rdDelta _ _ _ _ (by decide)) (both (rdDelta _ _ _ _ (by decide)) (.equal _ _)))))))
      (.bounded (rdDelta _ _ _ _ (by decide))))))

def graphP := powerGraph.choose

@[local simp] theorem pSat (ρ : Nat → N) (x n y : T) :
    sat ρ (at2 graphP x n y) ↔ y.realize ρ = powM (x.realize ρ) (n.realize ρ) :=
  powerGraph.choose_spec.2 N ρ x n y

theorem powSum (x i : N) : ∀ j, powM x (A i j) = powM x i * powM x j := by
  let f : F := .all 3 (.all 4 ((at2 graphP (v 1) (v 2) (v 3)).imp
    ((at2 graphP (v 1) (v 0) (v 4)).imp
      (at2 graphP (v 1) (add (v 2) (v 0)) (mul (v 3) (v 4))))))
  refine ind f 0 (fun j => if j = 1 then x else i)
    (fun j => powM x (A i j) = powM x i * powM x j) ?_ ?_ ?_
  · intro j
    simp [f]
    exact eq_comm
  · rw [az,powZ,mul_one]
  intro j ih
  rw [asu,powS,ih,powS,mul_assoc]

theorem powProduct (x i : N) : ∀ j, powM x (B i j) = powM (powM x i) j := by
  let f : F := .all 3 (.all 4 ((at2 graphP (v 1) (v 2) (v 3)).imp
    ((at2 graphP (v 3) (v 0) (v 4)).imp
      (at2 graphP (v 1) (mul (v 2) (v 0)) (v 4)))))
  refine ind f 0 (fun j => if j = 1 then x else i)
    (fun j => powM x (B i j) = powM (powM x i) j) ?_ ?_ ?_
  · intro j
    simp [f]
    exact eq_comm
  · rw [bz,powZ,powZ]
  intro j ih
  rw [bsu,powSum,ih,powS]

abbrev dbl {N : Model} : N := S (S Z)

theorem increasing (j : N) : R Z (powM dbl j) ∧ ∀ i, R i j → R (powM dbl i) (powM dbl j) := by
  let f : F := .all 1 ((at2 graphP two (v 0) (v 1)).imp
    ((Arithmetic.lt zero (v 1)).conj (.all 2 ((Arithmetic.lt (v 2) (v 0)).imp
      (.all 3 ((at2 graphP two (v 2) (v 3)).imp (Arithmetic.lt (v 3) (v 1))))))))
  refine ind f 0 (fun _ => (Z : N))
    (fun n => R Z (powM dbl n) ∧ ∀ i, R i n → R (powM dbl i) (powM dbl n)) ?_ ?_ ?_ j
  · intro n
    simp [f,two,dbl]
  · rw [powZ]
    exact ⟨posS _,fun i h => (excl h (botD _)).elim⟩
  rintro n ⟨pos,ih⟩
  have h : R (powM dbl n) (powM dbl (S n)) := by
    rw [powS]
    change R _ (B (powM dbl n) (S (S Z)))
    rw [bsu,bsu,bz,za]
    exact grow _ pos
  refine ⟨shift pos (weakR h),fun i hi => ?_⟩
  rcases splitD (succD.mp hi) with l|rfl
  · exact shift (ih i l) (weakR h)
  exact h

theorem parity (x : N) : (∃ a, x = a*dbl) ∨ (∃ a, x = a*dbl+1) := by
  obtain ⟨a,_,r,_,e,h⟩ := hasDiv dbl (posS _) x
  rcases splitD (succD.mp h) with k|k
  · have hr := anti (succD.mp k) (botD _)
    rw [hr,az] at e
    exact .inl ⟨a,e⟩
  rw [k] at e
  exact .inr ⟨a,e⟩

theorem evenFactor (x y t : N) (h : x*y = t*dbl) :
    (∃ a, x = a*dbl) ∨ (∃ b, y = b*dbl) := by
  rcases parity x with k|⟨a,rfl⟩
  · exact .inl k
  rcases parity y with k|⟨b,rfl⟩
  · exact .inr k
  have u : PABase.Div (t*dbl) dbl t Z := ⟨(az _).symm,posS _⟩
  have w : PABase.Div (t*dbl) dbl (a*b*dbl+a+b) 1 := by
    refine ⟨?_,reflD _⟩
    change t*dbl = (a*b*dbl+a+b)*dbl+1
    rw [← h]
    ring
  exact (nz Z (uniqueDiv w u).2).elim

theorem cancelTwo {a b : N} (e : a*dbl = b*dbl) : a = b := by
  rcases tri a b with h|h|h
  · have k : R (a*dbl) (b*dbl) := timesR (posS _) h
    rw [e] at k
    exact (excl k (reflD _)).elim
  · exact h
  have k : R (b*dbl) (a*dbl) := timesR (posS _) h
  rw [e] at k
  exact (excl k (reflD _)).elim

theorem factorPower : ∀ t x y : N, x*y = powM dbl t → ∃ z, x = powM dbl z := by
  let f : F := .all 1 (.all 2 ((at2 graphP two (v 0) (mul (v 1) (v 2))).imp
    (.ex 3 (at2 graphP two (v 3) (v 1)))))
  refine ind f 0 (fun _ => (Z : N))
    (fun t => ∀ x y, x*y = powM dbl t → ∃ z, x = powM dbl z) ?_ ?_ ?_
  · intro t
    simp [f,two,dbl]
    rfl
  · intro x y h
    rw [powZ] at h
    refine ⟨Z,?_⟩
    rw [powZ]
    exact dvdOne ⟨y,by rw [mul_comm]; exact h.symm⟩
  intro t ih x y h
  rw [powS] at h
  rcases evenFactor x y _ h with ⟨a,rfl⟩|⟨b,rfl⟩
  · rw [mul_right_comm] at h
    obtain ⟨z,hz⟩ := ih a y (cancelTwo h)
    exact ⟨S z,by rw [powS,hz]⟩
  rw [← mul_assoc] at h
  exact ih x b (cancelTwo h)

theorem powInjective {i j : N} (e : powM dbl i = powM dbl j) : i = j := by
  rcases tri i j with h|h|h
  · have k := (increasing j).2 i h
    rw [e] at k
    exact (excl k (reflD _)).elim
  · exact h
  have k := (increasing i).2 j h
  rw [e] at k
  exact (excl k (reflD _)).elim

theorem recover (u m r y : N) (hm : R Z m) (hr : R r m)
    (e : powM y m * powM dbl r = powM dbl u) :
    ∃ z, y = powM dbl z ∧ PABase.Div u m z r := by
  obtain ⟨n,hn⟩ := pred m (fun eq => excl hm (eq ▸ reflD _))
  have k : y * (powM y n * powM dbl r) = powM dbl u := by
    rw [hn,powS,mul_comm _ y,mul_assoc] at e
    exact e
  obtain ⟨z,hz⟩ := factorPower u y _ k
  refine ⟨z,hz,powInjective ?_,hr⟩
  rw [powSum,powProduct,← hz]
  exact e.symm

theorem powerFactors : expected := by
  refine ⟨graphP,powerGraph.choose_spec.1,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x
    apply validOf
    intro N ρ
    simp
    rfl
  · intro x i a
    apply validOf
    intro N ρ
    simp only [impn,pSat,es,eb,powS]
    intro h
    rw [h]
    rfl
  · intro x i j a b
    apply validOf
    intro N ρ
    simp only [impn,pSat,ea,eb,powSum]
    intro h k
    rw [h,k]
    rfl
  · intro x i j a b
    apply validOf
    intro N ρ
    simp only [impn,pSat,eb,powProduct]
    intro h k
    rw [k,h]
  · intro i j a b
    apply validOf
    intro N ρ
    simp only [impn,pSat,ltn,two,es,ez]
    intro h ha hb
    rw [ha,hb]
    exact (increasing _).2 _ h
  · apply validOf
    intro N ρ
    simp [two]
    exact factorPower _ _ _
  · apply validOf
    intro N ρ
    simp only [two,impn,ltn,ez,es,ev,pSat,eb,exn,conjn,dividesWith,eqn,ea]
    simp only [update_self,update_of_ne (by decide : (0:Nat) ≠ 6),
      update_of_ne (by decide : (1:Nat) ≠ 6), update_of_ne (by decide : (2:Nat) ≠ 6),
      update_of_ne (by decide : (3:Nat) ≠ 6)]
    intro hm hr ha hb e
    rw [ha,hb] at e
    exact recover _ _ _ _ hm hr e

end
end PC2D1.FND05.PowerFactors
