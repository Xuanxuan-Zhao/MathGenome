import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmniLogic

namespace PC2D1.FND04.OmniLogic
open BinaryTheory Omniscience
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

private abbrev T := Tm .num
private abbrev x : T := .var 0
private abbrev y : T := .var 1
private abbrev a : Tm .seq := .var 0
private abbrev z := numeral 0
private abbrev d (t : T) := mul t (numeral 2)
private abbrev o (t : T) := add (d t) (numeral 1)
local infix:55 " ≐ " => Form.equal (k := Kind.num)
local notation "∀₀ " A:30 => Form.all Kind.num 0 A
local notation "∀₁ " A:30 => Form.all Kind.num 1 A

@[local simp] private theorem subZ (σ : Sub) : (numeral 0).subst σ = z := by
  change Tm.arith Arithmetic.Op.zero _ = Tm.arith Arithmetic.Op.zero _
  congr 1
  funext i
  exact Fin.elim0 i
@[local simp] private theorem subS (σ : Sub) (t : T) :
    (succ t).subst σ = succ (t.subst σ) := rfl
@[local simp] private theorem subA (σ : Sub) (s t : T) :
    (add s t).subst σ = add (s.subst σ) (t.subst σ) := by
  unfold add
  rw [Tm.subst]
  congr 1
  funext i
  split <;> rfl
@[local simp] private theorem subM (σ : Sub) (s t : T) :
    (mul s t).subst σ = mul (s.subst σ) (t.subst σ) := by
  unfold mul
  rw [Tm.subst]
  congr 1
  funext i
  split <;> rfl
@[local simp] private theorem fvZ : (numeral 0).fv = ∅ := by
  unfold numeral
  simp [Arithmetic.numeral, Arithmetic.zero, liftTerm, Tm.fv]
@[local simp] private theorem fvS (t : T) : (succ t).fv = t.fv := by
  simp [succ, Tm.fv]
@[local simp] private theorem fvA (s t : T) : (add s t).fv = s.fv ∪ t.fv := by
  ext p
  simp [add, Tm.fv, Fin.exists_fin_succ]
@[local simp] private theorem fvM (s t : T) : (mul s t).fv = s.fv ∪ t.fv := by
  ext p
  simp [mul, Tm.fv, Fin.exists_fin_succ]
@[local simp] private theorem one : numeral 1 = succ z := rfl
@[local simp] private theorem two : numeral 2 = succ (succ z) := rfl

private def P (s t : T) := (d s ≐ succ (d t)).neg
private def Q (s : T) := ∀₁ P s y
private def R (s : T) := ∀₁ add (succ y) s ≐ succ (add y s)
private def ind (i : Nat) (A : Form) :=
  Form.imp (.conj (A.inst i z) (.all .num i (.imp A (A.inst i (succ (.var i)))))) (.all .num i A)
-- Labels 0–5 are the lifted arithmetic axioms, 6–7 govern sequences,
-- and 8–11 are instances of expanded numerical induction. The last
-- induction varies y with x as a universally closed parameter.
private def B : Context :=
  [(0, ∀₀ (succ x ≐ z).neg),
   (1, ∀₀ ∀₁ Form.imp (succ x ≐ succ y) (x ≐ y)),
   (2, ∀₀ add x z ≐ x),
   (3, ∀₀ ∀₁ add x (succ y) ≐ succ (add x y)),
   (4, ∀₀ mul x z ≐ z),
   (5, ∀₀ ∀₁ mul x (succ y) ≐ add (mul x y) x),
   (6, rangeAxiom), (7, evenAxiom),
   (8, ind 0 (add z x ≐ x)), (9, ind 0 (R x)), (10, ind 0 (Q x)),
   (11, ∀₀ ind 1 (P (succ x) y))]

local macro "clean" : tactic => `(tactic|
  simp [ind,Q,P,R,rangeAxiom,evenAxiom,Form.inst, Form.subst, Tm.subst, binderName,
    Form.fv, Tm.fv, update, z, Finset.mem_biUnion, Prod.exists, or_and_right,
    and_or_left, exists_or, Form.neg, x,y,a,d,o,Z,N,U,Z₀,Z₁,LPO,MP,WLPO,LLPO,
    Finset.filter_singleton, Finset.erase_insert_of_ne])

private theorem closed (k : Kind) (n : Nat) : Fresh k n B := by
  simp [Fresh,B]
  all_goals clean

private theorem inner : inductionAxiom 1 (P (succ x) y) = (∀₀ ind 1 (P (succ x) y)) := by
  change closeSort .seq (closeSort .num (ind 1 _)) = _
  unfold closeSort
  clean

private theorem full {i A} (h : (ind i A).fv = ∅) : ind i A ∈ axioms := by
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨i,A,?_⟩)))
  change _ = closeSort .seq (closeSort .num (ind i A))
  simp [closeSort,h]

@[local simp] private theorem liftAdd (s t : Arithmetic.Tm []) :
    liftTerm (Arithmetic.add s t) = add (liftTerm s) (liftTerm t) := by
  unfold Arithmetic.add add
  rw [liftTerm]
  congr 1
  funext i
  split <;> rfl
@[local simp] private theorem liftMul (s t : Arithmetic.Tm []) :
    liftTerm (Arithmetic.mul s t) = mul (liftTerm s) (liftTerm t) := by
  unfold Arithmetic.mul mul
  rw [liftTerm]
  congr 1
  funext i
  split <;> rfl
@[local simp] private theorem liftSucc (t : Arithmetic.Tm []) :
    liftTerm (Arithmetic.succ t) = succ (liftTerm t) := rfl

private theorem doneB {A} (h : Nonempty (Proof B A)) : HA_bin ∅ A := by
  refine ⟨B, by simp [B], ?_, h⟩
  intro b hb
  left
  simp [B] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try exact full (by clean)
  all_goals try exact Or.inr (Or.inl rfl)
  all_goals try exact Or.inr (Or.inr (Or.inl rfl))
  all_goals try exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, P (succ x) y, inner.symm⟩)))
  all_goals
    left
    simp [HA.basic, FOL.Formula.neg, liftForm, Form.neg, x,y,z,numeral,Arithmetic.numeral,
      show liftTerm (.var 0) = x from rfl, show liftTerm (.var 1) = y from rfl]

variable {Γ : Context} {s t u : T}
private theorem fixed (i : Nat) (r : T) {k} (v : Tm k) (h : (Kind.num,i) ∉ v.fv) :
    v.subst (update (fun _ => Tm.var) i r) = v := by
  induction v with
  | @var k j =>
    cases k <;> simp [Tm.fv, Tm.subst, update] at *
    exact fun hij => (h hij).elim
  | arith f ts ih =>
    rw [Tm.subst]
    congr 1
    funext j
    exact ih j (fun hj => h (by simp [Tm.fv]; exact ⟨j,hj⟩))
  | apply b r ih ig =>
    simp [Tm.fv] at h
    rw [Tm.subst, ih h.1, ig h.2]
  | even b ih => rw [Tm.subst, ih (by simpa [Tm.fv] using h)]

private noncomputable def tr (p : Proof Γ (s ≐ t)) (q : Proof Γ (t ≐ u)) : Proof Γ (s ≐ u) := by
  let i := s.fv.sup Prod.snd + 1
  have h : (Kind.num,i) ∉ s.fv := 
    fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := Prod.snd) h)
  have e (r : T) : (s ≐ .var i).inst i r = (s ≐ r) := by
    simp only [Form.inst,Form.subst,fixed i r s h,Tm.subst,update,↓reduceDIte,↓reduceIte]
  rw [← e u]
  exact Proof.replace (A := s ≐ .var i) (x := i) q (by rw [e]; exact p)

noncomputable section
private def sy (p : Proof Γ (s ≐ t)) : Proof Γ (t ≐ s) := by
  let i := s.fv.sup Prod.snd + 1
  have h : (Kind.num,i) ∉ s.fv := 
    fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := Prod.snd) h)
  have e (r : T) : (Tm.var i ≐ s).inst i r = (r ≐ s) := by
    simp only [Form.inst,Form.subst,fixed i r s h,Tm.subst,update,↓reduceDIte,↓reduceIte]
  rw [← e t]
  exact Proof.replace (A := Tm.var i ≐ s) (x := i) p (by rw [e]; exact .refl _)

private def sc (p : Proof Γ (s ≐ t)) : Proof Γ (succ s ≐ succ t) := by
  let i := s.fv.sup Prod.snd + 1
  have h : (Kind.num,i) ∉ s.fv := 
    fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := Prod.snd) h)
  have e (r : T) : (succ s ≐ succ (.var i)).inst i r = (succ s ≐ succ r) := by
    simp only [Form.inst,Form.subst,subS,fixed i r s h,Tm.subst,update,↓reduceDIte,↓reduceIte]
  rw [← e t]
  exact Proof.replace (A := succ s ≐ succ (.var i)) (x := i) p (by rw [e]; exact .refl _)

private def plus (u : T) (p : Proof Γ (s ≐ t)) : Proof Γ (add s u ≐ add t u) := by
  let i := ((s.fv ∪ u.fv).sup Prod.snd) + 1
  have h : (Kind.num,i) ∉ s.fv ∪ u.fv :=
    fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := Prod.snd) h)
  simp only [Finset.mem_union, not_or] at h
  have e (r : T) : (add s u ≐ add (.var i) u).inst i r = (add s u ≐ add r u) := by
    simp only [Form.inst,Form.subst,subA,fixed i r s h.1,fixed i r u h.2,Tm.subst,update,↓reduceDIte,↓reduceIte]
  rw [← e t]
  exact Proof.replace (A := add s u ≐ add (.var i) u) (x := i) p (by rw [e]; exact .refl _)
private def ax0 (b : B ⊆ Γ) : Proof Γ (∀₀ (succ x ≐ z).neg) := .hyp 0 (b (by simp [B]))
private def ax1 (b : B ⊆ Γ) : Proof Γ (∀₀ ∀₁ Form.imp (succ x ≐ succ y) (x ≐ y)) := .hyp 1 (b (by simp [B]))
private def ax2 (b : B ⊆ Γ) : Proof Γ (∀₀ add x z ≐ x) := .hyp 2 (b (by simp [B]))
private def ax3 (b : B ⊆ Γ) : Proof Γ (∀₀ ∀₁ add x (succ y) ≐ succ (add x y)) := .hyp 3 (b (by simp [B]))
private def ax4 (b : B ⊆ Γ) : Proof Γ (∀₀ mul x z ≐ z) := .hyp 4 (b (by simp [B]))
private def ax5 (b : B ⊆ Γ) : Proof Γ (∀₀ ∀₁ mul x (succ y) ≐ add (mul x y) x) := .hyp 5 (b (by simp [B]))
private def ax6 (b : B ⊆ Γ) : Proof Γ (rangeAxiom) := .hyp 6 (b (by simp [B]))
private def ax7 (b : B ⊆ Γ) : Proof Γ (evenAxiom) := .hyp 7 (b (by simp [B]))
private def ax8 (b : B ⊆ Γ) : Proof Γ (ind 0 (add z x ≐ x)) := .hyp 8 (b (by simp [B]))
private def ax9 (b : B ⊆ Γ) : Proof Γ (ind 0 (R x)) := .hyp 9 (b (by simp [B]))
private def ax10 (b : B ⊆ Γ) : Proof Γ (ind 0 (Q x)) := .hyp 10 (b (by simp [B]))
private def ax11 (b : B ⊆ Γ) : Proof Γ (∀₀ ind 1 (P (succ x) y)) := .hyp 11 (b (by simp [B]))
local macro "reduceAt " h:ident : tactic => `(tactic|
  simp [ind,Q,P,R,rangeAxiom,evenAxiom,Form.inst, Form.subst, Tm.subst, binderName,
    Form.fv, Tm.fv, update, z, Finset.mem_biUnion, Prod.exists, or_and_right,
    and_or_left, exists_or, Form.neg, x,y,a,d,o,Z,N,U,Z₀,Z₁,LPO,MP,WLPO,LLPO,
    Finset.filter_singleton, Finset.erase_insert_of_ne] at $h:ident)


local macro "takeTwo " h:ident " := " p:term "," r:term "," t:term : tactic => `(tactic| (
  have tmp := Proof.spec $r $p
  reduceAt tmp
  have $h := Proof.spec $t tmp
  reduceAt $h))

private theorem fr {k i j A} :
    Fresh k i ((j,A)::Γ) ↔ (k,i) ∉ A.fv ∧ Fresh k i Γ := by simp [Fresh]

local macro "freshB" : tactic => `(tactic| (simp [fr, closed] <;> clean))
local macro "freeB" : tactic => `(tactic| simp [Available,B])
local macro "arbitraryB " i:term : tactic => `(tactic| (
  refine Proof.gen (a := $i) (by freshB) (by clean) ?_
  clean))
local macro "assumeB " i:term : tactic => `(tactic|
  refine Proof.lam (i := $i) (by freeB) ?_)
local macro "takeOne " h:ident " := " p:term "," r:term : tactic => `(tactic| (
  have $h := Proof.spec $r $p
  reduceAt $h))

private def leftZero : Proof B (∀₀ add z x ≐ x) := by
  refine .app (ax8 (by exact List.Subset.refl _)) (.pair ?_ ?_)
  · takeOne h := (ax2 (Γ := B) (List.Subset.refl _)), z
    clean
    exact h
  · arbitraryB 0
    assumeB 12
    have b : B ⊆ (12,add z x ≐ x)::B := List.subset_cons_of_subset _ (List.Subset.refl _)
    takeTwo h := (ax3 b), z,x
    exact tr h (sc (.hyp 12 (by simp)))

private def leftSucc : Proof B (∀₀ R x) := by
  refine .app (ax9 (List.Subset.refl _)) (.pair ?_ ?_)
  · clean
    arbitraryB 1
    takeOne h := (ax2 (Γ := B) (List.Subset.refl _)), succ y
    takeOne j := (ax2 (Γ := B) (List.Subset.refl _)), y
    exact tr h (sy (sc j))
  · arbitraryB 0
    assumeB 12
    arbitraryB 1
    have b : B ⊆ (12,R x)::B := List.subset_cons_of_subset _ (List.Subset.refl _)
    takeTwo h := (ax3 b), succ y,x
    takeTwo j := (ax3 b), y,x
    have ih : Proof ((12,R x)::B) (R x) := .hyp 12 (by simp)
    takeOne l := ih, y
    exact tr h (sc (tr l (sy j)))

private def cutB {A C i} (p : Proof Γ A) (h : Available i Γ)
    (q : Proof ((i,A)::Γ) C) : Proof Γ C := .app (.lam h q) p

private abbrev D := (12,Form.conj (∀₀ add z x ≐ x) (∀₀ R x))::B
private theorem bd : B ⊆ D := by
  intro p hp
  simp [D,hp]
local macro "doubleSum " v:term : tactic => `(tactic| (
  takeTwo h := (ax5 bd), $v, succ z
  takeTwo j := (ax5 bd), $v, z
  takeOne l := (ax4 bd), $v
  have hz : Proof D (∀₀ add z x ≐ x) := .fst (B := ∀₀ R x) (.hyp 12 (by simp [D]))
  takeOne m := hz, $v
  exact tr h (plus $v (tr j (tr (plus $v l) m)))))

private def doubleStep : Proof B (∀₀ d (succ x) ≐ succ (succ (d x))) := by
  refine cutB (Proof.pair leftZero leftSucc) (i := 12) (by freeB) ?_
  · change Proof D _
    unfold D
    arbitraryB 0
    have h : Proof D (d x ≐ add x x) := by doubleSum x
    have j : Proof D (d (succ x) ≐ add (succ x) (succ x)) := by doubleSum (succ x)
    takeTwo l := (ax3 bd), succ x,x
    have hs : Proof D (∀₀ R x) := .snd (A := ∀₀ add z x ≐ x) (.hyp 12 (by simp [D]))
    takeTwo m := hs, x,x
    exact tr j (tr l (sc (tr m (sc (sy h)))))

private def doubleZero (b : B ⊆ Γ) : Proof Γ (d z ≐ z) := by
  takeTwo h := (ax5 b), z,succ z
  takeTwo j := (ax5 b), z,z
  takeOne l := (ax4 b), z
  takeOne m := (ax2 b), mul z z
  takeOne n := (ax2 b), mul z (succ z)
  exact tr h (tr n (tr j (tr m l)))

private abbrev Step := ∀₀ d (succ x) ≐ succ (succ (d x))
private abbrev H := (12,Step)::B
private abbrev J := (13,Q x)::H
private abbrev K := (14,P (succ x) y)::J

private theorem extend {c : Nat × Form} (b : B ⊆ Γ) : B ⊆ c::Γ :=
  List.subset_cons_of_subset _ b
local macro "baseB" : tactic => `(tactic| (repeat' first | exact List.Subset.refl _ | apply extend))

-- Induct on x in Q. In the step, induct on y in P (succ x) y.
-- The successor case only needs the outer induction hypothesis.
private def parityProof : Proof B (∀₀ Q x) := by
  refine cutB doubleStep (i := 12) (by freeB) ?_
  refine .app (ax10 (by baseB)) (.pair ?_ ?_)
  · clean
    arbitraryB 1
    assumeB 13
    let G := (13,d z ≐ succ (d y))::H
    have b : B ⊆ G := by baseB
    have e : Proof G (d z ≐ succ (d y)) := .hyp 13 (by simp [G])
    takeOne h := (ax0 b), d y
    exact .app h (tr (sy e) (doubleZero b))
  · arbitraryB 0
    assumeB 13
    takeOne inn := (ax11 (Γ := J) (by baseB)), x
    refine .app inn (.pair ?_ ?_)
    · assumeB 14
      let G := (14,d (succ x) ≐ succ (d z))::J
      have b : B ⊆ G := by baseB
      have e : Proof G (d (succ x) ≐ succ (d z)) := .hyp 14 (by simp [G])
      have st : Proof G Step := .hyp 12 (by simp [G,J,H])
      takeOne l := st,x
      takeTwo inj := (ax1 b),succ (d x),d z
      takeOne nz := (ax0 b),d x
      exact .app nz (tr (.app inj (tr (sy l) e)) (doubleZero b))
    · arbitraryB 1
      assumeB 14
      assumeB 15
      let G := (15,d (succ x) ≐ succ (d (succ y)))::K
      have b : B ⊆ G := by baseB
      have e : Proof G (d (succ x) ≐ succ (d (succ y))) := .hyp 15 (by simp [G])
      have st : Proof G Step := .hyp 12 (by simp [G,K,J,H])
      have ih : Proof G (Q x) := .hyp 13 (by simp [G,K,J])
      takeOne l := st,x
      takeOne r := st,y
      takeOne ne := ih,y
      takeTwo i := (ax1 b),succ (d x),d (succ y)
      takeTwo j := (ax1 b),d x,succ (d y)
      exact .app ne (.app j (tr (.app i (tr (sy l) e)) r))

theorem parity : HA_bin ∅ (.all .num 0 (.all .num 1
    (.neg (.equal (mul (.var 0) (numeral 2)) (succ (mul (.var 1) (numeral 2))))))) :=
  doneB ⟨parityProof⟩

private abbrev ZE := Form.all .seq 0 (.conj (.imp (N a).neg (Z a)) (.imp (Z a) (N a).neg))
private def zeroProof : Proof B ZE := by
  unfold ZE
  arbitraryB 0
  refine .pair ?_ ?_
  · assumeB 12
    arbitraryB 0
    let G := (12,(N a).neg)::B
    takeTwo r := (ax6 (Γ := G) (by baseB)),a,x
    refine Proof.split (i := 13) (j := 13) r (by freeB)
      (.hyp 13 (by simp)) (by freeB) ?_
    refine .abort (.app (A := N a) (.hyp 12 (.tail _ (.head _))) ?_)
    refine .pack x ?_
    clean
    exact .hyp 13 (by simp)
  · assumeB 12
    assumeB 13
    let G := (13,N a)::(12,Z a)::B
    have n : Proof G (N a) := .hyp 13 (by simp [G])
    refine Proof.unpack (a := 0) (i := 14) n (by freshB)
      (by clean) (by clean) (by freeB) ?_
    clean
    let F := (14,a.apply x ≐ numeral 1)::G
    have h : Proof F (Z a) := .hyp 12 (by simp [F,G])
    takeOne e := h,x
    takeOne nz := (ax0 (Γ := F) (by baseB)),z
    have bit : Proof F (a.apply x ≐ numeral 1) := .hyp 14 (.head _)
    exact .app nz (tr (sy bit) e)

theorem zeroEquivalence :
    let b : Tm .seq := .var 0
    HA_bin ∅ (.all .seq 0 (.conj (.imp (N b).neg (Z b)) (.imp (Z b) (N b).neg))) :=
  doneB ⟨zeroProof⟩

private def top {i A} : Proof ((i,A)::Γ) A := .hyp i (.head _)
private def second {i j A C} : Proof ((i,A)::(j,C)::Γ) C := .hyp j (.tail _ (.head _))

theorem comparison : HA_bin ∅ (.conj (.imp LPO (.conj WLPO MP)) (.imp (.conj WLPO MP) LPO)) := by
  apply doneB
  constructor
  refine cutB zeroProof (i := 12) (by freeB) ?_
  unfold ZE
  refine .pair ?_ ?_
  · assumeB 13
    refine .pair ?_ ?_
    · arbitraryB 0
      have p : Proof ((13,LPO)::(12,ZE)::B) LPO := top
      takeOne h := p,a
      refine .split (i := 14) (j := 14) h (by freeB) (.inl top) (by freeB) (.inr ?_)
      assumeB 15
      -- specialize the equivalence under the new assumption
      have f : Proof ((15,Z a)::(14,N a)::(13,LPO)::(12,ZE)::B) ZE := .hyp 12 (by simp)
      takeOne g := f,a
      exact .app (.app (.snd g) top) second
    · arbitraryB 0
      have p : Proof ((13,LPO)::(12,ZE)::B) LPO := top
      takeOne h := p,a
      refine .split (i := 14) (j := 14) h (by freeB) ?_ (by freeB) ?_
      · assumeB 15
        have f : Proof ((15,(N a).neg.neg)::(14,Z a)::(13,LPO)::(12,ZE)::B) ZE :=
          .hyp 12 (by simp)
        takeOne g := f,a
        exact .abort (.app top (.app (.snd g) second))
      · assumeB 15
        exact second
  · assumeB 13
    arbitraryB 0
    have p : Proof ((13,WLPO.conj MP)::(12,ZE)::B) WLPO := .fst top
    takeOne h := p,a
    refine .split (i := 14) (j := 14) h (by freeB) (.inl top) (by freeB) (.inr ?_)
    have m : Proof ((14,(Z a).neg)::(13,WLPO.conj MP)::(12,ZE)::B) MP := .snd second
    takeOne n := m,a
    refine .app n ?_
    assumeB 15
    have f : Proof ((15,(N a).neg)::(14,(Z a).neg)::(13,WLPO.conj MP)::(12,ZE)::B) ZE :=
      .hyp 12 (by simp)
    takeOne g := f,a
    exact .app second (.app (.fst g) top)

private abbrev L := (14,U a)::(13,WLPO)::(12,∀₀ Q x)::B
private abbrev M := (15,(Z a.even).neg)::L
private abbrev O := (16,a.apply (o y) ≐ numeral 1)::M
private abbrev E := (17,a.apply (d x) ≐ numeral 1)::O

-- In E an odd one and an even one have both been assumed. Uniqueness
-- equates their indices, while parity excludes that equation.
private def incompatible : Proof E .bot := by
  have hu : Proof E (U a) := .hyp 14 (by simp [E,O,M,L])
  takeTwo u1 := hu, d x,o y
  have eq : Proof E (d x ≐ o y) := .app u1 (.pair top second)
  takeTwo h := (ax3 (Γ := E) (by baseB)),d y,z
  takeOne k := (ax2 (Γ := E) (by baseB)),d y
  have hp : Proof E (∀₀ Q x) := .hyp 12 (by simp [E,O,M,L])
  takeTwo ne := hp,x,y
  exact .app ne (tr eq (tr h (sc k)))

private def evenZero : Proof O (Z a.even) := by
  unfold O M L
  arbitraryB 0
  takeTwo h := (ax7 (Γ := O) (by baseB)),a,x
  refine tr h ?_
  takeTwo r := (ax6 (Γ := O) (by baseB)),a,d x
  exact Proof.split (i := 17) (j := 17) r (by freeB) top (by freeB) (.abort incompatible)

theorem lesser : HA_bin ∅ (.imp WLPO LLPO) := by
  apply doneB
  constructor
  refine cutB parityProof (i := 12) (by freeB) ?_
  assumeB 13
  arbitraryB 0
  assumeB 14
  have w : Proof L WLPO := second
  takeOne h := w,a.even
  refine Proof.split (i := 15) (j := 15) h (by freeB) (.inl ?_) (by freeB) (.inr ?_)
  · arbitraryB 0
    let G := (15,Z a.even)::L
    have hz : Proof G (Z a.even) := top
    takeOne e := hz,x
    takeTwo k := (ax7 (Γ := G) (by baseB)),a,x
    exact tr (sy k) e
  · arbitraryB 1
    takeTwo r := (ax6 (Γ := M) (by baseB)),a,o y
    exact Proof.split (i := 16) (j := 16) r (by freeB) top (by freeB)
      (.abort (.app second evenZero))

end
end PC2D1.FND04.OmniLogic
