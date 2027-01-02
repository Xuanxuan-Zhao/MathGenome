import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PABase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Hilbert

namespace PC2D1.FND04.PABase
open Arithmetic HilbertSyntax Function FirstOrder.Language
set_option maxHeartbeats 2000000
variable {M : Type} [(lang []).Structure M] [Nonempty M]
def Z : M := Structure.funMap (L := lang []) Op.zero Fin.elim0
def S (x : M) : M := Structure.funMap (L := lang []) Op.succ (fun _ => x)
def A (x y : M) : M := Structure.funMap (L := lang []) Op.add (fun i => if i.val = 0 then x else y)
def B (x y : M) : M := Structure.funMap (L := lang []) Op.mul (fun i => if i.val = 0 then x else y)
def D (x y : M) := ∃ d, A d x = y
def R (x y : M) := D (S x) y
def sat (ρ : Nat → M) (a : F) := a.toFOL.Realize ρ
variable (ρ : Nat → M) (a b : F) (s t : T) (x : Nat)
@[local simp] theorem ez : (zero : T).realize ρ = Z := by
  simp only [zero, Term.realize_func, Z]
  congr 1
  funext i
  exact Fin.elim0 i
@[local simp] theorem es : (succ t).realize ρ = S (t.realize ρ) := by rfl
@[local simp] theorem ea : (add s t).realize ρ = A (s.realize ρ) (t.realize ρ) := by
  simp only [add, Term.realize_func, A]
  congr 1
  funext i
  split <;> rfl
@[local simp] theorem eb : (mul s t).realize ρ = B (s.realize ρ) (t.realize ρ) := by
  simp only [mul, Term.realize_func, B]
  congr 1
  funext i
  split <;> rfl
@[local simp] theorem ev : (v x).realize ρ = ρ x := by rfl
@[local simp] theorem eqn : sat ρ (.equal s t) ↔ s.realize ρ = t.realize ρ := by rfl
@[local simp] theorem negn : sat ρ (.neg a) ↔ ¬ sat ρ a := by rfl
@[local simp] theorem impn : sat ρ (.imp a b) ↔ (sat ρ a → sat ρ b) := by rfl
@[local simp] theorem alln : sat ρ (.all x a) ↔ ∀ m, sat (update ρ x m) a := by rfl
@[local simp] theorem exn : sat ρ (.ex x a) ↔ ∃ m, sat (update ρ x m) a := by
  simp [Formula.ex]
@[local simp] theorem conjn : sat ρ (.conj a b) ↔ sat ρ a ∧ sat ρ b := by
  simp [Formula.conj]
@[local simp] theorem disjn : sat ρ (.disj a b) ↔ sat ρ a ∨ sat ρ b := by
  simp [Formula.disj, imp_iff_not_or]
@[local simp] theorem instn : sat ρ (a.inst x t) ↔ sat (update ρ x (t.realize ρ)) a := by
  unfold sat Formula.inst
  rw [Hilbert.toSub]
  exact FOL.SubProof.satInst _ _ _ _
@[local simp] theorem len : sat ρ (Arithmetic.le s t) ↔ D (s.realize ρ) (t.realize ρ) := by
  let z := (s.varFinset ∪ t.varFinset).sup id + 1
  have h (u : T) (hu : u.varFinset ⊆ s.varFinset ∪ t.varFinset) (m : M) :
      u.realize (update ρ z m) = u.realize ρ := by
    apply FOL.SubProof.termDep
    intro i hi
    apply update_of_ne
    exact Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) (hu hi)))
  simp [Arithmetic.le, D, ← show z = (s.varFinset ∪ t.varFinset).sup id + 1 from rfl,
    h s Finset.subset_union_left, h t Finset.subset_union_right]
@[local simp] theorem ltn : sat ρ (Arithmetic.lt s t) ↔ R (s.realize ρ) (t.realize ρ) := by
  simp [Arithmetic.lt, R]

theorem closure (a : F) : (∀ ρ : Nat → M, sat ρ (close a).val) ↔ ∀ ρ : Nat → M, sat ρ a := by
  unfold close
  dsimp only
  generalize a.fv.sort (· ≤ ·) = xs
  change (∀ ρ : Nat → M, sat ρ (allBlock xs a)) ↔ _
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [← ih]
    change (∀ ρ : Nat → M, sat ρ (.all i (allBlock xs a))) ↔ _
    exact ⟨fun h ρ => by simpa using (alln ρ _ i).mp (h ρ) (ρ i),
      fun h ρ => (alln ρ _ i).mpr fun _ => h _⟩

theorem scheme (x : Nat) (a : F) :
    (∀ ρ : Nat → M, sat ρ (inductionAxiom x a).val) ↔
    ∀ ρ : Nat → M, sat (update ρ x Z) a →
      (∀ m, sat (update ρ x m) a → sat (update ρ x (S m)) a) →
      ∀ m, sat (update ρ x m) a := by
  unfold inductionAxiom
  rw [closure]
  simp [and_imp]

theorem standardPA : Expected.standardPA := by
  letI := standard
  intro s hs
  rcases hs with hs | ⟨x,a,_,rfl⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    apply (closure a).mpr
    intro ρ
    simp [qBodies] at ha
    rcases ha with h|h|h|h|h|h|h <;> rw [h] <;> simp
    all_goals simp [Z,S,A,B,Structure.funMap,natOp,Nat.mul_succ,Nat.add_assoc] <;> first | rfl | omega
  · apply (scheme x a).mpr
    intro ρ base step n
    exact Nat.rec base step n

variable [hPA : Fact (Hilbert.Models PA M)]
include hPA

theorem ind (f : F) (i : Nat) (ρ : Nat → M) (p : M → Prop)
    (e : ∀ m, sat (update ρ i m) f ↔ p m)
    (base : p Z) (step : ∀ m, p m → p (S m)) : ∀ m, p m := by
  have ar : IsArithmetic f := by
    clear e
    induction f with
    | atom r _ => exact Fin.elim0 r.val
    | _ => simp [IsArithmetic, *]
  have h := (scheme (M := M) i f).mp
    (hPA.out _ (.inr ⟨i,f,.inr ar,rfl⟩)) ρ
  simp only [e] at h
  exact h base step

theorem qfacts (x y : M) :
    S x ≠ Z ∧ (S x = S y → x = y) ∧ (x ≠ Z → ∃ t, x = S t) ∧
    A x Z = x ∧ A x (S y) = S (A x y) ∧ B x Z = Z ∧ B x (S y) = A (B x y) x := by
  have h : ∀ f ∈ qBodies [], sat (update (fun _ => x) 1 y) f :=
    fun f hf => (closure f).mp (hPA.out _ (.inl (List.mem_map.mpr ⟨f,hf,rfl⟩))) _
  simp [qBodies] at h
  exact h
def nz (x : M) := (qfacts x x).1
def inj {x y : M} := (qfacts x y).2.1
def pred (x : M) := (qfacts x x).2.2.1
def az (x : M) := (qfacts x x).2.2.2.1
def asu (x y : M) := (qfacts x y).2.2.2.2.1
def bz (x : M) := (qfacts x x).2.2.2.2.2.1
def bsu (x y : M) := (qfacts x y).2.2.2.2.2.2

theorem za  : ∀ t : M, A Z t = t := by
  refine ind (.equal (add zero (v 2)) ((v 2))) 2 (fun _ => (Z : M)) (fun t => A Z t = t) (by intro m; simp) (az _) ?_
  intro t ih
  rw [asu,ih]
theorem sa (x : M) : ∀ t : M, A (S x) t = S (A x t) := by
  refine ind (.equal (add (succ (v 0)) (v 2)) (succ (add (v 0) (v 2)))) 2 (fun _ => x) (fun t => A (S x) t = S (A x t)) (by intro m; simp) (by rw [az,az]) ?_
  intro t ih
  rw [asu,asu,ih]
theorem aa (x y : M) : ∀ t : M, A (A x y) t = A x (A y t) := by
  refine ind (.equal (add (add (v 0) (v 1)) (v 2)) (add (v 0) (add (v 1) (v 2)))) 2 (update (fun _ => x) 1 y) (fun t => A (A x y) t = A x (A y t)) (by intro m; simp) (by rw [az,az]) ?_
  intro t ih
  rw [asu,asu,asu,ih]
theorem ac (x : M) : ∀ t : M, A x t = A t x := by
  refine ind (.equal (add (v 0) (v 2)) (add (v 2) (v 0))) 2 (fun _ => x) (fun t => A x t = A t x) (by intro m; simp) (by rw [az,za]) ?_
  intro t ih
  rw [asu,sa,ih]
theorem cancel (x y : M) : ∀ t : M, A x t = A y t → x = y := by
  refine ind (.imp (.equal (add (v 0) (v 2)) (add (v 1) (v 2))) (.equal ((v 0)) ((v 1)))) 2 (update (fun _ => x) 1 y) (fun t => A x t = A y t → x = y) (by intro m; simp) (by simp only [az,imp_self]) ?_
  intro t ih
  rw [asu,asu]; exact fun h => ih (inj h)
theorem zb  : ∀ t : M, B Z t = Z := by
  refine ind (.equal (mul zero (v 2)) (zero)) 2 (fun _ => (Z : M)) (fun t => B Z t = Z) (by intro m; simp) (bz _) ?_
  intro t ih
  rw [bsu,az,ih]
theorem sb (x : M) : ∀ t : M, B (S x) t = A (B x t) t := by
  refine ind (.equal (mul (succ (v 0)) (v 2)) (add (mul (v 0) (v 2)) (v 2))) 2 (fun _ => x) (fun t => B (S x) t = A (B x t) t) (by intro m; simp) (by rw [bz,bz,az]) ?_
  intro t ih
  rw [bsu,ih,bsu,asu,asu,aa,aa,ac t x]
theorem dist (x y : M) : ∀ t : M, B x (A y t) = A (B x y) (B x t) := by
  refine ind (.equal (mul (v 0) (add (v 1) (v 2))) (add (mul (v 0) (v 1)) (mul (v 0) (v 2)))) 2 (update (fun _ => x) 1 y) (fun t => B x (A y t) = A (B x y) (B x t)) (by intro m; simp) (by rw [az,bz,az]) ?_
  intro t ih
  rw [asu,bsu,ih,bsu,aa]
theorem bc (x : M) : ∀ t : M, B x t = B t x := by
  refine ind (.equal (mul (v 0) (v 2)) (mul (v 2) (v 0))) 2 (fun _ => x) (fun t => B x t = B t x) (by intro m; simp) (by rw [bz,zb]) ?_
  intro t ih
  rw [bsu,sb,ih]
theorem ba (x y : M) : ∀ t : M, B (B x y) t = B x (B y t) := by
  refine ind (.equal (mul (mul (v 0) (v 1)) (v 2)) (mul (v 0) (mul (v 1) (v 2)))) 2 (update (fun _ => x) 1 y) (fun t => B (B x y) t = B x (B y t)) (by intro m; simp) (by rw [bz,bz,bz]) ?_
  intro t ih
  rw [bsu,ih,bsu,dist]


theorem distR (x y z : M) : B (A x y) z = A (B x z) (B y z) := by
  rw [bc,dist,bc z x,bc z y]
theorem leftCancel (x y z : M) : A z x = A z y → x = y := by
  rw [ac z x,ac z y]
  exact cancel x y z
theorem reflD (x : M) : D x x := ⟨Z,za x⟩
theorem botD (x : M) : D Z x := ⟨x,az x⟩
variable {x y z : M}
theorem transD (h : D x y) (k : D y z) : D x z := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨A b a,aa b a x⟩
theorem succD : D (S x) (S y) ↔ D x y := by
  constructor
  · rintro ⟨d,h⟩
    rw [asu] at h
    exact ⟨d,inj h⟩
  · rintro ⟨d,rfl⟩
    exact ⟨d,asu d x⟩
theorem totalD : ∀ x y : M, D x y ∨ D y x := by
  refine ind (.all 1 (.disj (Arithmetic.le (v 0) (v 1)) (Arithmetic.le (v 1) (v 0))))
    0 (fun _ => (Z : M)) (fun x => ∀ y, D x y ∨ D y x) (by intro m; simp)
    (fun y => .inl (botD y)) ?_
  intro x ih y
  by_cases h : y = Z
  · exact .inr (h.symm ▸ botD (S x))
  obtain ⟨t,rfl⟩ := pred y h
  exact (ih t).imp succD.mpr succD.mpr

theorem splitD (h : D x y) : R x y ∨ x = y := by
  obtain ⟨d,rfl⟩ := h
  by_cases e : d = Z
  · right; rw [e,za]
  obtain ⟨a,rfl⟩ := pred d e
  exact .inl ⟨a,by rw [asu,sa]⟩
theorem weakR (h : R x y) : D x y :=
  transD (show D x (S x) from ⟨S Z,by rw [sa,za]⟩) h
theorem excl (h : R x y) : ¬ D y x := by
  intro k
  obtain ⟨d,e⟩ := transD h k
  apply nz d
  apply cancel _ _ x
  rw [sa,za,← asu,e]
theorem tri (x y : M) : R x y ∨ x = y ∨ R y x := by
  rcases totalD x y with h|h
  · exact (splitD h).elim Or.inl (fun e => .inr (.inl e))
  · exact .inr ((splitD h).symm.imp Eq.symm id)
theorem strict (h : ¬ D y x) : R x y := by
  rcases tri x y with k|rfl|k
  · exact k
  · exact (h (reflD _)).elim
  · exact (h (weakR k)).elim
theorem anti (h : D x y) (k : D y x) : x = y :=
  (splitD h).resolve_left (fun e => excl e k)
theorem plusD (x y z : M) : D (A x z) (A y z) ↔ D x y := by
  constructor
  · rintro ⟨d,h⟩
    rw [← aa] at h
    exact ⟨d,cancel _ _ _ h⟩
  · rintro ⟨d,rfl⟩
    exact ⟨d,(aa _ _ _).symm⟩
theorem plusR (x y z : M) : R (A x z) (A y z) ↔ R x y := by
  unfold R
  rw [← sa,plusD]
theorem timesD (z : M) (h : D x y) : D (B x z) (B y z) := by
  obtain ⟨d,rfl⟩ := h
  exact ⟨B d z,(distR _ _ _).symm⟩
theorem grow (x : M) (h : R Z y) : R x (A x y) := by
  rw [ac]
  simpa only [za] using (plusR Z y x).mpr h
theorem timesR (h : R Z z) (k : R x y) : R (B x z) (B y z) := by
  apply transD _ (timesD z k)
  rw [sb]
  exact grow _ h


omit hPA in
theorem prove (f : F) (h : ∀ (M : Type) [(lang []).Structure M] [Nonempty M]
    [Fact (Hilbert.Models PA M)] (ρ : Nat → M), sat ρ f) : Proves PA (close f) := by
  apply (Hilbert.complete _ _).mpr
  intro M _ _ hm
  letI := Fact.mk hm
  exact (closure f).mpr (h M)

omit hPA in
theorem semiring : Expected.semiring := by
  unfold Expected.semiring
  suffices ∀ (M : Type) [(lang []).Structure M] [Nonempty M]
      [Fact (Hilbert.Models PA M)] (ρ : Nat → M), ∀ f ∈ laws, sat ρ f from
    fun f hf => prove f fun M _ _ _ ρ => this M ρ f hf
  intro N _ _ hm η
  simp only [laws,List.forall_mem_cons,
    eqn,negn,impn,disjn,ev,ez,ea,es,eb,len,ltn]
  exact ⟨za _,sa _ _,aa _ _ _,ac _ _,cancel _ _ _,leftCancel _ _ _,zb _,sb _ _,
    dist _ _ _,distR _ _ _,bc _ _,ba _ _ _,by rw [sb,zb,za],by rw [bsu,bz,za],nz _,
    reflD _,fun h k => transD h k,fun h k => anti h k,botD _,totalD _ _,tri _ _,
    fun h => excl h,fun h => strict h,reflD _,succD.mp,succD.mpr,
    (plusD _ _ _).mpr,(plusD _ _ _).mp,(plusR _ _ _).mpr,(plusR _ _ _).mp,
    timesD _,fun h k => timesR h k,fun h => grow _ h,by simp⟩

def Div (u m q r : M) := u = A (B q m) r ∧ R r m
def HasDiv (u m : M) := ∃ q, D q u ∧ ∃ r, D r u ∧ Div u m q r
theorem hasDiv (m : M) (pos : R Z m) : ∀ u, HasDiv u m := by
  refine ind (existsDiv (v 0) (v 1)) 0 (fun _ => m) (fun u => HasDiv u m)
    (by intro u; simp [existsDiv,boundedEx,comparison,dividesWith,HasDiv,Div]) ?_ ?_
  · exact ⟨Z,reflD _,Z,reflD _,by rw [zb,az],pos⟩
  intro u ih
  obtain ⟨q,hq,r,hr,e,lt⟩ := ih
  rcases splitD lt with k|k
  · exact ⟨q,transD hq (weakR (show R u (S u) from reflD _)),S r,succD.mpr hr,
      by rw [e,asu],k⟩
  · exact ⟨S q,succD.mpr hq,Z,botD _,by rw [az,sb,e,← asu,k],pos⟩

theorem smaller {u m q r p t : M} (h : Div u m q r) (k : Div u m p t) : ¬ R q p := by
  intro lt
  have l : R (A (B q m) r) (B (S q) m) := by
    rw [sb,ac,ac (B q m)]
    exact (plusR _ _ _).mpr h.2
  have d := transD (timesD m lt) (show D (B p m) u from ⟨t,by rw [ac,← k.1]⟩)
  exact excl l (h.1 ▸ d : D (B (S q) m) (A (B q m) r))

theorem uniqueDiv {u m q r p t : M} (h : Div u m q r) (k : Div u m p t) :
    q = p ∧ r = t := by
  have e := ((tri q p).resolve_left (smaller h k)).resolve_right (smaller k h)
  subst p
  exact ⟨rfl,leftCancel _ _ _ (h.1.symm.trans k.1)⟩

omit hPA in
theorem division : Expected.division := by
  constructor
  · apply prove
    intro N _ _ hm η
    simpa [divisionBody,existsDiv,boundedEx,comparison,dividesWith,HasDiv,Div] using
      (fun h : R Z (η 1) => hasDiv _ h (η 0))
  · apply prove
    intro N _ _ hm η
    simp only [uniqueBody,dividesWith,impn,conjn,eqn,ltn,ea,eb,ev,ez]
    exact fun _ h k => uniqueDiv h k


omit hPA in
theorem ignoreFresh (a : F) (ρ : Nat → M) {y : Nat} (hy : y ∉ a.fv) (m : M) :
    sat (update ρ y m) a ↔ sat ρ a := by
  apply FOL.SubProof.dep
  intro i hi
  exact update_of_ne (by rintro rfl; exact hy hi) _ _

theorem minimumWitness (a : F) (x y : Nat) (hy : y ∉ a.fv) (hne : x ≠ y)
    (ρ : Nat → M) (p : M → Prop) (hp : ∀ m, sat (update ρ x m) a ↔ p m)
    (w : M) (hw : p w) : ∃ m, p m ∧ ∀ t, R t m → ¬p t := by
  by_contra none
  have lower (m : M) (hm : p m) : ∃ t, R t m ∧ p t := by
    by_contra h
    exact none ⟨m,hm,fun t ht pt => h ⟨t,ht,pt⟩⟩
  have allneg : ∀ b, ∀ t, D t b → ¬p t := by
    refine ind (boundedAll false x (v y) a.neg) y ρ (fun b => ∀ t, D t b → ¬p t) ?_ ?_ ?_
    · intro b
      have he (t : M) : sat (update (update ρ y b) x t) a ↔ p t := by
        rw [update_comm hne.symm,ignoreFresh _ _ hy,hp]
      simp [boundedAll,comparison,hne.symm,he]
    · intro t ht pt
      obtain ⟨u,hu,_⟩ := lower t pt
      exact excl hu (transD ht (botD u))
    · intro b ih t ht pt
      obtain ⟨u,hu,pu⟩ := lower t pt
      exact ih u (succD.mp (transD hu ht)) pu
  exact allneg w w (reflD w) hw

omit hPA in
theorem least : Expected.least := by
  intro x a
  apply prove
  intro N _ _ hm η
  let y := max x (a.fv.sup id) + 1
  have hne : x ≠ y := Nat.ne_of_lt (Nat.lt_succ_of_le (le_max_left _ _))
  have hy : y ∉ a.fv := by
    intro h
    exact Nat.not_succ_le_self _ (le_trans (Finset.le_sup (f := id) h) (le_max_right x _))
  change sat η ((Formula.ex x a).imp (Formula.ex x (a.conj
    (boundedAll true y (v x) (a.inst x (v y)).neg))))
  simp only [impn,exn,conjn,boundedAll,alln,comparison,if_true,ltn,ev,
    Term.realize_var,update_self,update_of_ne hne,negn,instn]
  rintro ⟨w,hw⟩
  obtain ⟨m,pm,minimal⟩ := minimumWitness a x y hy hne η
    (fun t => sat (update η x t) a) (fun _ => Iff.rfl) w hw
  refine ⟨m,pm,?_⟩
  intro t ht
  rw [update_comm hne.symm,update_idem,ignoreFresh _ _ hy]
  exact minimal t ht

omit hPA in
theorem graph (η : Nat → M) : sat η betaGraph ↔
    D (η 3) (η 0) ∧ ∃ q, D q (η 0) ∧ Div (η 0) (modulus.realize η) q (η 3) := by
  simp [betaGraph,boundedEx,comparison,dividesWith,modulus,Div]
theorem betaModel (η : Nat → M) : sat η betaBody := by
  have pos : R Z (modulus.realize η) := by
    simp only [modulus,ea,es,ez]
    exact ⟨_,ac _ _⟩
  obtain ⟨q,hq,r,hr,h⟩ := hasDiv _ pos (η 0)
  rw [betaBody,exn]
  refine ⟨r, (conjn _ _ _).mpr ⟨?_,?_⟩⟩
  · rw [graph]
    simp only [modulus,ea,es,ez,eb,ev,update_self,update_of_ne (by decide : (0:Nat) ≠ 3)] at *
    exact ⟨hr,q,hq,by simpa using h⟩
  · simp [graph,modulus]
    intro t _ p _ hp
    exact (uniqueDiv hp (by simpa [modulus] using h : Div (η 0)
      (A (S Z) (B (A (η 2) (S Z)) (η 1))) q r)).2


omit hPA in
theorem boundedGraph : Delta0 betaGraph := by
  have both {a b : F} (ha : Delta0 a) (hb : Delta0 b) : Delta0 (a.conj b) :=
    .neg (.imp ha (.neg hb))
  refine both (.cmp false _ _) (.ex false 4 (v 0) ?_ ?_)
  · simp [v]
  · exact both (.equal _ _) (.cmp true _ _)

omit hPA in
theorem beta : Expected.beta := by
  refine ⟨boundedGraph,prove _ (fun _ _ _ _ η => betaModel η),?_⟩
  letI := standard
  letI : Fact (Hilbert.Models PA Nat) := ⟨standardPA⟩
  intro η
  change sat η betaGraph ↔ _
  rw [graph]
  let m := 1 + (η 2 + 1) * η 1
  have pos : 0 < m := Nat.add_pos_left (by decide) _
  have d {a b : Nat} (h : a ≤ b) : D a b :=
    ⟨b-a,show b-a+a = b from Nat.sub_add_cancel h⟩
  have div : Div (η 0) (modulus.realize η) (η 0 / m) (η 0 % m) := by
    constructor
    · change η 0 = η 0 / m * m + η 0 % m
      rw [Nat.mul_comm,Nat.div_add_mod]
    · exact d (Nat.mod_lt _ pos)
  constructor
  · rintro ⟨_,q,_,h⟩
    exact (uniqueDiv h div).2
  · intro e
    rw [e]
    exact ⟨d (Nat.mod_le _ _),η 0 / m,d (Nat.div_le_self _ _),div⟩

end PC2D1.FND04.PABase

