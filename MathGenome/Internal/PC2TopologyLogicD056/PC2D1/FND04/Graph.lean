import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Graph
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PR
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PARecordExist

namespace PC2D1.FND04.Graph
open Arithmetic HilbertSyntax PABase PACollect PARecordExist Function FirstOrder.Language
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

structure Model where
  carrier : Type
  str : (lang []).Structure carrier
  ne : Nonempty carrier
  pa : @Fact (@Hilbert.Models _ PA carrier str ne)

instance : CoeSort Model Type := ⟨Model.carrier⟩
attribute [instance] Model.str Model.ne Model.pa

variable {n m : Nat}
def vals {M : Type} [(lang []).Structure M] (x : Fin n → T) (ρ : Nat → M) :=
  fun i => (x i).realize ρ

@[simp] theorem snocVals {M : Type} [(lang []).Structure M] (x : Fin n → T)
    (t : T) (ρ : Nat → M) : vals (Fin.snoc x t) ρ = Fin.snoc (vals x ρ) (t.realize ρ) := by
  funext i
  cases i using Fin.lastCases <;> simp [vals]

def supp (x : Fin n → T) := Finset.univ.biUnion fun i => (x i).varFinset

theorem valsFresh {M : Type} [(lang []).Structure M] [Nonempty M] (x : Fin n → T)
    (ρ : Nat → M) {i : Nat} (h : i ∉ supp x) (u : M) :
    vals x (update ρ i u) = vals x ρ := by
  funext j
  exact termFresh _ _ (fun hj => h (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩)) _

abbrev Pred := (N : Model) → (Nat → N) → Prop
def Rep (P : Pred) := ∃ a : F, Positive a ∧ ∀ (N : Model) (ρ : Nat → N), sat ρ a ↔ P N ρ

theorem Rep.and {P Q : Pred} (p : Rep P) (q : Rep Q) : Rep fun N ρ => P N ρ ∧ Q N ρ := by
  obtain ⟨a,h,e⟩ := p
  obtain ⟨b,k,f⟩ := q
  exact ⟨_,.conj h k,fun N ρ => by rw [conjn,e N,f N]⟩

theorem Rep.iff {P Q : Pred} (p : Rep P) (h : ∀ N ρ, P N ρ ↔ Q N ρ) : Rep Q := by
  obtain ⟨a,k,e⟩ := p
  exact ⟨a,k,fun N ρ => (e N ρ).trans (h N ρ)⟩

theorem repAll {P : Fin n → Pred} (h : ∀ i, Rep (P i)) :
    Rep fun N ρ => ∀ i, P i N ρ := by
  suffices ∀ s : Finset (Fin n), Rep fun N ρ => ∀ i ∈ s, P i N ρ by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.bounded (.equal zero zero),fun _ _ => by simp [eqn]⟩
  | @insert a s _ ih => exact ((h a).and ih).iff fun _ _ => by simp

theorem bindEx {P : (N : Model) → (Nat → N) → N → Prop} (s : Finset Nat)
    (hs : ∀ (N : Model) ρ i, i ∉ s → ∀ u w, P N (update ρ i u) w ↔ P N ρ w)
    (h : ∀ t : T, Rep fun N ρ => P N ρ (t.realize ρ)) :
    Rep fun N ρ => ∃ u, P N ρ u := by
  obtain ⟨i,hi⟩ := fresh s
  obtain ⟨a,k,e⟩ := h (v i)
  exact ⟨_,.ex i k,fun N ρ => by simp only [exn,e N,ev,update_self,hs N ρ i hi]⟩

theorem bindVec {P : (N : Model) → (Nat → N) → (Fin n → N) → Prop} (s : Finset Nat)
    (hs : ∀ (N : Model) ρ i, i ∉ s → ∀ u w, P N (update ρ i u) w ↔ P N ρ w)
    (h : ∀ t : Fin n → T, Rep fun N ρ => P N ρ (vals t ρ)) :
    Rep fun N ρ => ∃ u, P N ρ u := by
  induction n generalizing s with
  | zero =>
    exact (h Fin.elim0).iff fun N ρ => ⟨fun e => ⟨_,e⟩,by
      rintro ⟨u,e⟩
      rwa [Subsingleton.elim (vals Fin.elim0 ρ) u]⟩
  | succ n ih =>
    suffices Rep fun N ρ => ∃ a, ∃ u : Fin n → N, P N ρ (Fin.snoc u a) from
      this.iff fun N ρ => ⟨by rintro ⟨a,u,e⟩; exact ⟨_,e⟩,by
        rintro ⟨w,e⟩
        exact ⟨w (Fin.last _),Fin.init w,by simpa using e⟩⟩
    refine bindEx s (by intro N ρ i hi u w; simp only [hs N ρ i hi]) ?_
    intro a
    refine ih (P := fun N ρ w => P N ρ (Fin.snoc w (a.realize ρ))) (s ∪ a.varFinset) ?_ ?_
    · intro N ρ i hi u w
      simp only [Finset.mem_union,not_or] at hi
      rw [hs N ρ i hi.1,termFresh _ _ hi.2]
    · intro t
      simpa only [snocVals] using h (Fin.snoc t a)

theorem bindLt {P : (N : Model) → (Nat → N) → N → Prop} (t : T) (s : Finset Nat)
    (hs : ∀ (N : Model) ρ i, i ∉ s → ∀ u w, P N (update ρ i u) w ↔ P N ρ w)
    (h : ∀ a : T, Rep fun N ρ => P N ρ (a.realize ρ)) :
    Rep fun N ρ => ∀ u, R u (t.realize ρ) → P N ρ u := by
  obtain ⟨i,hi⟩ := fresh (s ∪ t.varFinset)
  simp only [Finset.mem_union,not_or] at hi
  obtain ⟨a,k,e⟩ := h (v i)
  exact ⟨_,.all true i t hi.2 k,fun N ρ => by
    simp only [allSat _ _ hi.2,ite_true,e N,ev,update_self,hs N ρ i hi.1]⟩

theorem repRead (b d j y : T) :
    Rep fun _ ρ => Read (b.realize ρ) (d.realize ρ) (j.realize ρ) (y.realize ρ) := by
  let m := add (succ (zero : T)) (mul (add j (succ zero)) d)
  obtain ⟨i,hi⟩ := fresh (b.varFinset ∪ m.varFinset ∪ y.varFinset)
  simp only [Finset.mem_union,not_or] at hi
  refine ⟨_,.bounded (both (.cmp false y b) (.ex false i b hi.1.1
    (both (.equal b (add (mul (v i) m) y)) (.cmp true y m)))),?_⟩
  intro N ρ
  simp only [conjn,comparison,Bool.false_eq_true,ite_false,ite_true,len,boundedEx,exn,
    eqn,ltn,ea,eb,ev,Term.realize_var,update_self,termFresh _ _ hi.1.1,termFresh _ _ hi.2,
    termFresh _ _ hi.1.2]
  simp only [m,ea,eb,ez,es]
  rfl

def Runs {N : Model} (g : N → Prop) (h : N → N → N → Prop) (j y : N) :=
  ∃ b d : N, (∃ u, Read b d Z u ∧ g u) ∧
    (∀ i, R i j → ∃ u w, Read b d i u ∧ Read b d (S i) w ∧ h i u w) ∧ Read b d j y

def Rel (N : Model) : {n : Nat} → PRScheme n → (Fin n → N) → N → Prop
  | _, .zero, _, y => y = Z
  | _, .succ, x, y => y = S (x 0)
  | _, .proj i, x, y => y = x i
  | _, .comp f gs, x, y => ∃ z, (∀ i, Rel N (gs i) x (z i)) ∧ Rel N f z y
  | n+1, .prec g h, x, y => Runs (N := N) (Rel N g (Fin.init x))
      (fun i u => Rel N h (Fin.snoc (Fin.snoc (Fin.init x) i) u)) (x (Fin.last n)) y

theorem relPrec {N : Model} (g : PRScheme n) (h : PRScheme (n+2)) (x : Fin n → N) (j y : N) :
    Rel N (.prec g h) (Fin.snoc x j) y ↔ Runs (N := N) (Rel N g x)
      (fun i u => Rel N h (Fin.snoc (Fin.snoc x i) u)) j y := by
  rw [Rel,Fin.init_snoc,Fin.snoc_last]

def Builds (s : PRScheme n) :=
  ∀ (x : Fin n → T) (y : T), Rep fun N ρ => Rel N s (vals x ρ) (y.realize ρ)

theorem buildsPrec {g : PRScheme n} {h : PRScheme (n+2)} (ig : Builds g) (ih : Builds h)
    (x : Fin n → T) (j y : T) :
    Rep fun N ρ => Rel N (.prec g h) (Fin.snoc (vals x ρ) (j.realize ρ)) (y.realize ρ) := by
  simp only [relPrec,Runs]
  refine bindEx (supp x ∪ j.varFinset ∪ y.varFinset) ?_ ?_
  · intro N ρ i hi u w
    simp only [Finset.mem_union,not_or] at hi
    simp only [valsFresh x ρ hi.1.1,termFresh ρ j hi.1.2,termFresh ρ y hi.2]
  intro b
  refine bindEx (supp x ∪ j.varFinset ∪ y.varFinset ∪ b.varFinset) ?_ ?_
  · intro N ρ i hi u w
    simp only [Finset.mem_union,not_or] at hi
    simp only [valsFresh x ρ hi.1.1.1,termFresh ρ j hi.1.1.2,termFresh ρ y hi.1.2,termFresh ρ b hi.2]
  intro d
  refine Rep.and ?_ (Rep.and ?_ (repRead b d j y))
  · refine bindEx (supp x ∪ b.varFinset ∪ d.varFinset) ?_ ?_
    · intro N ρ i hi u w
      simp only [Finset.mem_union,not_or] at hi
      simp only [valsFresh x ρ hi.1.1,termFresh ρ b hi.1.2,termFresh ρ d hi.2]
    intro u
    simpa only [ez] using (repRead b d zero u).and (ig x u)
  refine bindLt j (supp x ∪ b.varFinset ∪ d.varFinset) ?_ ?_
  · intro N ρ i hi u w
    simp only [Finset.mem_union,not_or] at hi
    simp only [valsFresh x ρ hi.1.1,termFresh ρ b hi.1.2,termFresh ρ d hi.2]
  intro a
  refine bindEx (supp x ∪ b.varFinset ∪ d.varFinset ∪ a.varFinset) ?_ ?_
  · intro N ρ i hi u w
    simp only [Finset.mem_union,not_or] at hi
    simp only [valsFresh x ρ hi.1.1.1,termFresh ρ b hi.1.1.2,termFresh ρ d hi.1.2,termFresh ρ a hi.2]
  intro u
  refine bindEx (supp x ∪ b.varFinset ∪ d.varFinset ∪ a.varFinset ∪ u.varFinset) ?_ ?_
  · intro N ρ i hi z w
    simp only [Finset.mem_union,not_or] at hi
    simp only [valsFresh x ρ hi.1.1.1.1,termFresh ρ b hi.1.1.1.2,termFresh ρ d hi.1.1.2,
      termFresh ρ a hi.1.2,termFresh ρ u hi.2]
  intro w
  simpa only [snocVals,es] using (repRead b d a u).and
    ((repRead b d (succ a) w).and (ih (Fin.snoc (Fin.snoc x a) u) w))

theorem builds (s : PRScheme n) : Builds s := by
  induction s with
  | zero => exact fun _ y => ⟨_,.bounded (.equal y zero),fun N ρ => by rw [eqn,ez]; rfl⟩
  | succ => exact fun x y => ⟨_,.bounded (.equal y (succ (x 0))),fun N ρ => by rw [eqn,es]; rfl⟩
  | proj i => exact fun x y => ⟨_,.bounded (.equal y (x i)),fun N ρ => by rw [eqn]; rfl⟩
  | comp f gs ih ig =>
    intro x y
    simp only [Rel]
    refine bindVec (supp x ∪ y.varFinset) ?_ ?_
    · intro N ρ i hi u w
      simp only [Finset.mem_union,not_or] at hi
      simp only [valsFresh x ρ hi.1,termFresh ρ y hi.2]
    intro z
    exact (repAll (P := fun i N ρ => Rel N (gs i) (vals x ρ) ((z i).realize ρ))
      fun i => ig i x (z i)).and (ih z y)
  | prec g h ig ih =>
    intro x y
    have e := buildsPrec ig ih (Fin.init x) (x (Fin.last _)) y
    rw [← Fin.snoc_init_self x]
    simpa only [snocVals,Fin.init_snoc,Fin.snoc_last] using e

section
variable {N : Model} {g : N → Prop} {h : N → N → N → Prop} {j y : N}

theorem extend (b d j u : N) :
    ∃ b' d' : N, (∀ i, R i j → ∀ w, Read b d i w → Read b' d' i w) ∧ Read b' d' j u := by
  have k := appendM (fun i => if i = 2 then j else if i = 20 then b else if i = 21 then d else u)
  simp at k
  obtain ⟨d',b',e⟩ := k
  exact ⟨b',d',e⟩

theorem runZero : Runs (N := N) g h Z y ↔ g y := by
  constructor
  · rintro ⟨_,_,⟨u,r,gu⟩,_,s⟩
    exact sameRead r s ▸ gu
  · intro gy
    obtain ⟨b,d,_,r⟩ := extend (N := N) Z Z Z y
    exact ⟨b,d,⟨y,r,gy⟩,fun i hi => (excl hi (botD _)).elim,r⟩

theorem runSucc : Runs (N := N) g h (S j) y ↔ ∃ u, Runs (N := N) g h j u ∧ h j u y := by
  constructor
  · rintro ⟨b,d,e,k,r⟩
    obtain ⟨u,w,s,t,f⟩ := k j (reflD _)
    exact ⟨u,⟨b,d,e,fun i hi => k i (succD.mpr (weakR hi)),s⟩,sameRead t r ▸ f⟩
  · rintro ⟨u,⟨b,d,⟨a,r,e⟩,k,s⟩,t⟩
    obtain ⟨b',d',p,q⟩ := extend (N := N) b d (S j) y
    refine ⟨b',d',⟨a,p Z (succD.mpr (botD _)) a r,e⟩,?_,q⟩
    intro i hi
    rcases splitD (succD.mp hi) with l|rfl
    · obtain ⟨z,w,rz,rw,f⟩ := k i l
      exact ⟨z,w,p i hi z rz,p (S i) (succD.mpr l) w rw,f⟩
    exact ⟨u,y,p i hi u s,q,t⟩

theorem base (a : PRScheme n) (b : PRScheme (n+2)) (x : Fin n → N) :
    Rel N (.prec a b) (Fin.snoc x Z) y ↔ Rel N a x y := by
  rw [relPrec,runZero]

theorem step (a : PRScheme n) (b : PRScheme (n+2)) (x : Fin n → N) :
    Rel N (.prec a b) (Fin.snoc x (S j)) y ↔
      ∃ u, Rel N (.prec a b) (Fin.snoc x j) u ∧ Rel N b (Fin.snoc (Fin.snoc x j) u) y := by
  simp only [relPrec,runSucc]

/-- Induction in a model on the assertion that a represented relation
has exactly one output. Parameters occupy slots above the three working names. -/
theorem indUnique (s : PRScheme (n+1)) (x : Fin n → N)
    (b : ∃! y, Rel N s (Fin.snoc x Z) y)
    (k : ∀ j, (∃! y, Rel N s (Fin.snoc x j) y) → ∃! y, Rel N s (Fin.snoc x (S j)) y) :
    ∀ j, ∃! y, Rel N s (Fin.snoc x j) y := by
  let t := fun i : Fin n => v (i.val+3)
  let ρ := fun i : Nat => if h : i-3 < n then x ⟨i-3,h⟩ else (Z : N)
  obtain ⟨a,_,ha⟩ := builds s (Fin.snoc t (v 0)) (v 1)
  obtain ⟨d,_,hd⟩ := builds s (Fin.snoc t (v 0)) (v 2)
  refine ind (.ex 1 (a.conj (.all 2 (d.imp (.equal (v 2) (v 1)))))) 0 ρ
    (fun j => ∃! y, Rel N s (Fin.snoc x j) y) ?_ b k
  intro j
  have e (u : N) : vals t (update (update ρ 0 j) 1 u) = x := by
    funext i
    simp [vals,t,ev,update,ρ,i.isLt]
  have f (u w : N) : vals t (update (update (update ρ 0 j) 1 u) 2 w) = x := by
    funext i
    simp [vals,t,ev,update,ρ,i.isLt]
  simp only [exn,conjn,alln,impn,eqn,ha N,hd N,snocVals,e,f,ev,update_self,
    update_of_ne (by decide : 0 ≠ 1),update_of_ne (by decide : 0 ≠ 2),
    update_of_ne (by decide : 1 ≠ 2),ExistsUnique]

theorem unique (s : PRScheme n) (x : Fin n → N) : ∃! y, Rel N s x y := by
  induction s with
  | zero => exact ⟨Z,rfl,fun _ h => h⟩
  | succ => exact ⟨S (x 0),rfl,fun _ h => h⟩
  | proj i => exact ⟨x i,rfl,fun _ h => h⟩
  | comp f gs ih ig =>
    choose z hz uz using fun i => (show ∃ y, Rel N (gs i) x y ∧ ∀ z, Rel N (gs i) x z → z = y from ig i x)
    obtain ⟨y,hy,uy⟩ := ih z
    refine ⟨y,⟨z,hz,hy⟩,?_⟩
    rintro w ⟨t,ht,hw⟩
    have et : t = z := funext fun i => uz i _ (ht i)
    exact uy w (et ▸ hw)
  | prec a b ia ib =>
    rw [← Fin.snoc_init_self x]
    apply indUnique
    · simp only [base]
      exact ia _
    · rintro j ⟨u,hu,uu⟩
      obtain ⟨y,hy,uy⟩ := ib (Fin.snoc (Fin.snoc (Fin.init x) j) u)
      refine ⟨y,(step a b _).mpr ⟨u,hu,hy⟩,?_⟩
      intro w hw
      obtain ⟨t,ht,tw⟩ := (step a b _).mp hw
      exact uy _ (uu t ht ▸ tw)
end

def Depends (P : Pred) (s : Finset Nat) :=
  ∀ (N : Model) (ρ : Nat → N) i, i ∉ s → ∀ u, P N (update ρ i u) ↔ P N ρ

theorem trim {P : Pred} {s : Finset Nat} (d : Depends P s) (a : F)
    (e : ∀ (N : Model) (ρ : Nat → N), sat ρ a ↔ P N ρ) (l : List Nat)
    (hl : ∀ i ∈ l, i ∉ s) :
    ∀ (N : Model) (ρ : Nat → N), sat ρ (exBlock l a) ↔ P N ρ := by
  induction l with
  | nil => exact e
  | cons i l ih =>
    intro N ρ
    change sat ρ (.ex i (exBlock l a)) ↔ _
    simp only [exn,ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)),
      d N ρ i (hl _ List.mem_cons_self),exists_const]

theorem trimFV (l : List Nat) (a : F) (i : Nat) :
    i ∈ (exBlock l a).fv ↔ i ∉ l ∧ i ∈ a.fv := by
  induction l with
  | nil => simp [exBlock]
  | cons j l ih =>
    rw [show exBlock (j::l) a = .ex j (exBlock l a) from rfl,fvEx,ih]
    simp [and_assoc]

theorem trimmed {P : Pred} {s : Finset Nat} (d : Depends P s) (a : F)
    (e : ∀ (N : Model) (ρ : Nat → N), sat ρ a ↔ P N ρ) :
    ∃ l, (exBlock l a).fv ⊆ s ∧ ∀ (N : Model) (ρ : Nat → N), sat ρ (exBlock l a) ↔ P N ρ := by
  refine ⟨(a.fv \ s).toList,?_,trim d a e _ ?_⟩
  · intro i hi
    simp only [trimFV,Finset.mem_toList,Finset.mem_sdiff] at hi
    tauto
  · simp only [Finset.mem_toList,Finset.mem_sdiff]
    tauto

theorem normalRep {P : Pred} {s : Finset Nat} (d : Depends P s) (h : Rep P) :
    ∃ a : F, Sigma1 a ∧ a.fv ⊆ s ∧ ∀ (N : Model) (ρ : Nat → N), sat ρ a ↔ P N ρ := by
  obtain ⟨a,k,e⟩ := h
  obtain ⟨l,hl,el⟩ := trimmed d a e
  have pos : Positive (exBlock l a) := by
    clear hl el
    induction l with
    | nil => exact k
    | cons i _ ih => exact .ex i ih
  obtain ⟨xs,b,hb,hs,f⟩ := present pos
  exact ⟨_,⟨xs,b,hb,rfl⟩,fun _ hi => hl (hs hi),fun N ρ => (f N ρ).symm.trans (el N ρ)⟩

def Correct (G : Family) := ∀ {n} (s : PRScheme n) (N : Model) (ρ : Nat → N),
  sat ρ (G s) ↔ Rel N s (fun i => ρ (i.val+1)) (ρ 0)

theorem familyExists : ∃ G : Family, Correct G ∧
    ∀ {n} (s : PRScheme n), Sigma1 (G s) ∧ ∀ i ∈ (G s).fv, i ≤ n := by
  have k (n : Nat) (s : PRScheme n) := builds s (inputs n) (v 0)
  have d (n : Nat) (s : PRScheme n) : Depends
      (fun N ρ => Rel N s (vals (inputs n) ρ) ((v 0).realize ρ)) (Finset.range (n+1)) := by
    intro N ρ i hi u
    simp only [Finset.mem_range] at hi
    have e : vals (inputs n) (update ρ i u) = vals (inputs n) ρ := by
      funext j
      exact update_of_ne (by omega : j.val+1 ≠ i) _ _
    simp only [e,ev,update_of_ne (by omega : 0 ≠ i)]
  choose G hg hs e using fun n s => normalRep (d n s) (k n s)
  exact ⟨fun {n} => G n,fun {n} s => e n s,fun {n} s => ⟨hg n s,
    fun _ hi => Nat.le_of_lt_succ (Finset.mem_range.mp (hs n s hi))⟩⟩

def std : Model := ⟨Nat,standard,inferInstance,⟨standardPA⟩⟩

theorem standardRel (s : PRScheme n) (x : Fin n → Nat) :
    Rel std s x (s.eval x) := by
  induction s with
  | zero => rfl
  | succ => rfl
  | proj => rfl
  | comp f gs ih ig => exact ⟨_,fun i => ig i x,ih _⟩
  | prec a b ia ib =>
    rw [← Fin.snoc_init_self x]
    generalize Fin.init x = t
    generalize x (Fin.last _) = j
    induction j with
    | zero =>
      rw [PRScheme.eval_prec_zero]
      exact (base (N := std) a b t).mpr (ia t)
    | succ j ih =>
      rw [PRScheme.eval_prec_succ]
      exact (step (N := std) (j := j) a b t).mpr ⟨_,ih,ib _⟩

theorem standardCorrect {G : Family} (c : Correct G) (s : PRScheme n) (ρ : Nat → Nat) :
    TrueInNat (G s) ρ ↔ ρ 0 = s.eval (fun i => ρ (i.val+1)) := by
  apply (c s std ρ).trans
  exact ⟨fun h => (unique (N := std) s _).unique h (standardRel s _),
    fun e => e.symm ▸ standardRel s _⟩

section
variable {G : Family} (c : Correct G)
include c

theorem appSat (N : Model) (ρ : Nat → N) (s : PRScheme n) (x : Fin n → T) (y : T) :
    sat ρ (app G s x y) ↔ Rel N s (vals x ρ) (y.realize ρ) := by
  rw [app,subSat,c s N]
  simp [slots]
  rfl

omit c in
theorem validOf (a : F) (h : ∀ (N : Model) (ρ : Nat → N), sat ρ a) : valid a := by
  apply prove
  intro M st ne pa
  exact h ⟨M,st,ne,pa⟩

theorem functional (s : PRScheme n) : valid (totalUnique G s) := by
  apply validOf
  intro N ρ
  let x := fun i : Fin n => ρ (i.val+1)
  obtain ⟨y,hy,uy⟩ := unique (N := N) s x
  rw [totalUnique,exn]
  refine ⟨y,?_⟩
  rw [conjn,c s N,alln]
  constructor
  · simpa [update] using hy
  intro z
  rw [impn,appSat c N,eqn,ev,ev,update_self,update_of_ne (by omega : 0 ≠ n+1),update_self]
  have e : vals (inputs n) (update (update ρ 0 y) (n+1) z) = x := by
    funext i
    simp [vals,inputs,ev,update,x,Nat.ne_of_lt i.isLt]
  rw [e]
  exact uy z

omit c in
theorem finiteSat (N : Model) (ρ : Nat → N) (l : List F) :
    sat ρ (finiteAnd l) ↔ ∀ a ∈ l, sat ρ a := by
  induction l with
  | nil => simp [finiteAnd,eqn]
  | cons a l ih => simp [finiteAnd,conjn,ih]

theorem equations : Equations G := by
  constructor
  · intro n x y
    apply validOf
    intro N ρ
    rw [equivSat,appSat c N,eqn,ez]
    rfl
  · intro x y
    apply validOf
    intro N ρ
    rw [equivSat,appSat c N,eqn,es]
    rfl
  · intro n i x y
    apply validOf
    intro N ρ
    rw [equivSat,appSat c N,eqn]
    rfl
  · intro n m f g x z y
    apply validOf
    intro N ρ
    rw [impn,finiteSat N,equivSat,appSat c N,appSat c N,Rel]
    intro e
    have h (i : Fin m) : Rel N (g i) (vals x ρ) (vals z ρ i) :=
      (appSat c N ρ _ _ (z i)).mp (e _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    constructor
    · rintro ⟨w,hw,p⟩
      have eq : w = vals z ρ := funext fun i => (unique (N := N) (g i) _).unique (hw i) (h i)
      exact eq ▸ p
    exact fun p => ⟨_,h,p⟩
  · intro n g h x y
    apply validOf
    intro N ρ
    rw [equivSat,appSat c N,appSat c N,snocVals,ez,base]
  · intro n g h x j z y
    apply validOf
    intro N ρ
    simp only [impn,equivSat,appSat c N,snocVals,es,step]
    intro e
    constructor
    · rintro ⟨u,hu,p⟩
      have eq := (unique (N := N) (.prec g h) _).unique hu e
      exact eq ▸ p
    exact fun p => ⟨_,e,p⟩
end

noncomputable def meaning (N : Model) : Interpretation N :=
  fun s x => Classical.choose (unique (N := N) s x).exists

theorem relMeaning (N : Model) (s : PRScheme n) (x : Fin n → N) (y : N) :
    Rel N s x y ↔ y = meaning N s x := by
  have h : Rel N s x (meaning N s x) := Classical.choose_spec (unique (N := N) s x).exists
  exact ⟨fun k => (unique (N := N) s x).unique k h,fun e => e.symm ▸ h⟩

theorem meaningCorrect {G : Family} (c : Correct G) (N : Model) : Interprets G (meaning N) := by
  intro n s x y
  apply (c s N (slots x y)).trans
  simp [slots,relMeaning]

theorem exprDep (N : Model) (a : Expr) (ρ η : Nat → N)
    (e : ∀ i ∈ a.fv, ρ i = η i) : a.val (meaning N) ρ = a.val (meaning N) η := by
  induction a with
  | var i => exact e i (by simp [Expr.fv])
  | op o x ih | call o x ih =>
    simp only [Expr.val]
    congr 1
    funext i
    exact ih i fun j hj => e j (by rw [Expr.fv]; exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩)

theorem exprFresh (N : Model) (a : Expr) (ρ : Nat → N) {i} (hi : i ∉ a.fv) (u : N) :
    a.val (meaning N) (update ρ i u) = a.val (meaning N) ρ :=
  exprDep N a _ _ fun j hj => update_of_ne (by rintro rfl; exact hi hj) _ _

def ExprRep (a : Expr) :=
  ∀ y : T, Rep fun N ρ => y.realize ρ = a.val (meaning N) ρ

theorem applyExpr (x : Fin n → Expr) (ih : ∀ i, ExprRep (x i))
    (f : (N : Model) → (Fin n → N) → N)
    (hf : ∀ (z : Fin n → T) (y : T), Rep fun N ρ => y.realize ρ = f N (vals z ρ))
    (y : T) : Rep fun N ρ => y.realize ρ = f N (fun i => (x i).val (meaning N) ρ) := by
  suffices Rep fun N ρ => ∃ z : Fin n → N,
      (∀ i, z i = (x i).val (meaning N) ρ) ∧ y.realize ρ = f N z by
    apply this.iff
    intro N ρ
    constructor
    · rintro ⟨z,h,e⟩
      rw [← funext h]
      exact e
    · exact fun e => ⟨_,fun _ => rfl,e⟩
  refine bindVec (y.varFinset ∪ Finset.univ.biUnion fun i => (x i).fv) ?_ ?_
  · intro N ρ i hi u w
    simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,not_or,not_exists] at hi
    simp only [termFresh _ _ hi.1,fun j => exprFresh N (x j) ρ (hi.2 j) u]
  intro z
  exact (repAll (P := fun i N ρ => (z i).realize ρ = (x i).val (meaning N) ρ)
    fun i => ih i (z i)).and (hf z y)

theorem exprRep (a : Expr) : ExprRep a := by
  induction a with
  | var i => exact fun y => ⟨_,.bounded (.equal y (v i)),fun _ _ => Iff.rfl⟩
  | op o x ih =>
    exact applyExpr x ih (fun _ z => Structure.funMap (L := lang []) o z)
      fun z y => ⟨_,.bounded (.equal y (.func o z)),fun _ _ => Iff.rfl⟩
  | call s x ih =>
    exact applyExpr x ih (fun N => meaning N s) fun z y =>
      (builds s z y).iff fun N ρ => relMeaning N s _ _

theorem eqRep (a b : Expr) :
    Rep fun N ρ => a.val (meaning N) ρ = b.val (meaning N) ρ := by
  suffices Rep fun N ρ => ∃ z, z = a.val (meaning N) ρ ∧ z = b.val (meaning N) ρ from
    this.iff fun _ _ => by simp
  refine bindEx (a.fv ∪ b.fv) ?_ (fun t => (exprRep a t).and (exprRep b t))
  intro N ρ i hi u w
  simp only [Finset.mem_union,not_or] at hi
  simp only [exprFresh N a ρ hi.1 u,exprFresh N b ρ hi.2 u]

theorem translate (a : Extended) : ∃ b : F, b.fv ⊆ a.fv ∧
    ∀ (N : Model) (ρ : Nat → N), sat ρ b ↔ a.holds (meaning N) ρ := by
  induction a with
  | eq s t =>
    obtain ⟨b,_,e⟩ := eqRep s t
    have d : Depends (fun N ρ => s.val (meaning N) ρ = t.val (meaning N) ρ) (s.fv ∪ t.fv) := by
      intro N ρ i hi u
      simp only [Finset.mem_union,not_or] at hi
      simp only [exprFresh N s ρ hi.1 u,exprFresh N t ρ hi.2 u]
    obtain ⟨l,hl,k⟩ := trimmed d b e
    exact ⟨_,hl,k⟩
  | neg a ih =>
    obtain ⟨b,h,e⟩ := ih
    refine ⟨b.neg,?_,fun N ρ => by rw [negn,e N,Extended.holds]⟩
    simpa [Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv,Extended.fv] using h
  | imp a b ia ib =>
    obtain ⟨c,h,e⟩ := ia
    obtain ⟨d,k,f⟩ := ib
    exact ⟨c.imp d,Finset.union_subset_union h k,fun N ρ => by
      rw [impn,e N,f N,Extended.holds]⟩
  | all i a ih =>
    obtain ⟨b,h,e⟩ := ih
    exact ⟨.all i b,Finset.erase_subset_erase i h,fun N ρ => by
      simp only [alln,e N,Extended.holds]⟩

theorem interpretUnique {M : Type} [(lang []).Structure M] [Nonempty M]
    {G : Family} {I J : Interpretation M} (h : Interprets G I) (k : Interprets G J) :
    @I = @J := by
  funext n s x
  exact (k s x _).mp ((h s x _).mpr rfl)

theorem eliminates {G : Family} (c : Correct G) : Eliminates G := by
  constructor
  · intro M st ne pa
    let N : Model := ⟨M,st,ne,⟨pa⟩⟩
    exact ⟨meaning N,meaningCorrect c N⟩
  intro a
  obtain ⟨b,h,e⟩ := translate a
  refine ⟨b,h,?_,?_⟩
  · intro i
    have ar : IsArithmetic b := by
      clear h e
      induction b with
      | atom r _ => exact Fin.elim0 r.val
      | _ => simp [IsArithmetic, *]
    apply (Hilbert.complete _ _).mpr
    intro M st ne pa
    exact pa _ (.inr ⟨i,b,.inr ar,rfl⟩)
  · intro M st ne pa I hi ρ
    let N : Model := ⟨M,st,ne,⟨pa⟩⟩
    have eq := interpretUnique hi (meaningCorrect c N)
    subst I
    exact (e N ρ).symm

theorem representation : Expected.representation := by
  obtain ⟨G,c,h⟩ := familyExists
  exact ⟨G,fun s => ⟨(h s).1,(h s).2,standardCorrect c s,functional c s⟩,
    equations c,eliminates c⟩

end PC2D1.FND04.Graph
