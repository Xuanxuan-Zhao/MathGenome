import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C02_05

/-!
FND04-C02-05. The auxiliary substitutions `ts` and `ms` act on both free names
and bound indices. They let us open a pointer tree independently of the
binder name used to derive its typing. The equations `substT` and `substM`
specialize this operation to the free substitutions of the calculus.
-/
namespace PC2D1.FND04.Poly.C02_05
universe u
variable {O : Type u} {n m k l i j : Nat}
open Name

theorem lift_shift (f : Name n → Name k) (x : Name n) :
    lift f x.shift = (f x).shift := by cases x <;> simp [lift, shift]

theorem lift_comp (f : Name n → Name k) (g : Name k → Name i) :
    lift g ∘ lift f = lift (g ∘ f) := by
  funext x
  cases x with
  | free => exact lift_shift g _
  | bound a => cases a using Fin.cases <;> simp [lift]; exact lift_shift g (f (.bound _))

theorem lift_id : lift (@id (Name n)) = id := by
  funext x
  cases x with
  | free => rfl
  | bound a => cases a using Fin.cases <;> simp [lift, shift]

@[simp] theorem tr_id (A : TypeTree O n) : A.rename id = A := by
  induction A <;> simp [TypeTree.rename, lift_id, *]

@[simp] theorem mr_id (M : TermTree O n m) : M.rename id id = M := by
  induction M <;> simp [TermTree.rename, lift_id, *]

theorem tr_comp (A : TypeTree O n) (f : Name n → Name k) (g : Name k → Name i) :
    (A.rename f).rename g = A.rename (g ∘ f) := by
  induction A generalizing k i <;> simp [TypeTree.rename, lift_comp, *]

theorem mr_comp (M : TermTree O n m) (f : Name n → Name k) (g : Name m → Name l)
    (a : Name k → Name i) (b : Name l → Name j) :
    (M.rename f g).rename a b = M.rename (a ∘ f) (b ∘ g) := by
  induction M generalizing k l i j <;> simp [TermTree.rename, tr_comp, lift_comp, *]

abbrev T (O : Type u) (n k : Nat) := Name n → TypeTree O k
abbrev S (O : Type u) (m k l : Nat) := Name m → TermTree O k l

def tl (θ : T O n k) : T O (n+1) (k+1)
  | .free x => (θ (.free x)).rename shift
  | .bound a => Fin.cases (.var (.bound 0)) (fun b => (θ (.bound b)).rename shift) a

def sl (σ : S O m k l) : S O (m+1) k (l+1)
  | .free x => (σ (.free x)).rename id shift
  | .bound a => Fin.cases (.var (.bound 0)) (fun b => (σ (.bound b)).rename id shift) a

def up (σ : S O m k l) : S O m (k+1) l := fun x => (σ x).rename shift id

def ts {n k : Nat} (θ : T O n k) : TypeTree O n → TypeTree O k
  | .atom o => .atom o
  | .var x => θ x
  | .arr A B => .arr (ts θ A) (ts θ B)
  | .all A => .all (ts (tl θ) A)

def ms {n m k l : Nat} (θ : T O n k) (σ : S O m k l) : TermTree O n m → TermTree O k l
  | .var x => σ x
  | .lam A M => .lam (ts θ A) (ms θ (sl σ) M)
  | .app M N => .app (ms θ σ M) (ms θ σ N)
  | .tabs M => .tabs (ms (tl θ) (up σ) M)
  | .tapp M A => .tapp (ms θ σ M) (ts θ A)

@[simp] theorem tl_shift (θ : T O n k) (x : Name n) :
    tl θ x.shift = (θ x).rename shift := by cases x <;> simp [tl,shift]
@[simp] theorem sl_shift (σ : S O m k l) (x : Name m) :
    sl σ x.shift = (σ x).rename id shift := by cases x <;> simp [sl,shift]

theorem tl_pre (f : Name n → Name k) (θ : T O k i) :
    tl θ ∘ lift f = tl (θ ∘ f) := by
  funext x
  cases x with
  | free => exact tl_shift θ _
  | bound a => cases a using Fin.cases <;> simp [lift,tl]; exact tl_shift θ (f (.bound _))

theorem sl_pre (f : Name m → Name l) (σ : S O l i j) :
    sl σ ∘ lift f = sl (σ ∘ f) := by
  funext x
  cases x with
  | free => exact sl_shift σ _
  | bound a => cases a using Fin.cases <;> simp [lift,sl]; exact sl_shift σ (f (.bound _))

theorem preT (A : TypeTree O n) (f : Name n → Name k) (θ : T O k i) :
    ts θ (A.rename f) = ts (θ ∘ f) A := by
  induction A generalizing k i <;> simp [TypeTree.rename, ts, tl_pre, *]

theorem preM (M : TermTree O n m) (f : Name n → Name k) (g : Name m → Name l)
    (θ : T O k i) (σ : S O l i j) :
    ms θ σ (M.rename f g) = ms (θ ∘ f) (σ ∘ g) M := by
  induction M generalizing k l i j <;> simp [TermTree.rename, ms, preT, tl_pre, sl_pre, *]
  rfl

theorem shift_comp (f : Name n → Name k) : lift f ∘ shift = shift ∘ f :=
  funext (lift_shift f)

theorem tl_post (θ : T O n k) (f : Name k → Name i) :
    (fun x => (tl θ x).rename (lift f)) = tl (fun x => (θ x).rename f) := by
  funext x
  cases x with
  | free => simp [tl,tr_comp,shift_comp]
  | bound a => cases a using Fin.cases <;> simp [tl,tr_comp,shift_comp,TypeTree.rename,lift]

theorem sl_post (σ : S O m k l) (f : Name k → Name i) (g : Name l → Name j) :
    (fun x => (sl σ x).rename f (lift g)) = sl (fun x => (σ x).rename f g) := by
  funext x
  cases x with
  | free => simp [sl,mr_comp,shift_comp]
  | bound a => cases a using Fin.cases <;> simp [sl,mr_comp,shift_comp,TermTree.rename,lift]

theorem up_post (σ : S O m k l) (f : Name k → Name i) (g : Name l → Name j) :
    (fun x => (up σ x).rename (lift f) g) = up (fun x => (σ x).rename f g) := by
  funext x
  simp [up,mr_comp,shift_comp]

theorem postT (A : TypeTree O n) (θ : T O n k) (f : Name k → Name i) :
    (ts θ A).rename f = ts (fun x => (θ x).rename f) A := by
  induction A generalizing k i <;> simp [TypeTree.rename,ts,tl_post, *]

theorem postM (M : TermTree O n m) (θ : T O n k) (σ : S O m k l)
    (f : Name k → Name i) (g : Name l → Name j) :
    (ms θ σ M).rename f g = ms (fun x => (θ x).rename f) (fun x => (σ x).rename f g) M := by
  induction M generalizing k l i j <;> simp [TermTree.rename,ms,postT,tl_post,sl_post,up_post, *]

theorem tl_var : tl (O:=O) (n:=n) (k:=n) TypeTree.var = TypeTree.var := by
  funext x
  cases x with
  | free => rfl
  | bound a => cases a using Fin.cases <;> simp [tl,TypeTree.rename,shift]

theorem sl_var : sl (O:=O) (m:=m) (l:=m) (k:=k) TermTree.var = TermTree.var := by
  funext x
  cases x with
  | free => rfl
  | bound a => cases a using Fin.cases <;> simp [sl,TermTree.rename,shift]

@[simp] theorem ts_id (A : TypeTree O n) : ts TypeTree.var A = A := by
  induction A <;> simp [ts,tl_var, *]

@[simp] theorem ms_id (M : TermTree O n m) : ms TypeTree.var TermTree.var M = M := by
  have h {a b : Nat} : up (O:=O) (m:=a) (l:=a) (k:=b) TermTree.var = TermTree.var := by
    funext x; rfl
  induction M <;> simp [ms,tl_var,sl_var, *]

theorem tl_comp (θ : T O n k) (a : T O k i) :
    (fun x => ts (tl a) (tl θ x)) = tl (fun x => ts a (θ x)) := by
  have e : tl a ∘ shift = fun x => (a x).rename shift := funext (tl_shift a)
  funext x
  cases x with
  | free => simp [tl,preT,postT,e]
  | bound r => cases r using Fin.cases <;> simp [tl,preT,postT,e,ts]

theorem sl_comp (σ : S O m k l) (a : T O k i) (b : S O l i j) :
    (fun x => ms a (sl b) (sl σ x)) = sl (fun x => ms a b (σ x)) := by
  have e : sl b ∘ shift = fun x => (b x).rename id shift := funext (sl_shift b)
  funext x
  cases x with
  | free => simp [sl,preM,postM,e]
  | bound r => cases r using Fin.cases <;> simp [sl,preM,postM,e,ms]

theorem up_comp (σ : S O m k l) (a : T O k i) (b : S O l i j) :
    (fun x => ms (tl a) (up b) (up σ x)) = up (fun x => ms a b (σ x)) := by
  have e : tl a ∘ shift = fun x => (a x).rename shift := funext (tl_shift a)
  funext x
  simp [up,preM,postM,e]
  rfl

theorem compT (A : TypeTree O n) (θ : T O n k) (a : T O k i) :
    ts a (ts θ A) = ts (fun x => ts a (θ x)) A := by
  induction A generalizing k i <;> simp [ts,tl_comp, *]

theorem compM (M : TermTree O n m) (θ : T O n k) (σ : S O m k l) (a : T O k i) (b : S O l i j) :
    ms a b (ms θ σ M) = ms (fun x => ts a (θ x)) (fun x => ms a b (σ x)) M := by
  induction M generalizing k l i j <;> simp [ms,compT,tl_comp,sl_comp,up_comp, *]

def ft (θ : Nat → Ty O) : T O n n
  | .free x => (θ x).rename embed
  | .bound a => .var (.bound a)
def fm (σ : Nat → Tm O) : S O m n m
  | .free x => (σ x).rename embed embed
  | .bound a => .var (.bound a)

theorem emb (f : Name 0 → Name n) (h : ∀ x, f (.free x) = .free x) : f = embed := by
  funext x; cases x with
  | free x => exact h x
  | bound a => exact Fin.elim0 a

theorem tl_ft (θ : Nat → Ty O) : tl (n:=n) (ft θ) = ft θ := by
  funext x
  cases x with
  | free => simp [tl,ft,tr_comp,emb (shift ∘ embed) (fun _ => rfl)]
  | bound a => cases a using Fin.cases <;> simp [tl,ft,TypeTree.rename,shift]

theorem sl_fm (σ : Nat → Tm O) : sl (m:=m) (k:=n) (fm σ) = fm σ := by
  funext x
  cases x with
  | free => simp [sl,fm,mr_comp,emb (shift ∘ embed) (fun _ => rfl)]
  | bound a => cases a using Fin.cases <;> simp [sl,fm,TermTree.rename,shift]

theorem up_fm (σ : Nat → Tm O) : up (m:=m) (k:=n) (fm σ) = fm σ := by
  funext x
  cases x <;> simp [up,fm,mr_comp,emb (shift ∘ embed) (fun _ => rfl),TermTree.rename]

theorem substT (A : TypeTree O n) (θ : Nat → Ty O) : A.subst θ = ts (ft θ) A := by
  induction A with
  | var x => cases x <;> rfl
  | _ => simp [TypeTree.subst,ts,tl_ft, *]

theorem substM (M : TermTree O n m) (θ : Nat → Ty O) (σ : Nat → Tm O) :
    M.subst θ σ = ms (ft θ) (fm σ) M := by
  induction M with
  | var x => cases x <;> rfl
  | _ => simp [TermTree.subst,ms,substT,tl_ft,sl_fm,up_fm, *]

variable {s : Fragment} {D E : Delta} {G H : Gamma O} {A B : Ty O} {M N : Tm O}

def ext {α : Type u} (f : Nat → α) : Name 0 → α
  | .free x => f x
  | .bound a => Fin.elim0 a

theorem name_ext {α : Type u} {f g : Name 0 → α} (h : ∀ x, f (.free x) = g (.free x)) :
    f = g := by
  funext x; cases x with
  | free x => exact h x
  | bound a => exact Fin.elim0 a

@[simp] theorem ft0 (θ : Nat → Ty O) : ft (n:=0) θ = ext θ := by
  apply name_ext; intro x; simp [ft,ext,← emb id (n:=0) (fun _ => rfl)]
@[simp] theorem fm0 (σ : Nat → Tm O) : fm (m:=0) (n:=0) σ = ext σ := by
  apply name_ext; intro x; simp [fm,ext,← emb id (n:=0) (fun _ => rfl)]

abbrev tv (x : Nat) : Ty O := .var (.free x)
abbrev mv (x : Nat) : Tm O := .var (.free x)
@[simp] theorem et : ext (tv (O:=O)) = TypeTree.var := name_ext (fun _ => rfl)
@[simp] theorem em : ext (mv (O:=O)) = TermTree.var := name_ext (fun _ => rfl)

def put {α : Type u} (f : Nat → α) (x : Nat) (v : α) (y : Nat) := if y = x then v else f y

def Supported (M : Tm O) (D L : List Nat) : Prop :=
  ∀ {k l} {θ a : T O 0 k} {σ b : S O 0 k l},
  (∀ x ∈ D, θ (.free x) = a (.free x)) →
  (∀ x ∈ L, σ (.free x) = b (.free x)) → ms θ σ M = ms a b M

private theorem congrArg2 {α β γ : Type u} (f : α → β → γ) {x y : α} {z w : β} (p : x = y) (q : z = w) : f x z = f y w := by cases p; cases q; rfl

theorem typeCongr {A : TypeTree O n} (h : A.Formed s D)
    {θ a : T O n k} (hf : ∀ x ∈ D, θ (.free x) = a (.free x))
    (hb : ∀ i, θ (.bound i) = a (.bound i)) : ts θ A = ts a A := by
  induction A generalizing k with
  | atom => rfl
  | var x => cases x with
    | free x => exact hf x h
    | bound i => exact hb i
  | arr _ _ p q => exact congrArg2 TypeTree.arr (p h.1 hf hb) (q h.2 hf hb)
  | all _ p =>
    simp only [ts]
    apply congrArg TypeTree.all
    apply p h.2
    · intro x hx; simp [tl,hf x hx]
    · intro a; cases a using Fin.cases <;> simp [tl,hb]

theorem tc (h : A.Formed s D) {θ a : T O 0 k}
    (hf : ∀ x ∈ D, θ (.free x) = a (.free x)) : ts θ A = ts a A :=
  typeCongr h hf (fun i => Fin.elim0 i)

theorem formedRename {A : TypeTree O n} (h : A.Formed s D) {f : Name n → Name k}
    (hf : ∀ x ∈ D, ∃ y ∈ E, f (.free x) = .free y)
    (hb : ∀ i, ∃ j, f (.bound i) = .bound j) : (A.rename f).Formed s E := by
  induction A generalizing k with
  | atom => trivial
  | var x => cases x with
    | free x => obtain ⟨y,hy,e⟩ := hf x h; simp [TypeTree.rename,e,TypeTree.Formed,hy]
    | bound i => obtain ⟨j,e⟩ := hb i; simp [TypeTree.rename,e,TypeTree.Formed]
  | arr _ _ p q => exact ⟨p h.1 hf hb,q h.2 hf hb⟩
  | all _ p =>
    refine ⟨h.1,p h.2 ?_ ?_⟩
    · intro x hx; obtain ⟨y,hy,e⟩ := hf x hx; exact ⟨y,hy,by simp [lift,e,shift]⟩
    · intro i; cases i using Fin.cases with
      | zero => exact ⟨0,rfl⟩
      | succ i => obtain ⟨j,e⟩ := hb i; exact ⟨j.succ,by simp [lift,e,shift]⟩

theorem weakenT {A : TypeTree O n} (h : A.Formed s D) (inc : ∀ x ∈ D, x ∈ E) :
    A.Formed s E := by
  rw [← tr_id A]
  exact formedRename h (fun x hx => ⟨x,inc x hx,rfl⟩) (fun i => ⟨i,rfl⟩)

theorem formedSub {A : TypeTree O n} (h : A.Formed s D) (θ : Nat → Ty O)
    (hf : ∀ x ∈ D, (θ x).Formed s E) : (A.subst θ).Formed s E := by
  induction A with
  | atom => trivial
  | var x => cases x with
    | free x => exact formedRename (hf x h) (fun y hy => ⟨y,hy,rfl⟩) (fun i => Fin.elim0 i)
    | bound => trivial
  | arr _ _ p q => exact ⟨p h.1,q h.2⟩
  | all _ p => exact ⟨h.1,p h.2⟩

theorem context (h : HasType s D G M A) : Context s D G := by
  induction h <;> assumption

theorem supported (h : HasType s D G M A) : Supported M D (G.map Prod.fst) := by
  induction h with
  | lookup c p => intro k l θ a σ b hf hg; exact hg _ (List.mem_map_of_mem p)
  | @lam D G x A M B c fresh ha h ih =>
    intro k l θ a σ b hf hg
    simp only [Tm.abs,ms,preM,Function.comp_id]
    refine congrArg2 TermTree.lam (tc ha hf) (ih hf ?_)
    intro y hy
    by_cases e : y = x
    · simp [close,e,sl]
    · simp [close,e,sl,hg y (by simpa [e] using hy)]
  | app _ _ p q => intro k l θ a σ b hf hg; exact congrArg2 TermTree.app (p hf hg) (q hf hg)
  | @tabs D G X M A _ _ _ _ ih =>
    intro k l θ a σ b hf hg
    simp only [Tm.typeAbs,ms,preM,Function.comp_id]
    refine congrArg TermTree.tabs (ih ?_ ?_)
    · intro y hy
      by_cases e : y = X
      · simp [close,e,tl]
      · simp [close,e,tl,hf y (by simpa [e] using hy)]
    · intro y hy; simp [up,hg y hy]
  | tapp _ _ _ hb ih =>
    intro k l θ a σ b hf hg
    exact congrArg2 TermTree.tapp (ih hf hg) (tc hb hf)

theorem back {A : TypeTree O n} {f : Name n → Name k} (h : (A.rename f).Formed s D)
    (p : ∀ x, (TypeTree.var (O:=O) (f (.free x))).Formed s D → x ∈ E) :
    A.Formed s E := by
  induction A generalizing k with
  | atom => trivial
  | var x => cases x with
    | free x => exact p x h
    | bound => trivial
  | arr _ _ a b => exact ⟨a h.1 p,b h.2 p⟩
  | all _ a =>
    refine ⟨h.1,a h.2 ?_⟩
    intro x hx
    apply p
    simp only [lift] at hx
    cases e : f (.free x) <;> rw [e] at hx <;> exact hx

theorem unall {X : Nat} (h : (Ty.forallTy X A).Formed s D) : A.Formed s (X::D) := by
  apply back (f:=close X) (D:=D) h.2
  intro x hx
  by_cases e : x = X
  · simp [e]
  · simp [close,e,TypeTree.Formed] at hx; exact List.mem_cons_of_mem _ hx

theorem formed (h : HasType s D G M A) : A.Formed s D := by
  induction h with
  | lookup c p => exact c.2.2 _ p
  | lam _ _ ha _ ih => exact ⟨ha,ih⟩
  | app _ _ ih _ => exact ih.2
  | @tabs D G X M A e _ _ _ ih =>
    refine ⟨e,?_⟩
    -- Closing can also turn a free variable into a bound one.
    change (A.rename (close X)).Formed s D
    have aux {n k} {B : TypeTree O n} {f : Name n → Name k} (hb : B.Formed s (X::D))
        (p : ∀ x ∈ X::D, (TypeTree.var (O:=O) (f (.free x))).Formed s D)
        (q : ∀ i, (TypeTree.var (O:=O) (f (.bound i))).Formed s D) :
        (B.rename f).Formed s D := by
      induction B generalizing k with
      | atom => trivial
      | var x => cases x with
        | free x => exact p x hb
        | bound i => exact q i
      | arr _ _ a b => exact ⟨a hb.1 p q,b hb.2 p q⟩
      | all _ a =>
        refine ⟨hb.1,a hb.2 ?_ ?_⟩
        · intro x hx; exact formedRename (p x hx) (f:=shift) (fun y hy => ⟨y,hy,rfl⟩) (fun i => ⟨i.succ,rfl⟩)
        · intro i; cases i using Fin.cases with
          | zero => trivial
          | succ i =>
            simp only [lift, Fin.cases_succ]
            exact formedRename (q i) (f:=shift) (fun y hy => ⟨y,hy,rfl⟩) (fun i => ⟨i.succ,rfl⟩)
    apply aux ih _ (fun i => Fin.elim0 i)
    intro x hx; by_cases e : x = X <;> simp_all [close,TypeTree.Formed]
  | @tapp D G X M A B _ _ _ hb ih =>
    apply formedSub (unall ih)
    intro x hx; by_cases e : x = X <;> simp_all [tyOne,TypeTree.Formed]

theorem fresh (L : List Nat) : ∃ x, x ∉ L := by
  refine ⟨L.sum + 1, ?_⟩
  have aux (K : List Nat) (x : Nat) (h : x ∈ K) : x ≤ K.sum := by
    induction K with
    | nil => simp at h
    | cons a K ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega
  intro h; have := aux L _ h; omega

theorem avoidT (h : A.Formed s E) {y} (hy : y ∉ E) :
    A.rename (close y) = A.rename shift := by
  conv => lhs; arg 2; rw [← ts_id A]
  conv => rhs; arg 2; rw [← ts_id A]
  rw [postT,postT]
  apply tc h
  intro z hz
  have ne : z ≠ y := fun e => hy (e ▸ hz)
  simp [TypeTree.rename,close,shift,ne]

theorem avoidM (h : Supported M D E) {y} (hy : y ∉ E) :
    M.rename id (close y) = M.rename id shift := by
  conv => lhs; arg 3; rw [← ms_id M]
  conv => rhs; arg 3; rw [← ms_id M]
  rw [postM,postM]
  apply h (fun _ _ => rfl)
  intro z hz
  have ne : z ≠ y := fun e => hy (e ▸ hz)
  simp [TermTree.rename,close,shift,ne]

theorem avoidX (h : Supported M D E) {y} (hy : y ∉ D) :
    M.rename (close y) id = M.rename shift id := by
  conv => lhs; arg 3; rw [← ms_id M]
  conv => rhs; arg 3; rw [← ms_id M]
  rw [postM,postM]
  refine h ?_ (fun _ _ => rfl)
  intro z hz
  have ne : z ≠ y := fun e => hy (e ▸ hz)
  simp [TypeTree.rename,close,shift,ne]

variable {θ : Nat → Ty O} {σ : Nat → Tm O} {x y : Nat}

theorem absSub (h : Supported M D (x::E))
    (p : ∀ z ∈ E, (σ z).rename id (close y) = (σ z).rename id shift) :
    (Tm.abs x A M).subst θ σ = Tm.abs y (A.subst θ) (M.subst θ (put σ x (mv y))) := by
  rw [Tm.abs,TermTree.subst,Tm.abs]
  simp only [substM,ft0,fm0,preM,postM,Function.comp_id,tr_id]
  apply congrArg (TermTree.lam _)
  apply h (fun _ _ => rfl)
  intro z hz
  by_cases e : z = x
  · simp [close,e,put,ext,mv,TermTree.rename,fm]
  · have hz' : z ∈ E := by simpa [e] using hz
    simp [close,e,put,ext,fm,p z hz',emb shift (n:=1) (fun _ => rfl),
      ← emb id (n:=0) (fun _ => rfl)]

theorem tabsSub (h : Supported M (x::D) E)
    (p : ∀ z ∈ D, (θ z).rename (close y) = (θ z).rename shift)
    (q : ∀ z ∈ E, (σ z).rename (close y) id = (σ z).rename shift id) :
    (Tm.typeAbs x M).subst θ σ = Tm.typeAbs y (M.subst (put θ x (tv y)) σ) := by
  rw [Tm.typeAbs,TermTree.subst,Tm.typeAbs]
  simp only [substM,ft0,fm0,preM,postM,Function.comp_id]
  apply congrArg TermTree.tabs
  apply h
  · intro z hz
    by_cases e : z = x
    · simp [close,e,put,ext,tv,TypeTree.rename,ft]
    · have hz' : z ∈ D := by simpa [e] using hz
      simp [close,e,put,ext,ft,p z hz',emb shift (n:=1) (fun _ => rfl)]
  · intro z hz
    simp [ext,fm,q z hz,emb shift (n:=1) (fun _ => rfl),← emb id (n:=0) (fun _ => rfl)]

theorem allSub (h : A.Formed s (x::D))
    (p : ∀ z ∈ D, (θ z).rename (close y) = (θ z).rename shift) :
    (Ty.forallTy x A).subst θ = Ty.forallTy y (A.subst (put θ x (tv y))) := by
  rw [Ty.forallTy,TypeTree.subst,Ty.forallTy]
  simp only [substT,ft0,preT,postT]
  apply congrArg TypeTree.all
  apply tc h
  intro z hz
  by_cases e : z = x
  · simp [close,e,put,ext,tv,TypeTree.rename,ft]
  · have hz' : z ∈ D := by simpa [e] using hz
    simp [close,e,put,ext,ft,p z hz',emb shift (n:=1) (fun _ => rfl)]

def ot (B : Ty O) : T O 1 0
  | .free z => tv z
  | .bound _ => B
def om (N : Tm O) : S O 1 0 0
  | .free z => mv z
  | .bound _ => N

theorem ot_close (B : Ty O) (x : Nat) : ot B ∘ close x = ext (tyOne x B) := by
  apply name_ext; intro z; by_cases e : z = x <;> simp [e,ot,close,ext,tyOne,tv]
theorem om_close (N : Tm O) (x : Nat) : om N ∘ close x = ext (tmOne x N) := by
  apply name_ext; intro z; by_cases e : z = x <;> simp [e,om,close,ext,tmOne,mv]

theorem plugT (x : Nat) (A B : Ty O) :
    ts (ot B) (A.rename (close x)) = A.subst (tyOne x B) := by
  simp [preT,ot_close,substT]

theorem plugM (x : Nat) (M N : Tm O) :
    ms TypeTree.var (om N) (M.rename id (close x)) = M.subst tv (tmOne x N) := by
  simp [preM,om_close,substM]
theorem plugX (x : Nat) (M : Tm O) (B : Ty O) :
    ms (ot B) TermTree.var (M.rename (close x) id) = M.subst (tyOne x B) mv := by
  simp [preM,ot_close,substM]

theorem fuseT (x : Nat) (A B : Ty O) (θ : Nat → Ty O) :
    ts (ot (B.subst θ)) ((A.rename (close x)).subst θ) =
      (A.subst (tyOne x B)).subst θ := by
  simp only [substT,ft0,preT,compT]
  apply congrArg (fun f => ts f A)
  apply name_ext
  intro z
  have e1 : ot (ts (ext θ) B) ∘ embed = TypeTree.var := name_ext (fun _ => rfl)
  by_cases e : z = x <;> simp [close,e,ft,ext,tyOne,preT,e1,ts]
  rfl

/-- A replacement usable in every well-formed extension. Variables have
this property by lookup, so stable substitution first gives weakening.
Weakening then supplies stability for arbitrary typed replacements. -/
def Stable (s : Fragment) (D : Delta) (G : Gamma O) (M : Tm O) (A : Ty O) :=
  ∀ {E H}, Context s E H → (∀ x ∈ D, x ∈ E) → (∀ p ∈ G, p ∈ H) → HasType s E H M A

theorem here (h : Stable s D G M A) (c : Context s D G) : HasType s D G M A :=
  h c (fun _ p => p) (fun _ p => p)

theorem stableMono (h : Stable s D G M A)
    (d : ∀ x ∈ D, x ∈ E) (g : ∀ p ∈ G, p ∈ H) : Stable s E H M A :=
  fun c i j => h c (fun x hx => i x (d x hx)) (fun p hp => j p (g p hp))

theorem mapped {L : Gamma O} (p : x ∈ L.map Prod.fst) : ∃ A, (x,A) ∈ L := by
  obtain ⟨⟨z,A⟩,h,rfl⟩ := List.mem_map.mp p
  exact ⟨A,h⟩

theorem stableSub (h : HasType s D G M A) (θ : Nat → Ty O) (σ : Nat → Tm O)
    (c : Context s E H) (p : ∀ x ∈ D, (θ x).Formed s E)
    (q : ∀ x B, (x,B) ∈ G → Stable s E H (σ x) (B.subst θ)) :
    HasType s E H (M.subst θ σ) (A.subst θ) := by
  induction h generalizing θ σ E H with
  | lookup _ hx =>
    rw [substM,fm0,ms]
    exact here (q _ _ hx) c
  | @lam D G x A M B _ hx ha h ih =>
    obtain ⟨y,hy⟩ := fresh (H.map Prod.fst)
    have ht := formedSub ha θ p
    have cc : Context s E ((y,A.subst θ)::H) := by
      refine ⟨c.1,List.nodup_cons.mpr ⟨hy,c.2.1⟩,?_⟩
      intro a hh
      rcases List.mem_cons.mp hh with rfl | hh
      · exact ht
      · exact c.2.2 _ hh
    rw [absSub (y:=y) (supported h) (by
      intro z hz
      obtain ⟨C,hz⟩ := mapped (L:=G) hz
      exact avoidM (supported (here (q _ _ hz) c)) hy), TypeTree.subst]
    apply HasType.lam c hy ht
    apply ih _ _ cc p
    intro z C hz
    rcases List.mem_cons.mp hz with e | hz
    · cases e
      simp only [put,↓reduceIte]
      exact fun c' _ g => .lookup c' (g _ (by simp))
    · have ne : z ≠ x := fun e => hx (e ▸ List.mem_map_of_mem (f:=Prod.fst) hz)
      simp only [put,ne,↓reduceIte]
      intro E1 H1 c1 i1 j1; exact stableMono (H:=(y,A.subst θ)::H) (q _ _ hz) (fun _ a => a) (fun _ a => List.mem_cons_of_mem _ a) c1 i1 j1
  | app _ _ ih jh =>
    exact .app (ih θ σ c p q) (jh θ σ c p q)
  | @tabs D G X M A e cg hx h ih =>
    obtain ⟨Y,hy⟩ := fresh E
    have cc : Context s (Y::E) H :=
      ⟨List.nodup_cons.mpr ⟨hy,c.1⟩,c.2.1,fun a ha =>
        weakenT (c.2.2 a ha) (fun _ b => List.mem_cons_of_mem _ b)⟩
    have av := fun z hz => avoidT (p z hz) hy
    rw [tabsSub (supported h) av (by
      intro z hz
      obtain ⟨C,hz⟩ := mapped (L:=G) hz
      exact avoidX (supported (here (q _ _ hz) c)) hy), allSub (formed h) av]
    apply HasType.tabs e c hy
    apply ih _ _ cc
    · intro z hz
      by_cases ne : z = X
      · simp [put,ne,tv,TypeTree.Formed]
      · simp only [put,ne,↓reduceIte]
        exact weakenT (p z (by simpa [ne] using hz)) (fun _ a => List.mem_cons_of_mem _ a)
    · intro z C hz
      have eq : C.subst (put θ X (tv Y)) = C.subst θ := by
        simp only [substT,ft0]
        apply tc (A:=C) (cg.2.2 _ hz)
        intro w hw
        have ne : w ≠ X := fun e => hx (e ▸ hw)
        simp [ext,put,ne]
      rw [eq]
      intro E1 H1 c1 i1 j1; exact stableMono (E:=Y::E) (q _ _ hz) (fun _ a => List.mem_cons_of_mem _ a) (fun _ a => a) c1 i1 j1
  | @tapp D G X M A B e hx h hb ih =>
    obtain ⟨Y,hy⟩ := fresh E
    have eq := allSub (unall (formed h)) (fun z hz => avoidT (p z hz) hy)
    have ht := ih θ σ c p q
    rw [eq] at ht
    have res := HasType.tapp e hy ht (formedSub hb θ p)
    unfold Ty.forallTy at eq
    rw [TypeTree.subst] at eq
    rw [TermTree.subst,← fuseT,TypeTree.all.inj eq,plugT]
    exact res

@[simp] theorem tid (A : Ty O) : A.subst tv = A := by simp [substT]
@[simp] theorem mid (M : Tm O) : M.subst tv mv = M := by simp [substM]

theorem weakening (h : HasType s D G M A) : Stable s D G M A := by
  intro E H c i j
  have r := stableSub h tv mv c (fun x hx => i x hx) (by
    intro x B hx
    rw [tid]
    exact fun c' _ g => .lookup c' (g _ (j _ hx)))
  simpa using r

theorem substitution : Substitution.{u} := by
  intro O s D E G H M A θ σ h c p q
  exact stableSub h θ σ c p (fun x B hx => weakening (q x B hx))

theorem fuseM (x : Nat) (M N : Tm O) (θ : Nat → Ty O) (σ : Nat → Tm O) :
    ms TypeTree.var (om (N.subst θ σ)) ((M.rename id (close x)).subst θ σ) =
      (M.subst tv (tmOne x N)).subst θ σ := by
  simp only [substM,ft0,fm0,preM,compM,et,Function.comp_id,ts_id,ts]
  apply congrArg (fun f => ms (ext θ) f M)
  apply name_ext
  intro z
  have e1 : om (ms (ext θ) (ext σ) N) ∘ embed = TermTree.var := name_ext (fun _ => rfl)
  by_cases e : z = x <;> simp [close,e,fm,ext,tmOne,preM,e1,ms,← emb id (n:=0) (fun _ => rfl)]
  rfl

theorem fuseX (x : Nat) (M : Tm O) (B : Ty O) (θ : Nat → Ty O) (σ : Nat → Tm O) :
    ms (ot (B.subst θ)) TermTree.var ((M.rename (close x) id).subst θ σ) =
      (M.subst (tyOne x B) mv).subst θ σ := by
  simp only [substM,substT,ft0,fm0,preM,compM,em,Function.comp_id,ms]
  have e1 : ot (ts (ext θ) B) ∘ embed = TypeTree.var := name_ext (fun _ => rfl)
  apply congrArg2 (fun a b => ms a b M)
  · apply name_ext
    intro z
    by_cases e : z = x <;> simp [close,e,ft,ext,tyOne,preT,e1,ts]
    rfl
  · apply name_ext
    intro z
    simp [fm,ext,preM,e1,← emb id (n:=0) (fun _ => rfl)]

-- Finite support at arbitrary depths, keeping bound leaves fixed.
def Covers (D L : List Nat) (M : TermTree O n m) : Prop :=
  ∀ {k l} {θ a : T O n k} {σ b : S O m k l},
  (∀ x ∈ D, θ (.free x) = a (.free x)) → (∀ i, θ (.bound i) = a (.bound i)) →
  (∀ x ∈ L, σ (.free x) = b (.free x)) → (∀ i, σ (.bound i) = b (.bound i)) →
  ms θ σ M = ms a b M

theorem finiteT (A : TypeTree O n) : ∃ D, A.Formed .poly D := by
  induction A with
  | atom => exact ⟨[],trivial⟩
  | var x => cases x with
    | free x => exact ⟨[x],by simp [TypeTree.Formed]⟩
    | bound => exact ⟨[],trivial⟩
  | arr _ _ p q =>
    obtain ⟨D,p⟩ := p
    obtain ⟨E,q⟩ := q
    exact ⟨D++E,weakenT p (fun _ h => List.mem_append_left _ h),
      weakenT q (fun _ h => List.mem_append_right _ h)⟩
  | all _ p => obtain ⟨D,p⟩ := p; exact ⟨D,rfl,p⟩

theorem finiteM (M : TermTree O n m) : ∃ D L, Covers D L M := by
  induction M with
  | var x => cases x with
    | free x => exact ⟨[],[x],by intro k l θ a σ b p r q t; exact q x (by simp)⟩
    | bound i => exact ⟨[],[],by intro k l θ a σ b p r q t; exact t i⟩
  | lam A _ h =>
    obtain ⟨D,L,h⟩ := h
    obtain ⟨E,e⟩ := finiteT A
    refine ⟨E++D,L,?_⟩
    intro k l θ a σ b p r q t
    refine congrArg2 TermTree.lam (typeCongr e (fun x hx => p x (List.mem_append_left _ hx)) r)
      (h (fun x hx => p x (List.mem_append_right _ hx)) r ?_ ?_)
    · intro x hx; simp [sl,q x hx]
    · intro i; cases i using Fin.cases <;> simp [sl,t]
  | app _ _ h g =>
    obtain ⟨D,L,h⟩ := h
    obtain ⟨E,K,g⟩ := g
    refine ⟨D++E,L++K,?_⟩
    intro k l θ a σ b p r q t
    exact congrArg2 TermTree.app
      (h (fun x hx => p x (List.mem_append_left _ hx)) r (fun x hx => q x (List.mem_append_left _ hx)) t)
      (g (fun x hx => p x (List.mem_append_right _ hx)) r (fun x hx => q x (List.mem_append_right _ hx)) t)
  | tabs _ h =>
    obtain ⟨D,L,h⟩ := h
    refine ⟨D,L,?_⟩
    intro k l θ a σ b p r q t
    refine congrArg TermTree.tabs (h ?_ ?_ ?_ ?_)
    · intro x hx; simp [tl,p x hx]
    · intro i; cases i using Fin.cases <;> simp [tl,r]
    · intro x hx; simp [up,q x hx]
    · intro i; simp [up,t]
  | tapp _ A h =>
    obtain ⟨D,L,h⟩ := h
    obtain ⟨E,e⟩ := finiteT A
    refine ⟨E++D,L,?_⟩
    intro k l θ a σ b p r q t
    exact congrArg2 TermTree.tapp (h (fun x hx => p x (List.mem_append_right _ hx)) r q t)
      (typeCongr e (fun x hx => p x (List.mem_append_left _ hx)) r)

theorem finiteSupport (M : Tm O) (x : Nat) : ∃ D L, Supported M (x::D) (x::L) := by
  obtain ⟨D,L,h⟩ := finiteM M
  refine ⟨D,L,?_⟩
  intro k l θ a σ b p q
  exact h (fun z hz => p z (List.mem_cons_of_mem _ hz)) (fun i => Fin.elim0 i)
    (fun z hz => q z (List.mem_cons_of_mem _ hz)) (fun i => Fin.elim0 i)

theorem avoidList (P : Nat → Nat → Prop) (L : List Nat)
    (h : ∀ x, ∃ K : List Nat, ∀ y, y ∉ K → P x y) :
    ∃ K : List Nat, ∀ y, y ∉ K → ∀ x ∈ L, P x y := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons x L ih =>
    obtain ⟨K,p⟩ := ih
    obtain ⟨J,q⟩ := h x
    refine ⟨J++K,?_⟩
    intro y hy z hz
    simp only [List.mem_append,not_or] at hy
    rcases List.mem_cons.mp hz with rfl | hz
    · exact q y hy.1
    · exact p y hy.2 z hz

theorem freshTerm (σ : Nat → Tm O) (L W : List Nat) :
    ∃ y, y ∉ W ∧ ∀ z ∈ L, (σ z).rename id (close y) = (σ z).rename id shift := by
  obtain ⟨K,p⟩ := avoidList (fun z y => (σ z).rename id (close y) = (σ z).rename id shift) L (by
    intro z
    obtain ⟨D,E,h⟩ := finiteSupport (σ z) 0
    exact ⟨0::E,fun _ hy => avoidM h hy⟩)
  obtain ⟨y,hy⟩ := fresh (W++K)
  simp only [List.mem_append,not_or] at hy
  exact ⟨y,hy.1,p y hy.2⟩

theorem freshType (θ : Nat → Ty O) (σ : Nat → Tm O) (D L W : List Nat) :
    ∃ y, y ∉ W ∧ (∀ z ∈ D, (θ z).rename (close y) = (θ z).rename shift) ∧
      (∀ z ∈ L, (σ z).rename (close y) id = (σ z).rename shift id) := by
  obtain ⟨K,p⟩ := avoidList (fun z y => (θ z).rename (close y) = (θ z).rename shift) D (by
    intro z
    obtain ⟨E,h⟩ := finiteT (θ z)
    exact ⟨E,fun _ hy => avoidT h hy⟩)
  obtain ⟨J,q⟩ := avoidList (fun z y => (σ z).rename (close y) id = (σ z).rename shift id) L (by
    intro z
    obtain ⟨E,F,h⟩ := finiteSupport (σ z) 0
    exact ⟨0::E,fun _ hy => avoidX h hy⟩)
  obtain ⟨y,hy⟩ := fresh (W++(K++J))
  simp only [List.mem_append,not_or] at hy
  exact ⟨y,hy.1,p y hy.2.1,q y hy.2.2⟩

theorem stepSub (h : Step M N) (θ : Nat → Ty O) (σ : Nat → Tm O) :
    Step (M.subst θ σ) (N.subst θ σ) := by
  induction h generalizing θ σ with
  | beta x A M N =>
    obtain ⟨D,L,p⟩ := finiteSupport M x
    obtain ⟨y,_,q⟩ := freshTerm σ L []
    have eq := absSub (A:=A) (θ:=θ) p q
    have body := TermTree.lam.inj eq |>.2
    change Step _ ((M.subst tv (tmOne x N)).subst θ σ)
    rw [TermTree.subst,eq,← fuseM,body,plugM]
    exact .beta _ _ _ _
  | typeBeta x M B =>
    obtain ⟨D,L,p⟩ := finiteSupport M x
    obtain ⟨y,_,q,r⟩ := freshType θ σ D (x::L) []
    have eq := tabsSub p q r
    have body := TermTree.tabs.inj eq
    change Step _ ((M.subst (tyOne x B) mv).subst θ σ)
    rw [TermTree.subst,eq,← fuseX,body,plugX]
    exact .typeBeta _ _ _
  | @lam x A M N _ ih =>
    obtain ⟨D,L,p⟩ := finiteSupport M x
    obtain ⟨E,K,q⟩ := finiteSupport N x
    obtain ⟨y,_,r⟩ := freshTerm σ (L++K) []
    rw [absSub (y:=y) p (fun z hz => r z (List.mem_append_left _ hz)),
        absSub (y:=y) q (fun z hz => r z (List.mem_append_right _ hz))]
    exact .lam _ _ (ih _ _)
  | left _ _ ih => exact .left _ (ih _ _)
  | right _ _ ih => exact .right _ (ih _ _)
  | @tabs x M N _ ih =>
    obtain ⟨D,L,p⟩ := finiteSupport M x
    obtain ⟨E,K,q⟩ := finiteSupport N x
    obtain ⟨y,_,r,t⟩ := freshType θ σ (D++E) ((x::L)++(x::K)) []
    rw [tabsSub (y:=y) p (fun z hz => r z (List.mem_append_left _ hz))
          (fun z hz => t z (List.mem_append_left _ hz)),
        tabsSub (y:=y) q (fun z hz => r z (List.mem_append_right _ hz))
          (fun z hz => t z (List.mem_append_right _ hz))]
    exact .tabs _ (ih _ _)
  | tapp _ _ ih => exact .tapp _ (ih _ _)

-- Open the actual binder in the typing derivation. The surrounding
-- context may also grow, to allow opening with a fresh variable.
theorem openLam {P : TermTree O 0 1} {C : Ty O}
    (h : HasType s D G (.lam A P) (.arr B C)) (hn : HasType s D H N B)
    (inc : ∀ p ∈ G, p ∈ H) : HasType s D H (ms TypeTree.var (om N) P) C := by
  cases h with
  | @lam _ _ x _ M _ c hx ha hm =>
    rw [plugM]
    have r := substitution tv (tmOne x N) hm (context hn) (fun _ a => a) (by
      intro z T hz
      rw [tid]
      rcases List.mem_cons.mp hz with e | hz
      · cases e; simpa [tmOne] using hn
      · have ne : z ≠ x := fun e => hx (e ▸ List.mem_map_of_mem (f:=Prod.fst) hz)
        simp only [tmOne,ne,↓reduceIte]
        exact .lookup (context hn) (inc _ hz))
    simpa using r

theorem openTabs {P : TermTree O 1 0} {Q : TypeTree O 1}
    (h : HasType s D G (.tabs P) (.all Q)) (c : Context s E G)
    (inc : ∀ z ∈ D, z ∈ E) (hb : B.Formed s E) :
    HasType s E G (ms (ot B) TermTree.var P) (ts (ot B) Q) := by
  cases h with
  | @tabs _ _ x _ _ _ cg hx hm =>
    rw [plugX,plugT]
    apply substitution _ _ hm c
    · intro z hz
      by_cases e : z = x
      · simpa [tyOne,e] using hb
      · simp [tyOne,e,TypeTree.Formed,inc z (by simpa [e] using hz)]
    · intro z T hz
      have eq : T.subst (tyOne x B) = T := by
        rw [substT,ft0]
        refine Eq.trans ?_ (ts_id T)
        apply tc (A:=T) (cg.2.2 _ hz)
        intro w hw
        have ne : w ≠ x := fun e => hx (e ▸ hw)
        simp [ext,tyOne,ne]
      rw [eq]
      exact .lookup c hz

theorem rootLam (h : HasType s D G (.app (Tm.abs x A M) N) B) :
    HasType s D G (M.subst tv (tmOne x N)) B := by
  cases h with
  | app hf hn =>
    rw [← plugM]
    exact openLam hf hn (fun _ a => a)

theorem rootTabs (h : HasType s D G (.tapp (Tm.typeAbs x M) B) A) :
    HasType s D G (M.subst (tyOne x B) mv) A := by
  cases h with
  | tapp e hx hf hb =>
    rw [← plugX,← plugT]
    exact openTabs hf (context hf) (fun _ a => a) hb

theorem underLam (hy : y ∉ G.map Prod.fst)
    (h : HasType s D G (Tm.abs y A M) B)
    (ih : ∀ C, HasType s D ((y,A)::G) M C → HasType s D ((y,A)::G) N C) :
    HasType s D G (Tm.abs y A N) B := by
  have inv {P : TermTree O 0 1} (t : HasType s D G (.lam A P) B) :
      ∃ C, B = .arr A C ∧ A.Formed s D := by
    cases t with
    | lam _ _ ha _ => exact ⟨_,rfl,ha⟩
  obtain ⟨C,rfl,ha⟩ := inv h
  have c := context h
  have cc : Context s D ((y,A)::G) := by
    refine ⟨c.1,List.nodup_cons.mpr ⟨hy,c.2.1⟩,?_⟩
    intro a hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact ha
    · exact c.2.2 _ hh
  have r := openLam h (N:=mv y) (.lookup cc (by simp)) (fun _ a => List.mem_cons_of_mem _ a)
  have eq : tmOne y (mv (O:=O) y) = mv := by
    funext z; by_cases e : z = y <;> simp [e,tmOne,mv]
  rw [plugM,eq,mid] at r
  exact .lam c hy ha (ih C r)

theorem underTabs (hy : y ∉ D)
    (h : HasType s D G (Tm.typeAbs y M) A)
    (ih : ∀ C, HasType s (y::D) G M C → HasType s (y::D) G N C) :
    HasType s D G (Tm.typeAbs y N) A := by
  have inv {P : TermTree O 1 0} (t : HasType s D G (.tabs P) A) :
      ∃ x B, A = Ty.forallTy x B ∧ s = .poly ∧ B.Formed s (x::D) := by
    cases t with
    | tabs e _ _ hm => exact ⟨_,_,rfl,e,formed hm⟩
  obtain ⟨x,B,rfl,e,hb⟩ := inv h
  have c := context h
  have cc : Context s (y::D) G :=
    ⟨List.nodup_cons.mpr ⟨hy,c.1⟩,c.2.1,fun a ha =>
      weakenT (c.2.2 a ha) (fun _ b => List.mem_cons_of_mem _ b)⟩
  have r := openTabs h cc (fun _ a => List.mem_cons_of_mem _ a)
    (B:=tv y) (by simp [TypeTree.Formed])
  have eq : tyOne y (tv (O:=O) y) = tv := by
    funext z; by_cases ey : z = y <;> simp [ey,tyOne,tv]
  rw [plugX,plugT,eq,mid] at r
  have a := allSub (θ:=tv) hb (y:=y) (fun z hz => avoidT (A:=tv (O:=O) z) (s:=s) (E:=D) hz hy)
  rw [tid] at a
  rw [a]
  exact .tabs e c hy (ih _ r)

/-- Generalizing over substitutions lets the induction hypothesis follow
a fresh binder chosen for both sides of a step and the typing context.
Only the substituted source needs a typing derivation. -/
theorem preserveSub (h : Step M N) (θ : Nat → Ty O) (σ : Nat → Tm O) :
    HasType s D G (M.subst θ σ) B → HasType s D G (N.subst θ σ) B := by
  induction h generalizing θ σ D G B with
  | beta x A M N =>
    obtain ⟨D,L,p⟩ := finiteSupport M x
    obtain ⟨y,_,q⟩ := freshTerm σ L []
    have eq := absSub (A:=A) (θ:=θ) p q
    have body := TermTree.lam.inj eq |>.2
    intro ht
    change HasType _ _ _ ((M.subst tv (tmOne x N)).subst θ σ) _
    rw [TermTree.subst,eq] at ht
    rw [← fuseM,body,plugM]
    exact rootLam ht
  | typeBeta x M U =>
    obtain ⟨D,L,p⟩ := finiteSupport M x
    obtain ⟨y,_,q,r⟩ := freshType θ σ D (x::L) []
    have eq := tabsSub p q r
    have body := TermTree.tabs.inj eq
    intro ht
    change HasType _ _ _ ((M.subst (tyOne x U) mv).subst θ σ) _
    rw [TermTree.subst,eq] at ht
    rw [← fuseX,body,plugX]
    exact rootTabs ht
  | @lam x A M N _ ih =>
    obtain ⟨D,L,p⟩ := finiteSupport M x
    obtain ⟨E,K,q⟩ := finiteSupport N x
    obtain ⟨y,hy,r⟩ := freshTerm σ (L++K) (G.map Prod.fst)
    rw [absSub (y:=y) p (fun z hz => r z (List.mem_append_left _ hz)),
        absSub (y:=y) q (fun z hz => r z (List.mem_append_right _ hz))]
    exact fun ht => underLam hy ht (fun _ => ih _ _)
  | left _ _ ih =>
    intro ht
    rw [TermTree.subst] at ht ⊢
    cases ht with
    | app hf hn => exact .app (ih _ _ hf) hn
  | right _ _ ih =>
    intro ht
    rw [TermTree.subst] at ht ⊢
    cases ht with
    | app hf hn => exact .app hf (ih _ _ hn)
  | @tabs x M N _ ih =>
    let W := D
    obtain ⟨D,L,p⟩ := finiteSupport M x
    obtain ⟨E,K,q⟩ := finiteSupport N x
    obtain ⟨y,hy,r,t⟩ := freshType θ σ (D++E) ((x::L)++(x::K)) W
    rw [tabsSub (y:=y) p (fun z hz => r z (List.mem_append_left _ hz))
          (fun z hz => t z (List.mem_append_left _ hz)),
        tabsSub (y:=y) q (fun z hz => r z (List.mem_append_right _ hz))
          (fun z hz => t z (List.mem_append_right _ hz))]
    exact fun ht => underTabs hy ht (fun _ => ih _ _)
  | tapp _ _ ih =>
    intro ht
    rw [TermTree.subst] at ht ⊢
    cases ht with
    | tapp e hx hf hb => exact .tapp e hx (ih _ _ hf) hb

theorem preservation : Preservation.{u} := by
  intro O s D G M N A ht h
  simpa using preserveSub (D:=D) (G:=G) (B:=A) (s:=s) h tv mv (by simpa using ht)

end PC2D1.FND04.Poly.C02_05
