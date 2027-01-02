import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PolyChurch

namespace PC2D1.FND04.Poly
open Relation
universe u
variable {O : Type u} {n m k l p q : Nat}

@[simp] theorem extend_zero {D : Type u} (a : D) (f : Name n → D) :
    extendName a f (.bound 0) = a := rfl
@[simp] theorem extend_shift {D : Type u} (a : D) (f : Name n → D) (i : Name n) :
    extendName a f i.shift = f i := by cases i <;> simp [extendName, Name.shift]
@[simp] theorem lift_zero (f : Name n → Name k) :
    Name.lift f (.bound 0) = .bound 0 := rfl
@[simp] theorem lift_shift (f : Name n → Name k) (i : Name n) :
    Name.lift f i.shift = (f i).shift := by cases i <;> simp [Name.lift, Name.shift]

theorem nameCases {P : Name (n+1) → Prop} (z : P (.bound 0))
    (s : ∀ i : Name n, P i.shift) : ∀ i, P i
  | .free x => s (.free x)
  | .bound i => Fin.cases z (fun j => s (.bound j)) i

@[simp] theorem lift_id : Name.lift (@id (Name n)) = id := by
  funext i
  apply nameCases _ _ i <;> simp

@[simp] theorem TypeTree.ren_id (A : TypeTree O n) : A.rename id = A := by
  induction A <;> simp_all [rename]
@[simp] theorem TermTree.ren_id (a : TermTree O n m) : a.rename id id = a := by
  induction a <;> simp_all [rename]

@[simp] theorem lift_comp (f : Name n → Name k) (r : Name k → Name p) :
    Name.lift r ∘ Name.lift f = Name.lift (r ∘ f) := by
  funext i
  apply nameCases _ _ i <;> simp

theorem TypeTree.rr (a : TypeTree O n) (f : Name n → Name k) (r : Name k → Name p) :
    (a.rename f).rename r = a.rename (r ∘ f) := by
  induction a generalizing k p <;> simp_all [rename]
theorem TermTree.rr (a : TermTree O n m) (f : Name n → Name k) (g : Name m → Name l)
    (r : Name k → Name p) (s : Name l → Name q) :
    (a.rename f g).rename r s = a.rename (r ∘ f) (s ∘ g) := by
  induction a generalizing k l p q <;> simp_all [rename, TypeTree.rr]

@[simp] theorem upTy_var : upTy (@TypeTree.var O n) = TypeTree.var := by
  funext i
  apply nameCases _ _ i <;> simp [upTy, TypeTree.rename]
@[simp] theorem upTm_var : upTm (@TermTree.var O n m) = TermTree.var := by
  funext i
  apply nameCases _ _ i <;> simp [upTm, TermTree.rename]
@[simp] theorem under_var : underType (@TermTree.var O n m) = TermTree.var := rfl
@[simp] theorem TypeTree.bind_id (A : TypeTree O n) : A.bind var = A := by
  induction A <;> simp_all [bind]
@[simp] theorem TermTree.bind_id (a : TermTree O n m) : a.bind TypeTree.var var = a := by
  induction a <;> simp_all [bind]

@[simp] theorem upTy_comp (f : Name n → Name k) (r : Name k → TypeTree O p) :
    upTy r ∘ Name.lift f = upTy (r ∘ f) := by
  funext i
  apply nameCases _ _ i <;> simp [upTy]
@[simp] theorem upTm_comp (g : Name m → Name l) (s : Name l → TermTree O p q) :
    upTm s ∘ Name.lift g = upTm (s ∘ g) := by
  funext i
  apply nameCases _ _ i <;> simp [upTm]
@[simp] theorem under_comp (g : Name m → Name l) (s : Name l → TermTree O p q) :
    underType s ∘ g = underType (s ∘ g) := rfl

theorem TypeTree.rb (a : TypeTree O n) (f : Name n → Name k) (r : Name k → TypeTree O p) :
    (a.rename f).bind r = a.bind (r ∘ f) := by
  induction a generalizing k p <;> simp_all [rename, bind]
theorem TermTree.rb (a : TermTree O n m) (f : Name n → Name k) (g : Name m → Name l)
    (r : Name k → TypeTree O p) (s : Name l → TermTree O p q) :
    (a.rename f g).bind r s = a.bind (r ∘ f) (s ∘ g) := by
  induction a generalizing k l p q <;> simp_all [rename, bind, TypeTree.rb]
@[simp] theorem lift_shift_comp (f : Name n → Name k) :
    Name.lift f ∘ Name.shift = Name.shift ∘ f := funext (lift_shift f)

theorem upTy_br (f : Name n → TypeTree O k) (r : Name k → Name p) :
    (fun i => (upTy f i).rename (Name.lift r)) = upTy (fun i => (f i).rename r) := by
  funext i
  apply nameCases _ _ i <;> simp [TypeTree.rename, TypeTree.rr, upTy]
theorem upTm_br (f : Name n → TermTree O k l) (r : Name k → Name p) (s : Name l → Name q) :
    (fun i => (upTm f i).rename (r) (Name.lift s)) = upTm (fun i => (f i).rename r s) := by
  funext i
  apply nameCases _ _ i <;> simp [TermTree.rename, TermTree.rr, upTm]
theorem underType_br (f : Name n → TermTree O k l) (r : Name k → Name p) (s : Name l → Name q) :
    (fun i => (underType f i).rename (Name.lift r) s) = underType (fun i => (f i).rename r s) := by
  funext i
  simp [TermTree.rr, underType]

theorem TypeTree.br (a : TypeTree O n) (f : Name n → TypeTree O k) (r : Name k → Name p) :
    (a.bind f).rename r = a.bind (fun i => (f i).rename r) := by
  induction a generalizing k p <;> simp_all only [rename, bind, upTy_br]
theorem TermTree.br (a : TermTree O n m) (f : Name n → TypeTree O k) (g : Name m → TermTree O k l)
    (r : Name k → Name p) (s : Name l → Name q) :
    (a.bind f g).rename r s = a.bind (fun i => (f i).rename r) (fun i => (g i).rename r s) := by
  induction a generalizing k l p q <;> simp_all only [rename, bind, TypeTree.br, upTy_br, upTm_br, underType_br]

theorem upTy_bb (f : Name n → TypeTree O k) (r : Name k → TypeTree O p) :
    (fun i => (upTy f i).bind (upTy r)) = upTy (fun i => (f i).bind r) := by
  funext i
  apply nameCases _ _ i <;> simp [TypeTree.bind, TypeTree.rb, TypeTree.br, upTy]
  intro j
  congr 1
  funext x
  simp
theorem upTm_bb (f : Name n → TermTree O k l) (r : Name k → TypeTree O p) (s : Name l → TermTree O p q) :
    (fun i => (upTm f i).bind (r) (upTm s)) = upTm (fun i => (f i).bind r s) := by
  funext i
  apply nameCases _ _ i <;> simp [TermTree.bind, TermTree.rb, TermTree.br, upTm]
  intro j
  congr 1
  funext x
  simp
theorem underType_bb (f : Name n → TermTree O k l) (r : Name k → TypeTree O p) (s : Name l → TermTree O p q) :
    (fun i => (underType f i).bind (upTy r) (underType s)) = underType (fun i => (f i).bind r s) := by
  funext i
  simp [TermTree.rb, TermTree.br, upTy, underType]
  congr 1
  funext x
  simp

theorem TypeTree.bb (a : TypeTree O n) (f : Name n → TypeTree O k) (r : Name k → TypeTree O p) :
    (a.bind f).bind r = a.bind (fun i => (f i).bind r) := by
  induction a generalizing k p <;> simp_all only [bind, upTy_bb]
theorem TermTree.bb (a : TermTree O n m) (f : Name n → TypeTree O k) (g : Name m → TermTree O k l)
    (r : Name k → TypeTree O p) (s : Name l → TermTree O p q) :
    (a.bind f g).bind r s = a.bind (fun i => (f i).bind r) (fun i => (g i).bind r s) := by
  induction a generalizing k l p q <;> simp_all only [bind, TypeTree.bb, upTy_bb, upTm_bb, underType_bb]


@[simp] theorem extend_comp_shift {D : Type u} (a : D) (f : Name n → D) :
    extendName a f ∘ Name.shift = f := funext (extend_shift _ _)

theorem ren_instTm (b : TermTree O n (m+1)) (a : TermTree O n m)
    (f : Name n → Name k) (g : Name m → Name l) :
    (instTm b a).rename f g = instTm (b.rename f (Name.lift g)) (a.rename f g) := by
  simp only [instTm, TermTree.br, TermTree.rb, TypeTree.rename]
  congr 1
  funext i
  apply nameCases _ _ i <;> simp [TermTree.rename]

theorem ren_instTy (b : TermTree O (n+1) m) (a : TypeTree O n)
    (f : Name n → Name k) (g : Name m → Name l) :
    (instTy b a).rename f g = instTy (b.rename (Name.lift f) g) (a.rename f) := by
  simp only [instTy, TermTree.br, TermTree.rb, TermTree.rename]
  congr 1
  funext i
  apply nameCases _ _ i <;> simp [TypeTree.rename]

theorem bind_instTm (b : TermTree O n (m+1)) (a : TermTree O n m)
    (f : Name n → TypeTree O k) (g : Name m → TermTree O k l) :
    (instTm b a).bind f g = instTm (b.bind f (upTm g)) (a.bind f g) := by
  simp only [instTm, TermTree.bb, TypeTree.bind, TypeTree.bind_id]
  congr 1
  funext i
  apply nameCases _ _ i <;> simp [upTm, TermTree.bind, TermTree.rb]

theorem bind_instTy (b : TermTree O (n+1) m) (a : TypeTree O n)
    (f : Name n → TypeTree O k) (g : Name m → TermTree O k l) :
    (instTy b a).bind f g = instTy (b.bind (upTy f) (underType g)) (a.bind f) := by
  simp only [instTy, TermTree.bb, TermTree.bind, underType, TermTree.rb, extend_comp_shift, Function.comp_id, TermTree.bind_id]
  congr 1
  funext i
  apply nameCases _ _ i <;> simp [upTy, TypeTree.bind, TypeTree.rb]

theorem Parallel.ren {a b : TermTree O n m} (h : Parallel a b)
    (f : Name n → Name k) (g : Name m → Name l) : Parallel (a.rename f g) (b.rename f g) := by
  induction h generalizing k l with
  | var => exact .var _
  | lam _ _ ih => exact .lam _ (ih _ _)
  | tabs _ ih => exact .tabs (ih _ _)
  | app _ _ i j => exact .app (i _ _) (j _ _)
  | tapp _ _ i => exact .tapp _ (i _ _)
  | beta _ _ _ i j =>
    rw [ren_instTm]
    exact .beta _ (i _ _) (j _ _)
  | typeBeta _ _ i =>
    rw [ren_instTy]
    exact .typeBeta _ (i _ _)

theorem Parallel.graft {a b : TermTree O n m} (h : Parallel a b)
    (f : Name n → TypeTree O k) (g s : Name m → TermTree O k l)
    (hb : ∀ i, Parallel (g (.bound i)) (s (.bound i)))
    (hf : ∀ x, a.FreeTm x → Parallel (g (.free x)) (s (.free x))) :
    Parallel (a.bind f g) (b.bind f s) := by
  induction h generalizing k l with
  | var i =>
    cases i with
    | free x => exact hf x rfl
    | bound i => exact hb i
  | app _ _ i j =>
    exact .app (i f g s hb (fun x hx => hf x (.inl hx)))
      (j f g s hb (fun x hx => hf x (.inr hx)))
  | tapp A _ i => exact .tapp _ (i f g s hb hf)
  | tabs _ i =>
    exact .tabs (i (upTy f) (underType g) (underType s)
      (fun j => (hb j).ren _ _) (fun x hx => (hf x hx).ren _ _))
  | typeBeta A _ i =>
    rw [bind_instTy]
    exact .typeBeta _ (i (upTy f) (underType g) (underType s)
      (fun j => (hb j).ren _ _) (fun x hx => (hf x hx).ren _ _))
  | lam A _ i =>
    refine .lam _ (i f (upTm g) (upTm s) ?_ (fun x hx => (hf x hx).ren id Name.shift))
    intro j
    cases j using Fin.cases with
    | zero => exact .var _
    | succ j => simpa [upTm, extendName] using (hb j).ren id Name.shift
  | beta A _ _ i j =>
    rw [bind_instTm]
    refine .beta _ (i f (upTm g) (upTm s) ?_ (fun x hx => (hf x (.inl hx)).ren id Name.shift))
      (j f g s hb (fun x hx => hf x (.inr hx)))
    intro r
    cases r using Fin.cases with
    | zero => exact .var _
    | succ r => simpa [upTm, extendName] using (hb r).ren id Name.shift

theorem Parallel.refl (a : TermTree O n m) : Parallel a a := by
  induction a with
  | var => exact .var _
  | lam _ _ i => exact .lam _ i
  | tabs _ i => exact .tabs i
  | app _ _ i j => exact .app i j
  | tapp _ _ i => exact .tapp _ i

theorem Parallel.inst {a b : TermTree O n (m+1)} {c d : TermTree O n m}
    (h : Parallel a b) (e : Parallel c d) : Parallel (instTm a c) (instTm b d) := by
  apply h.graft
  · intro i
    cases i using Fin.cases with
    | zero => exact e
    | succ i => simp [extendName]; exact .var _
  · intros; exact .var _

theorem Parallel.triangle {a b : TermTree O n m} (h : Parallel a b) :
    Parallel b (develop a) := by
  induction h with
  | var => exact .var _
  | lam _ _ i => exact .lam _ i
  | tabs _ i => exact .tabs i
  | beta _ _ _ i j => exact i.inst j
  | typeBeta A _ i =>
    unfold instTy
    simp only [develop, instTy]
    exact i.graft _ _ _ (fun _ => .var _) (fun _ _ => .var _)
  | @app n m a b c d h _ i j =>
    cases a <;> try exact .app i j
    cases h
    cases i with
    | lam _ h => exact .beta _ h j
  | @tapp n m A b c h i =>
    cases b <;> try exact .tapp _ i
    cases h
    cases i with
    | tabs h => exact .typeBeta _ h

def freeTy (θ : Nat → Ty O) : Name n → TypeTree O n
  | .free x => (θ x).rename Name.embed
  | .bound i => .var (.bound i)
def freeTerm (σ : Nat → Tm O) : Name m → TermTree O n m
  | .free x => (σ x).rename Name.embed Name.embed
  | .bound i => .var (.bound i)

theorem zeroName {P : Name 0 → Prop} (h : ∀ x, P (.free x)) : ∀ i, P i
  | .free x => h x
  | .bound i => Fin.elim0 i

@[simp] theorem embed_zero : @Name.embed 0 = id := by
  funext i
  apply zeroName _ i
  intro x
  rfl
@[simp] theorem shift_embed : @Name.shift n ∘ Name.embed = Name.embed := by
  funext i
  apply zeroName _ i
  intro x
  rfl
@[simp] theorem up_freeTy (θ : Nat → Ty O) :
    upTy (freeTy (n := n) θ) = freeTy θ := by
  funext i
  apply nameCases _ _ i
  · rfl
  · intro j
    cases j <;> simp [upTy, freeTy, TypeTree.rr, Name.shift, extendName, TypeTree.rename]
@[simp] theorem up_freeTerm (σ : Nat → Tm O) :
    upTm (freeTerm (n := n) (m := m) σ) = freeTerm σ := by
  funext i
  apply nameCases _ _ i
  · rfl
  · intro j
    cases j <;> simp [upTm, freeTerm, TermTree.rr, Name.shift, extendName, TermTree.rename]
@[simp] theorem under_freeTerm (σ : Nat → Tm O) :
    underType (freeTerm (n := n) (m := m) σ) = freeTerm σ := by
  funext i
  cases i <;> simp [underType, freeTerm, TermTree.rr, TermTree.rename]

theorem TypeTree.subst_eq_bind (A : TypeTree O n) (θ : Nat → Ty O) :
    A.subst θ = A.bind (freeTy θ) := by
  induction A with
  | var i => cases i <;> rfl
  | _ => simp_all [subst, bind]
theorem TermTree.subst_eq_bind (a : TermTree O n m) (θ : Nat → Ty O) (σ : Nat → Tm O) :
    a.subst θ σ = a.bind (freeTy θ) (freeTerm σ) := by
  induction a with
  | var i => cases i <;> rfl
  | _ => simp_all [subst, bind, TypeTree.subst_eq_bind]

theorem close_instTm (x : Nat) (b a : Tm O) :
    instTm (b.rename id (Name.close x)) a =
      b.subst (fun X => .var (.free X)) (tmOne x a) := by
  rw [instTm, TermTree.rb, TermTree.subst_eq_bind]
  congr 1 <;> funext i <;> apply zeroName _ i <;> intro y
  · rfl
  · by_cases h : y = x <;> simp [Name.close, tmOne, freeTerm, h, extendName]

theorem close_instTy (X : Nat) (b : Tm O) (A : Ty O) :
    instTy (b.rename (Name.close X) id) A =
      b.subst (tyOne X A) (fun x => .var (.free x)) := by
  rw [instTy, TermTree.rb, TermTree.subst_eq_bind]
  congr 1 <;> funext i <;> apply zeroName _ i <;> intro y
  · by_cases h : y = X <;> simp [Name.close, tyOne, freeTy, h, extendName]
  · rfl

theorem Step.parallel {a b : Tm O} (h : Step a b) : Parallel a b := by
  induction h with
  | beta x A M N =>
    rw [← close_instTm]
    exact .beta _ (.refl _) (.refl _)
  | typeBeta X M B =>
    rw [← close_instTy]
    exact .typeBeta _ (.refl _)
  | lam x A _ i => exact .lam A (i.ren id (Name.close x))
  | left _ _ i => exact .app i (.refl _)
  | right _ _ i => exact .app (.refl _) i
  | tabs X _ i => exact .tabs (i.ren (Name.close X) id)
  | tapp B _ i => exact .tapp B i

/- Finite support for opening and reclosing a binder. -/
def Fixes (N : Nat) (f : Name n → Name n) :=
  (∀ x, x < N → f (.free x) = .free x) ∧ ∀ i, f (.bound i) = .bound i

theorem Fixes.mono {N K : Nat} {f : Name n → Name n} (h : Fixes N f)
    (e : K ≤ N) : Fixes K f :=
  ⟨fun x hx => h.1 x (Nat.lt_of_lt_of_le hx e), h.2⟩

theorem Fixes.lift {N : Nat} {f : Name n → Name n} (h : Fixes N f) :
    Fixes N (Name.lift f) := by
  constructor
  · intro x hx
    simp [Name.lift, h.1 x hx, Name.shift]
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [Name.lift, h.2, Name.shift]

theorem TypeTree.support (A : TypeTree O n) :
    ∃ N, ∀ f, Fixes N f → A.rename f = A := by
  induction A with
  | atom => exact ⟨0, fun _ _ => rfl⟩
  | var i =>
    cases i with
    | free x => exact ⟨x+1, fun _ h => congrArg var (h.1 x (Nat.lt_succ_self _))⟩
    | bound i => exact ⟨0, fun _ h => congrArg var (h.2 i)⟩
  | all _ ih =>
    obtain ⟨N, h⟩ := ih
    exact ⟨N, fun _ e => congrArg all (h _ e.lift)⟩
  | arr _ _ i j =>
    obtain ⟨N, h⟩ := i
    obtain ⟨K, t⟩ := j
    exact ⟨max N K, fun _ e => congrArg₂ arr (h _ (e.mono (Nat.le_max_left _ _)))
      (t _ (e.mono (Nat.le_max_right _ _)))⟩

theorem TermTree.support (a : TermTree O n m) :
    ∃ N, ∀ f g, Fixes N f → Fixes N g → a.rename f g = a := by
  induction a with
  | var i =>
    cases i with
    | free x => exact ⟨x+1, fun _ _ _ h => congrArg var (h.1 x (Nat.lt_succ_self _))⟩
    | bound i => exact ⟨0, fun _ _ _ h => congrArg var (h.2 i)⟩
  | tabs _ ih =>
    obtain ⟨N, h⟩ := ih
    exact ⟨N, fun _ _ e d => congrArg tabs (h _ _ e.lift d)⟩
  | lam A _ i =>
    obtain ⟨N, h⟩ := A.support
    obtain ⟨K, t⟩ := i
    exact ⟨max N K, fun _ _ e d => congrArg₂ lam (h _ (e.mono (Nat.le_max_left _ _)))
      (t _ _ (e.mono (Nat.le_max_right _ _)) (d.mono (Nat.le_max_right _ _)).lift)⟩
  | tapp _ A i =>
    obtain ⟨N, h⟩ := i
    obtain ⟨K, t⟩ := A.support
    exact ⟨max N K, fun _ _ e d => congrArg₂ tapp
      (h _ _ (e.mono (Nat.le_max_left _ _)) (d.mono (Nat.le_max_left _ _)))
      (t _ (e.mono (Nat.le_max_right _ _)))⟩
  | app _ _ i j =>
    obtain ⟨N, h⟩ := i
    obtain ⟨K, t⟩ := j
    exact ⟨max N K, fun _ _ e d => congrArg₂ app
      (h _ _ (e.mono (Nat.le_max_left _ _)) (d.mono (Nat.le_max_left _ _)))
      (t _ _ (e.mono (Nat.le_max_right _ _)) (d.mono (Nat.le_max_right _ _)))⟩

def expose (x : Nat) : Name 1 → Name 0 := extendName (.free x) id

theorem fixesClose (x : Nat) : Fixes x (Name.close x ∘ expose x) := by
  constructor
  · intro y hy
    simp [expose, extendName, Name.close, Nat.ne_of_lt hy]
  · intro i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    simp [expose, Name.close]

theorem fixesId (x : Nat) : Fixes (n := n) x id := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem openTm (a b : TermTree O 0 1) :
    ∃ x, (a.rename id (expose x)).rename id (Name.close x) = a ∧
         (b.rename id (expose x)).rename id (Name.close x) = b := by
  obtain ⟨N,h⟩ := a.support
  obtain ⟨K,t⟩ := b.support
  refine ⟨max N K, ?_, ?_⟩ <;> rw [TermTree.rr]
  · exact h _ _ (fixesId _) ((fixesClose _).mono (Nat.le_max_left _ _))
  · exact t _ _ (fixesId _) ((fixesClose _).mono (Nat.le_max_right _ _))

theorem openTy (a b : TermTree O 1 0) :
    ∃ x, (a.rename (expose x) id).rename (Name.close x) id = a ∧
         (b.rename (expose x) id).rename (Name.close x) id = b := by
  obtain ⟨N,h⟩ := a.support
  obtain ⟨K,t⟩ := b.support
  refine ⟨max N K, ?_, ?_⟩ <;> rw [TermTree.rr]
  · exact h _ _ ((fixesClose _).mono (Nat.le_max_left _ _)) (fixesId _)
  · exact t _ _ ((fixesClose _).mono (Nat.le_max_right _ _)) (fixesId _)

theorem Step.rootTm (A : Ty O) (b : TermTree O 0 1) (a : Tm O) :
    Step (.app (.lam A b) a) (instTm b a) := by
  obtain ⟨x, e, _⟩ := openTm b b
  have h := Step.beta x A (b.rename id (expose x)) a
  rw [Tm.abs, ← close_instTm, e] at h
  exact h

theorem Step.rootTy (b : TermTree O 1 0) (A : Ty O) :
    Step (.tapp (.tabs b) A) (instTy b A) := by
  obtain ⟨x, e, _⟩ := openTy b b
  have h := Step.typeBeta x (b.rename (expose x) id) A
  rw [Tm.typeAbs, ← close_instTy, e] at h
  exact h

abbrev Many (a b : Tm O) := ReflTransGen Step a b

theorem manyLam {a b : TermTree O 0 1} (A : Ty O)
    (h : ∀ x, Many (a.rename id (expose x)) (b.rename id (expose x))) :
    Many (.lam A a) (.lam A b) := by
  obtain ⟨x, e, d⟩ := openTm a b
  have r : Many (Tm.abs x A _) (Tm.abs x A _) :=
    ReflTransGen.lift (Tm.abs x A) (fun _ _ => Step.lam x A) _ _ (h x)
  rw [Tm.abs, Tm.abs, e, d] at r
  exact r

theorem manyTabs {a b : TermTree O 1 0}
    (h : ∀ x, Many (a.rename (expose x) id) (b.rename (expose x) id)) :
    Many (.tabs a) (.tabs b) := by
  obtain ⟨x, e, d⟩ := openTy a b
  have r : Many (Tm.typeAbs x _) (Tm.typeAbs x _) :=
    ReflTransGen.lift (Tm.typeAbs x) (fun _ _ => Step.tabs x) _ _ (h x)
  rw [Tm.typeAbs, Tm.typeAbs, e, d] at r
  exact r

theorem manyApp {a b c d : Tm O} (h : Many a b) (j : Many c d) :
    Many (.app a c) (.app b d) :=
  ReflTransGen.trans
    (ReflTransGen.lift (fun z => TermTree.app z c) (fun _ _ => Step.left c) _ _ h)
    (ReflTransGen.lift (TermTree.app b) (fun _ _ => Step.right b) _ _ j)

theorem manyTapp {a b : Tm O} (A : Ty O) (h : Many a b) :
    Many (.tapp a A) (.tapp b A) :=
  ReflTransGen.lift (fun z => TermTree.tapp z A) (fun _ _ => Step.tapp A) _ _ h

theorem Parallel.simulate {a b : TermTree O n m} (h : Parallel a b)
    (f : Name n → Name 0) (g : Name m → Name 0) : Many (a.rename f g) (b.rename f g) := by
  induction h with
  | var => exact .refl
  | app _ _ i j => exact manyApp (i f g) (j f g)
  | tapp A _ i => exact manyTapp _ (i f g)
  | lam A _ i =>
    simp only [TermTree.rename]
    apply manyLam
    intro x
    rw [TermTree.rr, TermTree.rr]
    exact i _ _
  | tabs _ i =>
    simp only [TermTree.rename]
    apply manyTabs
    intro x
    rw [TermTree.rr, TermTree.rr]
    exact i _ _
  | beta A _ _ i j =>
    rw [ren_instTm]
    simp only [TermTree.rename]
    refine ReflTransGen.tail (manyApp (manyLam _ ?_) (j f g)) (Step.rootTm _ _ _)
    intro x
    rw [TermTree.rr, TermTree.rr]
    exact i _ _
  | typeBeta A _ i =>
    rw [ren_instTy]
    simp only [TermTree.rename]
    refine ReflTransGen.tail (manyTapp _ (manyTabs ?_)) (Step.rootTy _ _)
    intro x
    rw [TermTree.rr, TermTree.rr]
    exact i _ _

theorem Parallel.many {a b : Tm O} (h : Parallel a b) : Many a b := by
  simpa using h.simulate id id

theorem TypeTree.simpleRename {A : TypeTree O n} (h : A.Simple) (f : Name n → Name k) :
    (A.rename f).Simple := by
  induction A generalizing k <;> simp_all [rename, Simple]

theorem TermTree.simpleRename {a : TermTree O n m} (h : a.Simple)
    (f : Name n → Name k) (g : Name m → Name l) : (a.rename f g).Simple := by
  induction a generalizing k l with
  | lam A b i => exact ⟨TypeTree.simpleRename h.1 f, i h.2 _ _⟩
  | app a b i j => exact ⟨i h.1 _ _, j h.2 _ _⟩
  | var => trivial
  | tabs | tapp => contradiction

theorem TypeTree.simpleBind {A : TypeTree O n} (h : A.Simple) (f : Name n → TypeTree O k)
    (e : ∀ i, (f i).Simple) : (A.bind f).Simple := by
  induction A with
  | atom => trivial
  | var i => exact e i
  | arr A B i j => exact ⟨i h.1 f e, j h.2 f e⟩
  | all => contradiction

theorem TermTree.simpleBind {a : TermTree O n m} (h : a.Simple)
    (f : Name n → TypeTree O k) (g : Name m → TermTree O k l)
    (e : ∀ i, (f i).Simple) (hb : ∀ i, (g (.bound i)).Simple)
    (hf : ∀ x, a.FreeTm x → (g (.free x)).Simple) : (a.bind f g).Simple := by
  induction a generalizing k l with
  | var i =>
    cases i with
    | free x => exact hf x rfl
    | bound i => exact hb i
  | lam A b i =>
    refine ⟨TypeTree.simpleBind h.1 f e, i h.2 f (upTm g) e ?_
      (fun x hx => simpleRename (hf x hx) id Name.shift)⟩
    intro j
    cases j using Fin.cases with
    | zero => trivial
    | succ j => simpa [upTm, extendName] using simpleRename (hb j) id Name.shift
  | app a b i j =>
    exact ⟨i h.1 f g e hb (fun x hx => hf x (.inl hx)), j h.2 f g e hb (fun x hx => hf x (.inr hx))⟩
  | tabs | tapp => contradiction

theorem Parallel.simple {a b : TermTree O n m} (h : Parallel a b) (e : a.Simple) :
    b.Simple := by
  induction h with
  | var => trivial
  | lam _ _ i => exact ⟨e.1, i e.2⟩
  | app _ _ i j => exact ⟨i e.1, j e.2⟩
  | beta _ _ _ i j =>
    unfold instTm
    refine TermTree.simpleBind (i e.1.2) _ _ (fun _ => True.intro) ?_ ?_
    · intro r
      cases r using Fin.cases with
      | zero => exact j e.2
      | succ r => simp [extendName, TermTree.Simple]
    · intros; trivial
  | tabs | tapp | typeBeta => contradiction

theorem simpleMany {a b : Tm O} (h : Many a b) (e : a.Simple) :
    b.Simple ∧ ReflTransGen SimpleStep a b := by
  induction h with
  | refl => exact ⟨e, .refl⟩
  | tail _ t i =>
    have d := t.parallel.simple i.1
    exact ⟨d, i.2.tail ⟨i.1, d, t⟩⟩

section
variable {α : Type u} {R P : α → α → Prop}

private theorem grid (d : ∀ {a b c}, P a b → P a c → Join P b c)
    (e : ∀ {a b}, ReflTransGen P a b ↔ ReflTransGen R a b)
    {a b c} (h : ReflTransGen R a b) (t : ReflTransGen R a c) :
    Join (ReflTransGen R) b c := by
  have g : ∀ a b c, P a b → P a c → ∃ z, ReflGen P b z ∧ ReflTransGen P c z := by
    intro a b c i j
    obtain ⟨z, u, v⟩ := d i j
    exact ⟨z, .single u, .single v⟩
  obtain ⟨z, u, v⟩ := Relation.church_rosser g (e.mpr h) (e.mpr t)
  exact ⟨z, e.mp u, e.mp v⟩

private theorem zigzag (d : ∀ {a b c}, ReflTransGen R a b → ReflTransGen R a c →
    Join (ReflTransGen R) b c) {a b} : EqvGen R a b ↔ Join (ReflTransGen R) a b := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact ⟨_, .single h, .refl⟩
    | refl => exact ⟨_, .refl, .refl⟩
    | symm _ _ _ i =>
      obtain ⟨z,u,v⟩ := i
      exact ⟨z,v,u⟩
    | trans _ _ _ _ _ i j =>
      obtain ⟨_,u,v⟩ := i
      obtain ⟨_,w,t⟩ := j
      obtain ⟨z,r,s⟩ := d v w
      exact ⟨z,u.trans r,t.trans s⟩
  · rintro ⟨z,u,v⟩
    exact .trans _ z _ (EqvGen.reflTransGen_le_eqvGen R _ _ u)
      (.symm _ _ (EqvGen.reflTransGen_le_eqvGen R _ _ v))

private theorem stable {a b} (h : ReflTransGen R a b) (e : ∀ c, ¬ R a c) : a = b := by
  induction h with
  | refl => rfl
  | tail _ t i => exact (e _ (i.symm ▸ t)).elim
end

namespace Church
variable {a b c : Tm O}

theorem reflexivity (a : Tm O) : Parallel a a := .refl _
theorem stepParallel (h : Step a b) : Parallel a b := h.parallel
theorem substitution (θ : Nat → Ty O) (σ τ : Nat → Tm O)
    (h : Parallel a b) (e : ∀ x, a.FreeTm x → Parallel (σ x) (τ x)) :
    Parallel (a.subst θ σ) (b.subst θ τ) := by
  rw [TermTree.subst_eq_bind, TermTree.subst_eq_bind]
  exact h.graft _ _ _ (fun i => Fin.elim0 i) (fun x hx => (e x hx).ren Name.embed Name.embed)

theorem triangle (h : Parallel a b) : Parallel b (develop a) := h.triangle
theorem diamond (h : Parallel a b) (t : Parallel a c) : Join Parallel b c :=
  ⟨_, h.triangle, t.triangle⟩
theorem coincidence : ReflTransGen Parallel a b ↔ ReflTransGen Step a b :=
  ⟨reflTransGen_closed (fun _ _ h => h.many) _ _,
   ReflTransGen.mono (fun _ _ h => h.parallel) _ _⟩
theorem confluence (h : Many a b) (t : Many a c) : Join (ReflTransGen Step) b c :=
  grid diamond coincidence h t
theorem churchRosser : EqvGen Step a b ↔ Join (ReflTransGen Step) a b :=
  zigzag confluence
theorem normalUnique (e : EqvGen Step a b) (h : ∀ c, ¬ Step a c) (t : ∀ c, ¬ Step b c) :
    a = b := by
  obtain ⟨_,u,v⟩ := churchRosser.mp e
  exact (stable u h).trans (stable v t).symm

theorem preservesSimple (h : Parallel a b) : a.Simple → b.Simple := h.simple

theorem simple_substitution (θ : Nat → Ty O) (σ τ : Nat → Tm O)
    (h : SimpleParallel a b) (d : ∀ X, (θ X).Simple)
    (e : ∀ x, a.FreeTm x → SimpleParallel (σ x) (τ x)) :
    SimpleParallel (a.subst θ σ) (b.subst θ τ) := by
  have p := substitution θ σ τ h.2.2 (fun x hx => (e x hx).2.2)
  have s : (a.subst θ σ).Simple := by
    rw [TermTree.subst_eq_bind]
    refine TermTree.simpleBind h.1 _ _ ?_ (fun i => Fin.elim0 i)
      (fun x hx => TermTree.simpleRename (e x hx).1 Name.embed Name.embed)
    apply zeroName
    exact fun x => TypeTree.simpleRename (d x) Name.embed
  exact ⟨s,p.simple s,p⟩

theorem simple_triangle (h : SimpleParallel a b) : SimpleParallel b (develop a) :=
  ⟨h.2.1, h.2.2.triangle.simple h.2.1, h.2.2.triangle⟩
theorem simple_diamond (h : SimpleParallel a b) (t : SimpleParallel a c) :
    Join SimpleParallel b c := ⟨_, simple_triangle h, simple_triangle t⟩
theorem simple_coincidence : ReflTransGen SimpleParallel a b ↔ ReflTransGen SimpleStep a b :=
  ⟨reflTransGen_closed (fun _ _ h => (simpleMany h.2.2.many h.1).2) _ _,
   ReflTransGen.mono (fun _ _ h => ⟨h.1,h.2.1,h.2.2.parallel⟩) _ _⟩
theorem simple_confluence (h : ReflTransGen SimpleStep a b) (t : ReflTransGen SimpleStep a c) :
    Join (ReflTransGen SimpleStep) b c := grid simple_diamond simple_coincidence h t
theorem simple_churchRosser : EqvGen SimpleStep a b ↔ Join (ReflTransGen SimpleStep) a b :=
  zigzag simple_confluence
theorem simple_normalUnique (e : EqvGen SimpleStep a b)
    (h : ∀ c, ¬ SimpleStep a c) (t : ∀ c, ¬ SimpleStep b c) : a = b := by
  obtain ⟨_,u,v⟩ := simple_churchRosser.mp e
  exact (stable u h).trans (stable v t).symm

def Parallel := @PC2D1.FND04.Poly.Parallel
def SimpleParallel := @PC2D1.FND04.Poly.SimpleParallel
def develop := @PC2D1.FND04.Poly.develop

end Church
end PC2D1.FND04.Poly
