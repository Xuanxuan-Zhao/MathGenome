import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ThinArithmetic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Bernstein

namespace PC2D1.FND06.ThinArithmetic
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Omega Bernstein Bernstein.Test Bernstein.Trees Codes.Grid
open Codes hiding Test
open FirstOrder FirstOrder.Language
open private naturalFacts closeZero from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
universe u
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
  {V : Fin 7 → M → M → Prop} {α : Type} {n : ℕ}
local notation "A" => UniverseHF E o
local notation "J" => sub E (UniverseHF E o)

def indexOfTerm {β : Type} : L.Term β → β
  | .var i => i
  | .func f _ => nomatch f

def every (p : Test) : Test := .neg (.ex (.neg p))

def compileBound {n : ℕ} (r : α → ℕ) (b : Fin n → ℕ) (p : L.BoundedFormula α n) : Test :=
  match p with
  | .falsum => .neg (.eq 0 0)
  | .equal x y => .eq (Sum.elim r b (indexOfTerm x)) (Sum.elim r b (indexOfTerm y))
  | .rel l ts => .mem (Sum.elim r b (indexOfTerm (ts (Fin.cast l.down.symm 0))))
      (Sum.elim r b (indexOfTerm (ts (Fin.cast l.down.symm 1))))
  | .imp p q => implies (compileBound r b p) (compileBound r b q)
  | .all p => every (compileBound (Nat.succ ∘ r) (Fin.snoc (Nat.succ ∘ b) 0) p)

omit [Nonempty M] in
theorem exIff (s : ℕ → M) (p : Test) :
    holds E o V s (.ex p) ↔ ∃ x : A, holds E o V (push s x.val) p :=
  ⟨fun ⟨x,h,t⟩ => ⟨⟨x,h⟩,t⟩,fun ⟨x,t⟩ => ⟨_,x.property,t⟩⟩

omit [Nonempty M] in
theorem everyIff (s : ℕ → M) (p : Test) :
    holds E o V s (every p) ↔ ∀ x : A, holds E o V (push s x.val) p := by
  rw [every,holds,exIff]
  simp only [holds,not_exists,not_not]

omit [Nonempty M] in
theorem compileBoundIff (p : L.BoundedFormula α n) (r : α → ℕ) (b : Fin n → ℕ)
    (s : ℕ → M) (v : α → A) (z : Fin n → A)
    (hr : ∀ i, s (r i) = (v i).val) (hb : ∀ i, s (b i) = (z i).val) :
    letI := Core.interpret J
    holds E o V s (compileBound r b p) ↔ p.Realize v z := by
  letI := Core.interpret J
  have term {m} {s : ℕ → M} {r : α → ℕ} {b : Fin m → ℕ} {v : α → A} {z : Fin m → A}
      (hr : ∀ i, s (r i) = (v i).val) (hb : ∀ i, s (b i) = (z i).val)
      (t : L.Term (α ⊕ Fin m)) :
      s (Sum.elim r b (indexOfTerm t)) = (t.realize (Sum.elim v z)).val := by
    cases t with
    | var i => cases i with
      | inl i => exact hr i
      | inr i => exact hb i
    | func f => exact nomatch f
  induction p generalizing r s v with
  | falsum => rw [compileBound,holds,holds]; exact ⟨fun h => (h rfl).elim,fun h => False.elim h⟩
  | equal x y =>
    rw [compileBound,holds,term hr hb,term hr hb,Subtype.val_inj]
    rfl
  | rel l ts =>
    rw [compileBound,holds,term hr hb,term hr hb]
    rfl
  | imp p q ip iq =>
    rw [compileBound,holds_imp]
    exact imp_congr (ip r b s v z hr hb) (iq r b s v z hr hb)
  | all p ih =>
    rw [compileBound,everyIff]
    apply forall_congr'
    intro x
    apply ih (Nat.succ ∘ r) _ (push s x.val) v (Fin.snoc z x) (fun i => hr i)
    intro i
    cases i using Fin.lastCases with
    | last => simp [push]
    | cast j => simpa [push] using hb j

def compile (r : α → ℕ) (p : Form α) := compileBound r Fin.elim0 p

omit [Nonempty M] in
theorem compileIff [Nonempty A] (p : Form α) (r : α → ℕ)
    (s : ℕ → M) (v : α → A) (hr : ∀ i, s (r i) = (v i).val) :
    holds E o V s (compile r p) ↔ Core.satisfies J p v :=
  compileBoundIff p r Fin.elim0 s v default hr (fun i => Fin.elim0 i)

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

def inclF (x y : α) : Form α :=
  Core.univ ((Core.mem v0 (some x)).imp (Core.mem v0 (some y)))

def injF (f n : α) : Form α :=
  Core.univ (Core.univ ((Core.eval (↑₂ f) v1 v0).imp (Core.mem v0 (↑₂ n)))) ⊓
  Core.univ (Core.univ (Core.univ ((Core.eval (↑₃ f) v2 v0).imp
    ((Core.eval (↑₃ f) v1 v0).imp (Core.eq v2 v1)))))

def localF (d n f i p h t x : α) : Form α :=
  Core.mem x d ⊓ (Core.univ ((Core.mem v0 (some d)).imp (inclF v0 (some d))) ⊓
    (Core.functionGraph f d ⊓ (injF f n ⊓ (Core.eval f x i ⊓
    (inclF t h ⊓ prefixF t h p)))))

def arrowF (f i j : α) : Form α :=
  Core.exist (Core.exist (Core.eval (↑₂ f) v1 (↑₂ i) ⊓
    (Core.eval (↑₂ f) v0 (↑₂ j) ⊓ Core.mem v1 v0)))

def Injection (E : M → M → Prop) (f n : M) :=
  (∀ a j, graphValue E f a j → E j n) ∧
  ∀ a b j, graphValue E f a j → graphValue E f b j → a = b

def Local (E : M → M → Prop) (d n f i p h t x : M) :=
  E x d ∧ Core.transSet E d ∧ graphOn E f d ∧ Injection E f n ∧
  graphValue E f x i ∧ setIncl E t h ∧ Prefix E t h p

theorem localReal (s : α → M) (d n f i p h t x : α) :
    Core.satisfies E (localF d n f i p h t x) s ↔
    Local E (s d) (s n) (s f) (s i) (s p) (s h) (s t) (s x) := by
  simp only [localF,injF,inclF,sat_inf,sat_all,sat_imp,sat_eval,sat_eq,graphReal,
    prefixReal,memClause,Option.elim,Local,Injection,Core.transSet,setIncl]

theorem arrowReal (s : α → M) (f i j : α) :
    Core.satisfies E (arrowF f i j) s ↔ Arrows E (s f) (s i) (s j) := by
  simp only [arrowF,sat_ex,sat_inf,sat_eval,memClause,Option.elim,Arrows]

omit [Nonempty M] in
theorem hereditary : Down E A := by
  rintro x y xy ⟨d,n,yd,tr,hn,j⟩
  exact ⟨d,n,tr y yd x xy,tr,hn,j⟩

omit [Nonempty M] in
theorem arrowAbs (f i j : A) : Arrows J f i j ↔ Arrows E f.val i.val j.val := by
  have dn : Down E A := hereditary
  simp only [Arrows,valueIff dn]
  constructor
  · rintro ⟨a,b,p,q,e⟩
    exact ⟨_,_,p,q,e⟩
  rintro ⟨a,b,p,q,e⟩
  exact ⟨⟨a,(valueMem dn (f := f) p).1⟩,⟨b,(valueMem dn (f := f) q).1⟩,p,q,e⟩

omit [Nonempty M] in
theorem injAbs (f n : A) : Injection J f n ↔ Injection E f.val n.val := by
  have dn : Down E A := hereditary
  simp only [Injection,valueIff dn]
  constructor
  · rintro ⟨p,q⟩
    constructor
    · intro a i h
      have m := valueMem dn (f := f) h
      exact p ⟨a,m.1⟩ ⟨i,m.2⟩ h
    intro a b i h k
    have m := valueMem dn (f := f) h
    exact congrArg Subtype.val (q ⟨a,m.1⟩ ⟨b,(valueMem dn (f := f) k).1⟩ ⟨i,m.2⟩ h k)
  rintro ⟨p,q⟩
  exact ⟨fun _ _ h => p _ _ h,fun _ _ _ h k => Subtype.ext (q _ _ _ h k)⟩

variable (H : modelsZF E) (ho : leastInductive E o) (C : Closure E o)
include H ho C in
theorem localAbs (d n f i p h t x : A) (hh : E h.val o) :
    Local J d n f i p h t x ↔ Local E d.val n.val f.val i.val p.val h.val t.val x.val := by
  have dn : Down E A := hereditary
  unfold Local
  exact and_congr Iff.rfl (and_congr (transIff dn d) (and_congr (graphIff dn f d)
    (and_congr (injAbs f n) (and_congr (valueIff dn f x i) (and_congr (inclIff dn t h)
      ⟨prefixUp dn (fun _ z => natHF H ho (closeZero H ho.1 z)),C.prefixDown hh⟩)))))

variable {B : Codes.Grid.Base E o} (U : Codes.Grid.Enumeration B)
  {G : GridReader} (readG : ReadsGrid E o U.f G)

theorem coords {k i j : M} (hk : E k o) (e : Entry E U.f k i j) : E i o ∧ E j o := by
  obtain ⟨u,g,p⟩ := e
  let a : Num E o := ⟨k,hk⟩
  have eq := (U.hist.1.1.2 k hk).unique g (U.val a)
  obtain ⟨r,s⟩ := (pairEquality E B.Z _ _ _ _ _ _ p
    (B.kp_spec (U.atN a).1 (U.atN a).2)).mp eq
  rw [r,s]
  exact ⟨(U.atN a).1.property,(U.atN a).2.property⟩

def lookup (G : GridReader) (w i j k : ℕ) : Test :=
  .conj (.mem i w) (.conj (.mem j w) (G w i j k))

include readG in
theorem lookupIff (s : ℕ → M) (w i j k : ℕ) (hw : s w = o) (hk : E (s k) o) :
    holds E o V s (lookup G w i j k) ↔ Entry E U.f (s k) (s i) (s j) := by
  rw [lookup,holds,holds,holds,holds,hw]
  constructor
  · rintro ⟨a,b,c⟩
    exact (readG V s w i j k hw a b hk).mp c
  intro e
  obtain ⟨a,b⟩ := coords U hk e
  exact ⟨a,b,(readG V s w i j k hw a b hk).mpr e⟩

def arrowsTest (f i j : ℕ) : Test :=
  compile ![f,i,j] (arrowF 0 1 2)

omit [Nonempty M] in
theorem arrowsTestIff (s : ℕ → M) (f i j : ℕ)
    (hf : HF E o (s f)) (hi : HF E o (s i)) (hj : HF E o (s j)) :
    holds E o V s (arrowsTest f i j) ↔ Arrows E (s f) (s i) (s j) := by
  let F : A := ⟨s f,hf⟩
  let I : A := ⟨s i,hi⟩
  let K : A := ⟨s j,hj⟩
  letI : Nonempty A := ⟨F⟩
  have eq : ∀ l : Fin 3, s (![f,i,j] l) = (![F,I,K] l).val := by
    intro l
    fin_cases l <;> rfl
  exact (compileIff (arrowF 0 1 2) _ s ![F,I,K] eq (V := V)).trans
    ((arrowReal _ _ _ _).trans (arrowAbs F I K))

def edgesTest (G : GridReader) (w f t : ℕ) : Test :=
  every (every (iffTest (arrowsTest (f+2) 1 0)
    (someNat (w+2) (.conj (.mem 0 (t+3)) (lookup G (w+3) 2 1 0)))))

def Edges (E : M → M → Prop) (F f t : M) :=
  ∀ a b, Arrows E f a b ↔ ∃ l, E l t ∧ Entry E F l a b

include H ho readG in
theorem edgesIff (s : ℕ → M) (w f t : ℕ) (hw : s w = o)
    (hf : HF E o (s f)) (ht : setIncl E (s t) o) :
    holds E o V s (edgesTest G w f t) ↔ Edges E U.f (s f) (s t) := by
  have step (a b : A) :
      let v := push (push s a.val) b.val
      holds E o V v (iffTest (arrowsTest (f+2) 1 0)
        (someNat (w+2) (.conj (.mem 0 (t+3)) (lookup G (w+3) 2 1 0)))) ↔
      (Arrows E (s f) a.val b.val ↔ ∃ l, E l (s t) ∧ Entry E U.f l a.val b.val) := by
    intro v
    have hw' : v (w+2) = o := hw
    rw [holds_iff,arrowsTestIff v (f+2) 1 0 hf a.property b.property,
      holds_someNat H ho hw']
    apply iff_congr Iff.rfl
    apply exists_congr
    intro l
    rw [holds,holds]
    constructor
    · rintro ⟨hl,e,q⟩
      exact ⟨e,(lookupIff U readG (V := V) (push v l) (w+3) 2 1 0 hw hl).mp q⟩
    rintro ⟨e,q⟩
    have hl := ht l e
    exact ⟨hl,e,(lookupIff U readG (V := V) (push v l) (w+3) 2 1 0 hw hl).mpr q⟩
  rw [edgesTest,everyIff]
  simp only [everyIff,step]
  constructor
  · intro h a b
    constructor
    · intro p
      obtain ⟨i,j,ia,jb,ij⟩ := p
      let F : A := ⟨s f,hf⟩
      have dn : Down E A := hereditary
      exact (h ⟨a,(valueMem dn (f := F) ia).2⟩ ⟨b,(valueMem dn (f := F) jb).2⟩).mp
        ⟨i,j,ia,jb,ij⟩
    rintro ⟨l,e,q⟩
    obtain ⟨ha,hb⟩ := coords U (ht l e) q
    exact (h ⟨a,natHF H ho ha⟩ ⟨b,natHF H ho hb⟩).mpr ⟨l,e,q⟩
  exact fun h a b => h a.val b.val

def localTest (d n f i p h t x : ℕ) : Test :=
  compile ![d,n,f,i,p,h,t,x] (localF 0 1 2 3 4 5 6 7)

include H ho C in
theorem localTestIff (s : ℕ → M) (d n f i p h t x : ℕ)
    (hd : HF E o (s d)) (hn : HF E o (s n)) (hf : HF E o (s f))
    (hi : HF E o (s i)) (hp : HF E o (s p)) (hh : HF E o (s h))
    (ht : HF E o (s t)) (hx : HF E o (s x)) (hnat : E (s h) o) :
    holds E o V s (localTest d n f i p h t x) ↔
      Local E (s d) (s n) (s f) (s i) (s p) (s h) (s t) (s x) := by
  let v : Fin 8 → A := ![⟨s d,hd⟩,⟨s n,hn⟩,⟨s f,hf⟩,⟨s i,hi⟩,
    ⟨s p,hp⟩,⟨s h,hh⟩,⟨s t,ht⟩,⟨s x,hx⟩]
  letI : Nonempty A := ⟨v 0⟩
  have eq : ∀ l : Fin 8, s (![d,n,f,i,p,h,t,x] l) = (v l).val := by
    intro l
    fin_cases l <;> rfl
  exact (compileIff (V := V) (localF 0 1 2 3 4 5 6 7) _ s v eq).trans
    ((localReal v 0 1 2 3 4 5 6 7).trans
      (localAbs H ho C (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) hnat))

def body (G : GridReader) (w k x : ℕ) : Test :=
  .conj (.mem 5 w) (.conj (.mem 2 w) (.conj (.mem 1 w)
    (.conj (lookup G w 3 2 k) (.conj (localTest 6 5 4 3 2 1 0 x) (edgesTest G w 4 0)))))

def Witness (E : M → M → Prop) (o F k x d n f i p h t : M) :=
  E n o ∧ E p o ∧ E h o ∧ Entry E F k i p ∧ Local E d n f i p h t x ∧ Edges E F f t

include H ho C readG in
theorem bodyIff (s : ℕ → M) (w k x : ℕ) (hw : s w = o) (hk : E (s k) o)
    (hx : HF E o (s x)) (hd : HF E o (s 6)) (hn : HF E o (s 5)) (hf : HF E o (s 4))
    (hi : HF E o (s 3)) (hp : HF E o (s 2)) (hh : HF E o (s 1)) (ht : HF E o (s 0)) :
    holds E o V s (body G w k x) ↔
      Witness E o U.f (s k) (s x) (s 6) (s 5) (s 4) (s 3) (s 2) (s 1) (s 0) := by
  rw [body,holds,holds,holds,holds,holds,holds,holds,holds,hw,lookupIff U readG s w 3 2 k hw hk]
  have subT (a : E (s 1) o) (b : Local E (s 6) (s 5) (s 4) (s 3) (s 2) (s 1) (s 0) (s x)) :
      setIncl E (s 0) o := fun i e => (naturalFacts H ho _ a).1 i (b.2.2.2.2.2.1 i e)
  have loc := localTestIff H ho C (V := V) s 6 5 4 3 2 1 0 x hd hn hf hi hp hh ht hx
  constructor
  · rintro ⟨a,b,c,d,e,g⟩
    have l := (loc c).mp e
    exact ⟨a,b,c,d,l,(edgesIff H ho U readG (V := V) s w 4 0 hw hf (subT c l)).mp g⟩
  rintro ⟨a,b,c,d,l,g⟩
  exact ⟨a,b,c,d,(loc c).mpr l,(edgesIff H ho U readG (V := V) s w 4 0 hw hf (subT c l)).mpr g⟩

include H ho C in
theorem witnessIff (F k x : M) :
    (∃ d n f i p h t : A, Witness E o F k x d.val n.val f.val i.val p.val h.val t.val) ↔
    Diagram E o F k x := by
  constructor
  · rintro ⟨d,n,f,i,p,h,t,hn,hp,hh,e,⟨xd,tr,g,⟨into,inj⟩,v,s,pre⟩,ar⟩
    exact ⟨_,_,_,_,_,_,_,xd,tr,hn,g,into,inj,v,hp,e,hh,s,pre,ar⟩
  rintro ⟨d,n,f,i,p,h,t,xd,tr,hn,g,into,inj,v,hp,e,hh,s,pre,ar⟩
  have hd : HF E o d := C.subsetHF ⟨tr,n,hn,f,g,into,inj⟩ (fun _ => id)
  have hf := C.graphHF hd g fun a j q => natHF H ho ((naturalFacts H ho n hn).1 j (into a j q))
  have hi := natHF H ho ((naturalFacts H ho n hn).1 i (into x i v))
  have ht := C.subsetHF ⟨(naturalFacts H ho h hh).2.1,h,hh,inclusionInjection H (fun _ => id)⟩ s
  exact ⟨⟨d,hd⟩,⟨n,natHF H ho hn⟩,⟨f,hf⟩,⟨i,hi⟩,⟨p,natHF H ho hp⟩,
    ⟨h,natHF H ho hh⟩,⟨t,ht⟩,hn,hp,hh,e,⟨xd,tr,g,⟨into,inj⟩,v,s,pre⟩,ar⟩

def diagramTest (G : GridReader) : Reader := fun w k x =>
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (body G (w+7) (k+7) (x+7))))))))

theorem diagramReader : Expected.diagramReader.{u} := by
  intro G
  refine ⟨diagramTest G,?_⟩
  intro M _ E H o ho C B U readG V s w k x hw hk hx
  rw [← witnessIff H ho C]
  simp only [diagramTest,exIff]
  iterate 7
    apply exists_congr
    intro
  rename_i d n f i p h t
  exact bodyIff H ho C U readG (V := V)
    (push (push (push (push (push (push (push s d.val) n.val) f.val) i.val) p.val) h.val) t.val)
    (w+7) (k+7) (x+7) hw hk hx d.property n.property f.property i.property p.property h.property t.property

end PC2D1.FND06.ThinArithmetic
