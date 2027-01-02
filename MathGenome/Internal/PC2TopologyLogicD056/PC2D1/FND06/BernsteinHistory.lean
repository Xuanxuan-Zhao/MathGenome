import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BernsteinHistory

namespace PC2D1.FND06.Bernstein
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible CountableLevels
universe u
namespace History
open Test
noncomputable section
variable {A : Forms} {M : Type u} [Nonempty M]
structure Run (A : Forms) (M : Type u) [Nonempty M] extends World A M where
  a : M
  y : M
  quant : Quantifiers.{u}

namespace Run
variable (B : Run A M)
abbrev V := oracles B.E B.r B.x B.d B.f B.g B.a B.y
abbrev ev := holds B.E B.o B.V
abbrev name := graphValue B.E B.e
abbrev levelM := ↥({z | B.E z B.m} : Set M)
abbrev D (x : M) := setIncl B.E x B.o ∧ B.E x B.m
abbrev pick (l : Bool) := ReadRow B.E B.e (if l then B.g else B.f)
variable {i j x y : M}
lemma nat (h : B.name i x) : B.E i B.o := (B.diag.2.1.1.1 i).mpr ⟨x,h⟩
lemma inside (h : B.name i x) : B.E x B.m :=
  (B.diag.2.2.1 x).mpr ⟨i,B.nat h,h⟩
lemma total (h : B.E i B.o) : ∃ x, B.name i x := (B.diag.2.1.1.1 i).mp h
lemma unique (h : B.name i x) (k : B.name i y) : x = y :=
  (B.diag.2.1.1.2 i (B.nat h)).unique h k
lemma bounded {b} (h : B.pick b x y) : B.E y B.m := by
  obtain ⟨_,_,_,k,_⟩ := h
  exact B.inside k
def obj (h : B.name i x) : B.levelM := ⟨x,B.inside h⟩
instance : Nonempty B.levelM := ⟨B.obj B.ir⟩

variable {s : ℕ → M} {w : ℕ}
lemma allI (sw : s w = B.o) (p) : B.ev s (allNat w p) ↔
    ∀ i, B.E i B.o → B.ev (push s i) p :=
  (B.quant B.H B.ho sw p).2
lemma exI (sw : s w = B.o) (p) : B.ev s (someNat w p) ↔
    ∃ i, B.E i B.o ∧ B.ev (push s i) p :=
  (B.quant B.H B.ho sw p).1
lemma impI (s : ℕ → M) (p q) : B.ev s (implies p q) ↔ (B.ev s p → B.ev s q) := by
  simp [ev,implies,Test.holds]
lemma iffI (s : ℕ → M) (p q) : B.ev s (iffTest p q) ↔ (B.ev s p ↔ B.ev s q) := by
  exact (and_congr (B.impI s p q) (B.impI s q p)).trans iff_iff_implies_and_implies.symm
lemma andI {p q P Q} (h : B.ev s p ↔ P) (k : P → (B.ev s q ↔ Q)) :
    B.ev s (.conj p q) ↔ P ∧ Q :=
  ⟨fun a => ⟨h.mp a.1,(k (h.mp a.1)).mp a.2⟩,fun a => ⟨h.mpr a.1,(k a.1).mpr a.2⟩⟩
lemma guardI {p q P Q} (h : B.ev s p ↔ P) (k : P → (B.ev s q ↔ Q)) :
    B.ev s (implies p q) ↔ (P → Q) := by
  rw [B.impI,h]
  exact ⟨fun a b => (k b).mp (a b),fun a b => (k b).mpr (a b)⟩

lemma allObj (sw : s w = B.o) {p} {P : M → Prop}
    (h : ∀ i x, B.name i x → (B.ev (push s i) p ↔ P x)) :
    B.ev s (allNat w p) ↔ ∀ x, B.E x B.m → P x := by
  rw [B.allI sw]
  constructor
  · intro a x hx
    obtain ⟨i,hi,k⟩ := (B.diag.2.2.1 x).mp hx
    exact (h i x k).mp (a i hi)
  · intro a i hi
    obtain ⟨x,k⟩ := B.total hi
    exact (h i x k).mpr (a x (B.inside k))

lemma exObj (sw : s w = B.o) {p} {P : M → Prop}
    (h : ∀ i x, B.name i x → (B.ev (push s i) p ↔ P x)) :
    B.ev s (someNat w p) ↔ ∃ x, B.E x B.m ∧ P x := by
  rw [B.exI sw]
  constructor
  · rintro ⟨i,hi,a⟩
    obtain ⟨x,k⟩ := B.total hi
    exact ⟨x,B.inside k,(h i x k).mp a⟩
  · rintro ⟨x,hx,a⟩
    obtain ⟨i,hi,k⟩ := (B.diag.2.2.1 x).mp hx
    exact ⟨i,hi,(h i x k).mpr a⟩

end Run
def atom (C : Compiler.{u}) {n} (φ : Form (Fin n)) (r : Fin n → ℕ) (w : ℕ) :=
  Classical.choose (C n φ r w)

variable (B : Run A M) (C : Compiler.{u}) {s : ℕ → M} {w a b r : ℕ} {x y : M}
lemma atomI (sw : s w = B.o) {n} (φ : Form (Fin n)) (regs : Fin n → ℕ)
    (z : Fin n → B.levelM) (hz : ∀ k, B.name (s (regs k)) (z k).val) :
    B.ev s (atom C φ regs w) ↔ Core.satisfies (sub B.E {z | B.E z B.m}) φ z :=
  Classical.choose_spec (C n φ regs w) (V := B.V) B.H B.ho B.diag rfl sw z hz

lemma realI (sw : s w = B.o) (hx : B.name (s a) x) :
    B.ev s (atom C A.realF ![a] w) ↔ setIncl B.E x B.o :=
  (atomI B C sw _ _ ![B.obj hx] (by intro k; fin_cases k; exact hx)).trans
    (B.atoms.1 _)


lemma goodI (sw : s w = B.o) (hx : B.name (s a) x) (dx : setIncl B.E x B.o) :
    B.ev s (atom C A.goodF ![a] w) ↔ Good B.E B.o x :=
  (atomI B C sw _ _ ![B.obj hx] (by intro k; fin_cases k; exact hx)).trans
    (B.atoms.2.1 _ dx)

lemma pathI (sw : s w = B.o) (hx : B.name (s a) x) (hy : B.name (s b) y)
    (dx : setIncl B.E x B.o) (dy : setIncl B.E y B.o) :
    B.ev s (atom C A.pathF ![a,b] w) ↔ Path B.E B.o x y :=
  (atomI B C sw _ _ ![B.obj hx,B.obj hy] (by intro k; fin_cases k; exact hx; exact hy)).trans
    (B.atoms.2.2.1 _ _ dx dy)

lemma orderI (sw : s w = B.o) (hr : B.name (s r) B.r)
    (hx : B.name (s a) x) (hy : B.name (s b) y)
    (dx : setIncl B.E x B.o) (dy : setIncl B.E y B.o) :
    B.ev s (atom C A.orderF ![r,a,b] w) ↔ B.R x y :=
  (atomI B C sw _ _ ![B.obj hr,B.obj hx,B.obj hy]
    (by intro k; fin_cases k; exact hr; exact hx; exact hy)).trans
    (B.atoms.2.2.2 _ _ _ rfl dx dy)

def equalT (w a b : ℕ) := allNat w (iffTest (.bit 2 0 (a+1)) (.bit 2 0 (b+1)))

lemma equalI (sw : s w = B.o) (hx : B.name (s a) x) (hy : B.name (s b) y) :
    B.ev s (equalT w a b) ↔ x = y := by
  have edge (i z) (h : B.name i z) (a : ℕ) (x) (k : B.name (s a) x) :
      B.ev (push s i) (.bit 2 0 (a+1)) ↔ B.E z x := by
    change (B.E i B.o ∧ B.E (s a) B.o ∧ graphValue B.E B.d i (s a)) ↔ _
    rw [and_iff_right (B.nat h),and_iff_right (B.nat k)]
    exact B.diag.2.2.2 _ _ _ _ h k
  refine (B.allObj sw (P := fun z => B.E z x ↔ B.E z y) ?_).trans ?_
  · intro i z h
    rw [B.iffI,edge i z h a x hx,edge i z h b y hy]
  · constructor
    · intro h
      apply (extensionalitySemantics B.E).mp (B.H _ (by simp [memZF]))
      intro z
      exact ⟨fun k => (h z (B.diag.1 _ (B.inside hx) z k)).mp k,
        fun k => (h z (B.diag.1 _ (B.inside hy) z k)).mpr k⟩
    · rintro rfl z _
      exact Iff.rfl

def matchT (w a : ℕ) (p : Test) :=
  someNat w (.conj (equalT (w+1) 0 (a+1)) p)
lemma matchI (sw : s w = B.o) (hx : B.name (s a) x) (p) :
    B.ev s (matchT w a p) ↔ ∃ i, B.name i x ∧ B.ev (push s i) p := by
  rw [matchT,B.exI sw]
  constructor
  · rintro ⟨i,hi,h,k⟩
    obtain ⟨z,hz⟩ := B.total hi
    have e := (equalI B (s := push s i) (w := w+1) (a := 0) (b := a+1) sw hz hx).mp h
    exact ⟨i,e ▸ hz,k⟩
  · rintro ⟨i,hi,k⟩
    exact ⟨i,B.nat hi,(equalI B (s := push s i) (w := w+1) (a := 0)
      (b := a+1) sw hi hx).mpr rfl,k⟩

def raw (l : Bool) (a b : ℕ) := Test.bit (if l then 4 else 3) a b
lemma rawI (l : Bool) (ha : B.E (s a) B.o) (hb : B.E (s b) B.o) :
    B.ev s (raw l a b) ↔ graphValue B.E (if l then B.g else B.f) (s a) (s b) := by
  cases l <;> exact ⟨fun h => h.2.2,fun h => ⟨ha,hb,h⟩⟩

def rowT (w : ℕ) (l : Bool) (a b : ℕ) :=
  matchT w a (matchT (w+1) (b+1) (raw l 1 0))

lemma rowI (sw : s w = B.o) (l : Bool) (hx : B.name (s a) x) (hy : B.name (s b) y) :
    B.ev s (rowT w l a b) ↔ B.pick l x y := by
  rw [rowT,matchI B sw hx]
  have eq (i) := matchI B (s := push s i) (w := w+1) (a := b+1) sw hy (raw l 1 0)
  constructor
  · rintro ⟨i,hi,k⟩
    obtain ⟨j,hj,h⟩ := (eq i).mp k
    exact ⟨i,j,hi,hj,(rawI B (s := push (push s i) j) (a := 1) (b := 0) l
      (B.nat hi) (B.nat hj)).mp h⟩
  · rintro ⟨i,j,hi,hj,h⟩
    exact ⟨i,hi,(eq i).mpr ⟨j,hj,(rawI B (s := push (push s i) j) (a := 1) (b := 0)
      l (B.nat hi) (B.nat hj)).mpr h⟩⟩

def bothT (p : Bool → Test) := Test.conj (p false) (p true)
lemma bothI {p : Bool → Test} {P : Bool → Prop} (h : ∀ l, B.ev s (p l) ↔ P l) :
    B.ev s (bothT p) ↔ ∀ l, P l := by
  constructor
  · intro k l
    cases l
    · exact (h false).mp k.1
    · exact (h true).mp k.2
  · exact fun k => ⟨(h false).mpr (k false),(h true).mpr (k true)⟩

def allR (C : Compiler.{u}) (A : Forms) (w : ℕ) (p : Test) :=
  allNat w (implies (atom C A.realF ![0] (w+1)) p)
def exR (C : Compiler.{u}) (A : Forms) (w : ℕ) (p : Test) :=
  someNat w (.conj (atom C A.realF ![0] (w+1)) p)
lemma allRI (sw : s w = B.o) {p} {P : M → Prop}
    (h : ∀ i x, B.name i x → B.D x → (B.ev (push s i) p ↔ P x)) :
    B.ev s (allR C A w p) ↔ ∀ x, B.D x → P x := by
  refine (B.allObj sw (P := fun x => setIncl B.E x B.o → P x) ?_).trans ?_
  · intro i x hx
    exact B.guardI (realI B C (s := push s i) (w := w+1) (a := 0) sw hx)
      (fun d => h i x hx ⟨d,B.inside hx⟩)
  · exact ⟨fun k x d => k x d.2 d.1,fun k x m d => k x ⟨d,m⟩⟩

lemma exRI (sw : s w = B.o) {p} {P : M → Prop}
    (h : ∀ i x, B.name i x → B.D x → (B.ev (push s i) p ↔ P x)) :
    B.ev s (exR C A w p) ↔ ∃ x, B.D x ∧ P x := by
  refine (B.exObj sw (P := fun x => setIncl B.E x B.o ∧ P x) ?_).trans ?_
  · intro i x hx
    exact B.andI (realI B C (s := push s i) (w := w+1) (a := 0) sw hx)
      (fun d => h i x hx ⟨d,B.inside hx⟩)
  · exact ⟨fun ⟨x,m,d,h⟩ => ⟨x,⟨d,m⟩,h⟩,fun ⟨x,d,h⟩ => ⟨x,d.2,d.1,h⟩⟩

def cand (C : Compiler.{u}) (A : Forms) (w r t a : ℕ) :=
  Test.conj (.conj (atom C A.realF ![a] w)
    (.conj (.neg (atom C A.orderF ![r,a,t] w))
      (allR C A w (implies (atom C A.orderF ![r+1,0,t+1] (w+1))
        (bothT fun l => .neg (rowT (w+1) l 0 (a+1)))))))
    (atom C A.pathF ![t,a] w)

abbrev Run.available (B : Run A M) (t x : M) :=
  Free B.D B.R B.pick t x ∧ Path B.E B.o t x

variable {t : ℕ} {z : M}
lemma candI (sw : s w = B.o) (hr : B.name (s r) B.r) (ht : B.name (s t) z)
    (dz : B.D z) (hx : B.name (s a) x) (dx : B.D x) :
    B.ev s (cand C A w r t a) ↔ B.available z x := by
  refine B.andI ?_ (fun _ => pathI B C sw ht hx dz.1 dx.1)
  refine B.andI (P := B.D x) (iff_of_true ((realI B C sw hx).mpr dx.1) dx) ?_
  intro _
  refine B.andI (not_congr (orderI B C sw hr hx ht dx.1 dz.1)) ?_
  intro _
  apply allRI B C sw
  intro i u hu du
  apply B.guardI (orderI B C (s := push s i) (w := w+1) (r := r+1)
    (a := 0) (b := t+1) sw hr hu ht du.1 dz.1)
  intro _
  apply bothI B
  intro l
  exact not_congr (rowI B (s := push s i) (w := w+1) (a := 0) (b := a+1) sw l hu hx)

def firstT (C : Compiler.{u}) (A : Forms) (w r a : ℕ) (p q : Test) :=
  Test.conj p (allR C A w (implies q (.neg (atom C A.orderF ![r+1,0,a+1] (w+1)))))

lemma firstI (sw : s w = B.o) (hr : B.name (s r) B.r)
    (hx : B.name (s a) x) (dx : B.D x) {P : M → Prop} {p q}
    (bd : ∀ y, P y → B.D y) (hp : B.ev s p ↔ P x)
    (hq : ∀ i y, B.name i y → B.D y → (B.ev (push s i) q ↔ P y)) :
    B.ev s (firstT C A w r a p q) ↔ First B.R P x := by
  refine B.andI hp (fun _ => ?_)
  refine (allRI B C sw (P := fun y => P y → ¬ B.R y x) ?_).trans ?_
  · intro i y hy dy
    exact B.guardI (hq i y hy dy) fun _ =>
      not_congr (orderI B C (s := push s i) (w := w+1) (r := r+1) (a := 0)
        (b := a+1) sw hr hy hx dy.1 dx.1)
  · exact ⟨fun h y k => h y (bd y k) k,fun h y _ => h y⟩

def singleT (w t a : ℕ) (l : Bool) :=
  allNat w (iffTest (rowT (w+1) l (t+1) 0) (equalT (w+1) 0 (a+1)))
lemma singleI (sw : s w = B.o) (ht : B.name (s t) z) (hx : B.name (s a) x) (l) :
    B.ev s (singleT w t a l) ↔ ∀ y, B.pick l z y ↔ y = x := by
  refine (B.allObj sw (P := fun y => B.pick l z y ↔ y = x) ?_).trans ?_
  · intro i y hy
    rw [B.iffI]
    exact iff_congr
      (rowI B (s := push s i) (w := w+1) (a := t+1) (b := 0) sw l ht hy)
      (equalI B (s := push s i) (w := w+1) (a := 0) (b := a+1) sw hy hx)
  · constructor
    · intro h y
      exact ⟨fun k => (h y (B.bounded k)).mp k,fun k =>
        (h y (k.symm ▸ B.inside hx)).mpr k⟩
    · exact fun h y _ => h y

def emptyT (w t : ℕ) :=
  bothT fun l => allNat w (.neg (rowT (w+1) l (t+1) 0))
lemma emptyI (sw : s w = B.o) (ht : B.name (s t) z) :
    B.ev s (emptyT w t) ↔ ∀ l y, ¬ B.pick l z y := by
  apply bothI B
  intro l
  refine (B.allObj sw (P := fun y => ¬ B.pick l z y) ?_).trans ?_
  · intro i y hy
    exact not_congr (rowI B (s := push s i) (w := w+1) (a := t+1) (b := 0) sw l ht hy)
  · exact ⟨fun h y k => h y (B.bounded k) k,fun h y _ => h y⟩

def pairT (C : Compiler.{u}) (A : Forms) (w r t a b : ℕ) :=
  Test.conj (firstT C A w r a (cand C A w r t a) (cand C A (w+1) (r+1) (t+1) 0))
    (.conj (firstT C A w r b
      (.conj (cand C A w r t b) (.neg (equalT w b a)))
      (.conj (cand C A (w+1) (r+1) (t+1) 0) (.neg (equalT (w+1) 0 (a+1)))))
      (.conj (singleT w t a false) (singleT w t b true)))

abbrev Run.chosen (B : Run A M) (z x y : M) :=
  First B.R (B.available z) x ∧ First B.R (fun u => B.available z u ∧ u ≠ x) y ∧
    (∀ u, B.pick false z u ↔ u = x) ∧ (∀ u, B.pick true z u ↔ u = y)

lemma pairI (sw : s w = B.o) (hr : B.name (s r) B.r) (ht : B.name (s t) z)
    (dz : B.D z) (hx : B.name (s a) x) (dx : B.D x) (hy : B.name (s b) y) (dy : B.D y) :
    B.ev s (pairT C A w r t a b) ↔ B.chosen z x y := by
  have shift (i u) (h : B.name i u) (d : B.D u) :=
    candI B C (s := push s i) (w := w+1) (r := r+1) (t := t+1) (a := 0) sw hr ht dz h d
  refine B.andI (firstI B C sw hr hx dx (P := B.available z)
    (fun _ h => h.1.1) (candI B C sw hr ht dz hx dx) shift) (fun _ => ?_)
  refine B.andI (firstI B C sw hr hy dy (P := fun u => B.available z u ∧ u ≠ x)
    (fun _ h => h.1.1.1) ?_ ?_) (fun _ => ?_)
  · exact B.andI (candI B C sw hr ht dz hy dy) fun _ => not_congr (equalI B sw hy hx)
  · intro i u h d
    exact B.andI (shift i u h d) fun _ =>
      not_congr (equalI B (s := push s i) (w := w+1) (a := 0) (b := a+1) sw h hx)
  · exact B.andI (singleI B sw ht hx false) fun _ => singleI B sw ht hy true

def stepT (C : Compiler.{u}) (A : Forms) (w r t : ℕ) :=
  let g := atom C A.goodF ![t] w
  Test.conj (implies g (exR C A w (exR C A (w+1) (pairT C A (w+2) (r+2) (t+2) 1 0))))
    (implies (.neg g) (emptyT w t))

lemma stepI (sw : s w = B.o) (hr : B.name (s r) B.r) (ht : B.name (s t) z) (dz : B.D z) :
    B.ev s (stepT C A w r t) ↔ Step B.D B.R (Good B.E B.o) (Path B.E B.o) B.pick z := by
  have g := goodI B C sw ht dz.1
  refine B.andI (B.guardI g (fun _ => ?_)) (fun _ =>
    B.guardI (not_congr g) (fun _ => emptyI B sw ht))
  refine (exRI B C sw (P := fun x => ∃ y, B.D y ∧ B.chosen z x y) ?_).trans ?_
  · intro i x hx dx
    apply exRI B C (s := push s i) (w := w+1) sw
    intro j y hy dy
    exact pairI B C (s := push (push s i) j) (w := w+2) (r := r+2) (t := t+2)
      (a := 1) (b := 0) sw hr ht dz hx dx hy dy
  · exact ⟨fun ⟨x,_,y,_,h⟩ => ⟨x,y,h⟩,
      fun ⟨x,y,h⟩ => ⟨x,h.1.1.1.1,y,h.2.1.1.1.1.1,h⟩⟩

def uptoT (C : Compiler.{u}) (A : Forms) (w r t a : ℕ) :=
  implies (.neg (atom C A.orderF ![r,t,a] w)) (equalT w t a)
lemma uptoI (sw : s w = B.o) (hr : B.name (s r) B.r) (ht : B.name (s t) z)
    (dz : setIncl B.E z B.o) (hx : B.name (s a) B.x) :
    B.ev s (uptoT C A w r t a) ↔ B.R z B.x ∨ z = B.x := by
  rw [uptoT,B.impI,equalI B sw ht hx]
  have h := not_congr (orderI B C sw hr ht hx dz B.dx)
  exact (imp_congr h Iff.rfl).trans (by by_cases k : B.R z B.x <;> simp [k])

def tableEntry (C : Compiler.{u}) (A : Forms) (w r t b a : ℕ) :=
  bothT fun l => iffTest (raw l t b) (.conj (atom C A.realF ![t] w)
    (.conj (uptoT C A w r t a) (rowT w l t b)))

lemma entryI (sw : s w = B.o) (hr : B.name (s r) B.r) (ht : B.name (s t) z)
    (hy : B.name (s b) y) (hx : B.name (s a) B.x) :
    B.ev s (tableEntry C A w r t b a) ↔
      ∀ l : Bool, graphValue B.E (if l then B.g else B.f) (s t) (s b) ↔
        setIncl B.E z B.o ∧ (B.R z B.x ∨ z = B.x) ∧ B.pick l z y := by
  apply bothI B
  intro l
  rw [B.iffI]
  exact iff_congr (rawI B l (B.nat ht) (B.nat hy)) (B.andI (realI B C sw ht)
    fun d => B.andI (uptoI B C sw hr ht d hx) fun _ => rowI B sw l ht hy)

def tableT (C : Compiler.{u}) (A : Forms) :=
  allNat 2 (allNat 3 (tableEntry C A 4 3 1 0 2))

abbrev Run.start (B : Run A M) := init B.o B.i B.j

lemma tableI :
    B.ev B.start (tableT C A) ↔
      ∀ j k u v, B.name j u → B.name k v →
        ∀ l : Bool, graphValue B.E (if l then B.g else B.f) j k ↔
          setIncl B.E u B.o ∧ (B.R u B.x ∨ u = B.x) ∧ B.pick l u v := by
  rw [tableT,B.allI (w := 2) rfl]
  have eq (j k u v) (h : B.name j u) (h' : B.name k v) :=
    entryI B C (s := push (push B.start j) k) (w := 4) (r := 3) (t := 1)
      (b := 0) (a := 2) rfl B.ir h h' B.jx
  constructor
  · intro H j k u v h h'
    exact (eq j k u v h h').mp
      ((B.allI (s := push B.start j) (w := 3) rfl _).mp (H j (B.nat h)) k (B.nat h'))
  · intro H j hj
    rw [B.allI (w := 3) rfl]
    intro k hk
    obtain ⟨u,h⟩ := B.total hj
    obtain ⟨v,h'⟩ := B.total hk
    exact (eq j k u v h h').mpr (H j k u v h h')

def stagesT (C : Compiler.{u}) (A : Forms) :=
  allR C A 2 (implies (uptoT C A 3 2 0 1) (stepT C A 3 2 0))

lemma stagesI :
    B.ev B.start (stagesT C A) ↔
      ∀ t, B.E t B.m → setIncl B.E t B.o → B.R t B.x ∨ t = B.x →
        Step B.D B.R (Good B.E B.o) (Path B.E B.o) B.pick t := by
  refine (allRI B C (s := B.start) (w := 2) rfl
    (P := fun t => B.R t B.x ∨ t = B.x →
      Step B.D B.R (Good B.E B.o) (Path B.E B.o) B.pick t) ?_).trans ?_
  · intro i u hu du
    exact B.guardI (uptoI B C (s := push B.start i) (w := 3) (r := 2) (t := 0)
      (a := 1) rfl B.ir hu du.1 B.jx) fun _ =>
        stepI B C (s := push B.start i) (w := 3) (r := 2) (t := 0) rfl B.ir hu du
  · exact ⟨fun h t m d => h t ⟨d,m⟩,fun h t d => h t d.2 d.1⟩

def flagT (b : Bool) : Test := if b then .eq 0 0 else .neg (.eq 0 0)
def colorT (b : Bool) :=
  iffTest (matchT 2 0 (someNat 3 (raw true 0 1))) (flagT b)
lemma colorI (b : Bool) :
    B.ev B.start (colorT b) ↔
      ((∃ j k, B.name k B.x ∧ graphValue B.E B.g j k) ↔ b = true) := by
  rw [colorT,B.iffI,matchI B (s := B.start) (w := 2) (a := 0) rfl B.jx]
  apply iff_congr
  · constructor
    · rintro ⟨k,hk,h⟩
      obtain ⟨j,_,hj⟩ := (B.exI (s := push B.start k) (w := 3) rfl _).mp h
      exact ⟨j,k,hk,hj.2.2⟩
    · rintro ⟨j,k,hk,h⟩
      have hj : B.E j B.o := by
        obtain ⟨z,hz,q⟩ := h
        obtain ⟨i,l,hi,_,p⟩ := B.bg z hz
        exact ((pairEquality B.E B.H j k i l z z q p).mp rfl).1.symm ▸ hi
      exact ⟨k,hk,(B.exI (s := push B.start k) (w := 3) rfl _).mpr
        ⟨j,hj,hj,B.nat hk,h⟩⟩
  · cases b <;> simp [flagT,Run.ev,Test.holds]

def body (C : Compiler.{u}) (A : Forms) (b : Bool) :=
  Test.conj (tableT C A) (.conj (stagesT C A) (colorT b))

theorem compileHistory : Expected.{u} := by
  intro Q C A
  refine ⟨body C A,?_⟩
  intro M _ W b a y
  let U : Run A M := ⟨W,a,y,Q⟩
  exact U.andI (tableI U C) fun _ => U.andI (stagesI U C) fun _ => colorI U b

end
end History
end PC2D1.FND06.Bernstein

