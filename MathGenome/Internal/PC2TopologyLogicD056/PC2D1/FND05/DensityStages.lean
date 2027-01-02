import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DensityStages
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D01_07
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.Density
open TrueStages StageApprox Oracle Enumeration
noncomputable section
open Classical
open private cfind cAll from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D01_07

variable {α β : Type} [Primcodable α] [Primcodable β]
variable {S T B : Approx} {D C : Set ℕ}

def tab (f : ℕ → β) (n : ℕ) := (List.range n).map f

theorem cTab {f : α → ℕ → β} {b : α → ℕ}
    (hb : Computable b) (hf : Computable₂ f) :
    Computable fun x => tab (f x) (b x) := by
  let g := fun (x : α) (p : ℕ × List β) => p.2 ++ [f x p.1]
  have hg : Computable₂ g := Computable.list_concat.comp (Computable.snd.comp .snd)
    (hf.comp .fst (Computable.fst.comp .snd))
  apply (Computable.nat_rec hb (.const []) hg).of_eq
  intro x
  induction b x with
  | zero => rfl
  | succ n ih => simp [g,ih,tab,List.range_succ]

omit [Primcodable β] in
theorem tab_get (f : ℕ → β) (n i : ℕ) :
    (tab f n)[i]? = if i < n then some (f i) else none := by
  by_cases h : i < n
  · simp [tab,h]
  · rw [List.getElem?_eq_none (by simpa [tab] using Nat.le_of_not_lt h), ite_eq_right h]

def E (p : α → Prop) := Computable fun x => @decide (p x) (Classical.propDecidable _)

theorem mkE {p : α → Prop} {f : α → Bool} (hf : Computable f)
    (h : ∀ x, f x = true ↔ p x) : E p :=
  hf.of_eq fun x => Bool.eq_iff_iff.mpr ((h x).trans (by simp))

theorem E.and {p q : α → Prop} (hp : E p) (hq : E q) : E fun x => p x ∧ q x :=
  mkE (Primrec.and.to_comp.comp hp hq) (by simp)
theorem E.neg {p : α → Prop} (hp : E p) : E fun x => ¬p x :=
  mkE (Primrec.not.to_comp.comp hp) (by simp)
theorem E.imp {p q : α → Prop} (hp : E p) (hq : E q) : E fun x => p x → q x :=
  mkE (Primrec.or.to_comp.comp hp.neg hq) (by simp [imp_iff_not_or])
theorem E.or {p q : α → Prop} (hp : E p) (hq : E q) : E fun x => p x ∨ q x :=
  mkE (Primrec.or.to_comp.comp hp hq) (by simp)
theorem E.all {p : α → ℕ → Prop} {b : α → ℕ} (hb : Computable b)
    (h : E fun x : α × ℕ => p x.1 x.2) : E fun x => ∀ i < b x, p x i :=
  mkE (cAll (f := fun x i => @decide (p x i) (Classical.propDecidable _)) h hb) (by simp)
theorem E.ex {p : α → ℕ → Prop} {b : α → ℕ} (hb : Computable b)
    (h : E fun x : α × ℕ => p x.1 x.2) : E fun x => ∃ i < b x, p x i := by
  simpa only [not_forall,not_imp,not_not,exists_prop] using (E.all (p := fun x i => ¬ p x i) hb h.neg).neg
theorem E.lt {a b : α → ℕ} (ha : Computable a) (hb : Computable b) :
    E fun x => a x < b x := mkE (Primrec.nat_lt.decide.to_comp.comp ha hb) (by simp)
theorem E.le {a b : α → ℕ} (ha : Computable a) (hb : Computable b) :
    E fun x => a x ≤ b x := mkE (Primrec.nat_le.decide.to_comp.comp ha hb) (by simp)
theorem E.eq {a b : α → β} [DecidableEq β] (ha : Computable a) (hb : Computable b) :
    E fun x => a x = b x := mkE (Primrec.beq.to_comp.comp ha hb) (by simp)

theorem cLongest {b : α → ℕ} {p : α → ℕ → Prop} (hb : Computable b)
    (h : E fun x : α × ℕ => p x.1 x.2) :
    Computable fun x => longest (b x) (p x) := by
  have he := (E.eq (Computable.snd (α := α) (β := ℕ)) (hb.comp .fst)).or h.neg
  unfold E at he
  exact cfind (fun x i => i = b x ∨ ¬p x i) (fun x => ⟨_,.inl rfl⟩)
    he.to₂ (by simp)

theorem cPeak {b : α → ℕ} {f : α → ℕ → ℕ} (hb : Computable b)
    (hf : Computable₂ f) : Computable fun x => peak (f x) (b x) := by
  let g := fun (x : α) (p : ℕ × ℕ) => max p.2 (f x p.1)
  have hg : Computable₂ g := Primrec.nat_max.to_comp.comp (Computable.snd.comp .snd)
    (hf.comp .fst (Computable.fst.comp .snd))
  apply (Computable.nat_rec hb (.const 0) hg).of_eq
  intro x
  induction b x with
  | zero => rfl
  | succ n ih => simp [g,ih,peak]

theorem prUse : Primrec aUse := by
  let f := fun (_ : Log) (p : (ℕ × Bool) × ℕ) =>
    max (cond (p.1.1 % 2 == 0) (p.1.1 / 2 + 1) 0) p.2
  have hf : Primrec₂ f := by
    have a : Primrec (fun x : Log × (ℕ × Bool) × ℕ => x.2.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp .snd)
    exact Primrec.nat_max.comp (Primrec.cond
      (Primrec.beq.comp (Primrec.nat_mod.comp a (.const 2)) (.const 0))
      (Primrec.succ.comp (Primrec.nat_div.comp a (.const 2))) (.const 0)) (Primrec.snd.comp .snd)
  exact Primrec.list_foldr .id (.const 0) hf

def Realized (a : α → Answers) : Prop :=
  ∃ (γ : Type) (inst : Primcodable γ), letI := inst
    ∃ (r : γ → Answers) (u : α → γ),
    Primrec₂ r ∧ Computable u ∧ ∀ x, a x = r (u x)

theorem realizedCut {X : α → Set ℕ} {b : α → ℕ}
    (h : Computable₂ fun x => bit (X x)) (hb : Computable b) :
    Realized fun x => cut (X x) (b x) := by
  refine ⟨List Bool,inferInstance,fun l n => l[n]?,_,Primrec.list_getElem?,cTab hb h,?_⟩
  intro x
  funext n
  exact (tab_get _ _ _).symm

variable {a d : α → Answers}
theorem Realized.split' (ha : Realized a) (hd : Realized d) :
    Realized fun x => split (a x) (d x) := by
  obtain ⟨γ,ig,r,u,hr,hu,ea⟩ := ha
  obtain ⟨δ,id',t,v,ht,hv,ed⟩ := hd
  let := ig
  let := id'
  refine ⟨γ × δ,inferInstance,fun p => split (r p.1) (t p.2),_,?_,hu.pair hv,
    fun x => by simp [ea,ed]⟩
  exact Primrec.cond (Primrec.beq.comp (Primrec.nat_mod.comp .snd (.const 2)) (.const 0))
    (hr.comp (Primrec.fst.comp .fst) (Primrec.nat_div.comp .snd (.const 2)))
    (ht.comp (Primrec.snd.comp .fst) (Primrec.nat_div.comp .snd (.const 2)))

theorem Realized.run (ha : Realized a) {i j s : α → ℕ}
    (hi : Computable i) (hj : Computable j) (hs : Computable s) :
    Computable (fun x => bounded (i x) (a x) (j x) (s x)) ∧
    Computable (fun x => aUse (stage (i x) (a x) (j x) (s x)).log) := by
  obtain ⟨γ,ig,r,u,hr,hu,ea⟩ := ha
  let := ig
  have z := (uniform r hr).2.to_comp.comp (hi.pair (hu.pair (hj.pair hs)))
  constructor
  · apply (output_pr.to_comp.comp z).of_eq
    intro x
    rw [ea]
    exact (correspondence ..).2
  · apply (prUse.to_comp.comp (Computable.snd.comp z)).of_eq
    intro x
    dsimp
    rw [ea,(correspondence ..).1]
    rfl

def Access (F : β → Approx) : Prop :=
  ∀ {γ : Type} [Primcodable γ] {u : γ → β} {s j : γ → ℕ},
    Computable u → Computable s → Computable j → Computable fun x => bit (F (u x) (s x)) (j x)

variable {F : β → Approx} {u : α → β} {s i y : α → ℕ}

theorem realizeN (h : Presentation S D) (hf : Access F)
    (hu : Computable u) (hs : Computable s) :
    Realized fun x => testN S (F (u x)) (s x) :=
  (realizedCut (X := fun x => F (u x) (s x))
    (hf (hu.comp .fst) (hs.comp .fst) .snd) hs).split'
    (realizedCut (X := fun x => S (s x)) (h.1.comp (hs.comp .fst) .snd) ((cLength h).comp hs))

theorem cEll (h : Presentation S D) (g : Presentation T C) (hf : Access F)
    (hu : Computable u) (hs : Computable s) (hi : Computable i) :
    Computable fun x => ell S T (F (u x)) (s x) (i x) := by
  unfold ell
  apply cLongest
  · exact (Computable.cond (Primrec.nat_le.decide.to_comp.comp
      (Primrec.nat_double.to_comp.comp hi) hs) hs (.const 0)).of_eq (by simp)
  exact E.eq ((realizeN h hf (hu.comp .fst) (hs.comp .fst)).run
    (hi.comp .fst) .snd (hs.comp .fst)).1 (Computable.option_some.comp
      ((Primrec.dom_bool Bool.toNat).to_comp.comp (g.1.comp (hs.comp .fst) .snd)))

theorem cK (h : Presentation S D) (hf : Access F)
    (hu : Computable u) (hs : Computable s) (hi : Computable i) :
    Computable fun x => k S (F (u x)) (s x) (i x) := by
  unfold k
  apply cLongest
  · exact (Computable.cond (Primrec.nat_le.decide.to_comp.comp
      (Primrec.nat_double_succ.to_comp.comp hi) hs) hs (.const 0)).of_eq (by simp)
  have hr : Realized (fun x : α × ℕ => cut (S (s x.1)) (lengthAt S (s x.1))) :=
    realizedCut (h.1.comp (hs.comp (Computable.fst.comp .fst)) .snd)
      ((cLength h).comp (hs.comp .fst))
  exact E.eq (hr.run (hi.comp .fst) .snd (hs.comp .fst)).1 (Computable.option_some.comp
    ((Primrec.dom_bool Bool.toNat).to_comp.comp (hf (hu.comp .fst) (hs.comp .fst) .snd)))

theorem cR (h : Presentation S D) (g : Presentation T C) (hf : Access F)
    (hu : Computable u) (hs : Computable s) (hi : Computable i) :
    Computable fun x => restraint S T (F (u x)) (s x) (i x) := by
  unfold restraint
  apply cPeak (cEll h g hf hu hs hi)
  exact ((realizeN h hf (hu.comp .fst) (hs.comp .fst)).run
    (hi.comp .fst) .snd (hs.comp .fst)).2

theorem cAnc (h : Presentation S D) (hs : Computable s) (hi : Computable i) :
    E fun x => ancestor S (s x) (i x) :=
  mkE ((cAncestor h).comp hs hi) (by simp [bit])

theorem cMark (h : Presentation S D) (hf : Access F)
    (hu : Computable u) (hs : Computable s) (hi : Computable i) (hy : Computable y) :
    E fun x => marked S (k S (F (u x))) (s x) (i x) (y x) := by
  unfold marked
  apply E.and (E.lt hy (cK h hf hu hs hi))
  apply E.all hs
  exact (cAnc h .snd (hs.comp .fst)).imp
    (E.lt (hy.comp .fst) (cK h hf (hu.comp .fst) .snd (hi.comp .fst))).neg

theorem cPos (hs : Computable s) (hi : Computable i) (hy : Computable y) :
    Computable fun x => pos (s x) (i x) (y x) :=
  Computable.succ.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp hs hs) hs) (Primrec.nat_mul.to_comp.comp hi hs)) hy)

theorem cRest (h : Presentation S D) (g : Presentation T C) (hf : Access F)
    (hu : Computable u) (hs : Computable s) (hi : Computable i) (hx : Computable y) :
    E fun x => ∀ v < s x, ancestor S v (s x) →
      ∀ j < i x+1, restraint S T (F (u x)) v j ≤ y x := by
  apply E.all hs
  apply E.imp (cAnc h .snd (hs.comp .fst))
  apply E.all (Computable.succ.comp (hi.comp .fst))
  exact E.le (cR h g hf (hu.comp (Computable.fst.comp .fst)) (Computable.snd.comp .fst) .snd)
    (hx.comp (Computable.fst.comp .fst))

theorem cPerm (h : Presentation S D) (g : Presentation T C) (hf : Access F)
    (hu : Computable u) (hs : Computable s) (hx : Computable y) :
    E fun x => permitted S T (k S (F (u x))) (restraint S T (F (u x))) (s x) (y x) := by
  unfold permitted
  apply E.ex hs
  apply E.and (cAnc h .snd (hs.comp .fst))
  apply E.ex Computable.snd
  apply E.ex (Computable.snd.comp .fst)
  have a : Computable (fun x : ((α × ℕ) × ℕ) × ℕ => x.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp .fst)
  have t : Computable (fun x : ((α × ℕ) × ℕ) × ℕ => x.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp .fst)
  have j : Computable (fun x : ((α × ℕ) × ℕ) × ℕ => x.1.2) := Computable.snd.comp .fst
  apply E.and (cMark h hf (hu.comp a) t j .snd)
  apply E.and (E.eq (hx.comp a) (cPos t j .snd))
  apply E.and
  · exact mkE (g.1.comp (hs.comp a) .snd) (by simp [bit])
  apply E.and
  · apply E.neg
    exact mkE (g.1.comp ((cParent h).comp (hs.comp a)) .snd) (by simp [bit])
  exact cRest h g hf (hu.comp a) (hs.comp a) j (hx.comp a)

abbrev History := List (List Bool)

def readRows (l : History) : Approx :=
  fun s => {j | ((l.getD s []).getD j false) = true}

theorem accessRows : Access readRows := by
  intro γ _ u s j hu hs hj
  apply ((Primrec.list_getD false).to_comp.comp
    ((Primrec.list_getD []).to_comp.comp hu hs) hj).of_eq
  intro x
  simp [bit,readRows]

def update (S T B : Approx) (s : ℕ) : Set ℕ :=
  {x | 0 < s ∧ (x ∈ B (s-1) ∨ permitted S T (k S B) (restraint S T B) s x)}

def cube (s : ℕ) := s*s*s

def row (S T : Approx) (l : History) :=
  tab (bit (update S T (readRows l) l.length)) (cube l.length)

theorem cRow (h : Presentation S D) (g : Presentation T C) :
    Computable (row S T) := by
  have L : Computable (@List.length (List Bool)) := Computable.list_length
  unfold row
  apply cTab (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp L L) L)
  apply Computable₂.mk
  change E fun x : History × ℕ => x.2 ∈ update S T (readRows x.1) x.1.length
  apply E.and (E.lt (.const 0) (L.comp .fst))
  apply E.or
  · exact accessRows .fst (Primrec.nat_sub.to_comp.comp (L.comp .fst) (.const 1)) .snd
  exact cPerm h g accessRows .fst (L.comp .fst) .snd

def history (S T : Approx) : ℕ → History
  | 0 => []
  | n+1 => history S T n ++ [row S T (history S T n)]

theorem cHistory (h : Presentation S D) (g : Presentation T C) :
    Computable (history S T) := by
  let f := fun (_ : ℕ) (p : ℕ × History) => p.2 ++ [row S T p.2]
  have hf : Computable₂ f := Computable.list_concat.comp (Computable.snd.comp .snd)
    ((cRow h g).comp (Computable.snd.comp .snd))
  apply (Computable.nat_rec .id (.const []) hf).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun l => l ++ [row S T l]) ih

def built (S T : Approx) : Approx := fun s => readRows (history S T (s+1)) s

theorem cBuilt (h : Presentation S D) (g : Presentation T C) :
    Computable₂ fun s => bit (built S T s) :=
  accessRows ((cHistory h g).comp (Computable.succ.comp .fst)) .fst .snd

@[simp] theorem histLen (S T : Approx) (s : ℕ) : (history S T s).length = s := by
  induction s <;> simp [history, *]

theorem prev (S T : Approx) {s t : ℕ} (ht : t < s) :
    readRows (history S T s) t = built S T t := by
  induction s, ht using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    rw [← ih]
    unfold readRows
    simp only [history,List.getD,List.getElem?_append_left (show t < (history S T s).length by
      simpa using hs)]

theorem samePerm {B' : Approx} {s x : ℕ} (e : ∀ t < s, B t = B' t)
    (p : permitted S T (k S B) (restraint S T B) s x) :
    permitted S T (k S B') (restraint S T B') s x := by
  have ek (t) (ht : t < s) (i) : k S B t i = k S B' t i := by
    unfold k
    rw [e t ht]
  have er (t) (ht : t < s) (i) : restraint S T B t i = restraint S T B' t i := by
    unfold restraint ell testN
    rw [e t ht]
  obtain ⟨t,ht,a,i,hi,y,hy,⟨m,n⟩,r,c,d,w⟩ := p
  refine ⟨t,ht,a,i,hi,y,hy,⟨by rwa [← ek t ht],?_⟩,r,c,d,?_⟩
  · intro v hv av
    rw [← ek v (hv.trans ht)]
    exact n v hv av
  · intro v hv av j hj
    rw [← er v hv]
    exact w v hv av j hj

theorem cubeMono : Monotone cube := fun _ _ h => Nat.mul_le_mul (Nat.mul_le_mul h h) h

theorem posLt {t s i y : ℕ} (ht : t < s) (hi : i < t) (hy : y < t) :
    pos t i y < cube s := by
  apply lt_of_lt_of_le _ (cubeMono (show t+1 ≤ s from ht))
  have := Nat.mul_le_mul_right t hi.le
  simp only [pos,cube,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem readBound (S T : Approx) (s x : ℕ) :
    x ∈ built S T s ↔ x < cube s ∧ x ∈ update S T (readRows (history S T s)) s := by
  change (((history S T (s+1)).getD s []).getD x false) = true ↔ _
  rw [history,List.getD,List.getD,List.getElem?_append_right (by simp)]
  simp only [histLen,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some,row,tab_get]
  by_cases hx : x < cube s <;> simp [hx,bit]

theorem initial (S T : Approx) : built S T 0 = ∅ := by
  ext x
  simp [readBound,cube]

theorem entries (S T : Approx) (s x : ℕ) :
    x ∈ built S T (s+1) ↔ x ∈ built S T s ∨
      permitted S T (k S (built S T)) (restraint S T (built S T)) (s+1) x := by
  have e : ∀ t < s+1, readRows (history S T (s+1)) t = built S T t :=
    fun _ ht => prev S T ht
  rw [readBound]
  simp only [update,Set.mem_ofPred_eq,Nat.zero_lt_succ,true_and,Nat.add_sub_cancel,
    e s (Nat.lt_succ_self s)]
  constructor
  · exact fun h => h.2.imp_right (samePerm e)
  rintro (m|m)
  · exact ⟨lt_of_lt_of_le ((readBound S T s x).mp m).1 (cubeMono (Nat.le_succ s)),.inl m⟩
  refine ⟨?_,.inr (samePerm (fun t ht => (e t ht).symm) m)⟩
  obtain ⟨t,ht,_,i,hi,y,hy,_,rfl,_⟩ := m
  exact posLt ht hi hy

theorem presentation (h : Presentation S D) (g : Presentation T C) :
    Presentation (built S T) (⋃ s, built S T s) := by
  refine ⟨cBuilt h g,fun s => (Set.finite_Iio (cube s)).subset
    (fun x m => ((readBound S T s x).mp m).1),?_,rfl⟩
  exact monotone_nat_of_le_succ fun s x m => (entries S T s x).mpr (.inl m)

theorem longest_le (b p) : longest b p ≤ b := Nat.find_min' _ (.inl rfl)

theorem longest_ok {b : ℕ} {p : ℕ → Prop} {j : ℕ} (h : j < longest b p) : p j :=
  by_contra fun n => Nat.find_min _ h (.inr n)

theorem peak_le {f : ℕ → ℕ} {n b : ℕ} (h : ∀ j < n, f j ≤ b) : peak f n ≤ b := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    exact max_le (ih fun j hj => h j (by omega)) (h n (by omega))

theorem aUse_le {l : Log} {X : Set ℕ} {s : ℕ} {d : Answers}
    (h : agrees (split (cut X s) d) l) : aUse l ≤ s := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons q l ih =>
    apply max_le _ (ih (fun z m => h z (List.mem_cons_of_mem _ m)))
    have e := h q (by simp)
    by_cases a : q.1 % 2 = 0
    · have b : q.1 / 2 < s := by
        by_contra n
        simp [split,cut,a,n] at e
      simpa [a] using Nat.succ_le_of_lt b
    · simp [a]

theorem bounds (S T B : Approx) (s i : ℕ) :
    ell S T B s i ≤ s ∧ k S B s i ≤ s ∧ restraint S T B s i ≤ s := by
  refine ⟨(longest_le _ _).trans (by split <;> omega),
    (longest_le _ _).trans (by split <;> omega),peak_le ?_⟩
  exact fun j _ => aUse_le (stage_agrees i (testN S B s) j s)

theorem marker_lt {s i y : ℕ} (m : marked S (k S B) s i y) : i < s ∧ y < s := by
  have a := m.1
  have b := lt_of_lt_of_le a (longest_le _ _)
  split at b <;> omega

theorem posGt (s i y : ℕ) : s < pos s i y := by
  have h : s ≤ s*s*s := by
    cases s with
    | zero => exact le_rfl
    | succ n =>
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
  unfold pos
  omega

theorem posOrder {s t i j y z : ℕ} (ht : t < s) (hj : j < t) (hz : z < t) :
    pos t j z < pos s i y := by
  have h := posLt ht hj hz
  unfold cube at h
  unfold pos
  unfold pos at h
  omega

theorem owner {s t i j y z : ℕ} (hi : i < s) (hy : y < s) (hj : j < t) (hz : z < t)
    (e : pos t j z = pos s i y) : t = s ∧ j = i ∧ z = y := by
  have eq : t = s := le_antisymm
    (le_of_not_gt fun h => (posOrder h hi hy).ne e.symm)
    (le_of_not_gt fun h => (posOrder h hj hz).ne e)
  subst t
  unfold pos at e
  have eq' : j = i := by
    rcases lt_trichotomy j i with h|h|h
    · have w := Nat.mul_le_mul_right s h
      rw [Nat.succ_mul] at w
      omega
    · exact h
    · have w := Nat.mul_le_mul_right s h
      rw [Nat.succ_mul] at w
      omega
  subst j
  exact ⟨rfl,rfl,by omega⟩

theorem coverage (S B : Approx) (s i y : ℕ) (h : y < k S B s i) :
    ∃ t, ancestor S t s ∧ marked S (k S B) t i y := by
  have p : ∃ t, ancestor S t s ∧ y < k S B t i :=
    ⟨s,⟨le_rfl,fun _ a b => by omega⟩,h⟩
  obtain ⟨a,m⟩ := Nat.find_spec p
  exact ⟨_,a,m,fun t ht b n => Nat.find_min p ht ⟨TrueStages.trans b a,n⟩⟩

theorem accessFixed {A : Set ℕ} (b : Presentation B A) : Access (fun _ : ℕ => B) := by
  intro γ _ u s j _ hs hj
  exact b.1.comp hs hj

theorem effN (h : Presentation S D) (g : Presentation T C)
    {A : Set ℕ} (b : Presentation B A) :
    Computable₂ (ell S T B) := by
  apply Computable₂.mk
  exact cEll (α := ℕ × ℕ) (F := fun _ : ℕ => B) (u := fun _ => 0)
    (s := Prod.fst) (i := Prod.snd) h g (accessFixed b) (.const 0) .fst .snd

theorem effP (h : Presentation S D)
    {A : Set ℕ} (b : Presentation B A) :
    Computable₂ (k S B) := by
  apply Computable₂.mk
  exact cK (α := ℕ × ℕ) (F := fun _ : ℕ => B) (u := fun _ => 0)
    (s := Prod.fst) (i := Prod.snd) h (accessFixed b) (.const 0) .fst .snd

theorem effR (h : Presentation S D) (g : Presentation T C)
    {A : Set ℕ} (b : Presentation B A) :
    Computable₂ (restraint S T B) := by
  apply Computable₂.mk
  exact cR (α := ℕ × ℕ) (F := fun _ : ℕ => B) (u := fun _ => 0)
    (s := Prod.fst) (i := Prod.snd) h g (accessFixed b) (.const 0) .fst .snd

theorem effM (h : Presentation S D)
    {A : Set ℕ} (b : Presentation B A) :
    Computable (fun p : ℕ × ℕ × ℕ => bit {y | marked S (k S B) p.1 p.2.1 y} p.2.2) := by
  change E (fun p : ℕ × ℕ × ℕ => marked S (k S B) p.1 p.2.1 p.2.2)
  exact cMark (α := ℕ × ℕ × ℕ) (F := fun _ : ℕ => B) (u := fun _ => 0)
    (s := Prod.fst) (i := fun p => p.2.1) (y := fun p => p.2.2) h (accessFixed b) (.const 0) .fst
    (Computable.fst.comp .snd) (Computable.snd.comp .snd)

theorem fresh (S B : Approx) : ∀ s i y, marked S (k S B) s i y →
    i < s ∧ y < s ∧ s < pos s i y ∧ y < pos s i y ∧
    ∀ t j z, marked S (k S B) t j z →
      (t < s → pos t j z < pos s i y) ∧
      (pos t j z = pos s i y → t = s ∧ j = i ∧ z = y) := by
  · intro s i y m
    obtain ⟨hi,hy⟩ := marker_lt m
    refine ⟨hi,hy,posGt ..,hy.trans (posGt ..),?_⟩
    intro t j z n
    obtain ⟨hj,hz⟩ := marker_lt n
    exact ⟨fun ht => posOrder ht hj hz,owner hi hy hj hz⟩

theorem unique (S B : Approx) : ∀ s t i y, ancestor S s t → marked S (k S B) s i y →
    marked S (k S B) t i y → s = t := by
  · intro s t i y anc m n
    exact anc.1.eq_or_lt.resolve_right fun lt => n.2 s lt anc m.1

theorem stagesOf (h : Presentation S D) (g : Presentation T C)
    {A : Set ℕ} (b : Presentation B A) (z : B 0 = ∅)
    (e : ∀ s x, x ∈ B (s+1) ↔ x ∈ B s ∨ permitted S T (k S B) (restraint S T B) (s+1) x) :
    Stages S T B := by
  exact ⟨effN h g b,effP h b,effR h g b,effM h b,z,e,bounds S T B, fresh S B, unique S B,coverage S B⟩

theorem approx (h : CE D) : ∃ S, Presentation S D := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨p,q⟩ := EnumConversions.stagesProof
  obtain ⟨f,m,r⟩ := q e
  refine ⟨WStage e,?_,f,m,r.symm⟩
  apply Computable₂.mk
  apply (p.decide.to_comp.comp ((Computable.const e).pair Computable.id)).of_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [bit]

theorem construct : Expected := by
  intro D C d c
  obtain ⟨S,h⟩ := approx d
  obtain ⟨T,g⟩ := approx c
  have b := presentation h g
  exact ⟨S,T,built S T,_,h,g,b,enumerableUnion _ _ b,
    stagesOf h g b (initial S T) (entries S T)⟩

end
end PC2D1.FND05.Density
