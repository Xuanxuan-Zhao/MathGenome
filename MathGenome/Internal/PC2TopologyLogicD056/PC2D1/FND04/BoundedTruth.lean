import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BoundedTruth
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ArithCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Graph

namespace PC2D1.FND04.BoundedTruth
open Arithmetic HilbertSyntax SyntaxCodes Pack Function
attribute [local instance] standard
set_option maxHeartbeats 1000000

theorem lookupPR : Primrec₂ lookup := by
  change Primrec (fun p : Env × ℕ => lookup p.1 p.2)
  exact Primrec.list_foldl (h := fun (p : Env × ℕ) (q : ℕ × ℕ × ℕ) =>
    if q.2.1 = p.2 then q.2.2 else q.1) .fst (.const 0)
    (Primrec.to₂ (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp .snd)) (Primrec.snd.comp .fst))
      (Primrec.snd.comp (Primrec.snd.comp .snd)) (Primrec.fst.comp .snd)))

def valT (l : Env) (t : Tm []) := t.realize (lookup l)
def valF (l : Env) : Fm [] → ℕ
  | .equal s t => if valT l s = valT l t then 1 else 0
  | .neg a => if valF l a = 1 then 0 else 1
  | .imp a b => if valF l a = 1 then valF l b else 1
  | _ => 0

def ev (l : Env) (c : ℕ) := valF l (parse [] c).2

theorem evPR : Primrec₂ ev := by
  suffices h : Primrec₂ (fun l c => (valT l (parse [] c).1,valF l (parse [] c).2)) from
    (Primrec.snd.comp h).to₂
  apply liftPR valT valF
  · intro X Y _ e q i h k
    exact h.bin k lookupPR
  · intro X Y _ e q n o s _ h
    cases o with
    | zero => exact Tracks.const 0
    | succ => exact (h 0).map Primrec.succ
    | add => exact (h 0).bin (h 1) Primrec.nat_add
    | mul => exact (h 0).bin (h 1) Primrec.nat_mul
  · intro X Y _ e q n r
    exact Fin.elim0 r.val
  · intro X Y _ e q s t h k
    simp only [valF]
    exact h.casesEq k (.const 1) (.const 0)
  · intro X Y _ e q a h
    simp only [valF]
    exact h.casesEq (.const 1) (.const 0) (.const 1)
  · intro X Y _ e q a b h k
    simp only [valF]
    exact h.casesEq (.const 1) k (.const 1)
  · intro X Y _ e q a i _ _ _
    simp only [valF]
    exact Tracks.const 0

theorem evaluation : Spec.evaluation := by
  classical
  refine ⟨ev,evPR,?_⟩
  intro l a h
  rw [ev,parseF]
  induction h with
  | eq s t =>
    simp [valF,valT,TrueInNat,Formula.toFOL,FOL.Formula.Realize]
    split_ifs <;> grind
  | neg h ih =>
    rw [valF,ih]
    simp [TrueInNat,Formula.toFOL,FOL.Formula.neg,FOL.Formula.Realize]
    split_ifs <;> grind
  | imp h g ih ig =>
    rw [valF,ih,ig]
    simp [TrueInNat,Formula.toFOL,FOL.Formula.Realize]
    split_ifs <;> grind

abbrev State := Env × ℕ
abbrev Run := State × ℕ

/- The tuple decoder consumes one projection per matching binder. The unused
   suffix is ignored. Pairing supplies a preimage for every head and tail. -/
def strip (u : Bool) (r : Run) : Run :=
  let c := r.1.2
  let d := if u then c else left (right c)
  let b := left (right (right d))
  let out := ((r.1.1 ++ [(left (right d),left r.2)],if u then b else left (right b)),right r.2)
  if left d = 8 then
    if u then out else if left c = 6 then out else r
  else r

theorem stripPR (u : Bool) : Primrec (strip u) := by
  have L := decodePR.1
  have R := decodePR.2
  have c : Primrec (fun r : Run => r.1.2) := Primrec.snd.comp .fst
  have d : Primrec (fun r : Run => if u then r.1.2 else left (right r.1.2)) := by
    cases u
    · exact L.comp (R.comp c)
    · exact c
  have b := L.comp (R.comp (R.comp d))
  have l := Primrec.list_append.comp (Primrec.fst.comp (Primrec.fst (α := State) (β := ℕ)))
    (Primrec.list_cons.comp ((L.comp (R.comp d)).pair (L.comp .snd)) (.const []))
  unfold strip
  cases u <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact Primrec.ite (Primrec.eq.comp (L.comp d) (.const 8))
      (Primrec.ite (Primrec.eq.comp (L.comp c) (.const 6))
        ((l.pair (L.comp (R.comp b))).pair (R.comp .snd)) .id) .id
  · exact Primrec.ite (Primrec.eq.comp (L.comp d) (.const 8))
      ((l.pair b).pair (R.comp .snd)) .id

def advance (u : Bool) (s : State) (n : ℕ) := ((strip u)^[s.2] (s,n)).1

theorem advancePR (u : Bool) : Primrec₂ (advance u) :=
  (Primrec.fst.comp (Primrec.nat_iterate (h := fun (_ : Run) => strip u)
    (Primrec.snd.comp .fst) .id ((stripPR u).comp Primrec.snd).to₂)).to₂

theorem lp (x y) : left (pack x y) = x := (decode x y).1
theorem rp (x y) : right (pack x y) = y := (decode x y).2

def bindQ (u : Bool) (i : ℕ) (a : Fm []) := if u then Formula.all i a else Formula.ex i a

theorem stripQ (u : Bool) (i : ℕ) (a : Fm []) (l : Env) (n : ℕ) :
    strip u ((l,form (bindQ u i a)),n) = ((l ++ [(i,left n)], form a),right n) := by
  cases u <;> simp [strip,bindQ,Formula.ex,form,payload,lp,rp]

theorem smallerQ (u : Bool) (i : ℕ) (a : Fm []) :
    form a < form (bindQ u i a) := by
  have hn (b : Fm []) : form b < form b.neg := by
    rw [form]
    exact lt_trans (smaller _ _ (by simp)) (bounds _ _).2
  have ha (b : Fm []) : form b < form (Formula.all i b) := by
    rw [form]
    exact lt_trans (smaller _ _ (by simp)) (bounds _ _).2
  cases u
  · exact lt_trans (hn a) (lt_trans (ha a.neg) (hn _))
  · exact ha a

def Stops (u : Bool) (a : Fm []) :=
  ∀ l n, strip u ((l,form a),n) = ((l,form a),n)

theorem stopMatrix {a} (h : Matrix a) (u) : Stops u a := by
  have ne {b} (g : Matrix b) : left (form b) ≠ 8 := by
    cases g <;> simp [form,lp]
  intro l n
  cases u
  · cases h with
    | neg g => simp [strip,form,payload,lp,rp,ne g]
    | _ => simp [strip,form,payload,lp,rp,ite_self]
  · simp [strip,ne h]

theorem stopNext {a u k} (h : Prenex (!u) k a) : Stops u a := by
  generalize hu : (!u) = v at h
  cases h with
  | matrix g => exact stopMatrix g u
  | more x xs g =>
    subst v
    intro l n
    cases u <;> simp [block,allBlock,exBlock,strip,Formula.ex,form,lp,rp,payload]

def quant (u : Bool) (P : ℕ → Prop) := if u then ∀ n, P n else ∃ n, P n

theorem quantCongr (u) {P Q} (h : ∀ n : ℕ, P n ↔ Q n) : quant u P ↔ quant u Q := by
  rw [show P = Q from funext fun i => propext (h i)]

theorem pairQuant (u) (P : ℕ → ℕ → Prop) :
    quant u (fun n => P (left n) (right n)) ↔ quant u (fun x => quant u (P x)) := by
  cases u
  · change (∃ n, P (left n) (right n)) ↔ ∃ x y, P x y
    exact ⟨fun ⟨n,h⟩ => ⟨_,_,h⟩, fun ⟨x,y,h⟩ => ⟨pack x y, by rwa [lp,rp]⟩⟩
  · change (∀ n, P (left n) (right n)) ↔ ∀ x y, P x y
    exact ⟨fun h x y => by simpa only [lp,rp] using h (pack x y),fun h _ => h _ _⟩

theorem lookupSnoc (l : Env) (i v : ℕ) :
    lookup (l ++ [(i,v)]) = update (lookup l) i v := by
  funext j
  simp [lookup,List.foldl_append,update,eq_comm]

theorem bindSat (u i a ρ) :
    TrueInNat (bindQ u i a) ρ ↔ quant u (fun v => TrueInNat a (update ρ i v)) := by
  cases u <;> simp [TrueInNat,bindQ,quant,Formula.ex,Formula.toFOL,
    FOL.Formula.neg,FOL.Formula.Realize]

theorem transfer (u : Bool) (a : Fm []) (stop : Stops u a) (P : State → Prop)
    (ok : ∀ l, P (l,form a) ↔ TrueInNat a (lookup l)) (xs : List ℕ) (l : Env)
    (fuel : ℕ) (hf : form (block u xs a) ≤ fuel) :
    quant u (fun n => P (((strip u)^[fuel] ((l,form (block u xs a)),n)).1)) ↔
      TrueInNat (block u xs a) (lookup l) := by
  induction xs generalizing l fuel with
  | nil =>
    rw [show block u [] a = a by cases u <;> rfl]
    simp only [iterate_fixed (stop l _),ok]
    cases u <;> simp [quant]
  | cons x xs ih =>
    rw [show block u (x :: xs) a = bindQ u x (block u xs a) by cases u <;> rfl] at *
    have lt := lt_of_lt_of_le (smallerQ u x (block u xs a)) hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [iterate_succ_apply,stripQ,bindSat]
      let R := fun v n => P (((strip u)^[fuel] ((l ++ [(x,v)],form (block u xs a)),n)).1)
      refine (pairQuant u R).trans (quantCongr u fun v => ?_)
      rw [← lookupSnoc]
      exact ih _ fuel (by omega)

def game (f : Env → ℕ → ℕ) : ℕ → Bool → State → Prop
  | 0, _, s => f s.1 s.2 = 1
  | k+1, u, s => quant u fun n => game f k (!u) (advance u s n)

theorem correct (f : Env → ℕ → ℕ)
    (hf : ∀ l a, Matrix a → (f l (form a) = 1 ↔ TrueInNat a (lookup l)))
    {u k a} (h : Prenex u k a) (l : Env) (m : ℕ) (hm : k ≤ m) :
    game f m u (l,form a) ↔ TrueInNat a (lookup l) := by
  induction h generalizing l m with
  | @matrix u k a g =>
    clear hm
    induction m generalizing u with
    | zero => exact hf l a g
    | succ m ih =>
      simp only [game,advance,iterate_fixed (stopMatrix g u l _),ih]
      cases u <;> simp [quant]
  | @more u k a x xs g ih =>
    cases m with
    | zero => omega
    | succ m =>
      exact transfer u a (stopNext g) (game f m (!u)) (fun l => ih l m (by omega))
        (x :: xs) l _ le_rfl

open Graph

def restrictEnv (n : ℕ) (ρ : ℕ → ℕ) (i : Fin n) := ρ i.val

theorem definable (f : Env → ℕ → ℕ) (hf : Primrec₂ f) (k : ℕ) (u : Bool)
    {n : ℕ} (s : (Fin n → ℕ) → State) (hs : Primrec s) :
    ∃ a : Extended, (∀ i ∈ a.fv, i < n) ∧
      ∀ ρ : ℕ → ℕ, a.holds (meaning std) ρ ↔ game f k u (s (restrictEnv n ρ)) := by
  induction k generalizing u n with
  | zero =>
    obtain ⟨p,hp⟩ := (PRScheme.tuple_iff (fun x => f (s x).1 (s x).2)).mpr
      (hf.comp (Primrec.fst.comp hs) (Primrec.snd.comp hs))
    obtain ⟨q,hq⟩ := (PRScheme.tuple_iff (fun _ : Fin n → ℕ => 1)).mpr (.const 1)
    let args := fun i : Fin n => Expr.var i.val
    refine ⟨.eq (.call p args) (.call q args),?_,?_⟩
    · intro i hi
      simp [Extended.fv,Expr.fv,args] at hi
      obtain ⟨j,rfl⟩ := hi
      exact j.isLt
    · intro ρ
      have eq (t : PRScheme n) : meaning std t (restrictEnv n ρ) = t.eval (restrictEnv n ρ) :=
        ((relMeaning std t _ _).mp (standardRel t _)).symm
      change meaning std p (restrictEnv n ρ) = meaning std q (restrictEnv n ρ) ↔ _
      rw [eq,eq,hp,hq]
      rfl
  | succ k ih =>
    let drop := fun (x : Fin (n+1) → ℕ) (i : Fin n) => x i.castSucc
    have hd : Primrec drop := Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr
      (fun i => Primrec.fin_app.comp .id (.const i.castSucc))).swap
    let next := fun x => advance u (s (drop x)) (x (Fin.last n))
    have hn : Primrec next := (advancePR u).comp (hs.comp hd)
      (Primrec.fin_app.comp .id (.const _))
    obtain ⟨a,ha,h⟩ := ih (!u) next hn
    refine ⟨if u then .all n a else .neg (.all n a.neg),?_,?_⟩
    · intro i hi
      have e : i ≠ n ∧ i ∈ a.fv := by
        cases u <;> simpa [Extended.fv] using hi
      have := ha i e.2
      omega
    · intro ρ
      have he (v : ℕ) : next (restrictEnv (n+1) (update ρ n v)) =
          advance u (s (restrictEnv n ρ)) v := by
        have de : drop (restrictEnv (n+1) (update ρ n v)) = restrictEnv n ρ := by
          funext i
          exact update_of_ne (show i.val ≠ n by omega) v ρ
        unfold next
        rw [de]
        simp [restrictEnv]
      have hv (v : ℕ) := (h (update ρ n v)).trans (iff_of_eq (congrArg (game f k (!u)) (he v)))
      cases u <;> simp [Extended.holds,game,quant]
      · exact exists_congr hv
      · exact forall_congr' hv

/- One extra universal round allows either starting sign. At the matrix,
   every remaining quantifier is vacuous. -/
theorem truth : Spec.truth := by
  intro k
  obtain ⟨f,hf,he⟩ := evaluation
  have ok (l a) (g : Matrix a) : f l (form a) = 1 ↔ TrueInNat a (lookup l) := by
    rw [he l a g]
    split <;> simp_all
  obtain ⟨a,ha,h⟩ := definable f hf (k+1) true (fun x : Fin 1 → ℕ => ([],x 0))
    ((Primrec.const []).pair (Primrec.fin_app.comp .id (.const 0)))
  obtain ⟨b,hb,e⟩ := translate a
  refine ⟨b,fun i hi => Finset.mem_singleton.mpr (by have := ha i (hb hi); omega),?_⟩
  rintro c hc ⟨u,g⟩ ρ hr
  refine (e std ρ).trans ((h ρ).trans (Iff.trans ?_ (FOL.SubProof.dep c.toFOL (lookup []) ρ
    (fun i hi => by change i ∈ c.fv at hi; simp [hc] at hi))))
  change game f (k+1) true ([],ρ 0) ↔ TrueInNat c (lookup [])
  rw [hr]
  cases u
  · have st : Stops true c := stopNext (u := true) g
    simp only [game,advance,iterate_fixed (st [] _)]
    simpa [quant] using correct f ok g [] k le_rfl
  · exact correct f ok g [] _ (by omega)

end PC2D1.FND04.BoundedTruth
