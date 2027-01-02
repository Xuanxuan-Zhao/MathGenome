import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ProgressLift
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CantorAdd

namespace PC2D1.FND04.ProgressLift
open Arithmetic HilbertSyntax PABase InductionOrders FiniteRecords CantorCompare Graph
open Function FirstOrder.Language
open CantorAdd hiding plus
local notation "sumC" => CantorAdd.plus
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
noncomputable section
section
variable {M : Type} [I : (lang [1]).Structure M] [Nonempty M]
def holds (ρ : Nat → M) (a : XF) := a.toFOL.Realize ρ
variable (ρ : Nat → M) (a b : XF) (x : Nat)
theorem impX : holds ρ (.imp a b) ↔ (holds ρ a → holds ρ b) := Iff.rfl
theorem allX : holds ρ (.all x a) ↔ ∀ m, holds (update ρ x m) a := Iff.rfl
theorem subX (σ : Nat → XT) :
    holds ρ (a.subst σ) ↔ holds (fun i => (σ i).realize ρ) a := by
  unfold holds
  rw [Hilbert.toSub]
  exact FOL.SubProof.sat _ _ _
theorem instX (t : XT) : holds ρ (a.inst x t) ↔ holds (update ρ x (t.realize ρ)) a := by
  unfold holds Formula.inst
  rw [Hilbert.toSub]
  exact FOL.SubProof.satInst _ _ _ _
theorem closeX : (∀ η : Nat → M, holds η (close a).val) ↔ ∀ η : Nat → M, holds η a := by
  suffices ∀ xs, (∀ η : Nat → M, holds η (allBlock xs a)) ↔ ∀ η : Nat → M, holds η a from this _
  intro xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [← ih]
    exact ⟨fun h η => by simpa using (allX η (allBlock xs a) i).mp (h η) (η i),
      fun h _ _ => h _⟩

local instance reduct : (lang []).Structure M where
  funMap := I.funMap
  RelMap r := Fin.elim0 r.val

theorem extendTerm (t : T) : (extendT t).realize ρ = t.realize ρ := by
  induction t with
  | var => rfl
  | func f ts ih =>
    simp only [extendT, Term.realize_func,ih]
    rfl
theorem extendSat (f : F) : holds ρ (extend f) ↔ sat ρ f := by
  induction f generalizing ρ with
  | atom r => exact Fin.elim0 r.val
  | equal => simp only [extend,holds,Formula.toFOL,FOL.Formula.Realize,eqn,extendTerm]
  | neg f ih => exact not_congr (ih ρ)
  | imp f g ih jh => exact imp_congr (ih ρ) (jh ρ)
  | all i f ih => exact forall_congr' fun _ => ih _

theorem schemeX (hm : Hilbert.Models PAX M) (f : XF) (i : Nat) :
    holds (update ρ i Z) f →
    (∀ m, holds (update ρ i m) f → holds (update ρ i (S m)) f) →
    ∀ m, holds (update ρ i m) f := by
  have h := (closeX (M := M) _).mp (hm _ (.inr ⟨i,f,.inl rfl,rfl⟩)) ρ
  intro h0 hs
  apply h
  change holds ρ (.neg (.imp _ (.neg _)))
  intro k
  apply k ((instX ρ f i zero).mpr (by
    change holds (update ρ i ((zero : XT).realize ρ)) f
    have e : (zero : XT).realize ρ = (Z : M) := by
      simp only [zero,Term.realize_func,Z]
      apply congrArg (I.funMap Op.zero)
      funext j
      exact Fin.elim0 j
    rwa [e]))
  intro m
  apply (impX _ _ _).mpr
  intro h'
  rw [instX,update_idem]
  simpa only [succ,Term.realize_func,Term.realize_var,update_self] using! hs m h'

theorem reductPA (hm : Hilbert.Models PAX M) : Hilbert.Models PA M := by
  rintro s (hs|⟨i,f,_,rfl⟩)
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hs
    apply (closure _).mpr
    have q : ∀ a ∈ qBodies [1], ∀ η : Nat → M, holds η a :=
      fun a ha => (closeX a).mp (hm _ (.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)))
    have z : extendT zero = zero := by
      simp only [zero,extendT]
      congr 1
      funext i
      exact Fin.elim0 i
    have addE (t u : T) : extendT (add t u) = add (extendT t) (extendT u) := by
      simp only [add,extendT,apply_ite extendT]
    have mulE (t u : T) : extendT (mul t u) = mul (extendT t) (extendT u) := by
      simp only [mul,extendT,apply_ite extendT]
    have he : (qBodies []).map extend = qBodies [1] := by
      simp [qBodies,extend,Formula.ex,addE,mulE,z,show ∀ t, extendT (succ t) = succ (extendT t) from fun _ => rfl,extendT]
    intro η
    apply (extendSat η f).mp
    exact q _ (he ▸ List.mem_map.mpr ⟨f,hf,rfl⟩) η
  · apply (scheme _ _).mpr
    intro η
    simpa only [extendSat] using schemeX η hm (extend f) i
end

structure World where
  N : Model
  pred : ∀ {n}, Letter [1] n → (Fin n → N) → Prop
  ax : letI : (lang [1]).Structure N := ⟨N.str.funMap,pred⟩
       Hilbert.Models PAX N
local instance expanded (W : World) : (lang [1]).Structure W.N :=
  ⟨W.N.str.funMap,W.pred⟩

theorem proveX (a : XF) (h : ∀ (W : World) (ρ : Nat → W.N), holds ρ a) :
    Proves PAX (close a) := by
  apply (Hilbert.complete _ _).mpr
  intro M I ne hm
  apply (closeX a).mpr
  exact h ⟨⟨M,@reduct M I,ne,⟨reductPA hm⟩⟩,I.RelMap,hm⟩

theorem extendedFV (t : T) : (extendT t).varFinset = t.varFinset := by
  induction t with
  | var => rfl
  | func f ts ih => simp [extendT,Term.varFinset,ih]

theorem extendFacts (f : F) : IsArithmetic (extend f) ∧ (extend f).fv = f.fv := by
  induction f with
  | atom r => exact Fin.elim0 r.val
  | _ => simp_all [extend,IsArithmetic,Formula.fv,Formula.toFOL,FOL.Formula.fv,
      FOL.Formula.neg,extendedFV]

theorem freeSub (f : F) (σ : Nat → T) (i : Nat) (h : i ∈ (f.subst σ).fv) :
    ∃ j ∈ f.fv, i ∈ (σ j).varFinset := by
  rw [Formula.fv,Hilbert.toSub,FOL.SubProof.free] at h
  exact h

def pres (a c : F) : Presentation where
  D := dom a
  R := rel c
  arg := 1
  left := 1
  right := 2
  distinct := by decide
  pureD := (extendFacts _).1
  pureR := (extendFacts _).1
  freeD := by
    rw [dom,(extendFacts _).2]
    intro i hi
    obtain ⟨j,_,hj⟩ := freeSub _ _ _ hi
    cases j with
    | zero => simp [succ,zero,Term.varFinset] at hj
    | succ => exact hj
  freeR := by
    rw [rel,(extendFacts _).2]
    intro i hi
    obtain ⟨j,_,hj⟩ := freeSub _ _ _ hi
    match j with
    | 0 => simp [succ,zero,Term.varFinset] at hj
    | 1 => exact Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp hj))
    | _+2 => exact Finset.mem_insert.mpr (.inr hj)

variable {N : Model}
def Below (P : N → Prop) (a : N) := ∀ t, OK t → LTc t a → P t
def Progressive (D P : N → Prop) :=
  ∀ t, D t → (∀ u, D u → LTc u t → P u) → P t
def Lift (P : N → Prop) (a : N) :=
  ∀ b, OK b → Below P b → Below P (sumC b (pk a Z))
def Seg (s t : N) := OK t ∧ LTc t s
def TI (s : N) (P : N → Prop) := Progressive (Seg s) P → Below P s

section
variable {W : World} (ρ : Nat → W.N) (x : Nat) (Y : XF)
def predAt (ρ : Nat → W.N) (x : Nat) (Y : XF) (u : W.N) := holds (update ρ x u) Y
theorem ignore {i : Nat} (hi : i ∉ Y.fv) (w : W.N) :
    predAt (update ρ i w) x Y = predAt ρ x Y := by
  funext t
  apply propext
  apply FOL.SubProof.dep
  intro j hj
  by_cases e : j = x
  · subst j
    simp
  simp only [update_of_ne e,update_of_ne (show j ≠ i from fun k => hi (k ▸ hj))]

theorem freshGt : x < fresh x Y :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_insert_self _ _))
theorem freshFV {i : Nat} (h : fresh x Y ≤ i) : i ∉ Y.fv := by
  intro hi
  exact Nat.not_lt.mpr h (Nat.lt_succ_of_le
    (Finset.le_sup (f := id) (Finset.mem_insert_of_mem hi)))

variable {a c s : F}
structure Graphs (a c s : F) : Prop where
  ha : U (fun _ => check) a
  hc : V (@cmp) c
  hs : V (@CantorAdd.plus) s

theorem extW (f : F) : holds ρ (extend f) ↔ sat ρ f := by
  have e : @reduct W.N (expanded W) = W.N.str := by
    unfold reduct expanded
    congr 1
    funext n r
    exact Fin.elim0 r.val
  have h := extendSat ρ f
  rw [e] at h
  exact h

theorem memberW (ha : U (fun _ => check) a) (c : F) (t : XT) :
    holds ρ ((pres a c).member t) ↔ OK (t.realize ρ) := by
  change holds ρ ((dom a).inst 1 t) ↔ _
  rw [instX,dom,extW,yes,ha W.N,es,ez,ev,update_self]
  rfl
theorem beforeW (hc : V (@cmp) c) (a : F) (u t : XT) :
    holds ρ ((pres a c).before u t) ↔ LTc (u.realize ρ) (t.realize ρ) := by
  unfold Presentation.before
  rw [subX]
  change holds _ (rel c) ↔ _
  rw [rel,extW,before,hc W.N,es,ez,ev,ev]
  simp [FOL.single,LTc,pres]

theorem jumpW (hs : V (@CantorAdd.plus) s) (b z : Nat) :
    holds ρ (jump s b x z) ↔ ρ z = sumC (ρ b) (pk (ρ x) Z) := by
  rw [jump,subX,extW,hs W.N,power,evalPair,ev,ev,ev,ez]
  rfl

variable (g : Graphs a c s)
include g
theorem belowW (t : XT) :
    holds ρ ((pres a c).below t x Y) ↔ Below (predAt ρ x Y) (t.realize ρ) := by
  let i := (insert x (t.varFinset ∪ Y.fv)).sup id + 1
  have lt (j) (h : j ∈ t.varFinset ∪ Y.fv) : j < i :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_insert_of_mem h))
  have hi : i ∉ Y.fv := fun h => Nat.lt_irrefl _ (lt _ (Finset.mem_union_right _ h))
  unfold Presentation.below
  rw [allX]
  apply forall_congr'
  intro u
  have et : t.realize (update ρ i u) = t.realize ρ := by
    apply FOL.SubProof.termDep
    intro j hj
    exact update_of_ne (lt _ (Finset.mem_union_left _ hj)).ne _ _
  simp only [impX,memberW _ g.ha,beforeW _ g.hc,instX,Term.realize_var,update_self]
  rw [et]
  exact imp_congr_right fun _ => imp_congr_right fun _ =>
    iff_of_eq (congrFun (ignore ρ x Y hi u) u)

theorem progW (d : XT → XF) (D : W.N → Prop)
    (hd : ∀ (η : Nat → W.N) t, holds η (d t) ↔ D (t.realize η)) :
    holds ρ (progOn (pres a c) d x Y) ↔ Progressive D (predAt ρ x Y) := by
  unfold progOn
  rw [allX]
  apply forall_congr'
  intro u
  simp only [impX,hd,allX,beforeW _ g.hc,instX,Term.realize_var,update_self,
    ← show fresh x Y = (insert x Y.fv).sup id + 1 from rfl,update_of_ne (freshGt x Y).ne]
  apply imp_congr_right
  intro _
  apply imp_congr_left
  apply forall_congr'
  intro w
  have h := ignore (update ρ x u) x Y (freshFV x Y le_rfl) w
  exact imp_congr_right fun _ => imp_congr_right fun _ =>
    iff_of_eq ((congrFun h w).trans (by simp [predAt]))

theorem globalW :
    holds ρ ((pres a c).prog x Y) ↔ Progressive OK (predAt ρ x Y) :=
  progW ρ x Y g _ _ fun η => memberW η g.ha c

theorem JW : predAt ρ x (J (pres a c) s x Y) = Lift (predAt ρ x Y) := by
  funext t
  apply propext
  change holds (update ρ x t) (J _ _ _ _) ↔ _
  have hx := freshGt x Y
  have hx' : x ≠ fresh x Y + 1 := by omega
  have eq : predAt (update ρ x t) x Y = predAt ρ x Y := by
    funext u
    simp [predAt]
  simp only [J,allX,impX,memberW _ g.ha,belowW _ _ _ g,jumpW _ _ g.hs,
    Term.realize_var,update_self,update_of_ne hx.ne,update_of_ne hx',
    update_of_ne (Nat.lt_succ_self (fresh x Y)).ne,
    ignore _ x Y (freshFV x Y (Nat.le_succ _)),ignore _ x Y (freshFV x Y le_rfl),eq]
  simp [Lift]
end

/-- Graph for w = b + [e]·i, with z as the intermediate multiple. -/
def iterGraph (s m : F) (b e i z w : Nat) : XF :=
  (extend ((at2 m (v 1) (v 2) (v 3)).conj (at2 s (v 4) (v 3) (v 5)))).subst
    fun | 1 => .var e | 2 => .var i | 3 => .var z | 4 => .var b | _ => .var w

section
variable {W : World} {a c s : F} (g : Graphs a c s)
include g
theorem iterW {m : F} (hm : V (@copies) m) (ρ : Nat → W.N) (b e i z w : Nat) :
    holds ρ (iterGraph s m b e i z w) ↔
      ρ z = copies (ρ e) (ρ i) ∧ ρ w = sumC (ρ b) (ρ z) := by
  rw [iterGraph,subX,extW,conjn,hm W.N,g.hs W.N]
  rfl

theorem iterateBelow (ρ : Nat → W.N) (x : Nat) (Y : XF) (b e : W.N)
    (hb : OK b) (he : OK e) (base : Below (predAt ρ x Y) b)
    (step : Lift (predAt ρ x Y) e) :
    ∀ i, Below (predAt ρ x Y) (sumC b (copies e i)) := by
  obtain ⟨m,hm⟩ := mGraph
  let j := fresh x Y
  let η := update (update ρ j b) (j+1) e
  let f : XF := .all (j+3) (.all (j+4)
    ((iterGraph s m j (j+1) (j+2) (j+3) (j+4)).imp
      ((pres a c).below (.var (j+4)) x Y)))
  have spec (i : W.N) : holds (update η (j+2) i) f ↔
      Below (predAt ρ x Y) (sumC b (copies e i)) := by
    have ign (k : Nat) (u : W.N) (θ : Nat → W.N) :
        predAt (update θ (j+k) u) x Y = predAt θ x Y :=
      ignore θ x Y (freshFV x Y (Nat.le_add_right _ _)) u
    simp (disch := omega) only [f,η,allX,impX,iterW g hm,belowW _ _ _ g,
      Term.realize_var,update_self,update_of_ne,ign]
    rw [show predAt (update ρ j b) x Y = predAt ρ x Y from ign 0 b ρ]
    simp [and_imp]
  have h := schemeX η W.ax f (j+2)
  simp only [spec] at h
  apply h
  · change Below _ (sumC b (copies e (Z : W.N)))
    rwa [copiesZ,rightZ]
  intro i ih
  obtain ⟨hi,eq⟩ := multiple i e he
  have hp := (checkPair e Z).mpr ⟨he,checkZero,.inl rfl⟩
  change Below _ (sumC b (copies e (S i)))
  rw [eq,← CantorAdd.assoc _ hb _ _ hi hp]
  exact step _ (sorted _ hb _ hi) ih

theorem liftProgress (ρ : Nat → W.N) (x : Nat) (Y : XF)
    (hp : Progressive OK (predAt ρ x Y)) :
    Progressive OK (Lift (predAt ρ x Y)) := by
  intro t ht ih b hb base u hu h
  rcases triC _ hu _ hb with k|k
  · exact base _ hu k
  obtain ⟨d,hd,lt,rfl⟩ := interval hb hu ht (k.imp_left Eq.symm) h
  rcases casesOK hd with rfl|⟨e,r,rfl⟩
  · rw [rightZ]
    exact hp _ hb base
  have he := ((checkPair _ _).mp hd).1
  have et := ((lexEq _ _ _ _).mp lt).resolve_right fun k => (CantorCompare.first _).2 k.2
  exact iterateBelow g ρ x Y b e hb he base (ih _ he et) (S (size (pk e r))) _ hu
    (strict hb hd (multiple _ _ he).1 (limitCopies _ hd _ _ rfl))
end

section
attribute [local instance] PAUnits.modelRing

theorem castPack (i j : Nat) : (Pack.pack i j : N) = pk (i : N) (j : N) := by
  simp only [Pack.pack,Nat.cast_add,Nat.cast_mul,Nat.cast_one,pow_two,up,pk]

theorem splitTerm {i : Nat} (hi : Cantor.Term i) (ne : i ≠ 0) :
    ∃ a t, i = Pack.pack a t := by
  by_contra! h
  exact Cantor.reject i ne (fun a t => (h a t).symm) hi

theorem ltCast (i j : Nat) (hi : Cantor.Term i) (hj : Cantor.Term j)
    (h : Cantor.Lt i j) : LTc (i : N) (j : N) := by
  by_cases ej : j = 0
  · subst j
    exact ((CantorCompare.first _).2 ((ltStd _ _).mpr h)).elim
  obtain ⟨b,u,rfl⟩ := splitTerm hj ej
  rw [castPack]
  by_cases ei : i = 0
  · subst i
    rw [Nat.cast_zero]
    exact (CantorCompare.first _).1.mpr (pk_ne _ _)
  obtain ⟨a,t,rfl⟩ := splitTerm hi ei
  rw [castPack,lexEq]
  have H := (Cantor.cell _ _).mp hi
  have K := (Cantor.cell _ _).mp hj
  rcases (Cantor.lt_pack _ _ _ _).mp h with k | ⟨rfl,k⟩
  · exact .inl (ltCast _ _ H.1 K.1 k)
  · exact .inr ⟨rfl,ltCast _ _ H.2.1 K.2.1 k⟩
termination_by i
decreasing_by all_goals have := Pack.bounds a t; omega

theorem okCast (i : Nat) (hi : Cantor.Term i) : OK (i : N) := by
  by_cases ei : i = 0
  · subst i
    rw [Nat.cast_zero]
    exact checkZero
  obtain ⟨a,t,rfl⟩ := splitTerm hi ei
  obtain ⟨ha,ht,h⟩ := (Cantor.cell _ _).mp hi
  rw [castPack,checkPair]
  refine ⟨okCast _ ha,okCast _ ht,?_⟩
  by_cases et : t = 0
  · subst t
    exact .inl Nat.cast_zero
  obtain ⟨d,u,rfl⟩ := splitTerm ht et
  rw [castPack,fstPk]
  rw [(Pack.decode _ _).1] at h
  rcases h.resolve_left et with rfl|h
  · exact .inr (.inl rfl)
  exact .inr (.inr (ltCast _ _ ((Cantor.cell _ _).mp ht).1 ha h))
termination_by i
decreasing_by all_goals have := Pack.bounds a t; omega

theorem numW {W : World} (ρ : Nat → W.N) (i : Nat) :
    (numeral (P := [1]) i).realize ρ = (i : W.N) := by
  induction i with
  | zero =>
    rw [Nat.cast_zero]
    simp only [numeral,zero,Term.realize_func]
    change W.N.str.funMap Op.zero _ = W.N.str.funMap Op.zero _
    congr 1
    funext j
    exact Fin.elim0 j
  | succ i ih =>
    rw [Nat.cast_succ,up]
    simp only [numeral,succ,Term.realize_func,ih]
    rfl

variable {W : World} {a c s : F} (g : Graphs a c s)
include g
theorem segmentW (ρ : Nat → W.N) (i : Nat) (t : XT) :
    holds ρ ((pres a c).segment (numeral i) t) ↔ Seg (i : W.N) (t.realize ρ) := by
  have conj (A B : XF) : holds ρ (A.conj B) ↔ holds ρ A ∧ holds ρ B := by
    change (¬ (holds ρ A → ¬ holds ρ B)) ↔ _
    simp
  rw [Presentation.segment,conj,memberW _ g.ha,beforeW _ g.hc,numW]
  rfl

theorem tiW (i x : Nat) (Y : XF) :
    Proves PAX ((pres a c).TIbelow i x Y) ↔
      ∀ (W : World) (ρ : Nat → W.N), TI (i : W.N) (predAt ρ x Y) := by
  let d := (pres a c).segment (numeral i)
  let f := (progOn (pres a c) d x Y).imp (allOn d x Y)
  have E (W : World) (ρ : Nat → W.N) : holds ρ f ↔ TI (i : W.N) (predAt ρ x Y) := by
    unfold f
    rw [impX,progW ρ x Y g d (Seg (i : W.N)) (fun η => segmentW g η i)]
    simp only [allOn,allX,impX,d,segmentW g,Term.realize_var,update_self,TI,Below,Seg,and_imp,predAt]
  constructor
  · intro h W ρ
    apply (E W ρ).mp
    exact (closeX (M := W.N) f).mp (Hilbert.sound h W.N W.ax) ρ
  intro h
  exact proveX f fun W ρ => (E W ρ).mpr (h W ρ)

theorem globalStep (i : Nat) (hi : Cantor.Term i) (ih : Instances (pres a c) i)
    (ρ : Nat → W.N) (x : Nat) (Y : XF) (hp : Progressive OK (predAt ρ x Y)) :
    Below (predAt ρ x Y) (Pack.pack i 0 : W.N) := by
  have h := (tiW g i x (J (pres a c) s x Y)).mp (ih _ _) W ρ
  rw [JW ρ x Y g] at h
  have ht := okCast (N := W.N) i hi
  have q := liftProgress g ρ x Y hp
  have small : Below (Lift (predAt ρ x Y)) (i : W.N) := by
    apply h
    intro t ht' step
    exact q t ht'.1 fun u hu hu' =>
      step u ⟨hu,transC _ hu _ _ ht'.1 ht hu' ht'.2⟩ hu'
  have big := q _ ht small Z checkZero (fun t _ lt => ((CantorCompare.first t).2 lt).elim)
  rw [leftZ] at big
  rwa [castPack,Nat.cast_zero]

theorem segmentStep (i : Nat) (hi : Cantor.Term i) (ih : Instances (pres a c) i) :
    Instances (pres a c) (Pack.pack i 0) := by
  intro x Y
  let j := Pack.pack i 0
  let f := ((pres a c).before (.var x) (numeral j)).imp Y
  apply (tiW g _ _ _).mpr
  intro W ρ hp
  have e (t : W.N) : predAt ρ x f t ↔ (LTc t (j : W.N) → predAt ρ x Y t) := by
    simp only [predAt,f,impX,beforeW _ g.hc,Term.realize_var,update_self,numW]
  have hj := okCast (N := W.N) j ((Cantor.cell _ _).mpr ⟨hi,Cantor.zero.1,.inl rfl⟩)
  have q : Progressive OK (predAt ρ x f) := by
    intro t ht step
    apply (e t).mpr
    intro lt
    apply hp t ⟨ht,lt⟩
    intro u hu k
    exact (e u).mp (step u hu.1 k) (transC _ hu.1 _ _ ht hj k lt)
  intro t ht k
  exact (e t).mp (globalStep g i hi ih ρ x f q t ht k) k
end

theorem progressLift : expected := by
  obtain ⟨c,uc,hc⟩ := binaryGraph (@cmp) _ cmpStd gcmp.rep
  obtain ⟨a,ua,ha⟩ := unaryGraph (fun _ => check) _ checkStd gcheck.rep
  obtain ⟨s,us,hs⟩ := binaryGraph (@CantorAdd.plus) _ (fun _ _ => rfl) gplus.rep
  obtain ⟨n,_,hn⟩ := unaryGraph (fun _ => size) _ sizeStd gsize.rep
  obtain ⟨m,_,hm⟩ := binaryGraph (@copies) _ (fun _ _ => rfl) gcopies.rep
  have g : Graphs a c s := ⟨ha,hc,hs⟩
  refine ⟨pres a c,a,c,s,n,m,_,rfl,rfl,rfl,rfl,rfl,ua,uc,gplus.pr,us,
    CantorAdd.laws hc ha hs hn hm,?_,?_,?_,segmentStep g⟩
  · intro i
    letI := standardExpansion [1] (fun _ _ => False)
    let η := update (fun _ : Nat => 0) 1 i
    change holds η (extend (yes a (v 1))) ↔ _
    apply (extendSat η _).trans
    apply (ha std η (v 1) (succ zero)).trans
    exact okStd i
  · intro i j
    letI := standardExpansion [1] (fun _ _ => False)
    let η := update (update (fun _ : Nat => 0) 1 i) 2 j
    change holds η (extend (before c (v 1) (v 2))) ↔ _
    apply (extendSat η _).trans
    apply (hc std η (v 1) (v 2) (succ zero)).trans
    exact ltStd i j
  intro x Y
  apply proveX
  intro W ρ
  rw [impX,globalW ρ x Y g,globalW ρ x _ g,JW ρ x Y g]
  exact liftProgress g ρ x Y
end
end PC2D1.FND04.ProgressLift
