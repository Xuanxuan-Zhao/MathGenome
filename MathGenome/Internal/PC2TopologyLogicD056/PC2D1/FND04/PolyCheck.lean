import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PolyCheck

namespace PC2D1.FND04.PolyCheck
open Poly
universe u
variable {O : Type u} {n m k l i j : Nat} {s : Fragment} {d e : Delta}
  {g h : Gamma O} {M : Tm O} {A : Ty O}
attribute [local instance] formation valid

private theorem outside (d : Delta) : fresh d ∉ d := by
  have aux : ∀ (l : Delta) (x : Nat), x ∈ l → x ≤ l.sum := by
    intro l x
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.sum_cons, List.mem_cons]
      rintro (rfl | hx)
      · omega
      · specialize ih hx; omega
  intro hx
  exact Nat.not_succ_le_self _ (aux d _ hx)

private theorem look {x : Nat} (hg : (g.map Prod.fst).Nodup) :
    g.lookup x = some A ↔ (x,A) ∈ g := by
  induction g with
  | nil => simp
  | cons p g ih =>
    obtain ⟨y,B⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hg
    by_cases he : x = y
    · subst y
      have hn : (x,A) ∉ g := fun hx => hg.1 (List.mem_map.mpr ⟨_,hx,rfl⟩)
      simp [List.lookup, hn, eq_comm]
    · simp [List.lookup, he, beq_eq_false_iff_ne.mpr he, ih hg.2]

private theorem sound [DecidableEq O] (fuel : Nat) (hs : run s fuel d g M = some A) :
    HasType s d g M A := by
  induction fuel generalizing d g M A with
  | zero => simp [run] at hs
  | succ k ih =>
    rw [run.eq_def] at hs
    dsimp only at hs
    split at hs
    next hc =>
      cases M with
      | var x =>
        cases x with
        | bound i => exact Fin.elim0 i
        | free x => exact .lookup hc ((look hc.2.1).mp hs)
      | lam B N =>
        dsimp only at hs
        split at hs
        next hp =>
          obtain ⟨C, hr, rfl⟩ := Option.map_eq_some_iff.mp hs
          have ht := HasType.lam hc (outside _) hp.1 (ih hr)
          unfold Tm.abs at ht
          rwa [hp.2] at ht
        contradiction
      | tabs N =>
        dsimp only at hs
        split at hs
        next hp =>
          obtain ⟨C, hr, rfl⟩ := Option.map_eq_some_iff.mp hs
          have ht := HasType.tabs hp.1 hc (outside _) (ih hr)
          unfold Tm.typeAbs at ht
          rwa [hp.2] at ht
        contradiction
      | app P Q =>
        change applyArrow _ _ = some A at hs
        unfold applyArrow at hs
        split at hs
        next B C D hp hq =>
          split at hs
          next he =>
            cases he
            cases hs
            exact .app (ih hp) (ih hq)
          contradiction
        contradiction
      | tapp P B =>
        dsimp only at hs
        split at hs
        next hp =>
          unfold instantiate at hs
          split at hs
          next C hr =>
            dsimp only at hs
            split at hs
            next he =>
              cases hs
              apply HasType.tapp hp.1 (outside _) _ hp.2
              unfold Ty.forallTy
              rw [he]
              exact ih hr
            contradiction
          contradiction
        contradiction
    contradiction

private theorem lift_comp (f : Name n → Name k) (p : Name k → Name i) :
    Name.lift p ∘ Name.lift f = Name.lift (p ∘ f) := by
  have a (x : Name k) : Name.lift p x.shift = (p x).shift := by
    cases x <;> simp [Name.shift, Name.lift]
  funext x
  cases x with
  | free => exact a _
  | bound t =>
    cases t using Fin.cases with
    | zero => simp [Name.lift]
    | succ t => simp only [Function.comp_apply, Name.lift, Fin.cases_succ]; exact a _

private theorem tc (T : TypeTree O n) (f : Name n → Name k) (p : Name k → Name i) :
    (T.rename f).rename p = T.rename (p ∘ f) := by
  induction T generalizing k i <;> simp_all [TypeTree.rename, lift_comp]

private theorem mc (T : TermTree O n m) (f : Name n → Name k) (b : Name m → Name l)
    (p : Name k → Name i) (q : Name l → Name j) :
    (T.rename f b).rename p q = T.rename (p ∘ f) (q ∘ b) := by
  induction T generalizing k l i j <;> simp_all [TermTree.rename, tc, lift_comp]

private theorem lift_id : @Name.lift n n id = id := by
  funext x
  cases x with
  | free => rfl
  | bound t => cases t using Fin.cases <;> simp [Name.lift, Name.shift]

@[simp] private theorem ti (T : TypeTree O n) : T.rename id = T := by
  induction T <;> simp_all [TypeTree.rename, lift_id]

@[simp] private theorem mi (T : TermTree O n m) : T.rename id id = T := by
  induction T <;> simp_all [TermTree.rename, lift_id]

private def ok (d : Delta) : Name n → Prop
  | .free x => x ∈ d
  | .bound _ => True

private theorem shift_ok (x : Name n) : ok d x.shift ↔ ok d x := by cases x <;> rfl

private theorem formRen (T : TypeTree O n) (f : Name n → Name k)
    (hf : ∀ x, ok d x → ok e (f x)) (ht : T.Formed s d) : (T.rename f).Formed s e := by
  induction T generalizing k with
  | atom => trivial
  | var x =>
    have hx : ok d x := by cases x <;> exact ht
    rw [TypeTree.rename]
    specialize hf x hx
    generalize f x = z at *; cases z <;> exact hf
  | arr _ _ a b => exact And.intro (a f hf ht.1) (b f hf ht.2)
  | all _ a =>
    refine And.intro ht.1 (a (Name.lift f) ?_ ht.2)
    intro x hx
    cases x with
    | free x => exact (shift_ok _).mpr (hf (.free x) hx)
    | bound t =>
      cases t using Fin.cases with
      | zero => trivial
      | succ t =>
        simp only [Name.lift, Fin.cases_succ, shift_ok]
        exact hf _ trivial

private theorem agreeLift {f p : Name n → Name k}
    (hf : ∀ x, ok d x → f x = p x) : ∀ x, ok d x → Name.lift f x = Name.lift p x := by
  intro x hx
  cases x with
  | free x => simp [Name.lift, hf (.free x) hx]
  | bound t =>
    cases t using Fin.cases with
    | zero => rfl
    | succ t => simp [Name.lift, hf (.bound t) trivial]

private theorem agreeTy {T : TypeTree O n} (ht : T.Formed s d) {f p : Name n → Name k}
    (hf : ∀ x, ok d x → f x = p x) : T.rename f = T.rename p := by
  induction T generalizing k with
  | atom => rfl
  | var x => rw [TypeTree.rename, TypeTree.rename, hf x (by cases x <;> exact ht)]
  | arr _ _ a b => rw [TypeTree.rename, TypeTree.rename, a ht.1 hf, b ht.2 hf]
  | all _ a => rw [TypeTree.rename, TypeTree.rename, a ht.2 (agreeLift hf)]

private theorem close_ok (x : Nat) (y : Name 0) (hy : ok (x::d) y) :
    ok d (Name.close x y) := by
  cases y with
  | bound i => exact Fin.elim0 i
  | free y =>
    simp [ok] at hy
    rcases hy with rfl | hy
    · simp [Name.close, ok]
    · by_cases h : y = x <;> simp [Name.close, h, ok, hy]

private theorem agreeTm (ht : HasType s d g M A) {f p : Name 0 → Name k}
    {b q : Name 0 → Name l} (hf : ∀ x, ok d x → f x = p x)
    (hb : ∀ x, ok (g.map Prod.fst) x → b x = q x) : M.rename f b = M.rename p q := by
  induction ht generalizing k l with
  | @lookup _ _ x _ _ hx =>
    rw [TermTree.rename, TermTree.rename, hb (.free x) (List.mem_map.mpr ⟨_, hx, rfl⟩)]
  | lam _ _ ha _ ih =>
    simp only [Tm.abs, TermTree.rename, mc, Function.comp_id, agreeTy ha hf]
    congr 1
    exact ih hf (fun y hy => agreeLift hb _ (close_ok _ y hy))
  | app _ _ a c => rw [TermTree.rename, TermTree.rename, a hf hb, c hf hb]
  | tabs _ _ _ _ ih =>
    simp only [Tm.typeAbs, TermTree.rename, mc, Function.comp_id]
    congr 1
    exact ih (fun y hy => agreeLift hf _ (close_ok _ y hy)) hb
  | tapp _ _ _ ha ih => rw [TermTree.rename, TermTree.rename, ih hf hb, agreeTy ha hf]

private theorem open_ok (x : Nat) (y : Name 1) (hy : ok d y) : ok (x::d) (unbind x y) := by
  cases y <;> simp_all [unbind, ok]

private theorem oc (x : Nat) : unbind x ∘ Name.close x = id := by
  funext y
  cases y with
  | bound i => exact Fin.elim0 i
  | free y => by_cases h : y = x <;> simp [Name.close, h, unbind]

private theorem bodyForm {X : Nat} (ha : (Ty.forallTy X A).Formed s d) :
    A.Formed s (X::d) := by
  have h := formRen _ _ (open_ok (d := d) X) ha.2
  rwa [tc, oc, ti] at h

private theorem subForm {T : TypeTree O n} {X : Nat} (ht : T.Formed s (X::d))
    (ha : A.Formed s d) : (T.subst (tyOne X A)).Formed s d := by
  induction T with
  | atom => trivial
  | var y =>
    cases y with
    | bound => trivial
    | free y =>
      simp only [TypeTree.subst, tyOne]
      split
      · exact formRen _ _ (by intro x hx; cases x with
                              | free => exact hx
                              | bound i => exact Fin.elim0 i) ha
      next hn =>
        simp only [TypeTree.Formed, List.mem_cons] at ht
        exact ht.resolve_left hn
  | arr _ _ a b => exact And.intro (a ht.1) (b ht.2)
  | all _ a => exact And.intro ht.1 (a ht.2)

private theorem resultForm (ht : HasType s d g M A) : A.Formed s d := by
  induction ht with
  | lookup hc hx => exact hc.2.2 _ hx
  | lam _ _ ha _ ih => exact And.intro ha ih
  | app _ _ a _ => exact a.2
  | tabs hs _ _ _ ih => exact And.intro hs (formRen _ _ (close_ok _) ih)
  | tapp _ _ _ hb ih => exact subForm (bodyForm ih) hb

private def R (f : Nat → Nat) : Name n → Name n
  | .free x => .free (f x)
  | .bound t => .bound t

private def upd (f : Nat → Nat) (x z y : Nat) := if y = x then z else f y

private theorem liftR (f : Nat → Nat) : Name.lift (R (n:=n) f) = R f := by
  funext x
  cases x with
  | free => rfl
  | bound i => cases i using Fin.cases <;> simp [Name.lift, R, Name.shift]

private theorem openR (f : Nat → Nat) (x z : Nat) :
    unbind z ∘ (R f ∘ Name.close x) = R (upd f x z) := by
  funext y
  cases y with
  | bound i => exact Fin.elim0 i
  | free y => by_cases h : y = x <;> simp [Name.close, R, upd, unbind, h]

private def Maps (d e : Delta) (f : Nat → Nat) := ∀ x, x ∈ d → f x ∈ e

private theorem mapsR {f : Nat → Nat} (hf : Maps d e f) :
    ∀ x : Name n, ok d x → ok e (R f x) := by
  intro x hx
  cases x with
  | free x => exact hf x hx
  | bound => trivial

private theorem mapsUpd {f : Nat → Nat} (hf : Maps d e f) (x z : Nat) :
    Maps (x::d) (z::e) (upd f x z) := by
  intro y hy
  by_cases h : y = x
  · simp [upd,h]
  · exact List.mem_cons_of_mem z (by simpa [upd,h] using hf y ((List.mem_cons.mp hy).resolve_left h))

private theorem closeR {f : Nat → Nat} (hf : Maps d e f) (x : Nat) :
    ∀ y : Name 0, ok (x::d) y →
    (Name.close (fresh e) ∘ R (upd f x (fresh e))) y = (R f ∘ Name.close x) y := by
  intro y hy
  cases y with
  | bound i => exact Fin.elim0 i
  | free y =>
    by_cases h : y = x
    · simp [upd, R, Name.close, h]
    · have hn : f y ≠ fresh e := fun he => outside e (he ▸ hf y ((List.mem_cons.mp hy).resolve_left h))
      simp [upd, R, Name.close, h, hn]

private theorem subR {f : Nat → Nat} (hf : Maps d e f) {X : Nat} {T : TypeTree O n}
    (ht : T.Formed s (X::d)) (B : Ty O) :
    (T.rename (R (upd f X (fresh e)))).subst (tyOne (fresh e) (B.rename (R f))) =
      (T.subst (tyOne X B)).rename (R f) := by
  induction T with
  | atom => rfl
  | var y =>
    cases y with
    | bound => rfl
    | free y =>
      by_cases h : y = X
      · have aux (a : Nat) : Name.embed ∘ R f = (R f ∘ Name.embed : Name 0 → Name a) := by
          funext z
          cases z with
          | free => rfl
          | bound i => exact Fin.elim0 i
        simp [TypeTree.rename, TypeTree.subst, R, upd, h, tyOne, tc, aux]
      · have hn : f y ≠ fresh e := fun he => outside e (he ▸ hf y ((List.mem_cons.mp ht).resolve_left h))
        simp [TypeTree.rename, TypeTree.subst, R, upd, h, tyOne, hn, Name.embed]
  | arr _ _ a b =>
    simp only [TypeTree.rename, TypeTree.subst, a ht.1, b ht.2]
  | all _ a => simp only [TypeTree.rename, TypeTree.subst, liftR, a ht.2]

private theorem heightR (T : TermTree O n m) (f : Name n → Name k) (b : Name m → Name l) :
    height (T.rename f b) = height T := by
  induction T generalizing k l <;> simp_all [TermTree.rename, height]

private def Env (g h : Gamma O) (f b : Nat → Nat) :=
  ∀ x T, (x,T) ∈ g → (b x, T.rename (R f)) ∈ h

private theorem envMaps {f b : Nat → Nat} (hb : Env g h f b) :
    Maps (g.map Prod.fst) (h.map Prod.fst) b := by
  intro x hx
  obtain ⟨⟨y,T⟩, hy, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨_, hb y T hy, rfl⟩

private theorem complete [DecidableEq O] (ht : HasType s d g M A)
    {f b : Nat → Nat} (hc : Context s e h) (hf : Maps d e f) (hb : Env g h f b)
    {fuel : Nat} (hk : height M ≤ fuel) :
    run s fuel e h (M.rename (R f) (R b)) = some (A.rename (R f)) := by
  induction ht generalizing e h f b fuel with
  | @lookup d g x A _ hx =>
    cases fuel with
    | zero => simp [height] at hk
    | succ k =>
      rw [run.eq_def]
      simp only [TermTree.rename, R, ite_eq_left hc]
      exact (look hc.2.1).mpr (hb _ _ hx)
  | @lam d g x A M B _ hx ha hm ih =>
    simp only [Tm.abs, height, heightR] at hk
    cases fuel with
    | zero => omega
    | succ k =>
      let z := fresh (h.map Prod.fst)
      let C := A.rename (R f)
      have hz : z ∉ h.map Prod.fst := outside _
      have hC : C.Formed s e := formRen _ _ (mapsR hf) ha
      have hc' : Context s e ((z,C)::h) := by
        refine ⟨hc.1, List.nodup_cons.mpr ⟨hz,hc.2.1⟩, ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hC
        · exact hc.2.2 _ hp
      have hb' : Env ((x,A)::g) ((z,C)::h) f (upd b x z) := by
        intro y T mem
        rcases List.mem_cons.mp mem with he | hy
        · cases he; simp [upd, C]
        · have hn : y ≠ x := by
            rintro rfl
            exact hx (List.mem_map.mpr ⟨(y,T),hy,rfl⟩)
          simp only [upd, ite_eq_right hn]
          exact List.mem_cons_of_mem _ (hb _ _ hy)
      have hr := ih hc' hf hb' (fuel:=k) (by omega)
      have he := agreeTm hm (f:=R f) (p:=R f) (fun _ _ => rfl) (closeR (envMaps hb) x)
      rw [run.eq_def]
      simp only [ite_eq_left hc, Tm.abs, TermTree.rename, TypeTree.rename, mc, liftR,
        Function.comp_id, Function.id_comp]
      rw [openR b x (fresh (h.map Prod.fst)), he, ite_eq_left (And.intro hC rfl)]
      rw [hr]
      rfl
  | app _ _ a c =>
    simp only [height] at hk
    cases fuel with
    | zero => omega
    | succ k =>
      rw [run.eq_def]
      simp only [ite_eq_left hc, TermTree.rename, a hc hf hb (fuel:=k) (by omega),
        c hc hf hb (fuel:=k) (by omega), TypeTree.rename, applyArrow, ite_true]
  | @tabs d g X M A hs cg hX hm ih =>
    simp only [Tm.typeAbs, height, heightR] at hk
    cases fuel with
    | zero => omega
    | succ k =>
      let z := fresh e
      have hc' : Context s (z::e) h := by
        refine ⟨List.nodup_cons.mpr ⟨outside _,hc.1⟩, hc.2.1, ?_⟩
        intro p hp
        have hh := formRen _ id (e:=z::e) (by
          intro y hy
          cases y with
          | free => exact List.mem_cons_of_mem z hy
          | bound => trivial) (hc.2.2 _ hp)
        simpa using hh
      have hb' : Env g h (upd f X z) b := by
        intro y T hy
        have ht : T.Formed s d := cg.2.2 _ hy
        rw [agreeTy ht (p:=R f) (by
          intro w hw
          cases w with
          | bound i => exact Fin.elim0 i
          | free w =>
            have hn : w ≠ X := by
              rintro rfl
              exact hX hw
            simp [R, upd, hn])]
        exact hb _ _ hy
      have hr := ih hc' (mapsUpd hf X z) hb' (fuel:=k) (by omega)
      have he := agreeTm hm (b:=R b) (q:=R b) (closeR hf X) (fun _ _ => rfl)
      have ha := agreeTy (resultForm hm) (closeR hf X)
      rw [run.eq_def]
      simp only [ite_eq_left hc, Tm.typeAbs, TermTree.rename, mc, liftR,
        Function.comp_id, Function.id_comp]
      rw [openR f X (fresh e), he, ite_eq_left (And.intro hs rfl)]
      rw [hr]
      simp only [Option.map_some, Ty.forallTy, TypeTree.rename, liftR, tc, z, ha]
  | @tapp d g X M A B hs _ hm ha ih =>
    simp only [height] at hk
    cases fuel with
    | zero => omega
    | succ k =>
      have ht := bodyForm (resultForm hm)
      have he := agreeTy ht (closeR hf X)
      have hr := ih hc hf hb (fuel:=k) (by omega)
      have hp := And.intro hs (formRen _ _ (mapsR hf) ha)
      rw [run.eq_def]
      simp only [ite_eq_left hc, TermTree.rename, ite_eq_left hp, hr, Ty.forallTy,
        TypeTree.rename, liftR, tc, instantiate]
      rw [openR f X (fresh e), he, ite_eq_left rfl, subR hf ht]

private theorem ctx (ht : HasType s d g M A) : Context s d g := by
  induction ht with
  | lookup hc _ | lam hc _ _ _ _ | tabs _ hc _ _ _ => exact hc
  | app _ _ ih _ | tapp _ _ _ _ ih => exact ih

private theorem Rid : @R n id = id := by
  funext x
  cases x <;> rfl

def inferType := @synth

theorem correct [DecidableEq O] (s : Fragment) (d : Delta) (g : Gamma O) (M : Tm O)
    (A : Ty O) : synth s d g M = some A ↔ HasType s d g M A := by
  refine ⟨sound _, fun ht => ?_⟩
  have hb : Env g g id id := by
    intro x T hx
    rw [Rid, ti]; exact hx
  have hr := complete (f:=id) ht (ctx ht) (fun _ hx => hx) hb (Nat.le_refl _)
  simpa only [synth, Rid, mi, ti] using hr

theorem unique {B : Ty O} (ha : HasType s d g M A) (hb : HasType s d g M B) : A = B := by
  classical
  exact Option.some.inj (((correct _ _ _ _ _).mpr ha).symm.trans ((correct _ _ _ _ _).mpr hb))

theorem checking [DecidableEq O] (s : Fragment) (d : Delta) (g : Gamma O) (M : Tm O)
    (A : Ty O) : decide (synth s d g M = some A) = true ↔ HasType s d g M A := by
  rw [decide_eq_true_iff, correct]

def decideTyping [DecidableEq O] (s : Fragment) (d : Delta) (g : Gamma O) (M : Tm O)
    (A : Ty O) : Decidable (HasType s d g M A) :=
  decidable_of_iff _ (correct s d g M A)

end PC2D1.FND04.PolyCheck
