import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PARecordExist
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PAUnits
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PACollect

namespace PC2D1.FND04.PARecordExist
open Arithmetic HilbertSyntax PABase PAUnits Function FirstOrder.Language
set_option maxHeartbeats 2000000
attribute [local instance] PAUnits.modelRing
attribute [local simp] ez es ea eb ev eqn impn alln exn conjn len ltn
variable {M : Type} [(lang []).Structure M] [Nonempty M]

def params (ρ : Nat → M) := fun n => ρ (n+20)
def Holds (a : F) (p : Nat → M) (i u : M) :=
  sat (fun | 0 => i | 1 => u | n+2 => p n) a

@[local simp] theorem params_up (ρ : Nat → M) (n : Nat) (u : M) (h : n < 20) :
    params (update ρ n u) = params ρ := by
  funext i
  exact update_of_ne (by omega : i+20 ≠ n) _ _

theorem subSat (a : F) (σ : Nat → T) (ρ : Nat → M) :
    sat ρ (a.subst σ) ↔ sat (fun n => (σ n).realize ρ) a := by
  unfold sat
  rw [Hilbert.toSub,FOL.SubProof.sat]

@[local simp] theorem entrySat (a : F) (ρ : Nat → M) :
    sat ρ (entry a) ↔ Holds a (params ρ) (ρ 0) (ρ 1) := by
  rw [entry,subSat,Holds]
  apply iff_of_eq
  apply congrArg (fun η => sat η a)
  funext n
  match n with | 0 | 1 | _+2 => rfl

variable [hm : Fact (Hilbert.Models PA M)]
include hm
def Read (b d i u : M) := D u b ∧ ∃ q, D q b ∧ Div b (ModM i d) q u

@[local simp] theorem readSat (ρ : Nat → M) (b d i u : T) :
    sat ρ (readAt b d i u) ↔ Read (b.realize ρ) (d.realize ρ) (i.realize ρ) (u.realize ρ) := by
  rw [readAt,subSat,PABase.graph]
  simp only [modulus,ea,eb,es,ez,ev]
  rfl

theorem modPos (i d : M) : R Z (ModM i d) := ⟨_,ac _ _⟩

theorem adjust {m N : M} (pos : R Z m) (h : UnitM N m) (b u : M) :
    ∃ t, Cong (b+N*t) u m := by
  obtain ⟨x,r,s,e⟩ := h
  have hb : D (1*b) (m*b) := timesD b pos
  rw [one_mul] at hb
  obtain ⟨w,hw⟩ := hb
  change w+b = m*b at hw
  refine ⟨x*(u+w),r*(u+w),s*(u+w)+b,?_⟩
  calc
    _ = b+(x*N+r*m)*(u+w) := by ring
    _ = u+(w+b)+s*(u+w)*m := by rw [e]; ring
    _ = _ := by rw [hw]; ring

theorem toRead {b d i u : M} (hu : R u (ModM i d)) (h : Cong b u (ModM i d)) :
    Read b d i u := by
  let m := ModM i d
  obtain ⟨x,y,e⟩ := h
  obtain ⟨q,hq,r,hr,eqr,lt⟩ := hasDiv _ (modPos i d) b
  change b = q*m+r at eqr
  have dv : Div (b+x*m) m (q+x) r := ⟨by
    change b+x*m = (q+x)*m+r
    rw [eqr]; ring,lt⟩
  have du : Div (b+x*m) m y u := ⟨e.trans (ac _ _),hu⟩
  obtain rfl := (uniqueDiv dv du).2
  exact ⟨hr,q,hq,eqr,lt⟩

local infixr:30 " ⟹ " => Formula.imp
local infixr:35 " ⋏ " => Formula.conj

def stage (a : F) : F :=
  let m := modAt (v 0) (v 4)
  Arithmetic.le (v 11) (v 2) ⟹ Formula.ex 10 (Formula.ex 12
    ((Formula.all 0 (Arithmetic.lt (v 0) (v 11) ⟹
      divides m (v 12) ⋏ Formula.ex 1 (Arithmetic.le (v 1) (v 3) ⋏
        entry a ⋏ congruent (v 10) (v 1) m))) ⋏
     Formula.all 0 (Arithmetic.le (v 11) (v 0) ⟹ Arithmetic.lt (v 0) (v 2) ⟹
       unitMod (v 12) m)))

def StageM (P : M → M → Prop) (l k d j : M) :=
  D j l → ∃ b N : M,
    (∀ i, R i j → DivBy (ModM i d) N ∧
      ∃ u, D u k ∧ P i u ∧ Cong b u (ModM i d)) ∧
    ∀ i, D j i → R i l → UnitM N (ModM i d)

theorem stageSat (a : F) (ρ : Nat → M) :
    sat ρ (stage a) ↔ StageM (Holds a (params ρ)) (ρ 2) (ρ 3) (ρ 4) (ρ 11) := by
  simp (disch := decide) [stage,divides,modAt,one,unitMod,congruent,-and_imp]
  rfl

theorem advance {P : M → M → Prop} {l k d : M}
    (hl : LargeM l k d) (hp : ∀ i, R i l → ∃ u, D u k ∧ P i u)
    (j : M) (ih : StageM P l k d j) : StageM P l k d (S j) := by
  intro hj
  obtain ⟨b,N,old,future⟩ := ih (weakR hj)
  obtain ⟨u,hu,pu⟩ := hp j hj
  let m := ModM j d
  obtain ⟨t,ht⟩ := adjust (modPos j d) (future j (reflD _) hj) b u
  refine ⟨b+N*t,N*m,?_,?_⟩
  · intro i hi
    rcases splitD (succD.mp hi) with lt|rfl
    · obtain ⟨⟨q,eq⟩,w,hw,pw,x,y,e⟩ := old i lt
      refine ⟨⟨q*m,by rw [eq]; ring⟩,w,hw,pw,x,y+q*t,?_⟩
      calc
        _ = b+x*ModM i d+N*t := by ring
        _ = _ := by rw [e,eq]; ring
    · exact ⟨⟨N,rfl⟩,u,hu,pu,ht⟩
  · intro i hi hil
    obtain ⟨x,_,hx⟩ := inverseM (modPos j d) (modPos i d) (pairM hl hi hil)
    exact productM (future i (weakR hi) hil) ⟨x,hx⟩

theorem construct (a : F) (ρ : Nat → M) (l k d : M)
    (hl : LargeM l k d)
    (hp : ∀ i, R i l → ∃ u, D u k ∧ Holds a (params ρ) i u) :
    ∃ b, ∀ i, R i l → ∃ u, D u k ∧ Holds a (params ρ) i u ∧ Read b d i u := by
  let η := update (update (update ρ 2 l) 3 k) 4 d
  have init : StageM (Holds a (params ρ)) l k d Z := by
    intro _
    exact ⟨0,1,fun i hi => (excl hi (botD i)).elim,
      fun _ _ _ => ⟨1,0,0,by simp⟩⟩
  obtain ⟨b,N,h,_⟩ := ind (stage a) 11 η (StageM (Holds a (params ρ)) l k d)
    (by intro j; simp (disch := decide) [stageSat,η]) init (advance hl hp) l (reflD _)
  refine ⟨b,?_⟩
  intro i hi
  obtain ⟨_,u,hu,pu,cu⟩ := h i hi
  have hm' : D d (ModM i d) := by
    have t : D (1*d) ((i+1)*d) := timesD d ⟨i,rfl⟩
    rw [one_mul] at t
    exact transD t ⟨1,rfl⟩
  exact ⟨u,hu,pu,toRead (transD (succD.mpr hu) (transD hl.1 hm')) cu⟩

omit hm in
theorem bounded : Expected.bounded := by
  intro a
  apply prove
  intro N _ _ h ρ
  simp (disch := decide) [boundedBody,small,recorded,each,large,divides,-and_imp]
  intro hp hl hd
  exact construct a ρ (ρ 2) (ρ 3) (ρ 4) ⟨hl,hd⟩ hp

omit hm in
theorem existence : Expected.existence := by
  intro a
  apply prove
  intro N _ _ h ρ
  simp (disch := decide) [existenceBody,small,recorded,each,large,divides,-and_imp]
  intro hp
  obtain ⟨z,hz⟩ := PACollect.fresh (insert 0 (insert 1 (entry a).fv))
  simp only [Finset.mem_insert,not_or] at hz
  obtain ⟨k,hk⟩ := PACollect.uniform (entry a) [1] 0 z hz.1 hz.2.2
    (by simp [hz.2.1]) ρ (ρ 2) (by simpa (disch := decide) [exBlock] using hp)
  simp (disch := decide) [PACollect.witnesses] at hk
  obtain ⟨d,hd⟩ := largeM k (ρ 2)
  exact ⟨k,hk,d,hd,construct a ρ (ρ 2) k d hd hk⟩

def extended : F :=
  (Arithmetic.lt (v 0) (v 5) ⟹ readAt (v 2) (v 3) (v 0) (v 1)) ⋏
    (Formula.equal (v 0) (v 5) ⟹ Formula.equal (v 1) (v 4))

theorem extendedSat (ρ : Nat → M) (i u : M) :
    Holds extended (params (update ρ 23 (ρ 2))) i u ↔
      (R i (ρ 2) → Read (ρ 20) (ρ 21) i u) ∧ (i = ρ 2 → u = ρ 22) := by
  simp [Holds,extended,params]

theorem sameRead {b d i u w : M} (h : Read b d i u) (g : Read b d i w) :
    u = w := by
  obtain ⟨_,_,_,hu⟩ := h
  obtain ⟨_,_,_,hw⟩ := g
  exact (uniqueDiv hu hw).2

theorem appendM (ρ : Nat → M) :
    ∃ d b, (∀ i, R i (ρ 2) → ∀ u, Read (ρ 20) (ρ 21) i u → Read b d i u) ∧
      Read b d (ρ 2) (ρ 22) := by
  obtain ⟨k,hk,hv⟩ := PACollect.upper (ρ 20) (ρ 22)
  obtain ⟨d,hd⟩ := largeM k (S (ρ 2))
  have hp : ∀ i, R i (S (ρ 2)) → ∃ u, D u k ∧
      Holds extended (params (update ρ 23 (ρ 2))) i u := by
    intro i hi
    rcases splitD (succD.mp hi) with lt|eq
    · obtain ⟨q,hq,u,hu,e⟩ := hasDiv _ (modPos i (ρ 21)) (ρ 20)
      refine ⟨u,transD hu hk,(extendedSat ρ i u).mpr ⟨fun _ => ⟨hu,q,hq,e⟩,?_⟩⟩
      intro f
      subst i
      exact (excl lt (reflD _)).elim
    · subst i
      exact ⟨_,hv,(extendedSat ρ _ _).mpr ⟨fun lt => (excl lt (reflD _)).elim,fun _ => rfl⟩⟩
  obtain ⟨b,hb⟩ := construct extended (update ρ 23 (ρ 2)) _ _ _ hd hp
  refine ⟨d,b,?_,?_⟩
  · intro i hi u hu
    obtain ⟨w,_,hw,r⟩ := hb i (succD.mpr (weakR hi))
    exact sameRead ((extendedSat ρ i w).mp hw |>.1 hi) hu ▸ r
  · obtain ⟨w,_,hw,r⟩ := hb (ρ 2) (reflD _)
    exact ((extendedSat ρ _ w).mp hw).2 rfl ▸ r

omit hm in
theorem append : Expected.append := by
  apply prove
  intro N _ _ h ρ
  simp [appendBody,preserves,each]
  exact appendM ρ

omit hm in
theorem restrict : Expected.restrict := by
  apply prove
  intro N _ _ h ρ
  simp [restrictBody,preserves,each]
  exact fun _ => ⟨ρ 21,ρ 20,fun _ _ _ hu => hu⟩

end PC2D1.FND04.PARecordExist
