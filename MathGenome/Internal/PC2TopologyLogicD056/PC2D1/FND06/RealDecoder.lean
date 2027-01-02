import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RealDecoder
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Definability
import Batteries.Tactic.OpenPrivate

open FirstOrder.Language JointFoundations.FND02
open JointFoundations.FND02.Core Core.Omega Core.Truth Core.ClassRec Codes Codes.Grid
open Core.OD
open private nextEq noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
universe u
namespace PC2D1.FND06.RealDecoder
open Definability
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
  {D : Machine E o} {P : Programs} {V q : Rel 0} {α : Type} {T : M → M → Prop}
  (C : Context D P) (G : hierarchy E T (rel E V))
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
local notation "η" => D.ops.num
local notation "u2" x:max => (some (some x))
local notation "u3" x:max => (some (some (some x)))
local notation "u4" x:max => (some (some (some (some x))))
local notation "u5" x:max => (some (some (some (some (some x)))))
local notation "u6" x:max => (some (some (some (some (some (some x))))))

include C
def packedDom (P : Programs) (V : Rel 0) : Dom 0 :=
  Core.exist (Core.exist (Core.exist (Core.exist
    (admF P V (u3 none) (u2 none) (some none) none ⊓
     packF (u3 none) (u2 none) (some none) none (u4 none)))))

def packedLt (P : Programs) (V : Rel 0) : Rel 0 :=
  Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (
    admF P V (some (some (some (some (some (some (some (none)))))))) (some (some (some (some (some (some (none))))))) (some (some (some (some (some (none)))))) (some (some (some (some (none))))) ⊓
    (admF P V (some (some (some (none)))) (some (some (none))) (some (none)) (none) ⊓
    (packF (some (some (some (some (some (some (some (none)))))))) (some (some (some (some (some (some (none))))))) (some (some (some (some (some (none)))))) (some (some (some (some (none))))) (some (some (some (some (some (some (some (some (some (none)))))))))) ⊓
    (packF (some (some (some (none)))) (some (some (none))) (some (none)) (none) (some (some (some (some (some (some (some (some (none))))))))) ⊓
     earlyF (some (some (some (some (some (some (some (none)))))))) (some (some (some (some (some (some (none))))))) (some (some (some (some (some (none)))))) (some (some (some (some (none))))) (some (some (some (none)))) (some (some (none))) (some (none)) (none))))))))))))

theorem domSpec (V : Rel 0) (x : M) :
    point E (packedDom P V) Fin.elim0 x ↔
    ∃ d, admissible E D (rel E V) d ∧ pack E d x := by
  simp only [point,packedDom,sat_ex,sat_inf,admFSpec C,packFSpec C,Option.elim,← ex4 C]

include G
theorem wo : wellOrderOn E (point E (packedDom P V) Fin.elim0) (rel E (packedLt P V)) := by
  have a := funext fun x => propext (domSpec C V x)
  have b : rel E (packedLt P V) = fun p q => ∃ d e,
      admissible E D (rel E V) d ∧ admissible E D (rel E V) e ∧
      pack E d p ∧ pack E e q ∧ earlier E d e := by
    funext x y
    apply propext
    simp only [rel,instanceRel,packedLt,sat_ex,sat_inf,admFSpec C,packFSpec C,earlyFSpec C,
      Option.elim,← ex4 C]
  rw [a,b]
  exact packedOrder C G

local notation "Index" => indexed E (point E (packedDom P V) Fin.elim0)
  (rel E (packedLt P V)) (rel E q)

theorem getIndex : ∃ q : Rel 0, indexed E (point E (packedDom P V) Fin.elim0)
    (rel E (packedLt P V)) (rel E q) := by
  obtain ⟨p,_,hp⟩ := rankRecursion.{u}
  obtain ⟨q,hq⟩ := classRecursion.{u} (packedDom P V) (packedLt P V) p
  obtain ⟨spec,total,_⟩ := hp E C.H Fin.elim0
  obtain ⟨sl,wf⟩ := recProps (wo C G)
  have sol := (hq E C.H Fin.elim0 sl wf (fun x _ _ _ g _ => (total x g).1)).1
  exact ⟨q,indexFrom (q := q) spec (fun x g => (total x g).2) sol⟩

theorem inj (J : Index) {x y t : M} (h : rel E q x t) (k : rel E q y t) : x = y := by
  rcases (wo C G).2.2.2.1 x y (J.1 x t h).1 (J.1 y t k).1 with e|l|l
  · exact e
  · exact (noLoop C.H _ (J.2.2 _ _ _ _ h k l)).elim
  · exact (noLoop C.H _ (J.2.2 _ _ _ _ k h l)).elim

theorem definesUnique {d : Description M} {r x y : M}
    (h : defines E D P V d r x) (l : defines E D P V d r y) : x = y := by
  obtain ⟨_,_,k,hk,_,m,e,hm,he,_,_,_,s⟩ := h
  obtain ⟨_,_,j,hj,_,n,f,hn,hf,_,_,_,t⟩ := l
  have eq := nextEq C.H hj hk
  subst j
  have eq := (G.2.2.1 _ (G.2.1 _ _ hm)).unique hn hm
  subst n
  have eq := graphUnique C.H hf he
  subst f
  exact (t x).mp ((s x).mpr rfl)

omit G in
private theorem padded {d : Description M} {r x : M}
    (h : defines E D P V d r x) :
    ∃ c, admissible E D (rel E V) ⟨d.stage,c,d.len,d.params⟩ := by
  obtain ⟨_,hn,_,_,_,m,_,hm,_,_,hf,ho,_⟩ := h
  let n : Num E o := ⟨d.len,hn⟩
  let p : TupleForm 1 := Core.eq 0 0
  let c := η (code (tree Fin.val p))
  have fit := tupleFit C (k := 0) p
  refine ⟨c.val,c,n,rfl,rfl,fit.1,?_,m,hm,hf,fun i a ha => (ho i a ha).1⟩
  intro h
  apply fit.2
  rcases (ordinalComparison E C.H _ _ (natOrd C _ (D.ops.succ (η 0)).property)
    (natOrd C _ (D.ops.succ n).property)).1 with l|e|l
  · exact (natOrd C _ (width D c).property).1 _ h _ l
  · exact e.symm ▸ h
  · have eq := ((C.Lw.next (η 0) _).mp l).resolve_left (C.Lw.empty _)
    have mem := (C.Lw.next n n.val).mpr (.inr rfl)
    rw [eq] at mem
    exact (C.Lw.empty _ mem).elim

def decoder (P : Programs) (V q : Rel 0) : TupleForm 4 :=
  Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (
    atRel q (u4 none) (u5 1) ⊓
    packF (u3 none) (u2 none) (some none) none (u4 none) ⊓
    recordForm P V (u3 none) (u5 2) (some none) none (u5 3) (u5 0))))))

omit G in
theorem decoderSpec (V q : Rel 0) (v : Fin 4 → M) :
    Core.satisfies E (decoder P V q) v ↔
    ∃ z s c n f, rel E q z (v 1) ∧ pack E ⟨s,c,n,f⟩ z ∧
      defines E D P V ⟨s,v 2,n,f⟩ (v 3) (v 0) := by
  simp only [decoder,sat_ex,sat_inf,relSpec,packFSpec C,recordSpec C,Option.elim,and_assoc]

/-- The first ordinal indexes the stage and parameter data with a dummy formula.
The second ordinal restores the actual formula, whose last two slots hold r and y. -/
theorem decode : ∃ p : TupleForm 4, ∀ x, realOD E D P V x →
    ∃ a b r, isOrdSet E a ∧ isOrdSet E b ∧ setIncl E r o ∧
      ∀ y, Core.satisfies E p ![y,a,b,r] ↔ y = x := by
  obtain ⟨q,J⟩ := getIndex C G
  refine ⟨decoder P V q,?_⟩
  rintro x ⟨⟨s,b,n,f⟩,r,h⟩
  obtain ⟨c,hc⟩ := padded C h
  obtain ⟨i,hi,_⟩ := pairExists E C.H s c
  obtain ⟨j,hj,_⟩ := pairExists E C.H n f
  obtain ⟨z,hz,_⟩ := pairExists E C.H i j
  have dom := (domSpec C V z).mpr ⟨⟨s,c,n,f⟩,hc,i,j,hi,hj,hz⟩
  obtain ⟨a,ha,_⟩ := J.2.1 z dom
  have ob : isOrdSet E b := by
    obtain ⟨_,_,_,_,⟨t,_,e,_⟩,_⟩ := h
    rw [show b = t.val from e]
    exact natOrd C _ t.property
  refine ⟨a,b,r,(J.1 _ _ ha).2,ob,h.1,fun y => ?_⟩
  rw [decoderSpec C]
  change (∃ w u d k g, rel E q w a ∧ pack E ⟨u,d,k,g⟩ w ∧
    defines E D P V ⟨u,b,k,g⟩ r y) ↔ y = x
  constructor
  · rintro ⟨w,u,d,k,g,hw,⟨i',j',hi',hj',hw'⟩,hy⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality E C.H _ _ _ _ _ _ hz hw').mp (inj C G J ha hw)
    obtain ⟨rfl,rfl⟩ := (pairEquality E C.H _ _ _ _ _ _ hi hi').mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality E C.H _ _ _ _ _ _ hj hj').mp rfl
    exact definesUnique C G hy h
  · rintro rfl
    exact ⟨z,s,c,n,f,ha,⟨i,j,hi,hj,hz⟩,h⟩

end PC2D1.FND06.RealDecoder
