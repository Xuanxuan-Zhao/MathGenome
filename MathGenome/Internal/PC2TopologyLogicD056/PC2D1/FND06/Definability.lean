import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Definability
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02
open JointFoundations.FND02.Core Core.Omega Core.Truth Core.ClassRec Codes Codes.Grid
open Core.OD
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private makeSeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
universe u
namespace PC2D1.FND06.Definability
namespace API
abbrev realOD := @PC2D1.FND06.Definability.realOD
abbrev W := @PC2D1.FND06.Definability.W
abbrev defines := @PC2D1.FND06.Definability.defines
abbrev before := @PC2D1.FND06.Definability.before
end API

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
  {D : Machine E o} {P : Programs} {V : Rel 0} {α : Type}
set_option maxHeartbeats 1200000

theorem available : Expected.available.{u} := by
  obtain ⟨Q,h⟩ := internalCodes.{u}
  obtain ⟨r,U,g⟩ := finiteReflection.{u} |>.2
  refine ⟨Q,r,U,fun E H => ⟨(g E H Fin.elim0).1,?_⟩⟩
  intro w hw
  obtain ⟨I,l,t,_⟩ := h E H w hw
  exact ⟨I,H,hw,l,t⟩

local notation "u2" x:max => (some (some x))
local notation "u3" x:max => (some (some (some x)))
local notation "u4" x:max => (some (some (some (some x))))
local notation "u5" x:max => (some (some (some (some (some x)))))
local notation "u6" x:max => (some (some (some (some (some (some x))))))

def solutionForm (Q : Programs) (w m e c n k f r y : α) : Form α :=
  Core.mem y m ⊓ Core.exist (mapEntry (some w) (some m) none ⊓
    agF (some n) (some f) none ⊓ Core.eval none (some n) (some r) ⊓
    Core.eval none (some k) (some y) ⊓ atSat Q (some m) (some e) (some c) none)

def recordForm (Q : Programs) (U : Rel 0) (a c n f r x : α) : Form α :=
  Core.exist (omegaForm none ⊓ Core.subset (some r) none ⊓ Core.mem (some n) none ⊓
    Core.exist (Core.successor (u2 n) none ⊓ fitForm Q (u2 c) none ⊓
      Core.exist (Core.exist (atRel U (u4 a) (some none) ⊓ graphF (some none) none ⊓
        Core.mem (u4 r) (some none) ⊓ mapEntry (u4 n) (some none) (u4 f) ⊓
        Core.univ (Core.univ ((Core.eval (u6 f) (some none) none).imp
          (Core.ordinal none ⊓ Core.mem none (u6 a)))) ⊓
        Core.univ ((solutionForm Q (u4 none) (u2 none) (some none) (u5 c) (u5 n)
          (u3 none) (u5 f) (u5 r) none).iff (Core.eq none (u5 x)))))))

def odForm (Q : Programs) (U : Rel 0) : Dom 0 :=
  Core.exist (Core.exist (Core.exist (Core.exist (Core.exist
    (recordForm Q U (u4 none) (u3 none) (u2 none) (some none) none (u5 none))))))

variable (C : Context D P)
include C

theorem solutionSpec (v : α → M) (w m e c n k f r y : α) :
    Core.satisfies E (solutionForm P w m e c n k f r y) v ↔
    solves E P (v w) (v m) (v e) (v c) (v n) (v k) (v f) (v r) (v y) := by
  simp only [solutionForm,solves,sat_inf,sat_ex,memClause,satMap C,agFSpec C,
    sat_eval,atSatSpec,Option.elim,and_assoc]

theorem recordSpec (U : Rel 0) (v : α → M) (a c n f r x : α) :
    Core.satisfies E (recordForm P U a c n f r x) v ↔
    defines E D P U ⟨v a,v c,v n,v f⟩ (v r) (v x) := by
  simp only [recordForm,defines,Core.subset,Core.ball,Core.successor,nextSet,setIncl,
    sat_inf,sat_ex,sat_all,sat_or,sat_iff,sat_eq,sat_imp,memClause,omegaSpec C,
    fitSpec C,relSpec,graphFSpec C,satMap C,sat_eval,ordinalSpec,solutionSpec C,
    Option.elim,and_assoc,exists_eq_left]

theorem odSpec (U : Rel 0) (x : M) :
    point E (odForm P U) Fin.elim0 x ↔ realOD E D P U x := by
  simp only [point,odForm,sat_ex,recordSpec C,Option.elim,realOD,← ex4 C]

omit C in
theorem firstOrder : Expected.firstOrder.{u} := by
  intro Q U
  refine ⟨recordForm Q U 0 1 2 3 4 5,odForm Q U,HOD.form (odForm Q U),?_⟩
  intro A _ R w I h
  refine ⟨fun d r x => recordSpec h U ![d.stage,d.formula,d.len,d.params,r,x] 0 1 2 3 4 5,
    odSpec h U,fun x => ?_⟩
  rw [HOD.formSpec,W,show point R (odForm Q U) Fin.elim0 = realOD R I Q U from
    funext fun y => propext (odSpec h U y)]

private def bitForm (Q : Programs) : TupleForm 3 :=
  Core.bex 1 (Core.bex (some 1) (call Q .pair (u2 1) (some none) none none (u2 0) ⊓
    Core.exist (Core.eval (u3 2) (u2 none) none ⊓ Core.mem (some none) none)))

private theorem bitSpec (s : Fin 3 → M) (h : s 1 = o) :
    Core.satisfies E (bitForm P) s ↔
    ∃ i j : Num E o, s 0 = (D.ops.pair i j).val ∧
      ∃ r, graphValue E (s 2) i.val r ∧ E j.val r := by
  simp only [bitForm,sat_bex,sat_inf,call_clause,sat_ex,sat_eval,memClause,
    Option.elim,h,subEx (E := E) (o := o)]
  exact exists_congr fun i => exists_congr fun j => and_congr_left' (C.R .pair i j j _)

theorem joinGraph (n f : M) (hf : graphOn E f n) :
    ∃ z, setIncl E z o ∧ ∀ (i : Num E o) r, graphValue E f i.val r → setIncl E r o →
      ∀ j : Num E o, E (D.ops.pair i j).val z ↔ E j.val r := by
  let p := fun x => ∃ i j : Num E o, x = (D.ops.pair i j).val ∧
    ∃ r, graphValue E f i.val r ∧ E j.val r
  have dp : DefP E p :=
    ⟨Fin 3,inferInstance,bitForm P,![.inl (),.inr o,.inr f],fun _ => bitSpec C _ rfl⟩
  obtain ⟨z,hz⟩ := cutP C.H o (p := p) dp
  refine ⟨z,fun x h => ((hz x).mp h).1,?_⟩
  intro i r hr _ j
  rw [hz]
  constructor
  · rintro ⟨_,a,b,h,t,ht,hj⟩
    have e : D.ops.pair i j = D.ops.pair a b := Subtype.ext h
    have ei : i = a := by simpa only [C.Lw.fst] using congrArg D.ops.left e
    have ej : j = b := by simpa only [C.Lw.snd] using congrArg D.ops.right e
    subst a b
    rwa [valEq hf hr ht]
  · exact fun h => ⟨(D.ops.pair i j).property,i,j,rfl,r,hr,h⟩

omit C in
theorem join : Expected.join.{u} := by
  intro A _ R w I Q h
  refine ⟨joinGraph h,?_⟩
  intro n v hv
  obtain ⟨b,_,hb⟩ := containsTuple h.H w v
  obtain ⟨f,hf,read⟩ := makeSeq h (m := b) (fun i => ⟨v i,hb i⟩)
  obtain ⟨z,hz,bits⟩ := joinGraph h _ f hf.1
  exact ⟨z,hz,fun i => bits (I.ops.num i.val) (v i) (read i) (hv i)⟩

omit C in
private theorem dataInfo {T : M → M → Prop} (G : hierarchy E T (rel E V))
    {d : Description M} (h : ∃ r x, defines E D P V d r x) :
    isOrdSet E d.stage ∧ E d.len o ∧ good E d.len d.params ∧ E d.formula o := by
  obtain ⟨r,x,_,hn,k,_,⟨c,_,hc,_⟩,m,e,hm,_,_,hf,ho,_⟩ := h
  exact ⟨G.2.1 _ _ hm,hn,⟨hf.1,fun i a h => (ho i a h).1⟩,hc.symm ▸ c.property⟩

private theorem sameOrd {a b : M} (ha : isOrdSet E a) (hb : isOrdSet E b)
    (l : ¬ E a b) (r : ¬ E b a) : a = b :=
  ((ordinalComparison E C.H a b ha hb).1.resolve_left l).resolve_right r

private theorem sameData {d e : Description M}
    (hd : isOrdSet E d.stage ∧ E d.len o ∧ good E d.len d.params ∧ E d.formula o)
    (he : isOrdSet E e.stage ∧ E e.len o ∧ good E e.len e.params ∧ E e.formula o)
    (l : ¬ before E d e) (r : ¬ before E e d) : d = e := by
  obtain ⟨a,c,n,f⟩ := d
  obtain ⟨b,t,k,g⟩ := e
  simp only [before] at l r
  obtain ⟨ha,hn,hf,hc⟩ := hd
  obtain ⟨hb,hk,hg,ht⟩ := he
  dsimp only at *
  have ab := sameOrd C ha hb (fun h => l (.inl h)) (fun h => r (.inl h))
  subst b
  have nk := sameOrd C (natOrd C _ hn) (natOrd C _ hk)
    (fun h => l (.inr ⟨rfl,.inl h⟩)) (fun h => r (.inr ⟨rfl,.inl h⟩))
  subst k
  have ag := ((lexCompare C.H (natOrd C _ hn) hf hg).resolve_right (by
    rintro (h|h)
    · exact l (.inr ⟨rfl,.inr ⟨rfl,.inl h⟩⟩)
    · exact r (.inr ⟨rfl,.inr ⟨rfl,.inl h⟩⟩)))
  have fg := extSet C.H fun x => Iff.intro (graphSub C.H hf.1 ag x)
    (graphSub C.H hg.1 (agree.sym hf.1 hg.1 (fun _ => id) ag) x)
  subst g
  have ct := sameOrd C (natOrd C _ hc) (natOrd C _ ht)
    (fun h => l (.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,h⟩⟩⟩))
    (fun h => r (.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,h⟩⟩⟩))
  rw [ct]

omit C in
theorem least : Expected.least.{u} := by
  intro A _ R w I Q U T H G p dp valid ex
  have ok := fun d h => dataInfo G (valid d h)
  let heights := fun a => ∃ c n f, p ⟨a,c,n,f⟩
  have dh : DefP R heights := by
    apply Reflection.D.ex
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact Reflection.D.sub dp ![.inl (u3 ()),.inl (u2 none),.inl (some none),.inl none]
  obtain ⟨⟨a,c,n,f⟩,h⟩ := ex
  obtain ⟨s,⟨c₁,n₁,f₁,h₁⟩,ms⟩ := minOrd H.H (p := heights) dh ⟨a,c,n,f,h⟩
    (fun _ ⟨_,_,_,l⟩ => (ok _ l).1)
  let lengths := fun k => ∃ t g, p ⟨s,t,k,g⟩
  have dl : DefP R lengths := by
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact Reflection.D.sub dp ![.inr s,.inl (some none),.inl (u2 ()),.inl none]
  obtain ⟨k,⟨t₂,g₂,h₂⟩,mk⟩ := minOrd H.H (p := lengths) dl ⟨n₁,c₁,f₁,h₁⟩
    (fun _ ⟨_,_,l⟩ => natOrd H _ (ok _ l).2.1)
  let tuples := fun g => ∃ t, p ⟨s,t,k,g⟩
  have dt : DefP R tuples := by
    apply Reflection.D.ex
    exact Reflection.D.sub dp ![.inr s,.inl none,.inr k,.inl (some ())]
  obtain ⟨g,⟨t₃,h₃⟩,mg⟩ := lexMin H H.H H.ho (ok _ h₂).2.1 (p := tuples) dt
    ⟨g₂,t₂,h₂⟩ (fun _ ⟨_,l⟩ => (ok _ l).2.2.1)
  obtain ⟨t,ht,mt⟩ := minOrd H.H (p := fun t => p ⟨s,t,k,g⟩)
    (Reflection.D.sub dp ![.inr s,.inl (),.inr k,.inr g]) ⟨t₃,h₃⟩
    (fun _ l => natOrd H _ (ok _ l).2.2.2)
  have minimal : ∀ e, p e → ¬ before R e ⟨s,t,k,g⟩ := by
    rintro ⟨b,j,m,u⟩ q
    simp only [before]
    rintro (l|⟨rfl,l|⟨rfl,l|⟨rfl,l⟩⟩⟩)
    · exact ms _ ⟨_,_,_,q⟩ l
    · exact mk _ ⟨_,_,q⟩ l
    · exact mg _ ⟨_,q⟩ l
    · exact mt _ q l
  refine ⟨_,⟨ht,minimal⟩,?_⟩
  rintro e ⟨he,me⟩
  exact sameData H (ok e he) (ok _ ht) (minimal e he) (me _ ht)

/-- In the successor selection rule, minimize over records only.
The real and the successor are existentially quantified inside the test. -/
theorem leastWitness {T : M → M → Prop} (G : hierarchy E T (rel E V))
    {q : M → Prop} (dq : DefP E q) (ex : ∃ x, q x ∧ realOD E D P V x) :
    let eligible := fun d => ∃ x, q x ∧ ∃ r, defines E D P V d r x
    ∃! d, eligible d ∧ ∀ e, eligible e → ¬ before E e d := by
  intro eligible
  have dp : Def4 E eligible := by
    apply Reflection.D.ex
    refine (param (p := q) dq none).and ?_
    apply Reflection.D.ex
    exact ⟨Fin 6,inferInstance,recordForm P V 0 1 2 3 4 5,
      ![.inl (u2 0),.inl (u2 1),.inl (u2 2),.inl (u2 3),.inl none,.inl (some none)],
      fun _ => recordSpec C V _ _ _ _ _ _ _⟩
  obtain ⟨x,hx,d,r,h⟩ := ex
  exact least E D P V T C G eligible dp (fun _ ⟨y,_,s,k⟩ => ⟨s,y,k⟩) ⟨d,x,hx,r,h⟩

end PC2D1.FND06.Definability
