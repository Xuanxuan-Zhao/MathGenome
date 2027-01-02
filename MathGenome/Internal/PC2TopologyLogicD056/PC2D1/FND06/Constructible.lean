import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Constructible
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D03_01
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.Constructible
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open private voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

abbrev API.relativeL := @PC2D1.FND06.Constructible.relativeL

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {P : Programs}
  {o r : M} {D : Machine E o}

private theorem boundedOrder {q c : Form (Fin 3)} (H : modelsZF E)
    (L : HierarchyLaws E P false true r) (W : Laws E P true r q c)
    (s : M) (hs : ∀ x, E x s → x ∈ relativeL E P r) : Well E s (At E true r c) := by
  obtain ⟨a,t,eq⟩ := Verify.towerOf L
  obtain ⟨i,m,oi,f,b⟩ := Verify.bounds H t s
  rw [eq] at b
  have inc : setIncl E s m := fun x h => b x h (hs x h)
  obtain ⟨w,g,_⟩ := W.1 i oi
  have h : Well E m (At E true r c) :=
    (((W.2.1 i w g).2 m f).2.1).congr fun x _ y hy => W.2.2.2.1 i m w f g y hy x
  exact ⟨fun a ha => h.1 a (fun x hx => inc x (ha x hx)),
    fun x hx => h.2.1 x (inc x hx),
    fun x hx y hy => h.2.2.1 x (inc x hx) y (inc y hy),
    fun x hx y hy z hz => h.2.2.2 x (inc x hx) y (inc y hy) z (inc z hz)⟩

private theorem emptyPredicate (C : Context D P)
    (A : ∀ (S : Set M) [Nonempty S], Core.innerModel E Core.ZF S → Agreement E S P)
    (hr : voidSet E r) :
    relativeL E P r = {x | Core.satisfies E (Core.Constructible.inL P ()) (fun _ => x)} := by
  obtain ⟨z,hz,e⟩ := C.ho.1.1
  have ro := ordMember (Verify.omegaOrd C.H C.ho) hz
  rw [voidEq C.H e hr] at ro
  have ord := (Reflection.ordIff E r).mpr ro
  have K := (Verify.model C (hierarchyLaws C false true r)).1
  have L := (Verify.model C (hierarchyLaws C false false r)).1
  apply Set.Subset.antisymm
  · rintro x ⟨i,m,f,h⟩
    apply (inL_iff_level C (fun _ => x) () r).mpr
    exact L.1 x m h (Relative.contains C A L (L.2.1 r ord) f)
  · intro x hx
    obtain ⟨i,m,f,h⟩ := (inL_iff_level C (fun _ => x) () r).mp hx
    exact K.1 x m h (Relative.contains C A K (K.2.1 r ord) f)

-- D03-01 can choose different syntax programs. Identify the two classes by
-- the minimality of the base hierarchy and the trace theorem for ordinals.
private theorem realModel (C : Context D P)
    (A : ∀ (S : Set M) [Nonempty S], Core.innerModel E Core.ZF S → Agreement E S P)
    (hr : setIncl E r o) : Core.innerModel E Core.ZFC (relativeL E P r) ∧ r ∈ relativeL E P r := by
  have ord : ∀ x, E x r → isOrdSet E x :=
    fun x h => ordMember (Verify.omegaOrd C.H C.ho) (hr x h)
  obtain ⟨_,_,Q,H⟩ := hodAndRelativeConstructibility.{u}
  obtain ⟨_,_,B,rb,minB,Z,mem,_⟩ := (H E C.H).2.2.2.2 r
  obtain ⟨_,eqB⟩ := mem ord
  obtain ⟨F,rf,minF⟩ := Relative.least C A r
  obtain ⟨rk,eqF⟩ := (Relative.trace C A r).2 ord
  have same := Set.Subset.antisymm (minF _ B rb) (minB _ F rf)
  rw [← eqB, ← same, eqF] at Z
  exact ⟨Z,rk⟩

theorem construction : Expected.construction.{u} := by
  obtain ⟨P,T,hT,H⟩ := hierarchyAbsoluteness.{u}
  obtain ⟨q,Q⟩ := ordersExist.{u} P true
  refine ⟨P,T,q,classOrder true q,hT,?_⟩
  intro M _ E Z
  obtain ⟨machines,agree⟩ := H E Z
  refine ⟨agree,?_,?_⟩
  · intro S _ d K r i oi
    obtain ⟨o,hi,ho,pw,⟨B,l,rep,_,I,A,_⟩,st⟩ :=
      agree S d (fun σ h => K σ (hT h))
    have X : Context B P := ⟨Z,ho,l,rep⟩
    have Y : Context I P := ⟨K,hi,A.1,A.2.1⟩
    have common (j : S) (hj : E j.val i.val ∨ j = i) :
        ∃ m : S, level (sub E S) P false true r j m ∧
          level E P false true r.val j.val m.val ∧
          (true = true → ∀ x, E x m.val → (E x r.val ↔ E x r.val)) := by
      have oj : isOrdSet E j.val := hj.elim (ordMember oi) (fun h => h.symm ▸ oi)
      have step := st.2.2.2 false true r j
      obtain ⟨m,f,_⟩ := step.2.1 oj
      exact ⟨m,f,(step.2.2 m).mp f,fun _ _ _ => Iff.rfl⟩
    obtain ⟨m,f,g,_⟩ := common i (.inr rfl)
    obtain ⟨w,u,v⟩ := Canonical.absolute d X Y A pw (Q X r.val) (Q Y r) i common i (.inr rfl)
    exact ⟨m,w,f,g,u,v⟩
  · intro o ho
    refine ⟨machines o ho,?_⟩
    obtain ⟨D,l,rep,_⟩ := machines o ho
    have C : Context D P := ⟨Z,ho,l,rep⟩
    have A (S : Set M) [Nonempty S] (h : Core.innerModel E Core.ZF S) : Agreement E S P :=
      agree S h.1 fun σ hs => h.2.2 σ (hT hs)
    intro r hr
    have L := hierarchyLaws C false true r
    have W := orderLaws C (Q C r)
    obtain ⟨model,mem⟩ := realModel C A hr
    exact ⟨L,model,mem,emptyPredicate C A,W,boundedOrder Z L W⟩

end PC2D1.FND06.Constructible
