import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TActuals
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TInterpret
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TCodes
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND04.TActuals
open TCodes TInterpret.Internal C04_07.Internal JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Reflection (D)
open private foldD foldNil foldCons foldInd foldUniq extendByD extendByUnique pairByD
  bindD varD constD pD tagEq pairEq from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TInterpret

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {c : Alphabet M} {R : Eval M}
variable (Z : modelsZF E) (hc : Realizes E c) (m : Machine c R) (r : Readable E R)
include Z hc m r in
private theorem replacementD {α : Type} (i j k : α) :
    D E (fun s => Matches c R E (c.repl c.nil (s i)) (s j) (s k)) := by
  refine bindD (f := fun s : α → M => c.repl c.nil (s i)) ?_ id
    (fun s v => Matches c R E v (s j) (s k))
    ((transport E Z c hc R m r).1 none (some j) (some k))
  simp only [Alphabet.repl,Alphabet.tag,Alphabet.seq,List.foldr_cons,List.foldr_nil]
  repeat' first | apply varD | apply constD | apply pD Z hc

theorem mapsD : Expected.mapsD.{u} := by
  intro M _ E Z c hc R m r _ one α g d xs ys
  have cd : Reflection.Def₂ E (ContextSet c R E one) := by
    intro β i j
    exact (foldD Z hc (extendByD Z hc r) one (0 : Fin 3) 1 2).sub ![.inr c.nil,.inl i,.inl j]
  have ld : ∀ {β : Type} (i j k : β), D E (fun s => ListValue c R E (s i) (s j) (s k)) :=
    fun i j k => foldD Z hc (pairByD Z hc r) c.nil i j k
  unfold Maps
  repeat' first | apply cd | apply ld | apply replacementD Z hc m r | apply D.mem | apply D.and | apply D.imp | apply D.all | apply D.ex

theorem instanceTransport : Expected.instanceTransport.{u} := by
  intro M _ E Z c hc R m r _ t xs v h δ ρ z l a
  obtain ⟨_,_,nil,cons,_,sub⟩ := transport E Z c hc R m r
  have q : Reflection.Def₂ E (fun x y => Matches c R E (c.repl c.nil x) y δ) := by
    intro α i j
    exact (replacementD Z hc m r (0 : Fin 3) 1 2).sub ![.inl i,.inl j,.inr δ]
  apply sub xs ρ δ t v z _ h a
  refine foldInd Z hc (pairByD Z hc r) (fun x y => Matches c R E (c.repl c.nil x) y δ) q (nil δ) ?_ l
  rintro e u x w p ⟨i,k,rfl⟩
  exact cons u x δ e i p k

theorem mapsNil : Expected.mapsNil.{u} := by
  intro M _ E Z c hc R m r _ one unit g hg
  refine ⟨hg, fun G _ δ _ => ?_⟩
  have l := (foldNil Z hc (pairByD Z hc r) c.nil δ c.nil).mpr rfl
  have k := (transport E Z c hc R m r).2.2.1 δ
  refine ⟨c.nil,?_,l,l,k,k⟩
  intro X h
  rw [(foldNil Z hc (extendByD Z hc r) one c.nil X).mp h]
  exact (unit _).mpr rfl

theorem mapsCons : Expected.mapsCons.{u} := by
  rintro M _ E Z c hc R m r f one _ g d xs ys A B x y maps ⟨X,hX,pA⟩ inst ⟨H,hH,px⟩
  refine ⟨maps.1,?_⟩
  intro G hG δ hδ
  have pe : HeadD E (ExtendBy c R E) := extendByD Z hc r
  have pp : HeadD E (PairBy c R) := pairByD Z hc r
  have eq : G = H := foldUniq Z hc pe (extendByUnique Z hc f) hG hH
  obtain ⟨ρ,mem,l,k,s,t⟩ := maps.2 G hG δ hδ
  obtain ⟨z,hx,hy,types⟩ := px δ (eq ▸ hδ)
  obtain ⟨Y,hB,hz⟩ := types B rfl
  obtain ⟨_,_,_,cons,_,sub⟩ := transport E Z c hc R m r
  refine ⟨c.p ρ z,?_,(foldCons Z hc pp _ _ _ _ _).mpr ⟨ρ,l,z,hx,rfl⟩,
    (foldCons Z hc pp _ _ _ _ _).mpr ⟨ρ,k,z,hy,rfl⟩,
    cons _ _ _ _ _ s hx,cons _ _ _ _ _ t hy⟩
  intro W hw
  obtain ⟨D₀,hD,F,ext,eval⟩ := (foldCons Z hc pe one c.nil A d W).mp hw
  have hρ := mem D₀ hD
  obtain ⟨T,hT⟩ := (ext.1.1.2 ρ hρ).exists
  have e : T = Y := f _ _ _ _ _ _ (sub _ _ _ _ _ _ s inst (eval _ _ hT)) hB
  exact (ext.2 _).mpr ⟨ρ,T,z,hρ,hT,e.symm ▸ hz,hc.2 _ _⟩

include Z hc in
set_option maxHeartbeats 2000000 in
private theorem classifierStep {j : M} {ps : List M} (cl : c.Clause j ps)
    (children : ∀ q ∈ ps, c.Accepted E q) (a xs B : M)
    (eq : j = c.specialize a xs (c.someC B)) :
    ∃ A, a = c.someC A ∧ c.Accepted E (c.instanceOf A xs B) := by
  have other (i : Nat) (l : List M)
      (h : c.tag i l = c.specialize a xs (c.someC B)) (ne : i ≠ 13) : False :=
    ne ((tagEq Z hc i 13 l [a,xs,c.someC B]).mp h).1
  cases cl with
  | typeSpec l =>
    have h := ((tagEq Z hc 13 13 [c.nil,l,c.nil] [a,xs,c.someC B]).mp eq).2
    have bad := ((pairEq Z hc _ _ _ _).mp ((pairEq Z hc _ _ _ _).mp
      ((pairEq Z hc _ _ _ _).mp h).2).2).1
    exact (((TCodes.coding E Z).2 c hc).2.1 B c.nil bad.symm).elim
  | termSpec A l b =>
    have h := ((tagEq Z hc 13 13 [c.someC A,l,c.someC b] [a,xs,c.someC B]).mp eq).2
    simp only [Alphabet.seq,List.foldr_cons,List.foldr_nil,Alphabet.someC,pairEq Z hc] at h
    obtain ⟨ha,hl,⟨hb,_⟩,_⟩ := h
    subst l b
    exact ⟨A,ha.symm,children _ (.head _)⟩
  | _ => exact (other _ _ eq (by decide)).elim

theorem specialization : Expected.specialization.{u} := by
  rintro M _ E Z c hc R m r f one _ g d xs ys t a b u v maps ⟨X,hX,body⟩ spec left right
  obtain ⟨G,hG⟩ := maps.1
  refine ⟨G,hG,?_⟩
  intro δ hδ
  obtain ⟨ρ,mem,l,k,s,_⟩ := maps.2 G hG δ hδ
  obtain ⟨z,hz,_,typed⟩ := body ρ (mem X hX)
  refine ⟨z,left _ _ _ l hz,right _ _ _ k hz,?_⟩
  rintro B rfl
  obtain ⟨w,checked⟩ := spec
  obtain ⟨j,ps,cl,eq,h⟩ := (TCodes.verifyNode Z c _).mp checked
  have ch : ∀ q ∈ ps.map Prod.fst, c.Accepted E q := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact ⟨p.2,h _ hp⟩
  obtain ⟨A,ha,inst⟩ := classifierStep Z hc cl ch a xs B ((pairEq Z hc _ _ _ _).mp eq).1.symm
  obtain ⟨Y,hY,memY⟩ := typed A ha
  exact ⟨Y,instanceTransport E Z c hc R m r f A xs B inst δ ρ Y l hY,memY⟩

end PC2D1.FND04.TActuals
