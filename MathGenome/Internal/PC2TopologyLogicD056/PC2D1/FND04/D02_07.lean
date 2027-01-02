import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D02_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TreeWqo
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.BadDescent
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D02_05
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.D02_07
open PABase Graph FiniteRecords CantorCompare BadDescent TreeCodes Function
open private unclose from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ACA
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
section
open TwoSort
open HilbertSyntax (Pattern)
local notation "P" => Pattern.letter
local infixr:50 " ⇒ₚ " => Pattern.imp

theorem noFailure {a c l g d e : F} (C : Codes a c l g)
    (hd : U (fun _ => test) d) (he : V (@emb) e)
    (p : Proves ACA (assertion d e)) : Derives ACA (failure a c).neg := by
  have b := unclose (bad d e).neg p.some
  have r : HilbertTree ACA (result a c l g d e).neg :=
    .mp (.taut (n := 4)
      ((P 3).neg ⇒ₚ ((P 0 ⇒ₚ ((P 1 ⇒ₚ ((P 2 ⇒ₚ (P 3).neg).neg).neg).neg).neg).neg).neg)
      ![graphEq a c l g, values (missing a),
        ordered (fun x y => ofArithmetic (before c y x)), bad d e]
      (by intro v; simp [Pattern.eval]; grind)) b
  have q := unclose _ (internalProof C hd he).some
  exact ⟨.mp (.mp (.taut (n := 2)
    ((P 0 ⇒ₚ (P 1).neg) ⇒ₚ P 1 ⇒ₚ (P 0).neg)
    ![failure a c, Formula.allSet 1 (result a c l g d e).neg]
    (by intro v; simp [Pattern.eval]; grind)) q) (.genSet 1 r)⟩
end

open ProgressLift Arithmetic InductionOrders DefinableExpansion
attribute [local instance] ProgressLift.expanded

private theorem changeSets {N : Model} {S : Set (Set N)} [Nonempty S]
    (η : Nat → S) (ρ : Nat → N) (f : TwoSort.Formula) (hf : Bridge.Simple f) :
    f.Realize S ρ η ↔ Bridge.holds (fun i => ⟨(η i).val,Set.mem_univ _⟩) ρ f := by
  induction f generalizing ρ with
  | mem | equal => rfl
  | neg a ih => exact not_congr (ih ρ hf)
  | imp a b ia ib => exact imp_congr (ia ρ hf.1) (ib ρ hf.2)
  | all i a ih => exact forall_congr' fun _ => ih _ hf
  | _ => exact False.elim hf

private theorem noDescent {a c l g : F} (C : Codes a c l g)
    (p : TwoSort.Derives TwoSort.ACA (failure a c).neg)
    (W : World) (ρ : Nat → W.N) :
    ¬ Fails (N := W.N) (fun _ => ⟨predicate W.N,Set.mem_univ _⟩) := by
  obtain ⟨hp, hm⟩ := expansion W.N W.ax
  let U : sets W.N := ⟨_,hp⟩
  letI : Nonempty (sets W.N) := ⟨U⟩
  have eq : DefinableExpansion.reduct W.N = W.N.str := by
    unfold DefinableExpansion.reduct ProgressLift.expanded
    congr 1
    funext n r
    exact Fin.elim0 r.val
  rw [eq] at hm
  have h := TwoSort.sound _ hm p ρ (fun _ => U)
  exact fun w => h ((changeSets (N := W.N) (fun _ => U) ρ _ (simpleFailure a c)).mpr
    ((failSat C ρ).mpr w))

private theorem transfer {a c l g s : F} (C : Codes a c l g) (G : Graphs a c s)
    (p : TwoSort.Derives TwoSort.ACA (failure a c).neg) :
    HilbertSyntax.Proves PAX (pres a c).test := by
  let Y := X (.var 0)
  apply proveX (((pres a c).prog 0 Y).imp (allOn (pres a c).member 0 Y))
  intro W ρ
  rw [impX,globalW ρ 0 Y G,allOn,allX]
  intro prog x
  rw [impX,memberW _ C.ha,FirstOrder.Language.Term.realize_var,update_self]
  intro hx
  have pred (t : W.N) : predAt ρ 0 Y t ↔ t ∈ predicate W.N := by
    simp only [predAt,Y,X,holds,HilbertSyntax.Formula.toFOL,FOL.Formula.Realize,
      FirstOrder.Language.Term.realize_var,update_self]
    rfl
  change predAt ρ 0 Y x
  by_contra hn
  apply noDescent C p W ρ
  refine ⟨?_, x,hx,mt (pred x).mpr hn⟩
  intro t ht
  by_contra h
  apply ht.2
  apply (pred t).mp
  apply prog t ht.1
  intro y hy lt
  by_contra miss
  exact h ⟨y,⟨hy,mt (pred y).mpr miss⟩,lt⟩

private theorem impossible {a c l g d e : F} (C : Codes a c l g)
    (hd : U (fun _ => test) d) (he : V (@emb) e) :
    ¬ TwoSort.Proves TwoSort.ACA (assertion d e) := by
  intro proof
  obtain ⟨s,_,hs⟩ := binaryGraph (@CantorAdd.plus) _ (fun _ _ => rfl) CantorAdd.gplus.rep
  apply D02_05.fullOrder (pres a c) _ _
    (transfer C (s := s) ⟨C.ha,C.hc,hs⟩ (noFailure C hd he proof))
  · intro i
    let inst := standardExpansion [1] (fun _ _ => False)
    let ρ := update (fun _ : Nat => 0) 1 i
    exact (extendSat ρ (yes a (v 1))).trans
      ((C.ha std ρ (v 1) (succ zero)).trans (okStd i))
  · intro i j _ _
    let inst := standardExpansion [1] (fun _ _ => False)
    let ρ := update (update (fun _ : Nat => 0) 1 i) 2 j
    exact (extendSat ρ (before c (v 1) (v 2))).trans
      ((C.hc std ρ (v 1) (v 2) (succ zero)).trans (ltStd i j))

theorem binaryTrees : expected := by
  obtain ⟨l,_,hl⟩ := unaryGraph (@fst) Pack.left (fun x => (decodeStd x).1) gf.rep
  obtain ⟨g,ug,hg⟩ := binaryGraph (@PARecCodes.get) Records.read getStd gg.rep
  obtain ⟨a,ua,ha⟩ := unaryGraph (fun _ => check) _ checkStd gcheck.rep
  obtain ⟨c,uc,hc⟩ := binaryGraph (@cmp) _ cmpStd gcmp.rep
  obtain ⟨d,ud,hd⟩ := unaryGraph (fun _ => test) _ (fun _ => rfl) gd.rep
  obtain ⟨e,ue,he⟩ := binaryGraph (@emb) _ (fun _ _ => rfl) gemb.rep
  obtain ⟨h,_,hh⟩ := unaryGraph (fun _ => rows) _ (fun _ => rfl) grows.rep
  obtain ⟨k,_,hk⟩ := unaryGraph (fun _ => trees) _ (fun _ => rfl) gtrees.rep
  refine ⟨TreeWqo.tree_wqo,a,c,g,d,e,h,k,_,_,ua,uc,ug,gd.pr.comp .id (.const 0),
    gemb.pr,ud,ue,?_,?_,rules hg hc ha hd he hh hk,impossible ⟨ha,hc,hl,hg⟩ hd he⟩
  · intro x
    constructor
    · exact fun w => recoverTree x w.symm
    rintro ⟨t,rfl⟩
    exact Eq.symm (codeTree t)
  · intro x y
    constructor
    · intro w
      have m : Fits (N := std) x y := w.symm
      obtain ⟨s,rfl⟩ := recoverTree x (domain m).1
      obtain ⟨t,rfl⟩ := recoverTree y (domain m).2
      exact ⟨s,t,rfl,rfl,(matchesTree s t).mp m⟩
    rintro ⟨s,t,rfl,rfl,w⟩
    exact Eq.symm ((matchesTree s t).mpr w)

end PC2D1.FND04.D02_07
