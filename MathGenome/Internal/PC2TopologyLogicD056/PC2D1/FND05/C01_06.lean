import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Acceptable
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C01_06
open Register FND04 PairData
open private index index_pr index_eval from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_02
open private unpack_pr from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PartBridge

theorem universal : Partrec₂ phi := by
  obtain ⟨u,hu⟩ := C01_03.universalIndex
  have h : Partrec (fun x : Fin 1 → ℕ => phiTuple u (List.ofFn x)) :=
    (C01_02.partialEquiv _).mp ⟨u,fun _ => rfl⟩
  apply ((h.comp (unpack_pr 1).to_comp).comp
    (Pair.pairT_pr.comp Primrec.fst Primrec.snd).to_comp).of_eq
  intro z
  simp only [phiTuple,List.ofFn_succ,List.ofFn_zero,tupleT,PartialTree.unpackTuple]
  exact hu _ _

-- Register 0 holds x. The prefix loads the single packed constant (e,a) into register 1.
theorem specialization : Spec.specialization := by
  have p (i : Fin 2) : Primrec (fun v : Fin 2 → ℕ => v i) :=
    Primrec.fin_app.comp .id (.const i)
  obtain ⟨s,hs⟩ := (PartBridge.partialBridge _).mpr
    (universal.comp (Pair.fstT_pr.comp (p 1)).to_comp
      (Pair.pairT_pr.comp (Pair.sndT_pr.comp (p 1)) (p 0)).to_comp)
  have pr : Primrec₂ (fun e a => index s (pairT e a)) :=
    (index_pr s).comp (Pair.pairT_pr.comp .fst .snd)
  refine ⟨_,pr,pr.to_comp,fun e a => (Pair.projections _ 0).2,?_⟩
  intro e a x
  rw [index_eval,hs]
  simp [Finsupp.update_apply,(Pair.projections e a).1,(Pair.projections e a).2]

theorem paddingProperties : Spec.paddingProperties := by
  have pr : Primrec₂ padding := Pair.pairT_pr.comp (Pair.fstT_pr.comp .fst)
    (Pair.pairT_pr.comp (Pair.sndT_pr.comp .fst) .snd)
  refine ⟨pr,pr.to_comp,?_,?_⟩
  · let recover := fun n => (pairT (fstT n) (fstT (sndT n)), sndT (sndT n))
    have inv : Function.LeftInverse recover (Function.uncurry padding) := by
      rintro ⟨e,b⟩
      simp only [recover,Function.uncurry,padding,(Pair.projections _ _).1,
        (Pair.projections _ _).2,(Pair.reconstruction e).1]
    exact inv.injective
  · intro e b
    funext x
    simp only [phi,decodeProgram,padding,(Pair.projections _ _).1]

theorem acceptable : Spec.acceptable := by
  obtain ⟨s,_,hc,_,hs⟩ := specialization
  refine ⟨?_,universal,s,hc,hs⟩
  intro f hf
  have h : Partrec (fun v : Fin 1 → ℕ => f (v 0)) :=
    hf.comp (Primrec.fin_app.comp .id (.const 0)).to_comp
  obtain ⟨e,he⟩ := (C01_02.partialEquiv _).mpr h
  refine ⟨e,funext fun x => ?_⟩
  simpa only [phiTuple,List.ofFn_succ,List.ofFn_zero,tupleT] using he (fun _ => x)

end PC2D1.FND05.C01_06
