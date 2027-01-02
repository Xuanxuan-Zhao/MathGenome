import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.MartinDegree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_05
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.MartinDegree
open Oracle Hierarchy Enumeration PostInduction
open private level unaryLevel negate from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PostInduction
open private comp complement from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BlockClosure

-- Compute the query without consulting the oracle, then negate its answer.
private theorem flipReduction {A B : Set ℕ} (h : ManyOne Aᶜ B) : turingLE A B := by
  obtain ⟨f,hf,hm⟩ := h
  obtain ⟨e,he⟩ := C01_06.acceptable.1 _ hf.partrec
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  have hfB : functionReducible f B := by
    refine ⟨k e, fun x => ?_⟩
    change f x ∈ eval (k e) (full B) x
    rw [(hk e).2, he]
    exact Part.mem_some _
  have red : turingLE Aᶜ B := by
    have eq : Aᶜ = {x | f x ∈ B} := Set.ext hm
    rw [eq]
    obtain ⟨i,hi⟩ := comp (turingLE.refl B) hfB
    exact ⟨i, fun x => hi x⟩
  simpa only [compl_compl] using complement red

theorem totalityDegree : turingEquiv C03_05.TOT (iterJump ∅ 2) := by
  have ht := C03_05.totality
  have hj := C03_03.completeness ∅ 2 (by decide)
  have st : sigma 2 ∅ (unary C03_05.TOTᶜ) := by
    apply (unaryLevel (by decide : 0 < 2)).mpr
    exact negate ((unaryLevel (b := false) (by decide : 0 < 2)).mp ht.1)
  have pj : Hierarchy.pi 2 ∅ (unary (iterJump ∅ 2)ᶜ) := by
    apply (unaryLevel (by decide : 0 < 2)).mpr
    exact negate ((unaryLevel (b := true) (by decide : 0 < 2)).mp hj.1)
  obtain ⟨f,hf,_⟩ := hj.2.2.1 _ st
  exact ⟨flipReduction ⟨f,hf⟩, flipReduction (ht.2 _ pj)⟩

end PC2D1.FND05.MartinDegree
