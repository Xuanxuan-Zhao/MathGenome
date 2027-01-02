import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.AckBound
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_02

namespace PC2D1.FND05.C01_05

theorem equations : Spec.equations :=
  ⟨ack_zero, ack_succ_zero, ack_succ_succ, ack_one, ack_two⟩

theorem fixedRow : FND05.Spec.ackBound := ackBound

theorem total : Spec.total := by
  have proj (i : Fin 2) : Computable (fun x : Fin 2 → ℕ => x i) :=
    (Primrec.fin_app.comp .id (.const i)).to_comp
  obtain ⟨e, he⟩ := (C01_02.total (fun x : Fin 2 → ℕ => ack (x 0) (x 1))).mpr
    (computable₂_ack.comp (proj 0) (proj 1))
  refine ⟨e, fun m n => ?_⟩
  simpa [List.ofFn_succ] using he ![m,n]

theorem outside : Spec.outside := by
  rintro ⟨s, hs⟩
  have diag : Primrec (fun n : ℕ => fun _ : Fin 2 => n) :=
    Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr (fun _ => Primrec.id)).swap
  apply not_primrec_ack_self
  have h : Primrec (fun n : ℕ => s.eval (fun _ => n)) := s.evalPR.comp diag
  simpa only [hs] using h

end PC2D1.FND05.C01_05
