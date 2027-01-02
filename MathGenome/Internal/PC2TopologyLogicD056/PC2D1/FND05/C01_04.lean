import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TapeEncode
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TapeDecode

namespace PC2D1.FND05.C01_04

private theorem agrees_of_eq {m : Tape.Machine} {p : Register.Program}
    (h : ∀ x, Tape.eval m x = Register.eval p x) : Agrees m p := by
  intro x
  rw [h x]
  exact ⟨rfl, Iff.rfl, Iff.rfl⟩

theorem translations : Spec.translations := by
  obtain ⟨emit, he, h⟩ := TapeDecode.translation
  exact ⟨fun p => agrees_of_eq (TapeEncode.correct p),
    emit, he, fun m => agrees_of_eq fun x => (h m x).symm⟩

theorem compileComputable : Spec.compileComputable :=
  Primrec.to_comp TapeEncode.effective

theorem equivalence : Spec.equivalence := by
  intro f
  obtain ⟨forward, emit, _, reverse⟩ := translations
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨Register.decodeProgram (emit (Tape.encode m)),
      funext fun x => (reverse m x).1.symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨TapeEncode.compile p, funext fun x => (forward p x).1⟩

theorem tuples : Spec.tuples := by
  intro k f
  obtain ⟨forward, emit, _, reverse⟩ := translations
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨emit (Tape.encode m), fun x =>
      (reverse m (FND04.PairData.tupleT (List.ofFn x))).1.symm.trans (hm x)⟩
  · rintro ⟨e, he⟩
    exact ⟨TapeEncode.compile (Register.decodeProgram e), fun x =>
      (forward (Register.decodeProgram e) (FND04.PairData.tupleT (List.ofFn x))).1.trans (he x)⟩

end PC2D1.FND05.C01_04
