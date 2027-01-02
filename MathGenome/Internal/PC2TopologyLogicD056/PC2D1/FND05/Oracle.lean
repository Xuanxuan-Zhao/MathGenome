import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle

namespace PC2D1.FND05.Oracle.Impl
noncomputable section

abbrev Program : Type := Oracle.Program
abbrev Answers : Type := Oracle.Answers
abbrev Prefix : Type := Oracle.Prefix
abbrev Log : Type := Oracle.Log
abbrev embed : Register.Program → Program := Oracle.embed
abbrev encodeInstr : Instr → ℕ := Oracle.encodeInstr
abbrev decodeInstr : ℕ → Instr := Oracle.decodeInstr
abbrev encodeProgram : Program → ℕ → ℕ := Oracle.encodeProgram
abbrev decodeProgram : ℕ → Program := Oracle.decodeProgram
abbrev bit : Set ℕ → ℕ → Bool := Oracle.bit
abbrev characteristic : Set ℕ → ℕ → ℕ := Oracle.characteristic
abbrev full : Set ℕ → Answers := Oracle.full
abbrev finite : Prefix → Answers := Oracle.finite
abbrev initial : ℕ → State := Oracle.initial
abbrev eraseQueries : Program → Register.Program := Oracle.eraseQueries
abbrev step : Program → Answers → State → State := Oracle.step
abbrev run : Program → Answers → State → ℕ → State := Oracle.run
abbrev stage : ℕ → Answers → ℕ → ℕ → State := Oracle.stage
abbrev use : Log → ℕ := Oracle.use
abbrev transcriptCode : ℕ → Log → ℕ := Oracle.transcriptCode
abbrev decodeTranscript : ℕ → ℕ × Log := Oracle.decodeTranscript
abbrev agrees : Answers → Log → Prop := Oracle.agrees
abbrev haltsAt : ℕ → Answers → ℕ → ℕ → Prop := Oracle.haltsAt
abbrev bounded : ℕ → Answers → ℕ → ℕ → Option ℕ := Oracle.bounded
abbrev finish : ℕ → Answers → ℕ → Part State := Oracle.finish
abbrev eval : ℕ → Answers → ℕ → Part ℕ := Oracle.eval
abbrev runUse : ℕ → Answers → ℕ → Part ℕ := Oracle.runUse
abbrev phi : ℕ → Set ℕ → ℕ → Part ℕ := Oracle.phi
abbrev phiPrefix : ℕ → Prefix → ℕ → Part ℕ := Oracle.phiPrefix
abbrev phiStage : ℕ → Set ℕ → ℕ → ℕ → Option ℕ := Oracle.phiStage
abbrev phiPrefixStage : ℕ → Prefix → ℕ → ℕ → Option ℕ := Oracle.phiPrefixStage
abbrev computes : ℕ → Set ℕ → (ℕ → ℕ) → Prop := Oracle.computes
abbrev functionReducible : (ℕ → ℕ) → Set ℕ → Prop := Oracle.functionReducible
abbrev turingLE : Set ℕ → Set ℕ → Prop := Oracle.turingLE
abbrev turingEquiv : Set ℕ → Set ℕ → Prop := Oracle.turingEquiv
abbrev enumerates : ℕ → Set ℕ → Set ℕ → Prop := Oracle.enumerates
abbrev enumerable : Set ℕ → Set ℕ → Prop := Oracle.enumerable
abbrev join : Set ℕ → Set ℕ → Set ℕ := Oracle.join
abbrev jump : Set ℕ → Set ℕ := Oracle.jump
abbrev iterJump : Set ℕ → ℕ → Set ℕ := Oracle.iterJump
abbrev K : Set ℕ := Oracle.K

end
end PC2D1.FND05.Oracle.Impl
