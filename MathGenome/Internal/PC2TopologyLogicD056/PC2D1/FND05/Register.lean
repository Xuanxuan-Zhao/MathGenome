import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Register

namespace PC2D1.FND05.Register.Impl
noncomputable section

abbrev Program : Type := Register.Program
abbrev Registers : Type := Register.Registers
abbrev encodeInstr : Instr → Nat := Register.encodeInstr
abbrev decodeInstr : Nat → Instr := Register.decodeInstr
abbrev encodeProgram : Program → Nat → Nat := Register.encodeProgram
abbrev decodeProgram : Nat → Program := Register.decodeProgram
abbrev start : Nat → Registers → Config := Register.start
abbrev initial : Nat → Config := Register.initial
abbrev step : Program → Config → Config := Register.step
abbrev run : Program → Config → Nat → Config := Register.run
abbrev haltsAt : Program → Config → Nat → Prop := Register.haltsAt
abbrev finish : Program → Config → Part Config := Register.finish
abbrev evalFrom : Program → Nat → Registers → Part Nat := Register.evalFrom
abbrev eval : Program → Nat → Part Nat := Register.eval
abbrev phi : Nat → Nat → Part Nat := Register.phi
abbrev phiTuple : Nat → List Nat → Part Nat := Register.phiTuple

end
end PC2D1.FND05.Register.Impl
