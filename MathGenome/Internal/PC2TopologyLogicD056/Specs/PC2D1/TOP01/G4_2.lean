import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Families
open scoped Uniformity Topology
universe u
namespace PC2D1.TOP01.G4_2

def Expected.mem_relCompType : Prop :=
  ∀ {Y : Type u} [UniformSpace Y] (D E : Set (Y × Y)) (x z : Y),
    (x, z) ∈ relComp D E ↔ ∃ y, (x, y) ∈ D ∧ (y, z) ∈ E

def Expected.symmetric_squareType : Prop :=
  ∀ {Y : Type u} [UniformSpace Y] {E : Set (Y × Y)}, E ∈ 𝓤 Y →
    ∃ D ∈ 𝓤 Y, SetRel.IsSymm D ∧ relComp D D ⊆ E

def Expected.symmetric_cubeType : Prop :=
  ∀ {Y : Type u} [UniformSpace Y] {E : Set (Y × Y)}, E ∈ 𝓤 Y →
    ∃ D ∈ 𝓤 Y, SetRel.IsSymm D ∧ relComp (relComp D D) D ⊆ E

def Expected.mem_nhds_iff_relBallType : Prop :=
  ∀ {Y : Type u} [UniformSpace Y] (y : Y) (S : Set Y),
    S ∈ 𝓝 y ↔ ∃ E ∈ 𝓤 Y, relBall E y ⊆ S

def Expected.relBall_mem_nhdsType : Prop :=
  ∀ {Y : Type u} [UniformSpace Y] (y : Y) {E : Set (Y × Y)},
    E ∈ 𝓤 Y → relBall E y ∈ 𝓝 y

def Expected.isOpen_iff_relBallType : Prop :=
  ∀ {Y : Type u} [UniformSpace Y] (O : Set Y),
    IsOpen O ↔ ∀ y ∈ O, ∃ E ∈ 𝓤 Y, relBall E y ⊆ O

def Expected.t2_iff_diagonalType : Prop :=
  ∀ {Y : Type u} [UniformSpace Y],
    T2Space Y ↔ ⋂₀ (𝓤 Y).sets = Set.diagonal Y

def Expected.closure_subset_cubeType : Prop :=
  ∀ {Y : Type u} [UniformSpace Y] {V : Set (Y × Y)},
    V ∈ 𝓤 Y → SetRel.IsSymm V → closure V ⊆ relComp (relComp V V) V

def Expected.compact_tubeType : Prop :=
  ∀ {Y : Type u} [UniformSpace Y] {L O : Set Y},
    IsCompact L → IsOpen O → L ⊆ O → ∃ D ∈ 𝓤 Y, SetRel.IsSymm D ∧ relImage D L ⊆ O

end PC2D1.TOP01.G4_2
