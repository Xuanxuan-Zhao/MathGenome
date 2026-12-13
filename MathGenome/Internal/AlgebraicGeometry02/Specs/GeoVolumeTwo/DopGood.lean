import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DOP01

open AlgebraicGeometry
namespace GeoVolumeTwo.DopGood
open Differential
variable {X : Space} {L : LeftModule X} {U : X.left.Opens}

def Bound (F H : Steps L) (B : X.left.Opens) (c : ℤ) : Prop :=
  ∀ V, V ≤ B → ∀ j, F V j ≤ H V (j+c)

def Kills (F : Steps L) (i : ℤ) (P : Op X U) : Prop :=
  ∀ V (h : V ≤ U) j s, s ∈ F V j → L.act (res h P) s ∈ F V (i+j-1)

/-- Homogeneous part of the radical annihilator at a germ. -/
def Radical (F : Steps L) (x : X.left) (i : ℤ) (P : Op X U) : Prop :=
  ∃ V, ∃ h : V ≤ U, x ∈ V ∧ ∃ r : ℕ, 0 < r ∧ Kills F (r*i) ((res h P)^r)

def characteristic (L : LeftModule X) (K : Type*) [Field K] : Set (SymbolPoint X K) :=
  {p | ∃ B F, Good (L := L) F B ∧ p ∈ symbolSupport F B K}

end GeoVolumeTwo.DopGood
namespace Specs.GeoVolumeTwo.DopGood
open _root_.GeoVolumeTwo.Differential _root_.GeoVolumeTwo.DopGood
universe u

def existence : Prop :=
  ∀ (X : Space), SmoothVariety X → ∀ (L : LeftModule X), Coherent L →
    ∀ x : X.left, ∃ B, x ∈ B ∧ ∃ F : Steps L, Good F B ∧
      ∃ n : ℕ, ∃ v : Fin n → Sections L B, ∀ U (h : U ≤ B) j s,
        s ∈ F U j ↔ ∀ y ∈ U, ∃ V, ∃ k : V ≤ U, y ∈ V ∧
          ∃ a : Fin n → Op X V, (∀ i, orderLE j (a i)) ∧
            rest L k s = ∑ i, L.act (a i) (rest L (k.trans h) (v i))

def comparison : Prop :=
  ∀ (X : Space), SmoothVariety X → ∀ (L : LeftModule X) (F H : Steps L) B C,
    Good F B → Good H C → ∀ x ∈ B ⊓ C,
      (∃ U, U ≤ B ⊓ C ∧ x ∈ U ∧ ∃ c : ℤ, 0 ≤ c ∧ Bound F H U c ∧ Bound H F U c) ∧
      ∀ U, U ≤ B ⊓ C → x ∈ U → ∀ i (P : Op X U), orderLE i P →
        (Radical F x i P ↔ Radical H x i P)

/-- Complement is a union of homogeneous principal opens on the relative spectrum. -/
def support : Prop :=
  ∀ (X : Space), SmoothVariety X → ∀ (L : LeftModule X), Coherent L →
    ∀ (K : Type u) [Field K],
      (∀ B (F : Steps L), Good F B →
        symbolSupport F B K = {p | p.x ∈ B ∧ p ∈ characteristic L K}) ∧
      ∀ p : SymbolPoint X K, p ∉ characteristic L K →
        ∃ U, ∃ h : p.x ∈ U, ∃ i, ∃ P : Op X U, orderLE i P ∧ p.eval h i P ≠ 0 ∧
          ∀ q ∈ characteristic L K, ∀ k : q.x ∈ U, q.eval k i P = 0
end Specs.GeoVolumeTwo.DopGood
