import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhEuler
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopDelta

noncomputable section
namespace GeoVolumeTwo.RhBlocks
open RH Module
attribute [local instance] scalars

abbrev Index := {α : ℂ // ⌊α.re⌋ = 0 ∧ α ≠ 0}

structure Diagram where
  U : ModuleCat.{0} ℂ
  W : ModuleCat.{0} ℂ
  V : Index → ModuleCat.{0} ℂ
  finU : FiniteDimensional ℂ U
  finW : FiniteDimensional ℂ W
  finV : ∀ α, FiniteDimensional ℂ (V α)
  support : {α | Nontrivial (V α)}.Finite
  a : U →ₗ[ℂ] W
  b : W →ₗ[ℂ] U
  N : ∀ α, End ℂ (V α)
  ba : IsNilpotent (b.comp a)
  ab : IsNilpotent (a.comp b)
  nil : ∀ α, IsNilpotent (N α)

@[ext] structure Arrow (D B : Diagram) where
  u : D.U →ₗ[ℂ] B.U
  w : D.W →ₗ[ℂ] B.W
  v : ∀ α, D.V α →ₗ[ℂ] B.V α
  ca : ∀ x, w (D.a x) = B.a (u x)
  cb : ∀ x, u (D.b x) = B.b (w x)
  cn : ∀ α x, v α (D.N α x) = B.N α (v α x)

structure Frame (D : Diagram) (M : ModD) where
  u : D.U ≃ₗ[ℂ] weightSpace M 0
  w : D.W ≃ₗ[ℂ] weightSpace M (-1)
  v : ∀ α, D.V α ≃ₗ[ℂ] weightSpace M α.val
  ca : ∀ x, (w (D.a x)).val = partialZ • (u x).val
  cb : ∀ x, (u (D.b x)).val = z • (w x).val
  cn : ∀ α x, (v α (D.N α x)).val = E • (v α x).val - α.val • (v α x).val

variable {D B : Diagram} {M L : ModD}

def Matches (p : Frame D M) (q : Frame B L) (f : M →ₗ[LineD] L) (g : Arrow D B) : Prop :=
  (∀ x, f (p.u x).val = (q.u (g.u x)).val) ∧
  (∀ x, f (p.w x).val = (q.w (g.w x)).val) ∧
  ∀ α x, f (p.v α x).val = (q.v α (g.v α x)).val

structure Extension (p : Frame D M) where
  u : ∀ n : ℕ, D.U ≃ₗ[ℂ] weightSpace M n
  w : ∀ n : ℕ, D.W ≃ₗ[ℂ] weightSpace M (-(n:ℂ)-1)
  v : ∀ α (j : ℤ), D.V α ≃ₗ[ℂ] weightSpace M (α.val+j)
  u0 : ∀ x, (u 0 x).val = (p.u x).val
  w0 : ∀ x, (w 0 x).val = (p.w x).val
  v0 : ∀ α x, (v α 0 x).val = (p.v α x).val
  zu : ∀ n x, z • (u n x).val = (u (n+1) x).val
  zw : ∀ n x, z • (w (n+1) x).val = (w n x).val
  zv : ∀ α j x, z • (v α j x).val = (v α (j+1) x).val
  du : ∀ n x, partialZ • (u (n+1) x).val =
    (u n (((n:ℂ)+1) • x + D.b (D.a x))).val
  dw : ∀ n x, partialZ • (w n x).val =
    (w (n+1) ((-(n:ℂ)-1) • x + D.a (D.b x))).val
  dv : ∀ α (j : ℤ) x, partialZ • (v α (j+1) x).val =
    (v α j ((α.val+j+1) • x + D.N α x)).val

def SymbolBound (M : ModD) : Prop :=
  letI : IsScalarTower ℂ LineD M := IsScalarTower.of_compHom ℂ LineD M
  ∃ F : ℤ → Submodule ℂ M, Differential.WeylGood 1 .order M F ∧
    Polynomial.C (Polynomial.X : Polynomial ℂ) * Polynomial.X ∈ (symbolIdeal M F).radical ∧
    ringKrullDim (Polynomial (Polynomial ℂ) ⧸ symbolIdeal M F) = 1
end GeoVolumeTwo.RhBlocks

namespace Specs.GeoVolumeTwo.RhBlocks
open _root_.GeoVolumeTwo.RH _root_.GeoVolumeTwo.RhBlocks

def extract : Prop := ∀ M : ModD, RegularHolonomic M → ∃ D, Nonempty (Frame D M)
def extendWeights : Prop := ∀ (D : Diagram) (M : ModD), RegularHolonomic M →
  ∀ p : Frame D M, Nonempty (Extension p)
def reconstruct : Prop := ∀ D : Diagram, ∃ M : ModD, RegularHolonomic M ∧
  Nonempty (Frame D M) ∧ (Nontrivial M → SymbolBound M) ∧
  ∃ C, Restriction M C ∧ RegularSingular C.toGenericConnection
def morphisms : Prop := ∀ (D B : Diagram) (M L : ModD), RegularHolonomic M →
  RegularHolonomic L → ∀ (p : Frame D M) (q : Frame B L),
  (∀ f, ∃! g, Matches p q f g) ∧ (∀ g, ∃! f, Matches p q f g)
end Specs.GeoVolumeTwo.RhBlocks
