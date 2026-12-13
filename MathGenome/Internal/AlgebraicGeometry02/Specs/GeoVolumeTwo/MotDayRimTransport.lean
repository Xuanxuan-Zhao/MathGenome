import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayActiveHorn

open CategoryTheory MonoidalCategory SSet
open scoped Simplicial
noncomputable section
universe v
namespace GeoVolumeTwo.MotDay.Restriction
namespace RimTransport
variable {U V T X : SSet.{v}}

@[ext] structure Comparison (p : U ⟶ V) (T : SSet.{v}) where
  b : T ⟶ V
  d : T ⟶ U
  K : T ⊗ Δ[1] ⟶ V
  startEq : ι₀ ≫ K = b
  endEq : ι₁ ≫ K = d ≫ p

def Comparison.restrict {p : U ⟶ V} (C : Comparison p T) (f : X ⟶ T) :
    Comparison p X where
  b := f ≫ C.b
  d := f ≫ C.d
  K := (f ▷ Δ[1]) ≫ C.K
  startEq := by rw [ι₀_comp_assoc,C.startEq]
  endEq := by rw [ι₁_comp_assoc,C.endEq,Category.assoc]

def Transport (p : U ⟶ V) : Prop :=
  ∀ {T : SSet.{v}} (S : T.Subcomplex) (C : Comparison p T)
    (R : Comparison p S.toSSet) (b₀ : T ⟶ V) (L : T ⊗ Δ[1] ⟶ V),
    ι₀ ≫ L = b₀ → ι₁ ≫ L = C.b →
    ∀ J : Comparison p (S.toSSet ⊗ Δ[1]),
    J.b = (S.ι ▷ Δ[1]) ≫ L → J.restrict ι₀ = R → J.restrict ι₁ = C.restrict S.ι →
    ∃ W : Comparison p (T ⊗ Δ[1]), W.b = L ∧ W.restrict ι₁ = C ∧
      W.restrict (S.ι ▷ Δ[1]) = J ∧ (W.restrict ι₀).b = b₀ ∧
      (W.restrict ι₀).restrict S.ι = R

def Expected.general : Prop :=
  ∀ {U V : SSet.{v}} [U.KanComplex] [V.KanComplex] (p : U ⟶ V), Transport p

def Expected.active : Prop :=
  ∀ {A B D : SSet.{v}} [D.Quasicategory] (a : A ⟶ B), Transport (Active.pull D a)

end RimTransport
end GeoVolumeTwo.MotDay.Restriction
