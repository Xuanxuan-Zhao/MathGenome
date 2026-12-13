import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDaySlotRealization
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day SSet RimTransport SlotRealization
open scoped SSet.modelCategoryQuillen

section
variable {T : SSet.{v}} {F G E : SymmetricMonoidal.{v}} {n l : ℕ}
  {φ : Fin n → Option (Fin l)} {f : value F.val 1 ⟶ value G.val 1}
  {a : value F.val n ⟶ value G.val n}

/-- The actual and the slot comparison on a family of flags, joined over
a fixed deformation of the base. -/
structure Track (r : Rule.{u,v} (F := F) (G := G) E φ f a)
    (R : Comparison (Active.pull (value E.val l) a) T)
    (L : T ⊗ Δ[1] ⟶ Active.space (value F.val n) (value E.val l)) where
  C : Data.{u,v} (F := F) (G := G) E φ f T
  J : Comparison (Active.pull (value E.val l) a) (T ⊗ Δ[1])
  over : J.b = L
  first : J.restrict ι₀ = R
  second : J.restrict ι₁ = r.run C

end

section
variable {U V T : SSet.{v}} {q : U ⟶ V}

/-- Only the second part of the rim needs to be moved. The motion
is vertical over the original base and stationary on the intersection. -/
def Correction (A B S : T.Subcomplex) (h : B ≤ S)
    (D : Comparison q T) (R : Comparison q S.toSSet) : Prop :=
  ∃ J : Comparison q (B.toSSet ⊗ Δ[1]), J.b = fst _ _ ≫ B.ι ≫ D.b ∧
    J.restrict ι₀ = R.restrict (Subcomplex.homOfLE h) ∧ J.restrict ι₁ = D.restrict B.ι ∧
    J.restrict (Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B) ▷ Δ[1]) =
      D.restrict (fst _ _ ≫ (A ⊓ B).ι)

end

namespace Expected

def comparisonExtension : Prop :=
  ∀ {U V T : SSet.{v}} {q : U ⟶ V}
    [U.KanComplex] [V.KanComplex]
    (S : T.Subcomplex) (hs : anodyneExtensions S.ι)
    (R : Comparison q S.toSSet) (b : T ⟶ V) (h : R.b = S.ι ≫ b),
    ∃ D : Comparison q T, D.b = b ∧ D.restrict S.ι = R

def comparisonPath : Prop :=
  ∀ {U V T : SSet.{v}} {q : U ⟶ V}
    [U.KanComplex] [V.KanComplex]
    (S : T.Subcomplex) (hs : anodyneExtensions S.ι)
    (D C : Comparison q T) (L : T ⊗ Δ[1] ⟶ V)
    (l₀ : ι₀ ≫ L = D.b) (l₁ : ι₁ ≫ L = C.b)
    (R : Comparison q (S.toSSet ⊗ Δ[1])) (rs : R.b = (S.ι ▷ Δ[1]) ≫ L)
    (r₀ : R.restrict ι₀ = D.restrict S.ι) (r₁ : R.restrict ι₁ = C.restrict S.ι),
    ∃ J : Comparison q (T ⊗ Δ[1]), J.b = L ∧ J.restrict ι₀ = D ∧ J.restrict ι₁ = C ∧
      J.restrict (S.ι ▷ Δ[1]) = R

def relativeComparison : Prop :=
  ∀ {U V T : SSet.{v}} {q : U ⟶ V}
    [U.KanComplex] [V.KanComplex]
    (S : T.Subcomplex) (hs : anodyneExtensions S.ι)
    (D C : Comparison q T) (hb : D.b = C.b) (h : D.restrict S.ι = C.restrict S.ι),
    ∃ J : Comparison q (T ⊗ Δ[1]), J.b = fst _ _ ≫ D.b ∧
      J.restrict ι₀ = D ∧ J.restrict ι₁ = C ∧
      J.restrict (S.ι ▷ Δ[1]) = D.restrict (fst _ _ ≫ S.ι)

def pasteComparison : Prop :=
  ∀ {U V T X Y Z : SSet.{v}} {q : U ⟶ V}
  {a : Z ⟶ X} {b : Z ⟶ Y} {i : X ⟶ T} {j : Y ⟶ T}
    (po : IsPushout a b i j)
    (D : Comparison q X) (C : Comparison q Y) (e : D.restrict a = C.restrict b),
    ∃ J : Comparison q T, J.restrict i = D ∧ J.restrict j = C

def comparisonJoint : Prop :=
  ∀ {U V T X Y Z : SSet.{v}} {q : U ⟶ V}
  {a : Z ⟶ X} {b : Z ⟶ Y} {i : X ⟶ T} {j : Y ⟶ T}
    (po : IsPushout a b i j) {D C : Comparison q T}
    (l : D.restrict i = C.restrict i) (r : D.restrict j = C.restrict j), D = C

def correction_iff : Prop :=
  ∀ {U V T : SSet.{v}} {q : U ⟶ V}
    [U.KanComplex] [V.KanComplex]
    {A B S : T.Subcomplex} (sq : Subcomplex.BicartSq (A ⊓ B) A B S)
    (ha : anodyneExtensions A.ι) (D : Comparison q T) (R : Comparison q S.toSSet)
    (e : D.restrict A.ι = R.restrict (Subcomplex.homOfLE sq.le₂₄)),
    Correction A B S sq.le₃₄ D R ↔
      ∃ C : Comparison q T, C.b = D.b ∧ C.restrict S.ι = R

def contractAnodyne : Prop :=
  ∀ {T : SSet.{v}}
    (S : T.Subcomplex) (x : T _⦋0⦌) (hx : x ∈ S.obj _)
    (G : T ⊗ Δ[1] ⟶ T) (g : S.toSSet ⊗ Δ[1] ⟶ S.toSSet)
    (h : g ≫ S.ι = (S.ι ▷ Δ[1]) ≫ G)
    (g₀ : ι₀ ≫ g = SSet.const (show S.toSSet _⦋0⦌ from ⟨x,hx⟩)) (g₁ : ι₁ ≫ g = 𝟙 _)
    (G₀ : ι₀ ≫ G = SSet.const x) (G₁ : ι₁ ≫ G = 𝟙 _),
    anodyneExtensions S.ι

def replaceTrack : Prop :=
  ∀ {F G E : SymmetricMonoidal.{v}} {r l : ℕ} {φ : Fin r → Option (Fin l)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val r ⟶ value G.val r}
    {T : SSet.{v}} (S : T.Subcomplex) (hs : anodyneExtensions S.ι)
    {R : Rule.{u,v} (F := F) (G := G) E φ f a}
    {D C : Comparison (Active.pull (value E.val l) a) T}
    {L : T ⊗ Δ[1] ⟶ Active.space (value F.val r) (value E.val l)}
    (A : Track R D L) (b : C.b = D.b) (e : C.restrict S.ι = D.restrict S.ι),
    ∃ B : Track R C L, B.C = A.C ∧ B.J.restrict (S.ι ▷ Δ[1]) =
      A.J.restrict (S.ι ▷ Δ[1])

end Expected
end GeoVolumeTwo.MotDay.Restriction.PanelStages
