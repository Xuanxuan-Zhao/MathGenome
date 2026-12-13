import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesSites

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u v

namespace Specs.GeoVolumeTwo.DesOpen

def fpqcMaps : Prop := ∀ {ι : Type v} {T : Scheme.{u}} {X : ι → Scheme.{u}}
  (f : ∀ i, X i ⟶ T), Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage T →
  ∀ {Y : Scheme.{u}} (g : ∀ i, X i ⟶ Y),
    (∀ i j, pullback.fst (f i) (f j) ≫ g i = pullback.snd (f i) (f j) ≫ g j) →
    ∃! h : T ⟶ Y, ∀ i, f i ≫ h = g i

def fpqcMapsOver : Prop := ∀ {ι : Type v} {T : Scheme.{u}} {X : ι → Scheme.{u}}
  (f : ∀ i, X i ⟶ T), Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage T →
  ∀ {S Y : Scheme.{u}} (a : T ⟶ S) (b : Y ⟶ S) (g : ∀ i, X i ⟶ Y),
    (∀ i, g i ≫ b = f i ≫ a) →
    (∀ i j, pullback.fst (f i) (f j) ≫ g i = pullback.snd (f i) (f j) ≫ g j) →
    ∃! h : T ⟶ Y, h ≫ b = a ∧ ∀ i, f i ≫ h = g i

def fpqcOpens : Prop := ∀ {ι : Type v} {T : Scheme.{u}} {X : ι → Scheme.{u}}
  (f : ∀ i, X i ⟶ T), Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage T →
  ∀ U : ∀ i, (X i).Opens,
    (∀ i j, pullback.fst (f i) (f j) ⁻¹ᵁ U i = pullback.snd (f i) (f j) ⁻¹ᵁ U j) →
    ∃! V : T.Opens, ∀ i, f i ⁻¹ᵁ V = U i

def fppfMaps : Prop := ∀ {ι : Type v} {T : Scheme.{u}} {X : ι → Scheme.{u}}
  (f : ∀ i, X i ⟶ T), Presieve.ofArrows X f ∈ Scheme.fppfPrecoverage T →
  ∀ {Y : Scheme.{u}} (g : ∀ i, X i ⟶ Y),
    (∀ i j, pullback.fst (f i) (f j) ≫ g i = pullback.snd (f i) (f j) ≫ g j) →
    ∃! h : T ⟶ Y, ∀ i, f i ≫ h = g i

def fppfMapsOver : Prop := ∀ {ι : Type v} {T : Scheme.{u}} {X : ι → Scheme.{u}}
  (f : ∀ i, X i ⟶ T), Presieve.ofArrows X f ∈ Scheme.fppfPrecoverage T →
  ∀ {S Y : Scheme.{u}} (a : T ⟶ S) (b : Y ⟶ S) (g : ∀ i, X i ⟶ Y),
    (∀ i, g i ≫ b = f i ≫ a) →
    (∀ i j, pullback.fst (f i) (f j) ≫ g i = pullback.snd (f i) (f j) ≫ g j) →
    ∃! h : T ⟶ Y, h ≫ b = a ∧ ∀ i, f i ≫ h = g i

def fppfOpens : Prop := ∀ {ι : Type v} {T : Scheme.{u}} {X : ι → Scheme.{u}}
  (f : ∀ i, X i ⟶ T), Presieve.ofArrows X f ∈ Scheme.fppfPrecoverage T →
  ∀ U : ∀ i, (X i).Opens,
    (∀ i j, pullback.fst (f i) (f j) ⁻¹ᵁ U i = pullback.snd (f i) (f j) ⁻¹ᵁ U j) →
    ∃! V : T.Opens, ∀ i, f i ⁻¹ᵁ V = U i

end Specs.GeoVolumeTwo.DesOpen
