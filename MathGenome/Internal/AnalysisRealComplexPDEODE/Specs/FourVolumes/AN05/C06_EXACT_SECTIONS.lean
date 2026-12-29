import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Stein
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.LongExact

noncomputable section
open CategoryTheory TopologicalSpace Opposite
universe v
namespace FourVolumes.AN05
open Godement
set_option backward.isDefEq.respectTransparency false
/-- Exactness tested on short sequences, with exactness of sheaves tested on stalks. -/
def Expected.exactSections : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X), IsStein A →
    ∀ S : ShortComplex (Modules A.ring),
      coherent S.X₁ → coherent S.X₂ → coherent S.X₃ →
      let D : Modules A.ring ⥤ AbSheaf X := SheafOfModules.toSheaf A.ring
      let T : ShortComplex (AbSheaf X) := ShortComplex.mk (D.map S.f) (D.map S.g)
        (by rw [← D.map_comp, S.zero]; rfl)
      stalkShort T → (T.map (globalSections X)).ShortExact

namespace Cousin
variable {X : TopCat.{0}}
abbrev Sec (F : AbSheaf X) (U : Opens X) := ↥(F.obj.obj (op U))
abbrev res (F : AbSheaf X) {U V : Opens X} (h : V ≤ U) : Sec F U →+ Sec F V :=
  (F.obj.map (homOfLE h).op).hom
end Cousin

open Cousin
/-- The additive structure sheaf is the underlying sheaf of the regular module. -/
def Expected.firstCousin : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X), IsStein A →
    let F := underlying (SheafOfModules.unit A.ring)
    ∀ {ι : Type v} (U : ι → Opens X), (∀ x : X, ∃ i, x ∈ U i) →
      ∀ f : ∀ i j, Sec F (U i ⊓ U j),
      (∀ i j k, let W := U i ⊓ U j ⊓ U k
                res F (show W ≤ U i ⊓ U j from inf_le_left) (f i j) +
                  res F (show W ≤ U j ⊓ U k from
                    inf_le_inf inf_le_right le_rfl) (f j k) =
                  res F (show W ≤ U i ⊓ U k from
                    inf_le_inf inf_le_left le_rfl) (f i k)) →
      ∃ g : ∀ i, Sec F (U i), ∀ i j,
        res F (V := U i ⊓ U j) inf_le_left (g i) - res F (V := U i ⊓ U j) inf_le_right (g j) = f i j
end FourVolumes.AN05
