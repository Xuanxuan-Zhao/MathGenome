import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DAG06
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PerfectChange
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SheafDual

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
open SchemeFoundations.DerivedSchemeSections (sections)
open Specs.DerivedFormalization.DerivedRestriction (derivedRestrictScalarsValue)
open Specs.GeoVolumeTwo.DAG06
universe u w z v
namespace GeoVolumeTwo.DAG06
open SheafDual ClosedCoinduction
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

theorem rings : Specs.GeoVolumeTwo.DAG06.rings.{u,w,z,v} :=
  ⟨coinduction.{v,u,w}, perfectEvaluation.{u,w,v}, perfectComparison.{u,w,z,v},
    AlgebraChange.ordinaryDerivedChange.{u,w,z,v}, flatRegularChange.{u,w,z,v},
    flatPerfectMate.{u,w,z,v}⟩

theorem counit {Z X : Scheme.{u}} {i : Z ⟶ X} {H : X.Modules ⥤ Z.Modules}
    [H.Additive] {a : Scheme.Modules.pushforward i ⊣ H} {b : Comparison i H a}
    (m : affineModels i H a b) : affineCounit i H a := by
  intro U hU f S
  refine ⟨m.chainIso U hU, fun I => ⟨m.chainIso_counit hU I, ?_⟩⟩
  intro hI G
  let r := G.modelIso f (S.obj I) (Iso.refl _) ((m U hU).1 I hI)
  refine ⟨DerivedCategory.Q.mapIso ((m.chainIso U hU).app I) ≪≫ r.symm, ?_⟩
  have h := G.modelCounit f (S.obj I) (Iso.refl _) ((m U hU).1 I hI)
  rw [Iso.refl_inv, Category.comp_id] at h
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc, r, h]
  rfl

theorem immersions : Specs.GeoVolumeTwo.DAG06.immersions.{u} := by
  intro Z X i hi c hc
  obtain ⟨hex, H, a, hadd, b, R, d, hp, hr, hmodel, m, adj, form⟩ :=
    SheafDual.duality i c hc
  refine ⟨hex, H, a, hadd, b, R, d, hp, hr, hmodel, m, counit m, adj, form, ?_⟩
  obtain ⟨line, _, _, ht, hl, hf, P, ⟨p⟩, hP, _, ⟨top⟩⟩ := form
  obtain ⟨e⟩ := RegularEvaluation.comparison i c hc P R p d line top
  exact ⟨ht, hl, hf, P, ⟨p⟩, hP, ⟨e.symm⟩⟩

end GeoVolumeTwo.DAG06
