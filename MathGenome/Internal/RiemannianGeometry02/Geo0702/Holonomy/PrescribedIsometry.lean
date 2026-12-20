import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.GermCovering
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OneSheet
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Rigidity
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PrescribedIsometry
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Holonomy

open Set
open P202.MetricData P202.LocalDevelopmentData
open P202.Geometry.GlobalSpaceFormDevelopment P202.Geometry.KillingHopf
open Specs.Geo0702.Holonomy.PrescribedIsometry

open private exists_germ_of_attainable from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.GermCovering

universe u

/-- Cartan–Ambrose–Hicks with a prescribed value and differential. -/
theorem prescribedIsometry : PrescribedIsometryType.{u} := by
  intro n M N _ _ _ _ S T g h hg hh p q I hcurvature
  let : LocallyPathConnectedSpace M :=
    SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  let : LocallyPathConnectedSpace N :=
    SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace T.topologicalManifold
  obtain ⟨f, hp, hf, hatt⟩ :=
    exists_germ_of_attainable hg hh I hcurvature (attainable_initial I)
  let a : AttainableGermSpace I := ⟨f.sectionMap ⟨p, hp⟩, hatt⟩
  obtain ⟨hcover, hsurj, hconn⟩ := attainableGerm_covering g h hg hh I hcurvature
  let : PathConnectedSpace (AttainableGermSpace I) := hconn
  obtain ⟨e, he, hbase⟩ := oneSheet (attainableGermProjection (I := I)) hcover hsurj
  let s : M → GermSpace g h := fun x => (e.symm x).val
  have hs : Continuous s := continuous_induced_dom.comp e.symm.continuous
  have hs_over (x : M) : germProjection (s x) = x :=
    (he (e.symm x)).symm.trans (e.apply_symm_apply x)
  have hs_initial : s p = f.sectionMap ⟨p, hp⟩ :=
    congrArg (fun b : AttainableGermSpace I => b.val) (hbase p a rfl)
  let F := germValue ∘ s
  have hF : IsLocalIsometry g h F :=
    (localIsometryOn_univ_iff g h F).mp (isLocalIsometry_section_value s hs hs_over)
  have hF_initial : HasCenterData F p q I.val :=
    section_value_hasCenterData s hs hs_over f ⟨p, hp⟩ hs_initial q I.val hf

  obtain ⟨hF_cover, hF_surj, _⟩ := completeLocalIsometry hF hg
  obtain ⟨E, hE, _⟩ := oneSheet F hF_cover hF_surj
  have hE_iso := riemannianIsometry_of_homeomorph_over g h h hF (localIsometry_id h) E hE
  have hE_initial : HasCenterData E p q I.val := by
    rw [show (E : M → N) = F from funext hE]
    exact hF_initial
  refine ⟨E, ⟨hE_iso, hE_initial⟩, ?_⟩
  rintro K ⟨hK_iso, hK_initial⟩
  have hEq := Rigidity.eqOn_of_centerData
    ((localIsometryOn_univ_iff g h K).mpr hK_iso.1)
    ((localIsometryOn_univ_iff g h E).mpr hE_iso.1)
    isPreconnected_univ (mem_univ p) hK_initial hE_initial
  exact Homeomorph.ext fun x => hEq (mem_univ x)

end Geo0702.Holonomy
