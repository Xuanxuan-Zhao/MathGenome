import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Rigidity
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.KillingHopf

set_option autoImplicit false

namespace Geo0702.Holonomy.Rigidity

open P202.Geometry.LocalSpaceFormDevelopment
open P202.Geometry.GlobalSpaceFormDevelopment
open Specs.Geo0702.Holonomy.Rigidity
open Set Filter
open scoped Topology

universe u

theorem restrict_localIsometry : RestrictLocalIsometry.{u} := by
  intro n X Y _ _ S T g h f U V hf hV hVU
  exact isLocalIsometryOn_restrict hf hV hVU

theorem germ_iff_centerData : GermIffCenterData.{u} := by
  intro n X Y _ _ S T g h f k U V x hf hk hxU hxV
  constructor
  · intro heq
    obtain ⟨A, _, hc⟩ := center_data_exists g h f U hf x hxU
    exact ⟨f x, A, hc, hasCenterData_congr_germ hc heq⟩
  · rintro ⟨y, A, hcf, hck⟩
    exact germ_uniqueness S T g h f k U V hf hk x hxU hxV y A hcf hck

theorem germ_rigidityOn : GermRigidityOn.{u} := by
  intro n X Y _ _ S T g h f k U x hf hk hU hx heq z hz
  let F : LocalRepresentative g h := ⟨f, U, hf⟩
  let K : LocalRepresentative g h := ⟨k, U, hk⟩
  exact germ_rigidity_on_connected F K U hU
    (local_germ_closed germ_uniqueness g h f k U hf hk) ⟨x, hx⟩ ⟨z, hz⟩ heq

theorem eqOn_of_centerData : EqOnOfCenterData.{u} := by
  intro n X Y _ _ S T g h f k U x y A hf hk hU hx hcf hck z hz
  have heq : f =ᶠ[𝓝 x] k :=
    (germ_iff_centerData hf hk hx hx).mpr ⟨y, A, hcf, hck⟩
  exact (germ_rigidityOn hf hk hU hx heq z hz).eq_of_nhds

theorem global_eq_of_germ : GlobalEqOfGerm.{u} := by
  intro n X Y _ _ S T _ g h f k x hf hk heq
  have hfOn := (P202.Geometry.KillingHopf.localIsometryOn_univ_iff g h f).mpr hf
  have hkOn := (P202.Geometry.KillingHopf.localIsometryOn_univ_iff g h k).mpr hk
  funext z
  exact (germ_rigidityOn hfOn hkOn isPreconnected_univ
    (mem_univ x) heq z (mem_univ z)).eq_of_nhds

end Geo0702.Holonomy.Rigidity
