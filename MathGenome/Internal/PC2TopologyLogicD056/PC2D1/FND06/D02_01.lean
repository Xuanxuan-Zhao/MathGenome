import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D02_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Stabilizer
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_01
namespace PC2D1.FND06.D02_01
open TopologicalSpace Set

theorem borel_orbits_conditional.{u,v} (choose : C05_01.Expected.choosing.{u,u}) :
    Expected.borel_orbits.{u,v} := by
  intro G X _ _ _ _ _ _ _ _ _ hm
  refine ⟨closed_stabilizer hm, ?_, ?_⟩
  · intro x
    let q : G → X := fun g => g • x
    have hq : Measurable q := hm.comp (measurable_id.prodMk measurable_const)
    have hc (g : G) : IsClosed {a : G | q a = q g} := by
      have e : {a : G | q a = q g} =
          (fun a => g⁻¹ * a) ⁻¹' (MulAction.stabilizer G x : Set G) := by
        ext a
        change a • x = g • x ↔ g⁻¹ * a ∈ MulAction.stabilizer G x
        rw [MulAction.mem_stabilizer_iff, mul_smul]
        constructor
        · intro h
          rw [h, inv_smul_smul]
        · intro h
          exact (smul_inv_smul g (a • x)).symm.trans (congrArg (g • ·) h)
      rw [e]
      exact (closed_stabilizer hm x).preimage (continuous_const.mul continuous_id)
    let F : G → Closeds G := fun g => ⟨_, hc g⟩
    have hF : Measurable F := by
      apply measurable_generateFrom
      rintro _ ⟨U, hU, rfl⟩
      apply IsOpen.measurableSet
      apply isOpen_iff_forall_mem_open.mpr
      rintro g ⟨a, ha, hu⟩
      change a • x = g • x at ha
      refine ⟨(fun b : G => b * (g⁻¹ * a)) ⁻¹' U, ?_,
        hU.preimage (continuous_id.mul continuous_const), ?_⟩
      · intro b hb
        refine ⟨b * (g⁻¹ * a), ?_, hb⟩
        change (b * (g⁻¹ * a)) • x = b • x
        rw [mul_smul, mul_smul, ha, inv_smul_smul]
      · change g * (g⁻¹ * a) ∈ U
        rwa [mul_inv_cancel_left]
    let D := {A : Closeds G // (A : Set G).Nonempty}
    obtain ⟨f, hf, hmem, _⟩ := (choose G).2 D Subtype.val measurable_subtype_coe
      (fun A => A.property)
    let c : G → D := fun g => ⟨F g, g, rfl⟩
    let r := f 0 ∘ c
    have hr : Measurable r := (hf 0).comp (show Measurable c from hF.subtype_mk)
    have he (g : G) : q (r g) = q g := hmem 0 (c g)
    have same (a b : G) (h : q a = q b) : r a = r b := by
      apply congrArg (f 0)
      apply Subtype.ext
      ext z
      change q z = q a ↔ q z = q b
      rw [h]
    let T := {g : G | r g = g}
    have ht : MeasurableSet T := measurableSet_eq_fun hr measurable_id
    have hi : InjOn q T := fun a ha b hb h =>
      (show r a = a from ha).symm.trans ((same a b h).trans hb)
    have e : MulAction.orbit G x = q '' T := by
      ext y
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨r g, same _ _ (he g), he g⟩
      · rintro ⟨g, _, rfl⟩
        exact ⟨g, rfl⟩
    rw [e]
    exact (C01_05.image_isomorphism hq ht hi).1
  · let := upgradeStandardBorel X
    apply (C02_01.standardAnalytic_iff _).mpr
    let f : G × X → X × X := fun p => (p.2, p.1 • p.2)
    have hf : Measurable f := measurable_snd.prodMk hm
    have e : {p : X × X | p.2 ∈ MulAction.orbit G p.1} = f '' univ := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨g, hg⟩
        change g • x = y at hg
        subst y
        exact ⟨(g, x), trivial, rfl⟩
      · rintro ⟨⟨g, z⟩, _, h⟩
        change (z, g • z) = (x, y) at h
        cases h
        exact ⟨g, rfl⟩
    rw [e]
    exact C02_01.analytic_image hf (C02_01.analytic_of_borel MeasurableSet.univ)

end PC2D1.FND06.D02_01

universe v8_closure_3a095f4835ea3551_u0 v8_closure_3a095f4835ea3551_u1
theorem _root_.«PC2D1».«FND06».«D02_01».«borel_orbits» : _root_.«PC2D1».«FND06».«D02_01».«Expected».«borel_orbits».{v8_closure_3a095f4835ea3551_u0, v8_closure_3a095f4835ea3551_u1} :=
  @_root_.«PC2D1».«FND06».«D02_01».«borel_orbits_conditional».{v8_closure_3a095f4835ea3551_u0, v8_closure_3a095f4835ea3551_u1} (@_root_.«PC2D1».«FND06».«C05_01».«choosing».{v8_closure_3a095f4835ea3551_u0, v8_closure_3a095f4835ea3551_u0})
