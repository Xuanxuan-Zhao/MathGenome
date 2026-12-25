import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_03_Dual
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_03
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Projective duality over a division ring, using the evaluation pairing. -/

namespace JointGeometry.ProjectiveDuality

open MulOpposite ProjectiveDual Projective

variable {D V ι : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]

@[inherit_doc ProjectiveDualitySpec.preannihilator]
abbrev preannihilator := @ProjectiveDualitySpec.preannihilator

theorem mem_preannihilator (S : Submodule D (RightDual D V)) (x : V) :
    x ∈ preannihilator S ↔ ∀ f ∈ S, f x = 0 :=
  Iff.rfl

private theorem annihilator_antitone :
    Antitone (annihilator (D := D) (V := V)) :=
  fun _ _ h _ hf x hx => hf x (h hx)

private theorem preannihilator_antitone :
    Antitone (preannihilator (D := D) (V := V)) :=
  fun _ _ h _ hx f hf => hx f (h hf)

section FiniteDimensional

variable [FiniteDimensional Dᵐᵒᵖ V]

set_option linter.unusedSectionVars false in
theorem preannihilator_annihilator (U : Submodule Dᵐᵒᵖ V) :
    preannihilator (annihilator U) = U := by
  apply le_antisymm
  · intro x hx
    by_contra h
    -- Extend the zero form on U to take value 1 on x.
    obtain ⟨f, hU, hfx⟩ :=
      LinearMap.exists_extend_of_notMem (0 : U →ₗ[Dᵐᵒᵖ] D) h 1
    have hf : f ∈ annihilator U := by
      intro y hy
      exact DFunLike.congr_fun hU ⟨y, hy⟩
    exact one_ne_zero (hfx.symm.trans (hx f hf))
  · exact fun x hx f hf => hf x hx

theorem annihilator_preannihilator (S : Submodule D (RightDual D V)) :
    annihilator (preannihilator S) = S := by
  apply le_antisymm
  · intro f hf
    by_contra h
    obtain ⟨g, hgf, hS⟩ := Submodule.exists_le_ker_of_notMem h
    -- A separating functional on the dual is evaluation at a vector.
    obtain ⟨x, rfl⟩ := (evalEquiv (D := D) (V := V)).surjective g
    have hx : x ∈ preannihilator S := fun a ha => hS ha
    exact hgf (hf x hx)
  · exact fun f hf x hx => hx f hf

theorem annihilator_bijective : Function.Bijective (annihilator (D := D) (V := V)) := by
  have hleft : Function.LeftInverse preannihilator (annihilator (D := D) (V := V)) :=
    preannihilator_annihilator
  have hright : Function.RightInverse preannihilator (annihilator (D := D) (V := V)) :=
    annihilator_preannihilator
  exact ⟨hleft.injective, hright.surjective⟩

theorem annihilator_le_iff (U W : Submodule Dᵐᵒᵖ V) :
    annihilator U ≤ annihilator W ↔ W ≤ U := by
  refine ⟨fun h => ?_, fun h => annihilator_antitone h⟩
  simpa only [preannihilator_annihilator] using preannihilator_antitone h

set_option linter.unusedSectionVars false in
theorem annihilator_sup (U W : Submodule Dᵐᵒᵖ V) :
    annihilator (U ⊔ W) = annihilator U ⊓ annihilator W := by
  apply le_antisymm
  · exact le_inf (annihilator_antitone le_sup_left) (annihilator_antitone le_sup_right)
  · intro f hf
    have hk : U ⊔ W ≤ LinearMap.ker f := sup_le hf.1 hf.2
    exact fun x hx => hk hx

theorem annihilator_inf (U W : Submodule Dᵐᵒᵖ V) :
    annihilator (U ⊓ W) = annihilator U ⊔ annihilator W := by
  obtain ⟨T, hT⟩ := annihilator_bijective.surjective (annihilator U ⊔ annihilator W)
  have hTU : T ≤ U := (annihilator_le_iff U T).mp (hT ▸ le_sup_left)
  have hTW : T ≤ W := (annihilator_le_iff W T).mp (hT ▸ le_sup_right)
  exact le_antisymm (hT ▸ annihilator_antitone (le_inf hTU hTW))
    (sup_le (annihilator_antitone inf_le_left) (annihilator_antitone inf_le_right))

theorem annihilator_finrank (U : Submodule Dᵐᵒᵖ V) :
    Module.finrank D (annihilator U) = Module.finrank Dᵐᵒᵖ V - Module.finrank Dᵐᵒᵖ U :=
  finrank_annihilator U

private theorem plane_ranks (hV : Module.finrank Dᵐᵒᵖ V = 3) (U : Submodule Dᵐᵒᵖ V) :
    (Module.finrank Dᵐᵒᵖ U = 1 ↔ IsLine (annihilator U)) ∧
    (IsLine U ↔ Module.finrank D (annihilator U) = 1) := by
  change (Module.finrank Dᵐᵒᵖ U = 1 ↔ Module.finrank D (annihilator U) = 2) ∧
    (Module.finrank Dᵐᵒᵖ U = 2 ↔ Module.finrank D (annihilator U) = 1)
  rw [finrank_annihilator, hV]
  omega

theorem plane_line_point (hV : Module.finrank Dᵐᵒᵖ V = 3) :
    (∀ L : Submodule Dᵐᵒᵖ V, IsLine L →
      ∃! q : Projectivization D (RightDual D V), q.submodule = annihilator L) ∧
    (∀ q : Projectivization D (RightDual D V),
      ∃! L : Submodule Dᵐᵒᵖ V, IsLine L ∧ q.submodule = annihilator L) := by
  constructor
  · intro L hL
    let q := Projectivization.mk'' (annihilator L) ((plane_ranks hV L).2.mp hL)
    have hq : q.submodule = annihilator L := Projectivization.submodule_mk'' _ _
    exact ⟨q, hq, fun r hr => Projectivization.submodule_injective (hr.trans hq.symm)⟩
  · intro q
    obtain ⟨L, hL⟩ := annihilator_bijective.surjective q.submodule
    have hLline : IsLine L := (plane_ranks hV L).2.mpr (hL.symm ▸ q.finrank_submodule)
    exact ⟨L, ⟨hLline, hL.symm⟩, fun M hM =>
      annihilator_bijective.injective (hM.2.symm.trans hL.symm)⟩

theorem plane_point_line (hV : Module.finrank Dᵐᵒᵖ V = 3) :
    (∀ p : Projectivization Dᵐᵒᵖ V, IsLine (annihilator p.submodule)) ∧
    (∀ M : Submodule D (RightDual D V), IsLine M →
      ∃! p : Projectivization Dᵐᵒᵖ V, annihilator p.submodule = M) := by
  refine ⟨fun p => (plane_ranks hV p.submodule).1.mp p.finrank_submodule, ?_⟩
  intro M hM
  obtain ⟨U, hU⟩ := annihilator_bijective.surjective M
  have hUrank : Module.finrank Dᵐᵒᵖ U = 1 := (plane_ranks hV U).1.mpr (hU.symm ▸ hM)
  let p := Projectivization.mk'' U hUrank
  have hp : annihilator p.submodule = M := by
    rw [Projectivization.submodule_mk'', hU]
  exact ⟨p, hp, fun q hq =>
    Projectivization.submodule_injective (annihilator_bijective.injective (hq.trans hp.symm))⟩

theorem incidence_dual (p : Projectivization Dᵐᵒᵖ V)
    (q : Projectivization D (RightDual D V)) (L : Submodule Dᵐᵒᵖ V)
    (hq : q.submodule = annihilator L) :
    p ∈ pointSet L ↔ q ∈ pointSet (annihilator p.submodule) := by
  change p.submodule ≤ L ↔ q.submodule ≤ annihilator p.submodule
  rw [hq, annihilator_le_iff]

theorem collinear_iff_concurrent (hV : Module.finrank Dᵐᵒᵖ V = 3)
    (p : ι → Projectivization Dᵐᵒᵖ V) :
    (∃ L : Submodule Dᵐᵒᵖ V, IsLine L ∧ ∀ i, p i ∈ pointSet L) ↔
    ∃ q : Projectivization D (RightDual D V),
      ∀ i, q ∈ pointSet (annihilator (p i).submodule) := by
  constructor
  · rintro ⟨L, hL, hp⟩
    obtain ⟨q, hq, _⟩ := (plane_line_point hV).1 L hL
    exact ⟨q, fun i => (incidence_dual (p i) q L hq).mp (hp i)⟩
  · rintro ⟨q, hq⟩
    obtain ⟨L, ⟨hL, hLq⟩, _⟩ := (plane_line_point hV).2 q
    exact ⟨L, hL, fun i => (incidence_dual (p i) q L hLq).mpr (hq i)⟩

theorem concurrent_iff_collinear (hV : Module.finrank Dᵐᵒᵖ V = 3)
    (L : ι → Submodule Dᵐᵒᵖ V) (q : ι → Projectivization D (RightDual D V))
    (hq : ∀ i, (q i).submodule = annihilator (L i)) :
    (∃ p : Projectivization Dᵐᵒᵖ V, ∀ i, p ∈ pointSet (L i)) ↔
    ∃ M : Submodule D (RightDual D V), IsLine M ∧ ∀ i, q i ∈ pointSet M := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨annihilator p.submodule, (plane_point_line hV).1 p,
      fun i => (incidence_dual p (q i) (L i) (hq i)).mp (hp i)⟩
  · rintro ⟨M, hM, hMq⟩
    obtain ⟨p, hp, _⟩ := (plane_point_line hV).2 M hM
    exact ⟨p, fun i => (incidence_dual p (q i) (L i) (hq i)).mpr (hp.symm ▸ hMq i)⟩

end FiniteDimensional

end JointGeometry.ProjectiveDuality
