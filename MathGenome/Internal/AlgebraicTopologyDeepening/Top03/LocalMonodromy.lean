import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.LocalSystems
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalMonodromy

/-! # The monodromy equivalence -/

open CategoryTheory
open scoped MonoidAlgebra

universe u v

noncomputable section

namespace Top03.LocalMonodromy

open Top03Specs.LocalMonodromy
  (basePath basedLoop evaluateRepresentation fiberRepresentation reconstructRepresentation)

variable {X : Type u} [TopologicalSpace X]

/-- The basepoint fiber, equipped with its left group-algebra action. -/
abbrev evaluate (b : X) : LocalSystem.{u, v} X ⥤ ModuleCat.{v} ℤ[FundamentalGroup X b] :=
  Top03Specs.LocalMonodromy.evaluate b

theorem evaluate_action (b : X) (L : LocalSystem.{u, v} X)
    (g : FundamentalGroup X b) (a : L.fiber b) :
    (MonoidAlgebra.of ℤ (FundamentalGroup X b) g : ℤ[FundamentalGroup X b]) •
      (show (evaluate b).obj L from a) = L.transport g.toPath a :=
  (Representation.asModuleEquiv_symm_map_rho (fiberRepresentation b L) g a).symm

theorem evaluate_map (b : X) {L K : LocalSystem.{u, v} X}
    (f : L ⟶ K) (a : L.fiber b) :
    (evaluate b).map f (show (evaluate b).obj L from a) = LocalSystem.homApp f b a := rfl

variable [PathConnectedSpace X]

/-- The local system with the given module at each point and conjugated actions on paths. -/
abbrev reconstruct (b : X) :
    ModuleCat.{v} ℤ[FundamentalGroup X b] ⥤ LocalSystem.{u, v} X :=
  Top03Specs.LocalMonodromy.reconstruct b

private theorem basedLoop_at_base (b : X) (g : FundamentalGroup X b) :
    basedLoop b g.toArrow = g := by
  apply End.ext
  simp [basedLoop]

/-- Transport from the base point identifies the reconstructed system with the original. -/
private def unitInvApp (b : X) (L : LocalSystem.{u, v} X) :
    (evaluateRepresentation b ⋙ reconstructRepresentation b).obj L ≅ L :=
  NatIso.ofComponents (fun x => L.mapIso (basePath b x)) (by
    intro x y γ
    change L.map ((basePath b x).hom ≫ γ ≫ (basePath b y).inv) ≫ L.map (basePath b y).hom =
      L.map (basePath b x).hom ≫ L.map γ
    simp only [← L.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id])

private def unitIso (b : X) :
    𝟭 (LocalSystem.{u, v} X) ≅ evaluateRepresentation b ⋙ reconstructRepresentation b :=
  (NatIso.ofComponents (unitInvApp b) (by
    intro L K f
    ext x a
    exact congrArg (fun h : L.fiber b ⟶ K.obj x => h a)
      (f.naturality (basePath b x).hom).symm)).symm

/-- Evaluating the reconstruction recovers the original representation at the base point. -/
private def counitApp (b : X) (V : Rep.{v} ℤ (FundamentalGroup X b)) :
    (reconstructRepresentation b ⋙ evaluateRepresentation b).obj V ≅ V :=
  Rep.mkIso <| .mk (LinearEquiv.refl ℤ V) (fun g => by
    ext a
    change V.ρ (basedLoop b g.toArrow) a = V.ρ g a
    rw [basedLoop_at_base])

private def counitIso (b : X) :
    reconstructRepresentation b ⋙ evaluateRepresentation b ≅
      𝟭 (Rep.{v} ℤ (FundamentalGroup X b)) :=
  NatIso.ofComponents (counitApp b) (by
    intro V W f
    ext a
    rfl)

private def representationEquivalence (b : X) :
    LocalSystem.{u, v} X ≌ Rep.{v} ℤ (FundamentalGroup X b) where
  functor := evaluateRepresentation b
  inverse := reconstructRepresentation b
  unitIso := unitIso b
  counitIso := counitIso b
  functor_unitIso_comp L := by
    ext a
    change L.map (basePath b (FundamentalGroupoid.mk b)).inv a = a
    rw [Top03Specs.LocalMonodromy.basePath_base, Iso.refl_inv, L.map_id]
    rfl

/-- Evaluation with loop transport is an equivalence with left modules over the
integral group algebra of the fundamental group. -/
def monodromyEquivalence (b : X) :
    LocalSystem.{u, v} X ≌ ModuleCat.{v} ℤ[FundamentalGroup X b] :=
  (representationEquivalence b).trans Rep.equivalenceModuleMonoidAlgebra

theorem monodromy : Top03Specs.LocalMonodromy.Monodromy.{u, v} := by
  intro X _ _ b
  let e := monodromyEquivalence.{u, v} b
  exact ⟨e.unitIso, e.counitIso, fun _ _ _ => rfl, fun _ _ => rfl, e.functor_unitIso_comp⟩

end Top03.LocalMonodromy
