import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GroupData

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open MonObj GrpObj ModObj
open scoped CategoryTheory.Obj
universe u
noncomputable section
namespace GeoVolumeTwo.GroupData

abbrev groupUnit := @GeoVolumeTwo.groupUnit.{u}
abbrev groupMul := @GeoVolumeTwo.groupMul.{u}
abbrev groupInv := @GeoVolumeTwo.groupInv.{u}
abbrev groupPoints := @GeoVolumeTwo.groupPoints.{u}
abbrev leftAction := @GeoVolumeTwo.leftAction.{u}
abbrev rightAction := @GeoVolumeTwo.rightAction.{u}
abbrev leftMap := @GeoVolumeTwo.leftMap.{u}
abbrev rightMap := @GeoVolumeTwo.rightMap.{u}
abbrev equivariant := @GeoVolumeTwo.equivariant.{u}
abbrev changeGroup := @GeoVolumeTwo.changeGroup.{u}
abbrev changeAction := @GeoVolumeTwo.changeAction.{u}
abbrev gm := @GeoVolumeTwo.gm.{u}
abbrev gmGroup := @GeoVolumeTwo.gmGroup.{u}
abbrev gmEquiv := @GeoVolumeTwo.gmEquiv.{u}
abbrev gmIso := @GeoVolumeTwo.gmIso.{u}

theorem testEquality : ∀ {S : Scheme.{u}} {X Y : Over S} (f g : X ⟶ Y),
    f = g ↔ ∀ (T : Over S) (x : T ⟶ X), x ≫ f = x ≫ g := by
  intro S X Y f g
  exact ⟨fun e _ _ => congrArg _ e, fun h => by simpa using h X (𝟙 X)⟩

theorem groupLaws : ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] (T : Over S) (g h k : T ⟶ G),
    (1 : T ⟶ G) = toUnit T ≫ groupUnit G ∧
    g * h = lift g h ≫ groupMul G ∧ g⁻¹ = g ≫ groupInv G ∧
    1 * g = g ∧ g * 1 = g ∧ (g * h) * k = g * (h * k) ∧ g⁻¹ * g = 1 ∧ g * g⁻¹ = 1 := by
  intro S G _ T g h k
  exact ⟨rfl, rfl, rfl, one_mul g, mul_one g, mul_assoc g h k, inv_mul_cancel g, mul_inv_cancel g⟩

private theorem right_apply {S : Scheme.{u}} (G : Over S) [GrpObj G] {X T : Over S}
    [ModObj G X] (x : T ⟶ X) (g : T ⟶ G) :
    lift x g ≫ rightMap G X = g⁻¹ • x := by
  simp [rightMap, GeoVolumeTwo.rightMap, Hom.smul_def, Hom.inv_def, comp_lift_assoc]

theorem actionLaws : ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] (X : Over S) [ModObj G X]
    (T : Over S) (x : T ⟶ X) (g h : T ⟶ G),
    let l := fun a y => lift a y ≫ leftMap G X
    let r := fun y a => lift y a ≫ rightMap G X
    l 1 x = x ∧ l (g * h) x = l g (l h x) ∧
    r x g = l g⁻¹ x ∧ r x 1 = x ∧ r (r x g) h = r x (g * h) := by
  intro S G _ X _ T x g h
  dsimp only
  refine ⟨one_smul (M := T ⟶ G) x, mul_smul g h x, right_apply G x g, ?_, ?_⟩
  · rw [right_apply, inv_one, _root_.one_smul]
  · rw [right_apply, right_apply, right_apply, _root_.mul_inv_rev]
    exact (mul_smul h⁻¹ g⁻¹ x).symm

theorem equivariantIff : ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G] {X Y : Over S}
    [ModObj G X] [ModObj G Y] (f : X ⟶ Y),
    equivariant G f ↔ ∀ (T : Over S) (x : T ⟶ X) (g : T ⟶ G),
      lift x g ≫ rightMap G X ≫ f = lift g⁻¹ (x ≫ f) ≫ leftMap G Y := by
  intro S G _ X Y _ _ f
  constructor
  · intro hf T x g
    let : IsModHom G f := hf
    rw [← Category.assoc, right_apply, IsModHom.map_smul]
    rfl
  · intro h
    have a := h (G ⊗ X) (snd G X) (fst G X)⁻¹
    rw [← Category.assoc, right_apply, _root_.inv_inv, Hom.smul_def, lift_fst_snd,
      Category.id_comp] at a
    constructor
    change γ[G,X] ≫ f = G ◁ f ≫ γ[G,Y]
    rw [a]
    congr 1

theorem changeEquivariant : ∀ {S B : Scheme.{u}} (G : Over S) [GrpObj G] {X Y : Over S}
    [ModObj G X] [ModObj G Y] (f : X ⟶ Y) (b : B ⟶ S), equivariant G f →
    letI := changeAction G X b
    letI := changeAction G Y b
    equivariant ((baseChange b).obj G) ((baseChange b).map f) := by
  intro S B G _ X Y _ _ f b hf
  let := GeoVolumeTwo.changeAction G X b
  let := GeoVolumeTwo.changeAction G Y b
  have e : γ[G,X] ≫ f = G ◁ f ≫ γ[G,Y] := hf.smul_hom
  constructor
  let F := baseChange b
  change (Functor.LaxMonoidal.μ F G X ≫ F.map γ[G,X]) ≫ F.map f =
    F.obj G ◁ F.map f ≫ Functor.LaxMonoidal.μ F G Y ≫ F.map γ[G,Y]
  rw [Category.assoc, ← F.map_comp, e, F.map_comp, Functor.LaxMonoidal.μ_natural_right_assoc]

end GeoVolumeTwo.GroupData
