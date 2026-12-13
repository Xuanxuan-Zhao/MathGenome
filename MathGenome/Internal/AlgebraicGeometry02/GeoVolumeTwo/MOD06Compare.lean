import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD06Compare
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD06Units

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GeoVolumeTwo.Zariski GeoVolumeTwo.LiftGeometry GeoVolumeTwo.MOD06Units
universe u
noncomputable section
namespace GeoVolumeTwo.MOD06Compare
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {X Y Z T : Scheme.{u}}

lemma onUnits (A : UnitSheaf Y) (C : UnitSheaf T)
    {U : Y.Opens} {V : T.Opens} (p : Γ(Y,U) ⟶ Γ(T,V)) (a : Sec A.group U) :
    ∃ b : Sec C.group V, uv C V b = p (uv A U a) := by
  have hu := (A.units U a).toMul.isUnit.map p.hom
  exact ⟨fromUnit C V _ hu, uv_fromUnit _ _ _ _⟩

lemma baseUnits (f : Z ⟶ X) (B : UnitSheaf X) (C : UnitSheaf Z) :
    ∃ c : B.group ⟶ (direct f).obj C.group, ∀ U x,
      uv C (f ⁻¹ᵁ U) (c.hom.app (op U) x) = f.app U (uv B U x) := by
  choose m hm using fun U => onUnits B C (f.app U)
  refine ⟨mkMap m ?_ ?_,hm⟩
  · intro U a b
    apply uv_inj C (f ⁻¹ᵁ U)
    rw [uv_add,hm,hm,hm,uv_add,map_mul]
  · intro U V l a
    apply uv_inj C (f ⁻¹ᵁ V)
    erw [hm,uv_res C ((TopologicalSpace.Opens.map f.base).map l),hm,uv_res B l]
    exact ConcreteCategory.congr_hom (f.naturality l.op) _

variable (i : X ⟶ Y) [IsClosedImmersion i] (h : i.ker ^ 2 = ⊥)
    (j : Z ⟶ T) [IsClosedImmersion j] (k : j.ker ^ 2 = ⊥)
    (f : Z ⟶ X) (g : T ⟶ Y) (w : j ≫ g = f ≫ i)
    (v : ∀ U, up j k (f ⁻¹ᵁ U) ≤ g ⁻¹ᵁ up i h U)

include w in
lemma square (U : X.Opens) (x : Γ(Y,up i h U)) :
    rho j k (f ⁻¹ᵁ U) (g.appLE _ _ (v U) x) = f.app U (rho i h U x) := by
  unfold rho
  rw [f.app_eq_appLE, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  have aux {p q : Z ⟶ Y} (e : p = q) (V : Y.Opens) (W : Z.Opens)
      (a : W ≤ p ⁻¹ᵁ V) (b : W ≤ q ⁻¹ᵁ V) : p.appLE V W a = q.appLE V W b := by
    subst q
    rfl
  exact ConcreteCategory.congr_hom (aux w _ _ _ _) x

lemma upperUnits (A : UnitSheaf Y) (C : UnitSheaf T) :
    ∃ b : (transport i h).obj A.group ⟶ (direct f).obj ((transport j k).obj C.group),
      ∀ U x, uv C (up j k (f ⁻¹ᵁ U)) (b.hom.app (op U) x) =
        g.appLE _ _ (v U) (uv A (up i h U) x) := by
  choose m hm using fun U => onUnits A C (g.appLE _ _ (v U))
  refine ⟨mkMap m ?_ ?_,hm⟩
  · intro U a b
    apply uv_inj C (up j k (f ⁻¹ᵁ U))
    rw [uv_add,hm,hm,hm,uv_add,map_mul]
  · intro U V l a
    apply uv_inj C (up j k (f ⁻¹ᵁ V))
    let r := (TopologicalSpace.Opens.map (back i h)).map l
    let s := (TopologicalSpace.Opens.map (back j k)).map ((TopologicalSpace.Opens.map f.base).map l)
    erw [hm,uv_res C s,hm,uv_res A r]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,g.map_appLE,g.appLE_map]

lemma val_inj (U : X.Opens) : Function.Injective (value i h U) :=
  kinj (ringMap i) (up i h U)

lemma val_add (U : X.Opens) (a b : Sec (thickeningIdeal i h) U) :
    value i h U (a+b) = value i h U a + value i h U b :=
  map_add ((kernel.ι (ringMap i)).hom.app (op (up i h U))).hom a b

lemma val_res {U V : X.Opens} (l : V ⟶ U) (a : Sec (thickeningIdeal i h) U) :
    value i h V ((thickeningIdeal i h).obj.map l.op a) =
      Y.presheaf.map ((TopologicalSpace.Opens.map (back i h)).map l).op (value i h U a) :=
  ConcreteCategory.congr_hom ((kernel.ι (ringMap i)).hom.naturality
    ((TopologicalSpace.Opens.map (back i h)).map l).op) a

include w in
lemma idealMap :
    ∃ a : thickeningIdeal i h ⟶ (direct f).obj (thickeningIdeal j k),
      ∀ U x, value j k (f ⁻¹ᵁ U) (a.hom.app (op U) x) =
        g.appLE _ _ (v U) (value i h U x) := by
  have lift (U : X.Opens) (x : Sec (thickeningIdeal i h) U) :
      ∃ y : Sec (thickeningIdeal j k) (f ⁻¹ᵁ U),
        value j k _ y = g.appLE _ _ (v U) (value i h U x) := by
    apply kexists (ringMap j) (up j k (f ⁻¹ᵁ U))
    apply (rho_zero j k (f ⁻¹ᵁ U) _).mp
    rw [square i h j k f g w v, (rho_zero i h U _).mpr (value_zero i h U x), map_zero]
  choose m hm using lift
  refine ⟨mkMap m ?_ ?_,hm⟩
  · intro U a b
    apply val_inj j k (f ⁻¹ᵁ U)
    rw [val_add,hm,hm,hm,val_add,map_add]
  · intro U V l a
    apply val_inj j k (f ⁻¹ᵁ V)
    erw [hm,val_res j k ((TopologicalSpace.Opens.map f.base).map l),hm,val_res i h l]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,g.map_appLE,g.appLE_map]

theorem result : Specs.GeoVolumeTwo.MOD06Compare.statement.{u} := by
  intro X Y Z T i _ h j _ k f g w v A B A' B' inc red inc' red' s t
  obtain ⟨a,ha⟩ := idealMap i h j k f g w v
  obtain ⟨b,hb⟩ := upperUnits i h j k f g v A A'
  obtain ⟨c,hc⟩ := baseUnits f B B'
  refine ⟨a,b,c,?_,?_,ha,hc⟩
  · apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    apply uv_inj A' (up j k (f ⁻¹ᵁ U.unop))
    change uv A' _ (b.hom.app U (inc.hom.app U x)) =
      uv A' _ (inc'.hom.app (op (f ⁻¹ᵁ U.unop)) (a.hom.app U x))
    erw [hb U.unop]
    unfold uv
    erw [s.2.1 U.unop,t.2.1,ha U.unop,map_add,map_one]
  · apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    apply uv_inj B' (f ⁻¹ᵁ U.unop)
    change uv B' _ (c.hom.app U (red.hom.app U x)) =
      uv B' _ (red'.hom.app (op (f ⁻¹ᵁ U.unop)) (b.hom.app U x))
    erw [hc U.unop]
    unfold uv
    erw [s.2.2 U.unop,t.2.2]
    have eb := hb U.unop x
    unfold uv at eb
    rw [eb]
    exact (square i h j k f g w v U.unop _).symm

end GeoVolumeTwo.MOD06Compare
