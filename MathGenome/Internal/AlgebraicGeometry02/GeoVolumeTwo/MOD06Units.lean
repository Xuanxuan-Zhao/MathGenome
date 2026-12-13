import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD06Units
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.CategoryTheory.Sites.LeftExact

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GeoVolumeTwo.Zariski GeoVolumeTwo.LiftGeometry
open AdvancedHomologicalAlgebra.SheafTheory
universe u
noncomputable section
namespace GeoVolumeTwo.MOD06Units
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {X Y : Scheme.{u}}

set_option backward.defeqAttrib.useBackward true
local instance sectionsLimits (U : X.Opens) : PreservesFiniteLimits (abelianSections X.toTopCat U) := by
  change PreservesFiniteLimits (sheafToPresheaf (Opens.grothendieckTopology X.toTopCat)
    AddCommGrpCat.{u} ⋙ (CategoryTheory.evaluation (TopologicalSpace.Opens X.toTopCat)ᵒᵖ AddCommGrpCat.{u}).obj (op U))
  exact comp_preservesFiniteLimits _ _

lemma kinj {F G : Ab X} (f : F ⟶ G) (U : X.Opens) :
    Function.Injective ((kernel.ι f).hom.app (op U)) := by
  apply (AddCommGrpCat.mono_iff_injective _).mp
  exact Functor.map_mono (abelianSections X.toTopCat U) (kernel.ι f)

lemma kexists {F G : Ab X} (f : F ⟶ G) (U : X.Opens) (x : Sec F U)
    (hx : f.hom.app (op U) x = 0) :
    ∃ a : Sec (kernel f) U, (kernel.ι f).hom.app (op U) a = x := by
  have e := (ShortComplex.kernelSequence_exact f).map_of_mono_of_preservesKernel
    (abelianSections X.toTopCat U) (by infer_instance) (by infer_instance)
  exact (ShortComplex.ab_exact_iff _).mp e x hx

variable (i : X ⟶ Y) [IsClosedImmersion i] (h : i.ker ^ 2 = ⊥)
include h in
lemma mul_zero_of_ker (U : Y.Opens) (a b : Γ(Y,U))
    (ha : i.app U a = 0) (hb : i.app U b = 0) : a * b = 0 := by
  refine Y.IsSheaf.section_ext fun y hy => ?_
  obtain ⟨_, ⟨V,hV,rfl⟩,hyV,hVU : V ≤ U⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hy U.isOpen
  refine ⟨V,hVU,hyV,?_⟩
  rw [map_mul, map_zero]
  have mem (c : Γ(Y,U)) (hc : i.app U c = 0) :
      Y.presheaf.map (homOfLE hVU).op c ∈ i.ker.ideal ⟨V,hV⟩ := by
    rw [i.ker_apply, RingHom.mem_ker]
    change i.app V _ = 0
    rw [← ConcreteCategory.comp_apply, i.naturality]
    simp [hc]
  have m := Ideal.mul_mem_mul (mem a ha) (mem b hb)
  change _ ∈ (i.ker * i.ker).ideal ⟨V,hV⟩ at m
  rw [← pow_two, h] at m
  exact m

abbrev ringMap (i : X ⟶ Y) :=
  (sheafCompose _ (forget₂ RingCat AddCommGrpCat.{u})).map i.toRingCatSheafHom

abbrev rho (U : X.Opens) := i.appLE (up i h U) U (leUp i h U)

theorem pre_up (U : X.Opens) : i ⁻¹ᵁ up i h U = U := by
  ext x
  change (thickeningHomeomorph i h).symm (thickeningHomeomorph i h x) ∈ U ↔ _
  simp

theorem rho_zero (U : X.Opens) (a : Γ(Y,up i h U)) :
    rho i h U a = 0 ↔ i.app (up i h U) a = 0 := by
  suffices ∀ (V : Y.Opens) (W : X.Opens) (e : i ⁻¹ᵁ V = W) (b : Γ(Y,V)),
      i.appLE V W e.ge b = 0 ↔ i.app V b = 0 from this _ _ (pre_up i h U) a
  rintro V _ rfl b
  rw [← Scheme.Hom.app_eq_appLE]

lemma value_zero (U : X.Opens) (a : Sec (thickeningIdeal i h) U) :
    i.app (up i h U) (value i h U a) = 0 := by
  exact (ShortComplex.ab_zero_apply ((ShortComplex.kernelSequence (ringMap i)).map
    (abelianSections Y.toTopCat (up i h U))) a)

lemma unit_of_one (U : X.Opens) (a : Γ(Y,up i h U)) (ha : rho i h U a = 1) :
    IsUnit a := by
  have hz : i.app (up i h U) (a - 1) = 0 :=
    (rho_zero i h U _).mp (by rw [map_sub,ha,map_one,sub_self])
  have hn : IsNilpotent (a - 1) := ⟨2, by rw [pow_two,mul_zero_of_ker i h _ _ _ hz hz]⟩
  simpa using hn.isUnit_one_add


def uv (A : UnitSheaf X) (U : X.Opens) (x : Sec A.group U) : Γ(X,U) :=
  (A.units U x).toMul.val

lemma uv_inj (A : UnitSheaf X) (U : X.Opens) : Function.Injective (uv A U) := by
  intro a b e
  exact (A.units U).injective (congrArg Additive.ofMul (Units.ext e))

lemma uv_add (A : UnitSheaf X) (U : X.Opens) (a b : Sec A.group U) :
    uv A U (a + b) = uv A U a * uv A U b := by
  unfold uv
  rw [map_add]
  rfl

lemma uv_zero (A : UnitSheaf X) (U : X.Opens) : uv A U 0 = 1 := by
  unfold uv
  rw [map_zero]
  rfl

def fromUnit (A : UnitSheaf X) (U : X.Opens) (x : Γ(X,U)) (hx : IsUnit x) :
    Sec A.group U := (A.units U).symm (Additive.ofMul hx.unit)

lemma uv_fromUnit (A : UnitSheaf X) (U : X.Opens) (x : Γ(X,U)) (hx : IsUnit x) :
    uv A U (fromUnit A U x hx) = x := by
  unfold uv fromUnit
  rw [AddEquiv.apply_symm_apply]
  rfl

variable (A : UnitSheaf Y) (B : UnitSheaf X)
def incl (U : X.Opens) (a : Sec (thickeningIdeal i h) U) :=
  fromUnit A (up i h U) (1 + value i h U a) (unit_of_one i h U _ (by
    rw [map_add,map_one,(rho_zero i h U _).mpr (value_zero i h U a),add_zero]))

def reduction (U : X.Opens) (a : Sec A.group (up i h U)) :=
  fromUnit B U (rho i h U (uv A _ a))
    ((A.units _ a).toMul.isUnit.map (rho i h U).hom)

lemma vi (U : X.Opens) (a : Sec (thickeningIdeal i h) U) :
    uv A _ (incl i h A U a) = 1 + value i h U a := uv_fromUnit _ _ _ _

lemma vr (U : X.Opens) (a : Sec A.group (up i h U)) :
    uv B _ (reduction i h A B U a) = rho i h U (uv A _ a) := uv_fromUnit _ _ _ _

def mkMap {F G : Ab X} (m : ∀ U, Sec F U → Sec G U)
    (add : ∀ U a b, m U (a+b) = m U a + m U b)
    (nat : ∀ {U V} (j : V ⟶ U) a, m V (F.obj.map j.op a) = G.obj.map j.op (m U a)) :
    F ⟶ G :=
  ⟨{ app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk' _ (add U.unop))
     naturality := fun _ _ j => ConcreteCategory.hom_ext _ _ (nat j.unop) }⟩

lemma uv_res (C : UnitSheaf X) {U V : X.Opens} (j : V ⟶ U) (a : Sec C.group U) :
    uv C V (C.group.obj.map j.op a) = X.presheaf.map j.op (uv C U a) := C.natural j a

def inc : thickeningIdeal i h ⟶ (transport i h).obj A.group := by
  refine mkMap (fun U => incl i h A U) ?_ ?_
  · intro U a b
    apply uv_inj A (up i h U)
    rw [uv_add,vi,vi,vi,add_mul,one_mul,mul_add,mul_one,
      mul_zero_of_ker i h _ _ _ (value_zero i h U a) (value_zero i h U b)]
    have e : value i h U (a+b) = value i h U a + value i h U b :=
      map_add ((kernel.ι (ringMap i)).hom.app (op (up i h U))).hom a b
    rw [e,add_zero,add_assoc,add_comm (value i h U b)]
  · intro U V j a
    let k : up i h V ⟶ up i h U := (TopologicalSpace.Opens.map (back i h)).map j
    apply uv_inj A (up i h V)
    erw [vi,uv_res A k,vi,map_add,map_one]
    exact congrArg (1 + ·) (ConcreteCategory.congr_hom
      ((kernel.ι (ringMap i)).hom.naturality k.op) a)

def red : (transport i h).obj A.group ⟶ B.group := by
  refine mkMap (fun U => reduction i h A B U) ?_ ?_
  · intro U a b
    apply uv_inj B U
    rw [uv_add,vr,vr,vr,uv_add,map_mul]
  · intro U V j a
    let k : up i h V ⟶ up i h U := (TopologicalSpace.Opens.map (back i h)).map j
    apply uv_inj B V
    erw [vr,uv_res B j,vr,uv_res A k]
    unfold rho
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      i.map_appLE,i.appLE_map]

lemma mono_of_inj {F G : Ab X} (f : F ⟶ G)
    (hi : ∀ U : X.Opens, Function.Injective (f.hom.app (op U))) : Mono f := by
  constructor
  intro R g k e
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  apply hi U.unop
  exact congrArg (fun m : R ⟶ G => m.hom.app U x) e

lemma short {F G H : Ab X} (f : F ⟶ G) (g : G ⟶ H)
    (hi : ∀ U : X.Opens, Function.Injective (f.hom.app (op U)))
    (hz : ∀ U a, g.hom.app (op U) (f.hom.app (op U) a) = 0)
    (hk : ∀ U (a : Sec G U), g.hom.app (op U) a = 0 →
      ∃ b : Sec F U, f.hom.app (op U) b = a)
    (hs : Sheaf.IsLocallySurjective g) :
    ∃ z : f ≫ g = 0, (ShortComplex.mk f g z).ShortExact := by
  have z : f ≫ g = 0 := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact ConcreteCategory.hom_ext _ _ (hz U.unop)
  have := mono_of_inj f hi
  have := Sheaf.epi_of_isLocallySurjective g
  refine ⟨z, { exact := ShortComplex.exact_of_f_is_kernel _ ?_ }⟩
  let l := kernel.lift g f z
  have el : l ≫ kernel.ι g = f := kernel.lift_ι _ _ _
  have : Mono l := mono_of_mono_fac el
  have sl : Sheaf.IsLocallySurjective l := by
    constructor
    intro U a x hx
    obtain ⟨b,hb⟩ := hk U ((kernel.ι g).hom.app (op U) a)
      (ShortComplex.ab_zero_apply ((ShortComplex.kernelSequence g).map
        (abelianSections X.toTopCat U)) a)
    refine ⟨U,𝟙 U,⟨b,?_⟩,hx⟩
    rw [op_id,(kernel g).obj.map_id]
    apply kinj g U
    exact (congrArg (fun m : F ⟶ G => m.hom.app (op U) b) el).trans hb
  have := Sheaf.epi_of_isLocallySurjective l
  have : IsIso l := isIso_of_mono_of_epi _
  exact IsLimit.ofIsoLimit (kernelIsKernel g)
    (Fork.ext (asIso l).symm (by
      change inv l ≫ f = kernel.ι g
      rw [← el, IsIso.inv_hom_id_assoc]))

lemma rho_surj (U : X.Opens) (hu : IsAffineOpen (up i h U)) :
    Function.Surjective (rho i h U) := by
  suffices ∀ (V : Y.Opens) (W : X.Opens) (e : i ⁻¹ᵁ V = W) (_ : IsAffineOpen V),
      Function.Surjective (i.appLE V W e.ge) from this _ _ (pre_up i h U) hu
  rintro V _ rfl hv
  rw [← Scheme.Hom.app_eq_appLE]
  exact i.app_surjective V hv

lemma local_red : Sheaf.IsLocallySurjective (red i h A B) := by
  constructor
  intro U a x hx
  obtain ⟨_, ⟨V,hV,rfl⟩,hyV,hVU : V ≤ up i h U⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (leUp i h U hx : i x ∈ up i h U)
      (up i h U).isOpen
  let W := i ⁻¹ᵁ V
  have hw : up i h W = V := by
    ext y
    change (thickeningHomeomorph i h) ((thickeningHomeomorph i h).symm y) ∈ V ↔ _
    simp
  let j : W ⟶ U := homOfLE (((TopologicalSpace.Opens.map i.base).map
    (homOfLE hVU)).le.trans (pre_up i h U).le)
  let b : Sec B.group W := B.group.obj.map j.op a
  have sur := rho_surj i h W (hw.symm ▸ hV)
  obtain ⟨c,hc⟩ := sur (uv B W b)
  obtain ⟨d,hd⟩ := sur (↑(B.units W b).toMul⁻¹)
  have hc' : IsUnit c := by
    apply isUnit_of_mul_isUnit_left (y := d)
    apply unit_of_one i h W
    rw [map_mul,hc,hd]
    exact (B.units W b).toMul.val_inv
  refine ⟨W,j,⟨fromUnit A _ c hc',?_⟩,hyV⟩
  apply uv_inj B W
  change uv B W (reduction i h A B W (fromUnit A _ c hc')) = uv B W b
  rw [vr,uv_fromUnit,hc]

theorem result : Specs.GeoVolumeTwo.MOD06Units.statement.{u} := by
  intro X Y i _ h A B
  refine ⟨inc i h A,red i h A B,?_,vi i h A,vr i h A B⟩
  apply short _ _ _ _ _ (local_red i h A B)
  · intro U a b e
    change incl i h A U a = incl i h A U b at e
    have eq := congrArg (uv A (up i h U)) e
    rw [vi,vi] at eq
    exact kinj (ringMap i) (up i h U) (add_left_cancel eq)
  · intro U a
    apply uv_inj B U
    change uv B U (reduction i h A B U (incl i h A U a)) = uv B U 0
    rw [vr,vi,map_add,map_one,(rho_zero i h U _).mpr (value_zero i h U a),
      add_zero,uv_zero]
  · intro U a ha
    change reduction i h A B U a = 0 at ha
    have eq := congrArg (uv B U) ha
    rw [vr,uv_zero] at eq
    have hz : i.app (up i h U) (uv A (up i h U) a - 1) = 0 :=
      (rho_zero i h U _).mp (by rw [map_sub,eq,map_one,sub_self])
    obtain ⟨b,hb⟩ := kexists (ringMap i) (up i h U) _ hz
    refine ⟨b,?_⟩
    apply uv_inj A (up i h U)
    change uv A _ (incl i h A U b) = uv A (up i h U) a
    change value i h U b = uv A (up i h U) a - 1 at hb
    rw [vi,hb,add_comm,sub_add_cancel]

end GeoVolumeTwo.MOD06Units
