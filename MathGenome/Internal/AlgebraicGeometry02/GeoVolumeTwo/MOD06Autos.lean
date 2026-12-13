import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD06Autos
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD06Units
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZariskiTorsors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GeoVolumeTwo.Zariski GeoVolumeTwo.LiftGeometry GeoVolumeTwo.MOD06Units
open GeoVolumeTwo.ZariskiTorsors
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open private pullSection_smul pullSection_map from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

universe u
noncomputable section
namespace GeoVolumeTwo.MOD06Autos
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {X Y : Scheme.{u}}

abbrev res (X : Scheme.{u}) (U : X.Opens) :=
  X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op

lemma res_res {U V : X.Opens} (j : V ⟶ U) (r : Γ(X,⊤)) :
    X.presheaf.map j.op (res X U r) = res X V r := by
  unfold res
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

def scalar (M : X.Modules) (r : Γ(X,⊤)) : M ⟶ M :=
  ⟨{ app := fun U => (show ModuleCat.of Γ(X,U.unop) Γ(M,U.unop) ⟶
        ModuleCat.of Γ(X,U.unop) Γ(M,U.unop) from
        ModuleCat.ofHom (res X U.unop r • LinearMap.id))
     naturality := by
       intro U V i
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro x
       change res X V.unop r • M.presheaf.map i.unop.op x =
         M.presheaf.map i.unop.op (res X U.unop r • x)
       rw [M.map_smul i.unop, res_res] }⟩

lemma scalar_app (M : X.Modules) (r : Γ(X,⊤)) (U : X.Opens) (s : Γ(M,U)) :
    (scalar M r).app U s = res X U r • s := rfl

lemma scalar_inj (L : LineBundle X) : Function.Injective (scalar L.val) := by
  intro a b hab
  refine X.IsSheaf.section_ext fun x _ => ?_
  obtain ⟨U,hx,⟨s⟩⟩ := line_frame L x
  refine ⟨U,le_top,hx,(frame_basis s).1 ?_⟩
  exact congrArg (fun f : L.val ⟶ L.val => f.app U s.val) hab

lemma local_scalar {M : X.Modules} (f : M ⟶ M) {U : X.Opens} (s : Frame M U) :
    ∃ r : Γ(X,U), ∀ {V : X.Opens} (j : V ⟶ U) (t : Γ(M,V)),
      f.app V t = X.presheaf.map j.op r • t := by
  obtain ⟨r,hr⟩ := (frame_basis s).2 (f.app U s.val)
  refine ⟨r,?_⟩
  intro V j t
  let b : Frame M V := ⟨_,frame_res j s.property⟩
  have hb : f.app V b.val = X.presheaf.map j.op r • b.val := by
    change f.app V (M.presheaf.map j.op s.val) = _
    rw [show f.app V (M.presheaf.map j.op s.val) = M.presheaf.map j.op (f.app U s.val)
      from ConcreteCategory.congr_hom (f.mapPresheaf.naturality j.op) s.val]
    change r • s.val = _ at hr
    rw [← hr, M.map_smul]
    rfl
  obtain ⟨c,rfl⟩ := (frame_basis b).2 t
  dsimp only
  rw [f.app_smul, hb, smul_comm]

lemma scalar_surj (L : LineBundle X) : Function.Surjective (scalar L.val) := by
  intro f
  choose U hx hs using line_frame L
  let s := fun x => (hs x).some
  choose r hr using fun x => local_scalar f (s x)
  have cov : (⊤ : X.Opens) ≤ iSup U := fun x _ => (le_iSup U x) (hx x)
  have compat : TopCat.Presheaf.IsCompatible X.presheaf U r := by
    intro x y
    let j : U x ⊓ U y ⟶ U x := homOfLE inf_le_left
    let k : U x ⊓ U y ⟶ U y := homOfLE inf_le_right
    let b : Frame L.val (U x ⊓ U y) := ⟨_,frame_res j (s x).property⟩
    exact (frame_basis b).1 ((hr x j b.val).symm.trans (hr y k b.val))
  obtain ⟨a,ha,_⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) cov r compat
  refine ⟨a,Scheme.Modules.hom_ext _ _ fun V => ?_⟩
  ext t
  rw [scalar_app]
  refine L.val.isSheaf.section_ext fun x hv => ?_
  let j : V ⊓ U x ⟶ V := homOfLE inf_le_left
  let k : V ⊓ U x ⟶ U x := homOfLE inf_le_right
  refine ⟨V ⊓ U x,inf_le_left,⟨hv,hx x⟩,?_⟩
  have e : res X (U x) a = r x := ha x
  have n : f.app _ (L.val.presheaf.map j.op t) = L.val.presheaf.map j.op (f.app V t) :=
    ConcreteCategory.congr_hom (f.mapPresheaf.naturality j.op) t
  rw [L.val.map_smul j, ← n, hr x k, ← e, res_res, res_res]

lemma scalar_one (M : X.Modules) : scalar M 1 = 𝟙 _ := by
  apply Scheme.Modules.hom_ext
  intro U
  ext t
  rw [scalar_app, map_one, one_smul]
  rfl

lemma scalar_mul (M : X.Modules) (a b : Γ(X,⊤)) :
    scalar M b ≫ scalar M a = scalar M (a*b) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext t
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, scalar_app, scalar_app,
    scalar_app, map_mul, mul_smul]

lemma scalar_pull (i : X ⟶ Y) (M : Y.Modules) (r : Γ(Y,⊤)) :
    (modulePullback i).map (scalar M r) =
      scalar ((modulePullback i).obj M) (i.app ⊤ r) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).injective
  apply Scheme.Modules.hom_ext
  intro V
  ext s
  change ((Scheme.Modules.pullback i).map (scalar M r)).app (i ⁻¹ᵁ V)
    (pullSection i (M := M) s) =
    (scalar ((modulePullback i).obj M) (i.app ⊤ r)).app _ (pullSection i (M := M) s)
  have hn : i.app V (res Y V r) = res X (i ⁻¹ᵁ V) (i.app ⊤ r) :=
    ConcreteCategory.congr_hom (i.naturality (homOfLE (show V ≤ ⊤ from le_top)).op) r
  rw [pullSection_map, scalar_app, pullSection_smul, scalar_app, hn]

variable {i : X ⟶ Y} [IsClosedImmersion i] {h : i.ker ^ 2 = ⊥}
    {L : LineBundle X} (A : MarkedLineLift i h L)

lemma marked_iff (r : Γ(Y,⊤)) :
    (modulePullback i).map (scalar A.line.val r) ≫ A.marking.hom = A.marking.hom ↔
      i.app ⊤ r = 1 := by
  rw [scalar_pull]
  have e (a : Γ(X,⊤)) : scalar ((modulePullback i).obj A.line.val) a ≫ A.marking.hom =
      A.marking.hom ≫ scalar L.val a := by
    apply Scheme.Modules.hom_ext
    intro U
    ext t
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, scalar_app, scalar_app,
      A.marking.hom.app_smul]
  rw [e]
  constructor
  · intro he
    apply scalar_inj L
    rw [scalar_one]
    exact (cancel_epi A.marking.hom).mp (by rw [he, Category.comp_id])
  · intro he
    rw [he, scalar_one, Category.comp_id]

variable (i h)
abbrev J := Multiplicative (Sec (thickeningIdeal i h) ⊤)
def factor (a : J i h) : Γ(Y,up i h ⊤) := 1 + value i h ⊤ a.toAdd

lemma factor_mul (a b : J i h) :
    factor i h (a*b) = factor i h a * factor i h b := by
  have e : value i h ⊤ (a.toAdd+b.toAdd) = value i h ⊤ a.toAdd + value i h ⊤ b.toAdd :=
    map_add ((kernel.ι (ringMap i)).hom.app (op (up i h ⊤))).hom _ _
  unfold factor
  rw [show (a*b).toAdd = a.toAdd + b.toAdd from rfl, e, add_mul, one_mul, mul_add, mul_one,
    mul_zero_of_ker i h _ _ _ (value_zero i h ⊤ a.toAdd) (value_zero i h ⊤ b.toAdd),
    add_zero, add_assoc, add_comm (value i h ⊤ b.toAdd)]

lemma factor_one : factor i h 1 = 1 := by
  have e : value i h ⊤ 0 = 0 := map_zero ((kernel.ι (ringMap i)).hom.app (op (up i h ⊤))).hom
  unfold factor
  rw [show (1 : J i h).toAdd = 0 from rfl,e,add_zero]

variable {i h}
def act (a : J i h) : CategoryTheory.Aut A := by
  let e : A.line.val ≅ A.line.val :=
    { hom := scalar A.line.val (factor i h a)
      inv := scalar A.line.val (factor i h a⁻¹)
      hom_inv_id := by rw [scalar_mul, ← factor_mul, inv_mul_cancel, factor_one, scalar_one]
      inv_hom_id := by rw [scalar_mul, ← factor_mul, mul_inv_cancel, factor_one, scalar_one] }
  refine .of (asIso (show A ⟶ A from ⟨e, (marked_iff A _).mpr ?_⟩))
  unfold factor
  rw [map_add, map_one, show i.app ⊤ (value i h ⊤ a.toAdd) = 0 from value_zero i h ⊤ a.toAdd,add_zero]

lemma act_ext {a b : CategoryTheory.Aut A}
    (he : a.asIso.hom.val.hom = b.asIso.hom.val.hom) : a = b :=
  CategoryTheory.Aut.ext (Iso.ext (Subtype.ext (Iso.ext he)))

lemma act_hom (a : J i h) : (act A a).asIso.hom.val.hom =
    scalar A.line.val (factor i h a) := rfl

lemma act_bijective : Function.Bijective (act A) := by
  constructor
  · intro a b he
    have eq := congrArg (fun c : CategoryTheory.Aut A => c.asIso.hom.val.hom) he
    rw [act_hom, act_hom] at eq
    have ee := scalar_inj A.line eq
    unfold factor at ee
    exact congrArg Multiplicative.ofAdd (kinj (ringMap i) (up i h ⊤) (add_left_cancel ee))
  · intro c
    obtain ⟨r,hr⟩ := scalar_surj A.line c.asIso.hom.val.hom
    have he : i.app ⊤ r = 1 := (marked_iff A r).mp (by rw [hr]; exact c.asIso.hom.property)
    obtain ⟨a,ha⟩ := kexists (ringMap i) ⊤ (show Γ(Y,⊤) from r-1) (by
      change i.app ⊤ (r-1) = 0
      rw [map_sub, he, map_one, sub_self])
    refine ⟨Multiplicative.ofAdd a,act_ext A ?_⟩
    rw [act_hom, ← hr]
    apply congrArg
    have e : value i h ⊤ a = (show Γ(Y,⊤) from r-1) := ha
    change 1 + value i h ⊤ a = r
    rw [e,add_comm,sub_add_cancel]

def classification : J i h ≃* CategoryTheory.Aut A where
  toEquiv := Equiv.ofBijective _ (act_bijective A)
  map_mul' a b := by
    apply act_ext A
    change scalar A.line.val (factor i h (a*b)) =
      scalar A.line.val (factor i h b) ≫ scalar A.line.val (factor i h a)
    rw [scalar_mul,factor_mul]

theorem result : Specs.GeoVolumeTwo.MOD06Autos.statement.{u} := by
  intro X Y i _ h
  refine ⟨fun L A => classification A, ?_⟩
  intro L A a U s
  change (scalar A.line.val (factor i h a)).app (up i h U) s = _
  rw [scalar_app, factor, map_add, map_one]
  have hn := ConcreteCategory.congr_hom ((kernel.ι (ringMap i)).hom.naturality
    (homOfLE (show up i h U ≤ up i h ⊤ from le_top)).op) a.toAdd
  exact congrArg (fun b : Γ(Y,up i h U) => (1 + b) • s) hn.symm

end GeoVolumeTwo.MOD06Autos
