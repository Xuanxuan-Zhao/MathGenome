import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FineAcyclic
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.LongExact

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf
universe u
namespace FourVolumes.AN05.Fine
open Godement
variable {X : TopCat.{u}} {R : Rings X}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section
variable {D : Type (u+1)} [Category.{u} D] {FC : D → D → Type*} {CC : D → Type u}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{u} D FC]
  [HasLimits D] [HasColimits D] [PreservesFilteredColimits (forget D)]
  [PreservesLimits (forget D)] [(forget D).ReflectsIsomorphisms]

lemma realize (F : X.Sheaf D) (U : Opens X) (g : ∀ x : U, ToType (stalk F.obj x.val))
    (h : ∀ x : U, ∃ V : Opens X, x.val ∈ V ∧ ∃ i : V ⟶ U,
      ∃ s : ToType (F.obj.obj (op V)), ∀ y : V, germ F.obj V y.val y.property s = g (i y)) :
    ∃ s : ToType (F.obj.obj (op U)), ∀ y : U, germ F.obj U y.val y.property s = g y := by
  choose V m i s hs using h
  have hc : U ≤ iSup V := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,m ⟨x,hx⟩⟩
  have he : IsCompatible F.obj V s := by
    intro a b
    apply section_ext F
    intro y hy
    rw [germ_res_apply, germ_res_apply]
    exact (hs a ⟨y,hy.1⟩).trans (hs b ⟨y,hy.2⟩).symm
  obtain ⟨t,ht,_⟩ := F.existsUnique_gluing' V U i hc s he
  refine ⟨t, fun y => ?_⟩
  rw [← germ_res_apply F.obj (i y) y.val (m y), ht]
  exact hs y ⟨y.val,m y⟩
end

abbrev rg (R : Rings X) (x : X) := (germ R.obj ⊤ x trivial).hom
def Bumps (R : Rings X) : Prop :=
  ∀ (x : X) (U : Opens X), x ∈ U → ∃ a : Scalars R ⊤, rg R x a = 1 ∧
    ∀ y : X, y ∉ U → rg R y a = 0

lemma extendScalar (h : Bumps R) (U : Opens X) (r : Scalars R U) (x : X) (hx : x ∈ U) :
    ∃ a : Scalars R ⊤, rg R x a = germ R.obj U x hx r := by
  classical
  obtain ⟨b,hb,hz⟩ := h x U hx
  let g : ∀ y : (⊤ : Opens X), ↥(stalk R.obj y.val) :=
    fun y => if hy : y.val ∈ U then rg R y.val b * germ R.obj U y.val hy r else 0
  have hg (y : (⊤ : Opens X)) : ∃ V : Opens X, y.val ∈ V ∧ ∃ i : V ⟶ ⊤,
      ∃ s : Scalars R V, ∀ z : V, germ R.obj V z.val z.property s = g (i z) := by
    by_cases hy : y.val ∈ U
    · refine ⟨U,hy,homOfLE le_top,res R U b * r,fun z => ?_⟩
      change (germ R.obj U z.val z.property).hom _ =
        if h : z.val ∈ U then rg R z.val b * germ R.obj U z.val h r else 0
      rw [dite_eq_left z.property, map_mul]
      exact congrArg (· * _) (germ_res_apply R.obj (homOfLE le_top) z.val z.property b)
    · have eq : germ R.obj ⊤ y.val trivial b = germ R.obj ⊤ y.val trivial 0 :=
        (hz y.val hy).trans (map_zero (rg R y.val)).symm
      obtain ⟨V,hv,i,j,he⟩ := germ_eq R.obj y.val (show y.val ∈ (⊤ : Opens X) from trivial) (show y.val ∈ (⊤ : Opens X) from trivial) b 0 eq
      refine ⟨V,hv,i,0,fun z => ?_⟩
      have hb' : rg R z.val b = 0 :=
        (germ_ext R.obj V z.property i j he).trans (map_zero (rg R z.val))
      change (germ R.obj V z.val z.property).hom 0 =
        if h : z.val ∈ U then rg R z.val b * germ R.obj U z.val h r else 0
      simp [hb']
  obtain ⟨a,ha⟩ := realize R ⊤ g hg
  exact ⟨a, (ha ⟨x,trivial⟩).trans (by simp [g,hx,hb])⟩

variable {B D : AbSheaf X}
abbrev Sec (B : AbSheaf X) (U : Opens X) := B.obj.obj (op U)
abbrev st (B : AbSheaf X) (x : X) := stalk B.obj x
abbrev gm (B : AbSheaf X) (U : Opens X) (x : X) (hx : x ∈ U) := (germ B.obj U x hx).hom
abbrev atG (f : B ⟶ D) (x : X) := ((atPoint x).map f).hom
lemma atG_gm (f : B ⟶ D) (U : Opens X) (x : X) (hx : x ∈ U) (s : Sec B U) :
    atG f x (gm B U x hx s) = gm D U x hx (f.hom.app (op U) s) :=
  stalkFunctor_map_germ_apply U x hx f.hom s

abbrev Rep (R : Rings X) (B : AbSheaf X) := Scalars R ⊤ →+* CategoryTheory.End B
abbrev opAt (p : Rep R B) (x : X) := inducedAction (atPoint x) p
def Local (p : Rep R B) : Prop :=
  ∀ (x : X) (a b : Scalars R ⊤), rg R x a = rg R x b → opAt p x a = opAt p x b

lemma op_gm (p : Rep R B) (a : Scalars R ⊤) (U : Opens X) (x : X) (hx : x ∈ U)
    (s : Sec B U) :
    opAt p x a (gm B U x hx s) = gm B U x hx ((p a).asHom.hom.app (op U) s) :=
  atG_gm _ _ _ _ _

def push (p : Rep R B) (T : AbSheaf X ⥤ AbSheaf X) [T.Additive] : Rep R (T.obj B) :=
  { toFun := fun a => CategoryTheory.End.of (T.map (p a).asHom)
    map_zero' := by rw [map_zero]; apply CategoryTheory.End.ext; exact T.map_zero B B
    map_one' := by rw [map_one]; apply CategoryTheory.End.ext; exact T.map_id B
    map_add' := by intro a b; rw [map_add]; apply CategoryTheory.End.ext; exact T.map_add (f := (p a).asHom) (g := (p b).asHom)
    map_mul' := by intro a b; rw [map_mul]; apply CategoryTheory.End.ext; exact T.map_comp (p b).asHom (p a).asHom }

def Equivariance (p : Rep R B) (q : Rep R D) (f : B ⟶ D) : Prop :=
  ∀ a, (p a).asHom ≫ f = f ≫ (q a).asHom

lemma equivAt {p : Rep R B} {q : Rep R D} {f : B ⟶ D} (hf : Equivariance p q f)
    (x : X) (a : Scalars R ⊤) (t : st B x) :
    atG f x (opAt p x a t) = opAt q x a (atG f x t) := by
  have e := congrArg (atPoint x).map (hf a)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) t

lemma Local.families {p : Rep R B} (hp : Local p) : Local (push p (C X)) := by
  intro x a b hab
  obtain ⟨V,hx,i,j,he⟩ := germ_eq R.obj x (show x ∈ (⊤ : Opens X) from trivial)
    (show x ∈ (⊤ : Opens X) from trivial) a b hab
  apply AddMonoidHom.ext
  intro t
  obtain ⟨U,hu,s,rfl⟩ := exists_germ_eq (Godement.families B) t
  refine (op_gm (push p (C X)) a U x hu s).trans (Eq.trans ?_ (op_gm (push p (C X)) b U x hu s).symm)
  apply germ_ext (Godement.families B) (V ⊓ U) ⟨hx,hu⟩ (homOfLE inf_le_right) (homOfLE inf_le_right)
  funext y
  exact DFunLike.congr_fun (hp y.val a b (germ_ext R.obj V y.property.1 i j he)) (s ⟨y.val,y.property.2⟩)

lemma Local.desc {p : Rep R B} {q : Rep R D} {f : B ⟶ D} (hp : Local p)
    (hf : Equivariance p q f) [Epi f] : Local q := by
  intro x a b hab
  apply AddMonoidHom.ext
  intro t
  obtain ⟨s,rfl⟩ := (locally_surjective_iff_surjective_on_stalks f.hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi f).mpr inferInstance) x t
  change opAt q x a (atG f x s) = opAt q x b (atG f x s)
  rw [← equivAt hf, ← equivAt hf, hp x a b hab]

def original (F : Modules R) : Rep R (underlying F) where
  toFun a := CategoryTheory.End.of ⟨{
    app := fun U => AddCommGrpCat.ofHom
      (Module.toAddMonoidEnd (Scalars R U.unop) (Sections F U.unop) (res R U.unop a))
    naturality := by
      intro U V i
      apply AddCommGrpCat.ext
      intro (s : Sections F U.unop)
      symm
      change F.val.map i (res R U.unop a • s) = res R V.unop a • F.val.map i s
      rw [F.val.map_smul]
      congr 1
      exact (ConcreteCategory.comp_apply (R.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op) (R.obj.map i) a).symm.trans
        (by rw [← R.obj.map_comp]; rfl) }⟩
  map_one' := by
    apply CategoryTheory.End.ext; apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro (s : Sections F U.unop)
    change res R U.unop 1 • s = s
    rw [map_one,one_smul]
  map_mul' a b := by
    apply CategoryTheory.End.ext; apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro (s : Sections F U.unop)
    change res R U.unop (a*b) • s = res R U.unop a • res R U.unop b • s
    rw [map_mul,mul_smul]
  map_zero' := by
    apply CategoryTheory.End.ext; apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro (s : Sections F U.unop)
    change res R U.unop 0 • s = 0
    rw [map_zero,zero_smul]
  map_add' a b := by
    apply CategoryTheory.End.ext; apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro (s : Sections F U.unop)
    change res R U.unop (a+b) • s = res R U.unop a • s + res R U.unop b • s
    rw [map_add,add_smul]

abbrev gr (R : Rings X) (U : Opens X) (x : X) (hx : x ∈ U) := (germ R.obj U x hx).hom
lemma rg_res (U : Opens X) (x : X) (hx : x ∈ U) (a : Scalars R ⊤) :
    gr R U x hx (res R U a) = rg R x a :=
  germ_res_apply R.obj (homOfLE le_top) x hx a

lemma orig_gm (F : Modules R) (a : Scalars R ⊤) (U : Opens X) (x : X) (hx : x ∈ U)
    (s : Sections F U) (r : Scalars R U) (ha : rg R x a = gr R U x hx r) :
    opAt (original F) x a (gm (underlying F) U x hx s) = gm (underlying F) U x hx (r • s) := by
  refine (op_gm (original F) a U x hx s).trans ?_
  obtain ⟨V,hv,i,j,he⟩ := germ_eq R.obj x hx hx (res R U a) r ((rg_res U x hx a).trans ha)
  obtain rfl : i = j := Subsingleton.elim _ _
  apply germ_ext (underlying F).obj V hv i i
  change F.val.map i.op (res R U a • s) = F.val.map i.op (r • s)
  rw [F.val.map_smul,F.val.map_smul,he]

lemma origLocal (F : Modules R) : Local (original F) := by
  intro x a b hab
  apply AddMonoidHom.ext
  intro t
  obtain ⟨U,hx,s,rfl⟩ := exists_germ_eq (underlying F).obj t
  exact (orig_gm F a U x hx s (res R U b) (hab.trans (rg_res U x hx b).symm)).trans
    (op_gm (original F) b U x hx s).symm

variable (h : Bumps R) {p : Rep R B} (hp : Local p)
include h hp in
lemma actExists (U : Opens X) (r : Scalars R U) (s : Sec B U) :
    ∃ t : Sec B U, ∀ (x : X) (hx : x ∈ U) (a : Scalars R ⊤), rg R x a = gr R U x hx r →
       gm B U x hx t = opAt p x a (gm B U x hx s) := by
  choose a ha using fun x : U => extendScalar h U r x.val x.property
  let g := fun x : U => opAt p x.val (a x) (gm B U x.val x.property s)
  have hg (x : U) : ∃ V : Opens X, x.val ∈ V ∧ ∃ i : V ⟶ U,
      ∃ t : Sec B V, ∀ y : V, germ B.obj V y.val y.property t = g (i y) := by
    obtain ⟨V,hv,j,i,he⟩ := germ_eq R.obj x.val (show x.val ∈ (⊤ : Opens X) from trivial)
      x.property (a x) r (ha x)
    refine ⟨V,hv,i,B.obj.map i.op ((p (a x)).asHom.hom.app (op U) s), fun y => ?_⟩
    rw [germ_res_apply]
    refine (op_gm p (a x) U y.val (i.le y.property) s).symm.trans ?_
    exact DFunLike.congr_fun (hp y.val (a x) (a (i y))
      ((germ_ext R.obj V y.property j i he).trans (ha (i y)).symm)) _
  obtain ⟨t,ht⟩ := realize B U g hg
  exact ⟨t,fun x hx b hb => (ht ⟨x,hx⟩).trans
    (DFunLike.congr_fun (hp x _ _ ((ha ⟨x,hx⟩).trans hb.symm)) _)⟩

lemma extG (U : Opens X) {s t : Sec B U}
    (he : ∀ x hx, gm B U x hx s = gm B U x hx t) : s = t :=
  section_ext B U s t he

def mulSec (h : Bumps R) (hp : Local p) (U : Opens X) (r : Scalars R U) (s : Sec B U) :=
  (actExists h hp U r s).choose

lemma gm_mul (h : Bumps R) (hp : Local p) (U : Opens X) (r : Scalars R U)
    (s : Sec B U) (x : X) (hx : x ∈ U) {a : Scalars R ⊤} (ha : rg R x a = gr R U x hx r) :
    gm B U x hx (mulSec h hp U r s) = opAt p x a (gm B U x hx s) :=
  (actExists h hp U r s).choose_spec x hx a ha

def action (h : Bumps R) (hp : Local p) : Action R B where
  act U := {
    toFun := fun r => {
      toFun := mulSec h hp U r
      map_zero' := by
        apply extG (B := B) U
        intro x hx
        obtain ⟨a,ha⟩ := extendScalar h U r x hx
        rw [gm_mul h hp U r _ x hx ha, map_zero, map_zero]
      map_add' := by
        intro s t
        apply extG (B := B) U
        intro x hx
        obtain ⟨a,ha⟩ := extendScalar h U r x hx
        rw [map_add, gm_mul h hp U r _ x hx ha, gm_mul h hp U r _ x hx ha,
          gm_mul h hp U r _ x hx ha, map_add, map_add] }
    map_one' := by
      apply AddMonoidHom.ext
      intro s
      change mulSec h hp U 1 s = s
      apply extG (B := B) U
      intro x hx
      rw [gm_mul h hp U 1 s x hx (a := 1) (by simp), map_one]
      rfl
    map_zero' := by
      apply AddMonoidHom.ext
      intro s
      change mulSec h hp U 0 s = 0
      apply extG (B := B) U
      intro x hx
      rw [gm_mul h hp U 0 s x hx (a := 0) (by simp), map_zero, map_zero]
      rfl
    map_mul' := by
      intro r t
      apply AddMonoidHom.ext
      intro s
      change mulSec h hp U (r*t) s = mulSec h hp U r (mulSec h hp U t s)
      apply extG (B := B) U
      intro x hx
      obtain ⟨a,ha⟩ := extendScalar h U r x hx
      obtain ⟨b,hb⟩ := extendScalar h U t x hx
      rw [gm_mul h hp U r _ x hx ha, gm_mul h hp U t _ x hx hb,
        gm_mul h hp U (r*t) _ x hx (a := a*b) (by rw [map_mul,map_mul,ha,hb]),map_mul]
      rfl
    map_add' := by
      intro r t
      apply AddMonoidHom.ext
      intro s
      change mulSec h hp U (r+t) s = mulSec h hp U r s + mulSec h hp U t s
      apply extG (B := B) U
      intro x hx
      obtain ⟨a,ha⟩ := extendScalar h U r x hx
      obtain ⟨b,hb⟩ := extendScalar h U t x hx
      rw [map_add, gm_mul h hp U r _ x hx ha, gm_mul h hp U t _ x hx hb,
        gm_mul h hp U (r+t) _ x hx (a := a+b) (by rw [map_add,map_add,ha,hb]),map_add]
      rfl }
  natural {V U} i r s := by
    apply extG (B := B) V
    intro x hx
    obtain ⟨a,ha⟩ := extendScalar h U r x (i.le hx)
    refine (germ_res_apply B.obj i x hx _).trans ((gm_mul h hp U r s x (i.le hx) ha).trans ?_)
    refine Eq.trans ?_ (gm_mul h hp V _ _ x hx (a := a)
      (ha.trans (germ_res_apply R.obj i x hx r).symm)).symm
    exact congrArg (opAt p x a) (germ_res_apply B.obj i x hx s).symm

lemma linearAction (h : Bumps R) (hp : Local p) {q : Rep R D} (hq : Local q)
    {f : B ⟶ D} (hf : Equivariance p q f) : Linear (action h hp) (action h hq) f := by
  intro U r s
  apply extG (B := D) U
  intro x hx
  obtain ⟨a,ha⟩ := extendScalar h U r x hx
  refine (atG_gm f U x hx _).symm.trans ?_
  change atG f x (gm B U x hx (mulSec h hp U r s)) =
    gm D U x hx (mulSec h hq U r _)
  rw [gm_mul h hp U r _ x hx ha, gm_mul h hq U r _ x hx ha, equivAt hf, atG_gm]

lemma stageLocal (hp : Local p) (n : ℕ) : Local (push p (stage (germs X) n)) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    let e := germs X
    let A := (stage e n).obj B
    exact ih.families.desc (f := cokernel.π (e.app A))
      (fun a => (projection e).naturality ((stage e n).map (p a).asHom))

lemma compatible (h : Bumps R) (F : Modules R) : Compatible F := by
  let l := stageLocal (origLocal F)
  refine ⟨fun n => action h (l n),fun n => action h (l n).families,?_,?_⟩
  · intro U r s
    apply extG (B := underlying F) U
    intro x hx
    obtain ⟨a,ha⟩ := extendScalar h U r x hx
    exact (gm_mul h (origLocal F) U r s x hx ha).trans (orig_gm F a U x hx s r ha)
  · intro n
    let e := germs X
    let m := fun a => (stage e n).map ((original F) a).asHom
    exact ⟨linearAction h (l n) (l n).families (fun a => e.naturality (m a)),
      linearAction h (l n).families (l (n+1)) (fun a => (projection e).naturality (m a))⟩

abbrev gg (B : AbSheaf X) (x : X) := gm B ⊤ x trivial

lemma supportedLift {q : Rep R D} {f : B ⟶ D} (hp : Local p) (hq : Local q)
    (hf : Equivariance p q f) (t : Sec D ⊤) (V : Opens X)
    (s : Sec B V) (hs : f.hom.app (op V) s = D.obj.map (homOfLE le_top).op t)
    (a : Scalars R ⊤) (ha : ∀ x : X, x ∉ V → ∃ W : Opens X, x ∈ W ∧ res R W a = 0) :
    ∃ b : Sec B ⊤, ∀ x : X, atG f x (gg B x b) = opAt q x a (gg D x t) ∧
      (rg R x a = 0 → gg B x b = 0) := by
  classical
  let g : ∀ x : (⊤ : Opens X), ↥(st B x.val) := fun x =>
    if hx : x.val ∈ V then opAt p x.val a (gm B V x.val hx s) else 0
  have hz (x : X) (he : rg R x a = 0) : opAt p x a = 0 :=
    (hp x a 0 (he.trans (map_zero _).symm)).trans (map_zero _)
  have hg (x : (⊤ : Opens X)) : ∃ W : Opens X, x.val ∈ W ∧ ∃ i : W ⟶ ⊤,
      ∃ b : Sec B W, ∀ y : W, germ B.obj W y.val y.property b = g (i y) := by
    by_cases hx : x.val ∈ V
    · refine ⟨V,hx,homOfLE le_top,(p a).asHom.hom.app (op V) s,fun y => ?_⟩
      exact (op_gm p a V y.val y.property s).symm.trans
        (by change _ = if hy : y.val ∈ V then opAt p y.val a (gm B V y.val hy s) else 0; rw [dite_eq_left y.property])
    · obtain ⟨W,hw,he⟩ := ha x.val hx
      refine ⟨W,hw,homOfLE le_top,0,fun y => ?_⟩
      have e := hz y.val ((rg_res W y.val y.property a).symm.trans (by rw [he,map_zero]))
      refine (map_zero (gm B W y.val y.property)).trans ?_
      change (0 : st B y.val) = if hy : y.val ∈ V then opAt p y.val a (gm B V y.val hy s) else 0
      rw [e]; split <;> rfl
  obtain ⟨b,hb⟩ := realize B ⊤ g hg
  refine ⟨b,fun x => ?_⟩
  have e : gg B x b = g ⟨x,trivial⟩ := hb ⟨x,trivial⟩
  rw [e]
  by_cases hx : x ∈ V
  · simp only [g,dite_eq_left hx]
    constructor
    · rw [equivAt hf,atG_gm,hs]
      exact congrArg (opAt q x a) (germ_res_apply D.obj (homOfLE le_top) x hx t)
    · intro he
      rw [hz x he]
      rfl
  · obtain ⟨W,hw,he⟩ := ha x hx
    have ez := (rg_res W x hw a).symm.trans (by rw [he,map_zero])
    have eq := (hq x a 0 (ez.trans (map_zero _).symm)).trans (map_zero _)
    rw [eq]; simp only [g,dite_eq_right hx,map_zero]; exact ⟨rfl,fun _ => trivial⟩

lemma lift {q : Rep R D} {f : B ⟶ D} (part : Partitions R) (hp : Local p) (hq : Local q)
    (hf : Equivariance p q f) (epi : IsLocallySurjective f.hom) :
    Function.Surjective (f.hom.app (op ⊤)) := by
  intro t
  cases isEmpty_or_nonempty X with
  | inl he => exact ⟨0,section_ext D ⊤ _ _ (fun x => isEmptyElim x)⟩
  | inr hn =>
    choose U i hs hu using fun x : X => (isLocallySurjective_iff f.hom).mp epi ⊤ t x trivial
    obtain ⟨a,ha,hsum⟩ := part U hu
    have step (n : ℕ) : ∃ b : Sec B ⊤, ∀ x : X,
        atG f x (gg B x b) = opAt q x (a n) (gg D x t) ∧
        (rg R x (a n) = 0 → gg B x b = 0) := by
      obtain ⟨V,hv,hz⟩ := ha n
      have hsub : ∃ x, V ≤ U x := hv.elim (fun e => ⟨hn.some,e ▸ bot_le⟩) id
      obtain ⟨x,hx⟩ := hsub
      obtain ⟨s,he⟩ := hs x
      exact supportedLift hp hq hf t (U x) s he (a n) (fun y hy => hz y (mt (@hx y) hy))
    choose b hb using step
    let g := fun x : (⊤ : Opens X) => ∑ᶠ n, gg B x.val (b n)
    have fin (W : Opens X) (N : ℕ) (hz : ∀ i ≥ N, res R W (a i) = 0)
        (y : X) (hy : y ∈ W) : g ⟨y,trivial⟩ = ∑ n ∈ Finset.range N, gg B y (b n) := by
      apply finsum_eq_sum_of_support_subset
      intro n hn
      exact Finset.mem_range.mpr (lt_of_not_ge fun hge => hn ((hb n y).2
        ((rg_res W y hy _).symm.trans (by rw [hz n hge,map_zero]))))
    have hg (x : (⊤ : Opens X)) : ∃ W : Opens X, x.val ∈ W ∧ ∃ i : W ⟶ ⊤,
        ∃ s : Sec B W, ∀ y : W, germ B.obj W y.val y.property s = g (i y) := by
      obtain ⟨W,hw,N,hz,_⟩ := hsum x.val
      refine ⟨W,hw,homOfLE le_top,B.obj.map (homOfLE le_top).op (∑ n ∈ Finset.range N,b n),fun y => ?_⟩
      refine (germ_res_apply B.obj (homOfLE le_top) y.val y.property _).trans ?_
      exact (map_sum (gg B y.val) b _).trans (fin W N hz y.val y.property).symm
    obtain ⟨s,hs'⟩ := realize B ⊤ g hg
    refine ⟨s,extG (B := D) ⊤ fun x _ => ?_⟩
    obtain ⟨W,hw,N,hz,he⟩ := hsum x
    have one : rg R x (∑ n ∈ Finset.range N,a n) = rg R x 1 := by
      rw [← rg_res W x hw,← rg_res W x hw 1,map_sum,he,map_one,map_one,map_one]
    refine (atG_gm f ⊤ x trivial s).symm.trans ?_
    change atG f x (gg B x s) = gg D x t
    have e : gg B x s = _ := (hs' ⟨x,trivial⟩).trans (fin W N hz x hw)
    rw [e,map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun n _ => (hb n x).1) ?_
    let ev : AddMonoid.End (st D x) →+ st D x := ⟨⟨fun m => m (gg D x t),rfl⟩, fun _ _ => rfl⟩
    refine (map_sum (ev.comp (opAt q x).toAddMonoidHom) a (Finset.range N)).symm.trans ?_
    change opAt q x (∑ n ∈ Finset.range N,a n) (gg D x t) = _
    rw [hq x _ _ one,map_one]
    rfl

open private preExact from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.LongExact

lemma vanishes (part : Partitions R) (hp : Local p) (n : ℕ) :
    IsZero ((H X (n+1)).obj B) := by
  let e := germs X
  let T := (stage e n).obj B
  let A := (stage e (n+1)).obj B
  let π : (C X).obj T ⟶ A := cokernel.π (e.app T)
  let G := globalSections X
  have epi : Epi (G.map π) := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    exact lift (f := π) part (stageLocal hp n).families (stageLocal hp (n+1))
      (fun a => (projection e).naturality ((stage e n).map (p a).asHom))
      ((TopCat.Sheaf.isLocallySurjective_iff_epi π).mpr (by unfold π; infer_instance))
  obtain ⟨hm,⟨w,hex⟩,_⟩ := augmented A
  have hh := hex.map_of_mono_of_preservesKernel G hm (by infer_instance)
  let K := (cochains X).obj B
  apply (HomologicalComplex.exactAt_iff_isZero_homology K (n+1)).mp
  apply (K.exactAt_iff' n (n+1) (n+2) (by simp) (by simp)).mpr
  suffices ∀ v : G.map (((complex X).obj B).d n (n+1)) ≫
      G.map (((complex X).obj B).d (n+1) (n+2)) = 0, (ShortComplex.mk _ _ v).Exact from
    this (K.d_comp_d _ _ _)
  rw [complex_d B n, complex_d B (n+1)]
  change ∀ v : G.map (π ≫ e.app A) ≫ G.map ((differential e 0).app A) = 0,
    (ShortComplex.mk _ _ v).Exact
  rw [Functor.map_comp,← complex_d A 0]
  intro v
  exact preExact (G.map π) _ _ _ hh v

lemma result (h : Bumps R) (part : Partitions R) : Result R := by
  refine ⟨part,?_,fun F => ⟨compatible h F,vanishes part (origLocal F)⟩⟩
  intro F G f he
  let g := (SheafOfModules.toSheaf R).map f
  apply lift (f := g) part (origLocal F) (origLocal G) _
    ((locally_surjective_iff_surjective_on_stalks g.hom).mpr he)
  intro a
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro (s : Sections F U.unop)
  exact map_smul (f.val.app U).hom (res R U.unop a) s

open scoped ContDiff NNReal ENNReal Topology
set_option maxHeartbeats 800000

section Series
variable {n : ℕ}
def deg (a : MultiIndex n) := ∑ j, a j
abbrev Fiber (n k : ℕ) := (deg (n := n)) ⁻¹' ({k} : Set ℕ)
instance fiberFinite (k : ℕ) : Finite (Fiber n k) := by
  have bound (a : Fiber n k) (j : Fin n) : a.val j ≤ k :=
    (Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq a.property
  exact Finite.of_injective (fun (a : Fiber n k) (j : Fin n) => (⟨a.val j,Nat.lt_succ_of_le (bound a j)⟩ : Fin (k+1)))
    (fun _ _ h => Subtype.ext (funext fun j => congrArg Fin.val (congrFun h j))) 

lemma monomial (k : ℕ) (a : Fiber n k) :
    ∃ L : (Cn n) [×k]→L[ℂ] ℂ, ‖L‖ ≤ 1 ∧ ∀ y, L (fun _ => y) = multiPow y a.val := by
  let I := Σ j, Fin (a.val j)
  let e : Fin k ≃ I := (Fintype.equivFinOfCardEq (α := I) (n := k)
    (by simpa [I,Fintype.card_sigma] using (show (∑ j, a.val j) = k from a.property))).symm
  let L : (Cn n) [×k]→L[ℂ] ℂ := (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap
    (fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) (e i).1)
  refine ⟨L,ContinuousMultilinearMap.opNorm_le_bound zero_le_one ?_,?_⟩
  · intro m
    change ‖∏ i, m i (e i).1‖ ≤ _
    rw [norm_prod,one_mul]
    gcongr with i
    exact norm_le_pi_norm _ _
  · intro y
    change (∏ i, y (e i).1) = _
    rw [Fintype.prod_equiv e _ (fun i : I => y i.1) (fun _ => rfl),Fintype.prod_sigma]
    simp [multiPow]

lemma seriesSmooth {f : Cn n → ℂ} {c : MultiIndex n → ℂ} {z : Cn n} {r : Polyradius n}
    (h : HasPolydiscSeries f c z r) : ContDiffAt ℝ ∞ f z := by
  classical
  obtain ⟨d,hd,hr⟩ : ∃ d : ℝ, 0 < d ∧ ∀ j, d < r.val j := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl hi => exact ⟨1,one_pos,fun j => isEmptyElim j⟩
    | inr hi =>
      obtain ⟨i,_,hm⟩ := Finset.univ.exists_min_image r.val Finset.univ_nonempty
      exact ⟨_,half_pos (r.property i),fun j => (half_lt_self (r.property i)).trans_le
        (hm j (Finset.mem_univ j))⟩
  let D : ℝ≥0 := ⟨d,hd.le⟩
  have hc : Summable (fun a => ‖c a‖ * d ^ deg a) := by
    simpa [radiusPow,deg,Finset.prod_pow_eq_pow_sum] using h.1 ⟨fun _ => d,fun _ => hd⟩ hr
  let (k : ℕ) : Fintype (Fiber n k) := Fintype.ofFinite _
  choose L hL ev using monomial (n := n)
  let p : FormalMultilinearSeries ℂ (Cn n) ℂ := fun k => ∑ a : Fiber n k, c a.val • L k a
  suffices HasFPowerSeriesOnBall f p z D from this.analyticAt.contDiffAt.restrict_scalars ℝ
  refine ⟨p.le_radius_of_summable (r := D) ?_, by exact_mod_cast (show 0 < D from hd),?_⟩
  · apply Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hd.le k)) _
      (hc.hasSum.tsum_fiberwise deg).summable
    intro k
    change ‖p k‖ * d ^ k ≤ ∑' a : Fiber n k, ‖c a.val‖ * d ^ deg a.val
    rw [tsum_fintype]
    apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hd.le _))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    rw [show deg a.val = k from a.property, norm_smul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hL k a)) (pow_nonneg hd.le _)
  · intro y hy
    rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right] at hy
    have hy' : z+y ∈ polydisc z r := by
      intro j
      simpa using ((norm_le_pi_norm y j).trans_lt (lt_trans (show ‖y‖ < d from hy) (hr j)) :
        ‖y j‖ < r.val j)
    refine ((h.2 (z+y) hy').tsum_fiberwise deg).congr_fun ?_
    intro k
    symm
    change (∑' a : Fiber n k, c a.val * multiPow (z+y-z) a.val) = _
    rw [tsum_fintype,add_sub_cancel_left]
    simp [p,ev]
end Series

lemma equalGerm {A : ComplexAtlas X} (S : SmoothRingSheaf A) (a b : Scalars S.ring ⊤)
    (x : X) (h : ∀ᶠ y in 𝓝 x, S.eval ⊤ a ⟨y,trivial⟩ = S.eval ⊤ b ⟨y,trivial⟩) :
    rg S.ring x a = rg S.ring x b := by
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp h
  let V : Opens X := ⟨W,ho⟩
  let i : V ⟶ ⊤ := homOfLE le_top
  apply germ_ext S.ring.obj V hx i i
  apply S.inj
  funext y
  rw [S.res,S.res]
  exact hw y.property

/-- Admissible weights, closed under the operations in the telescoping partition. -/
structure Weights (R : Rings X) where
  ok : Scalars R ⊤ → Prop
  zero : ok 0
  one : ok 1
  mul : ∀ {a b}, ok a → ok b → ok (a*b)
  compl : ∀ {a}, ok a → ok (1-a)

def HasBumps (w : Weights R) : Prop :=
  ∀ (x : X) (U : Opens X), x ∈ U → ∃ a : Scalars R ⊤, w.ok a ∧ rg R x a = 1 ∧
    ∀ y : X, y ∉ U → rg R y a = 0

lemma HasBumps.forget {w : Weights R} (h : HasBumps w) : Bumps R := by
  intro x U hx
  obtain ⟨a,_,ha⟩ := h x U hx
  exact ⟨a,ha⟩

def smoothWeights {A : ComplexAtlas X} (S : SmoothRingSheaf A) : Weights S.ring where
  ok a := ∀ x, ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ S.eval ⊤ a x = (t : ℂ)
  zero x := ⟨0,⟨le_rfl,zero_le_one⟩,by simp⟩
  one x := ⟨1,⟨zero_le_one,le_rfl⟩,by simp⟩
  mul ha hb x := by
    obtain ⟨t,ht,et⟩ := ha x
    obtain ⟨s,hs,es⟩ := hb x
    exact ⟨t*s,⟨mul_nonneg ht.1 hs.1,(mul_le_of_le_one_right ht.1 hs.2).trans ht.2⟩,
      by simp [et,es]⟩
  compl ha x := by
    obtain ⟨t,ht,et⟩ := ha x
    exact ⟨1-t,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,by simp [et]⟩

lemma smoothBumps (A : ComplexAtlas X) (S : SmoothRingSheaf A) : HasBumps (smoothWeights S) := by
  classical
  let := A.hausdorff
  intro x U hx
  obtain ⟨n,e,he,xe⟩ := A.cover x
  have hmem : e x ∈ e.target ∩ e.symm ⁻¹' (U : Set X) :=
    ⟨e.map_source xe,by change e.symm (e x) ∈ U; rwa [e.left_inv xe]⟩
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((e.isOpen_inter_preimage_symm U.isOpen).mem_nhds hmem)
  let b : ContDiffBump (e x) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let K := e.symm '' Metric.closedBall (e x) r
  have kc : IsClosed K := ((isCompact_closedBall (e x) r).image_of_continuousOn
    (e.continuousOn_symm.mono (fun _ hy => (sub hy).1))).isClosed
  have ks : K ⊆ e.source ∩ (U : Set X) := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨e.map_target (sub hw).1,(sub hw).2⟩
  let f := fun y : X => if y ∈ e.source then (b (e y) : ℂ) else 0
  have hz (y : X) (hy : y ∉ K) : f y = 0 := by
    by_cases h : y ∈ e.source
    · have hdist : r ≤ dist (e y) (e x) :=
        le_of_not_gt fun hh => hy ⟨e y,Metric.mem_closedBall.mpr hh.le,e.left_inv h⟩
      simp [f,h,b.zero_of_le_dist hdist]
    · simp [f,h]
  have sm : (smoothPredicate A).pred (U := ⊤) (fun y => f y.val) := by
    intro y m d hd yd
    by_cases hy : y.val ∈ e.source
    · have tr : ContDiffAt ℝ ∞ (e ∘ d.symm) (d y.val) := by
        apply contDiffAt_pi.mpr
        intro j
        obtain ⟨_,_,_,h⟩ := (A.change d e hd he).2 j (d y.val)
          ⟨d.map_source yd,by change d.symm (d y.val) ∈ e.source; rwa [d.left_inv yd]⟩
        exact seriesSmooth h
      refine ⟨Complex.ofRealCLM ∘ b ∘ (e ∘ d.symm),
        Complex.ofRealCLM.contDiff.contDiffAt.comp _ (b.contDiff.contDiffAt.comp _ tr),
        ⟨e.source ∩ d.source,e.open_source.inter d.open_source⟩,⟨hy,yd⟩,?_⟩
      intro z h
      simp only [f,ite_eq_left h.1,Function.comp_apply,d.left_inv h.2]
      rfl
    · have h : y.val ∉ K := fun k => hy (ks k).1
      exact ⟨fun _ => 0,contDiffAt_const,⟨Kᶜ,kc.isOpen_compl⟩,h,fun z he' => hz z.val he'⟩
  obtain ⟨a,ha⟩ := (S.image ⊤ _).mpr sm
  refine ⟨a,?_,?_,?_⟩
  · intro y
    rw [ha]
    by_cases hy : y.val ∈ e.source
    · exact ⟨b (e y.val),⟨b.nonneg,b.le_one⟩,by simp [f,hy]⟩
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [f,hy]⟩
  · rw [← map_one (rg S.ring x)]
    apply equalGerm S
    filter_upwards [e.open_source.mem_nhds xe,(e.continuousAt xe).eventually b.eventuallyEq_one] with y hy h
    change b (e y) = 1 at h
    simp [ha,f,hy,h]
  · intro y hy
    rw [← map_zero (rg S.ring y)]
    apply equalGerm S
    filter_upwards [kc.isOpen_compl.mem_nhds (show y ∈ Kᶜ from fun k => hy (ks k).2)] with z h
    simp [ha,hz z h]

def imageWeights (w : Weights R) {Y : TopCat.{u}} {Q : Rings Y}
    (φ : Scalars R ⊤ →+* Scalars Q ⊤) : Weights Q where
  ok b := ∃ a, w.ok a ∧ φ a = b
  zero := ⟨0,w.zero,map_zero _⟩
  one := ⟨1,w.one,map_one _⟩
  mul := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨_,w.mul ha hb,map_mul _ _ _⟩
  compl := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,w.compl ha,by rw [map_sub,map_one]⟩

lemma pullBumps {w : Weights R} (h : HasBumps w) (K : Set X) :
    ∃ φ : Scalars R ⊤ →+* Scalars (inverseImage K R) ⊤, HasBumps (imageWeights w φ) := by
  let f := inclusion K
  let Q : Rings (TopCat.of K) := inverseImage K R
  let η : R ⟶ (TopCat.Sheaf.pushforward RingCat f).obj Q :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction RingCat f).homEquiv R Q
      ((TopCat.Sheaf.pullbackIso RingCat f).hom.app R)
  let φ : Scalars R ⊤ →+* Scalars Q ⊤ := (η.hom.app (op ⊤)).hom
  have localEq (x : TopCat.of K) (a b : Scalars R ⊤) (he : rg R (f x) a = rg R (f x) b) :
      rg Q x (φ a) = rg Q x (φ b) := by
    obtain ⟨W,hw,i,j,e⟩ := germ_eq R.obj (f x) (show f x ∈ (⊤ : Opens X) from trivial)
      (show f x ∈ (⊤ : Opens X) from trivial) a b he
    have ee := congrArg (fun s => η.hom.app (op W) s) e
    simp only [← ConcreteCategory.comp_apply,η.hom.naturality] at ee
    exact germ_ext Q.obj ((Opens.map f).obj W) hw ((Opens.map f).map i) ((Opens.map f).map j) ee
  refine ⟨φ,?_⟩
  intro x U hx
  obtain ⟨V,hv,eq⟩ := isOpen_induced_iff.mp U.isOpen
  obtain ⟨a,hw,ha,hz⟩ := h (f x) ⟨V,hv⟩ (show x ∈ Subtype.val ⁻¹' V by rwa [eq])
  refine ⟨φ a,⟨a,hw,rfl⟩,?_,?_⟩
  · exact (localEq x a 1 (ha.trans (map_one _).symm)).trans (by rw [map_one,map_one])
  · intro y hy
    have hv' : y ∉ Subtype.val ⁻¹' V := by rwa [eq]
    exact (localEq y a 0 ((hz (f y) hv').trans (map_zero _).symm)).trans (by rw [map_zero,map_zero])

lemma localRes {a b : Scalars R ⊤} (x : X) (he : rg R x a = rg R x b) :
    ∃ W : Opens X, x ∈ W ∧ res R W a = res R W b := by
  obtain ⟨W,hw,i,j,e⟩ := germ_eq R.obj x (show x ∈ (⊤ : Opens X) from trivial)
      (show x ∈ (⊤ : Opens X) from trivial) a b he
  rw [Subsingleton.elim i (homOfLE le_top),Subsingleton.elim j (homOfLE le_top)] at e
  exact ⟨W,hw,e⟩

def remaining {T : Type*} [Ring T] (b : ℕ → T) : ℕ → T
  | 0 => 1
  | n+1 => remaining b n * (1 - b n)

lemma telescope {T : Type*} [Ring T] (b : ℕ → T) (n : ℕ) :
    (∑ i ∈ Finset.range n, remaining b i * b i) = 1 - remaining b n := by
  induction n with
  | zero => simp [remaining]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,remaining,mul_sub,mul_one,sub_sub_eq_add_sub,
      sub_add_eq_add_sub]

lemma weightedPartitions {w : Weights R} (h : HasBumps w) (hl : IsLindelof (Set.univ : Set X)) :
    ∀ U : X → Opens X, (∀ x, x ∈ U x) →
    ∃ a : ℕ → Scalars R ⊤, (∀ i, w.ok (a i)) ∧
      (∀ i, ∃ V : Opens X, (V = ⊥ ∨ ∃ x, V ≤ U x) ∧
        ∀ x : X, x ∉ V → ∃ W : Opens X, x ∈ W ∧ res R W (a i) = 0) ∧
      ∀ x : X, ∃ W : Opens X, x ∈ W ∧ ∃ N : ℕ,
        (∀ i ≥ N, res R W (a i) = 0) ∧
        ∑ i ∈ Finset.range N, res R W (a i) = 1 := by
  intro U hu
  cases isEmpty_or_nonempty X with
  | inl hi =>
    exact ⟨fun _ => 0,fun _ => w.zero,fun _ => ⟨⊥,Or.inl rfl,fun x => isEmptyElim x⟩,fun x => isEmptyElim x⟩
  | inr hn =>
    choose b wb hb hz using fun x => h x (U x) (hu x)
    choose W hw he using fun x => localRes x ((hb x).trans (map_one _).symm)
    obtain ⟨f,hf⟩ := hl.indexed_countable_subcover (fun x => (W x : Set X))
      (fun x => (W x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hw x⟩)
    let c := b ∘ f
    have ok (n : ℕ) : w.ok (remaining c n) := by
      induction n with
      | zero => exact w.one
      | succ n ih => exact w.mul ih (w.compl (wb (f n)))
    refine ⟨fun n => remaining c n * c n,fun n => w.mul (ok n) (wb (f n)),?_,?_⟩
    · intro n
      refine ⟨U (f n),Or.inr ⟨f n,le_rfl⟩,fun x hx => ?_⟩
      obtain ⟨V,hv,e⟩ := localRes x ((hz (f n) x hx).trans (map_zero _).symm)
      refine ⟨V,hv,?_⟩
      rw [map_mul,show res R V (c n) = 0 from e.trans (map_zero _),mul_zero]
    · intro x
      obtain ⟨n,hn'⟩ := Set.mem_iUnion.mp (hf (Set.mem_univ x))
      let V := W (f n)
      have ec : res R V (c n) = 1 := (he (f n)).trans (map_one _)
      have ez (i : ℕ) (hi : n+1 ≤ i) : res R V (remaining c i) = 0 := by
        induction i,hi using Nat.le_induction with
        | base => rw [remaining,map_mul,map_sub,map_one,ec,sub_self,mul_zero]
        | succ i _ ih => rw [remaining,map_mul,ih,zero_mul]
      refine ⟨V,hn',n+1,fun i hi => ?_,?_⟩
      · rw [map_mul,ez i hi,zero_mul]
      · rw [← map_sum,telescope,map_sub,map_one,ez _ le_rfl,sub_zero]

lemma partitions {w : Weights R} (h : HasBumps w) (hl : IsLindelof (Set.univ : Set X)) :
    Partitions R := by
  intro U hu
  obtain ⟨a,_,ha⟩ := weightedPartitions h hl U hu
  exact ⟨a,ha⟩

theorem manifold : Expected.manifold.{u} := by
  intro X _ A S
  have h := smoothBumps A S
  exact result h.forget (partitions h isLindelof_univ)

theorem compact : Expected.compact.{u} := by
  intro X A S K hk
  let : CompactSpace (TopCat.of K) := isCompact_iff_compactSpace.mp hk
  obtain ⟨_,h⟩ := pullBumps (smoothBumps A S) K
  exact result h.forget (partitions h isCompact_univ.isLindelof)

variable {n : ℕ}
lemma selfChange {Y : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph Y (Cn n)) :
    HolomorphicMapOn (e ∘ e.symm) (e.target ∩ e.symm ⁻¹' e.source) := by
  classical
  let V := e.target ∩ e.symm ⁻¹' e.source
  have ho : IsOpen V := e.isOpen_inter_preimage_symm e.open_source
  refine ⟨ho,?_⟩
  intro j z hz
  obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp ho z hz
  let r : Polyradius n := ⟨fun _ => d,fun _ => hd⟩
  have hsub : polydisc z r ⊆ V := by
    intro w hw
    apply hb
    rw [Metric.mem_ball,dist_eq_norm]
    exact (pi_norm_lt_iff hd).mpr hw
  let u : MultiIndex n := Pi.single j 1
  let c := fun a : MultiIndex n => (if a = 0 then z j else 0) + if a = u then (1 : ℂ) else 0
  refine ⟨r,hsub,c,?_,?_⟩
  · intro s _
    apply summable_of_ne_finset_zero (s := {0,u})
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
    simp [c,ha.1,ha.2]
  · intro w hw
    have mu : multiPow (w-z) u = w j - z j := by
      unfold multiPow
      rw [Finset.prod_eq_single j]
      · simp [u]
      · intro i _ hi
        simp [u,Pi.single_eq_of_ne hi]
      · simp
    have h := (hasSum_ite_eq (0 : MultiIndex n) (z j)).add (hasSum_ite_eq u (w j-z j))
    dsimp only [Function.comp_apply]
    rw [e.right_inv (hsub hw).1,← show z j + (w j - z j) = w j by abel]
    apply h.congr_fun
    intro a
    simp only [c,add_mul,ite_mul,zero_mul,one_mul]
    have un : u ≠ 0 := fun h => by simpa [u] using congrFun h j
    by_cases ha : a = 0
    · subst a
      have h0 : multiPow (w-z) 0 = 1 := by simp [multiPow]
      simp [h0,un.symm]
    · by_cases hu : a = u
      · simp [un,hu,mu]
      · simp [ha,hu]

def openAtlas (U : Opens (Cn n)) : ComplexAtlas (TopCat.of U) where
  hausdorff := inferInstanceAs (T2Space U)
  charts m := {e | m = n ∧ ∃ h : Nonempty U, HEq e (U.openPartialHomeomorphSubtypeCoe h)}
  cover x := ⟨n,U.openPartialHomeomorphSubtypeCoe ⟨x⟩,⟨rfl,⟨x⟩,HEq.rfl⟩,Set.mem_univ _⟩
  change := by
    rintro i j e d ⟨rfl,h,he⟩ ⟨rfl,_,hd⟩
    obtain rfl := eq_of_heq he
    obtain rfl := eq_of_heq hd
    exact selfChange _

theorem compactOpen {n : ℕ} (U : Opens (Cn n)) (S : SmoothRingSheaf (openAtlas U))
    (K : Set U) (hK : IsCompact K) : Result (inverseImage K S.ring) :=
  FourVolumes.AN05.Fine.compact (openAtlas U) S K hK
end FourVolumes.AN05.Fine

