import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ComoduleExt
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Limits.Preserves.Creates.Finite
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.CategoryTheory.Preadditive.EilenbergMoore
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.CategoryTheory.Adjunction.Additive

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
namespace IndexGeometry.TOP05.ComoduleExt
open ComoduleSpec
universe v u

section
variable {C : Type u} [Category.{v} C] [Abelian C]
  (G : Comonad C) [(G : C ⥤ C).Additive]


variable [PreservesFiniteLimits (G : C ⥤ C)] [PreservesFiniteColimits (G : C ⥤ C)]

local instance creates : CreatesFiniteLimits G.forget where
  createsFiniteLimits _ _ _ := by infer_instance

@[instance_reducible] def ab : Abelian G.Coalgebra := by
  have := hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits G.forget
  have : HasFiniteColimits G.Coalgebra := ⟨fun _ _ _ =>
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape G.forget⟩
  have : ∀ {X Y : G.Coalgebra} (f : X ⟶ Y), IsIso (coimageImageComparison f) := by
    intro X Y f
    have : IsIso (G.forget.map (coimageImageComparison f)) := by
      rw [Arrow.isIso_iff_isIso_of_isIso (PreservesCoimageImageComparison.iso G.forget f).hom]
      infer_instance
    exact isIso_of_reflects_iso _ G.forget
  exact Abelian.ofCoimageImageComparisonIsIso
end

section
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C]
  (P : C) {S : ShortComplex C} (h : S.ShortExact)
  (van : ∀ n, Subsingleton (Ext.{v} P S.X₂ (n+1)))

include h van in
lemma onto (n : ℕ) : Function.Surjective (h.extClass.postcomp P (a := n) rfl) := by
  intro x
  exact Ext.covariant_sequence_exact₁ P h x ((van n).elim _ _) rfl

include h van in
lemma shift (n : ℕ) : Nonempty (Ext.{v} P S.X₃ (n+1) ≃+ Ext.{v} P S.X₁ (n+2)) := by
  refine ⟨AddEquiv.ofBijective (h.extClass.postcomp P rfl) ⟨?_, onto P h van _⟩⟩
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ P h x rfl hx
  rw [(van n).elim y 0, Ext.zero_comp]

def delta : (P ⟶ S.X₃) →+ Ext.{v} P S.X₁ 1 :=
  (h.extClass.postcomp P (zero_add 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom

lemma delta_zero (x : P ⟶ S.X₃) :
    delta P h x = 0 ↔ ∃ y : P ⟶ S.X₂, y ≫ S.g = x := by
  change (Ext.mk₀ x).comp h.extClass (zero_add 1) = 0 ↔ _
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ P h _ (zero_add 1) hx
    obtain ⟨z, rfl⟩ := (Ext.mk₀_bijective P S.X₂).surjective y
    refine ⟨z, (Ext.mk₀_bijective P S.X₃).injective ?_⟩
    rwa [Ext.mk₀_comp_mk₀] at hy
  · rintro ⟨y, rfl⟩
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ _ (zero_add 1) rfl,
      h.comp_extClass, Ext.comp_zero]

variable (T : C ⥤ C) (η : 𝟭 C ⟶ T) [∀ X, Mono (η.app X)]

def step (X : C) := ShortComplex.mk (η.app X) (cokernel.π (η.app X))
  (cokernel.condition _)

omit [HasExt C] in
lemma step_exact (X : C) : (step T η X).ShortExact :=
  { exact := ShortComplex.exact_cokernel (η.app X)
    mono_f := show Mono (η.app X) from inferInstance
    epi_g := show Epi (cokernel.π (η.app X)) from inferInstance }

omit [HasExt C] in
lemma identifyCycles (M : C) : cycles T η P M := by
  intro n f
  let X := reduced T η M n
  have h := (step_exact T η X).exact
  constructor
  · intro hf
    have hz : f ≫ cokernel.π (η.app X) = 0 := by
      apply (cancel_mono (η.app (cokernel (η.app X)))).mp
      erw [zero_comp, Category.assoc]
      exact hf
    have : Mono (step T η X).f := (step_exact T η X).mono_f
    refine ⟨h.lift f hz, h.lift_f f hz, ?_⟩
    intro g hg
    exact (cancel_mono (η.app X)).mp (hg.trans (h.lift_f f hz).symm)
  · rintro ⟨g, rfl, _⟩
    unfold differential
    erw [Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero]

lemma quotientIso {B D : Type*} [AddCommGroup B] [AddCommGroup D] (f : B →+ D)
    (H : AddSubgroup B) (he : f.ker = H) (hs : Function.Surjective f) :
    Nonempty ((B ⧸ H) ≃+ D) := by
  subst H
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f hs⟩

variable (acyc : ∀ X n, Subsingleton (Ext.{v} P (T.obj X) (n+1)))

include acyc in
lemma iterateShift (M : C) (n k : ℕ) :
    Nonempty (Ext.{v} P (reduced T η M n) (k+1) ≃+ Ext.{v} P M (k+1+n)) := by
  induction n generalizing k with
  | zero => exact ⟨AddEquiv.refl _⟩
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm (k+1) n 1]
    obtain ⟨e⟩ := shift P (step_exact T η (reduced T η M n)) (acyc _) k
    exact ⟨e.trans (ih (k+1)).some⟩

include acyc in
lemma compute (M : C) (s : ℕ) :
    Nonempty (cohomology T η P M s ≃+ Ext.{v} P M s) := by
  cases s with
  | zero => exact ⟨Ext.addEquiv₀.symm⟩
  | succ n =>
    let X := reduced T η M n
    let h := step_exact T η X
    have surj : Function.Surjective (delta P h) :=
      (onto P h (acyc X) 0).comp Ext.addEquiv₀.symm.surjective
    have he : (delta P h).ker = boundaries T η P M n := by
      ext x
      exact delta_zero P h x
    have e := quotientIso (B := (P ⟶ reduced T η M (n+1))) (D := Ext.{v} P X 1) (delta P h) _ he surj
    have e' := iterateShift P T η acyc M n 0
    rw [Nat.zero_add, Nat.add_comm 1] at e'
    exact ⟨e.some.trans e'.some⟩
end

/-- Normalization by the split cokernel convention (Hovey, §2.3).
The counit retracts the coaction. Each spliced short exact sequence
therefore splits after forgetting, giving the contraction degreewise. -/
def counitSplitting {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
    {F : B ⥤ D} {R : D ⥤ B} [F.Faithful] [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (adj : F ⊣ R) (X : B) :
    ((step _ adj.unit X).map F).Splitting :=
  let h := (step_exact _ adj.unit X).map_of_exact F
  ShortComplex.Splitting.ofExactOfRetraction _ h.exact
    (adj.counit.app (F.obj X)) (adj.left_triangle_components X) h.epi_g

/-- The section of the quotient identifies it with the kernel of
the retraction. Thus the reduced coefficient removes one counit. -/
lemma normalizedKernel {D : Type*} [Category* D] [Abelian D] {L : ShortComplex D}
    (q : L.Splitting) (Y : D) (x : Y ⟶ L.X₂) :
    x ≫ q.r = 0 ↔ ∃! y : Y ⟶ L.X₃, y ≫ q.s = x := by
  have hr : q.s ≫ q.r = 0 := by
    simp
  constructor
  · intro hx
    refine ⟨x ≫ L.g, ?_, ?_⟩
    · dsimp only
      rw [Category.assoc, q.g_s, Preadditive.comp_sub, ← Category.assoc, hx,
        zero_comp, sub_zero, Category.comp_id]
    · intro y hy
      rw [← hy, Category.assoc, q.s_g, Category.comp_id]
  · rintro ⟨y, rfl, _⟩
    rw [Category.assoc, hr, comp_zero]

lemma differential_squared {D : Type*} [Category* D] [Abelian D]
    (T : D ⥤ D) (η : 𝟭 D ⟶ T) (M : D) (n : ℕ) :
    differential T η M n ≫ differential T η M (n+1) = 0 := by
  unfold differential
  erw [Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero]

theorem comparison : ComoduleSpec.comparison.{v,u} := by
  intro D _ _ _ G _ _ _
  let := ab G
  let := creates G
  have : G.forget.Additive := inferInstance
  have : PreservesFiniteColimits G.forget := by infer_instance
  have : PreservesFiniteLimits G.forget := by infer_instance
  have : PreservesFiniteLimits G.cofree := by
    have := G.adj.rightAdjoint_preservesLimits
    infer_instance
  have : PreservesFiniteColimits (G.cofree ⋙ G.forget) :=
    show PreservesFiniteColimits (G : D ⥤ D) from inferInstance
  have : PreservesFiniteColimits G.cofree :=
    preservesFiniteColimits_of_reflects_of_preserves _ G.forget
  have : EnoughInjectives G.Coalgebra := EnoughInjectives.of_adjunction G.adj
  have := hasExt_of_enoughInjectives.{v} G.Coalgebra
  have := hasExt_of_enoughInjectives.{v} D
  refine ⟨ab G, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_⟩
  intro A _ t
  have : G.cofree.Additive := Functor.additive_of_preserves_binary_products _
  have van : ∀ N n, Subsingleton (Ext.{v} (A t) (G.cofree.obj N) (n+1)) := by
    intro N n
    have := Ext.subsingleton_of_projective (G.forget.obj (A t)) N n
    exact G.adj.extEquiv.symm.injective.subsingleton
  exact ⟨van, fun M => ⟨identifyCycles _ _ _ _, compute _ _ _ (fun X => van _) M⟩⟩

section
variable {I : Type} [Category.{v} I] [Preadditive I]

local instance lim (J : Type) [SmallCategory J] :
    (additiveFunctor I AddCommGrpCat.{v}).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro F ⟨c⟩
    refine ⟨?_⟩
    intro X Y f g
    apply (isLimitOfPreserves ((evaluation I AddCommGrpCat).obj Y) c.isLimit).hom_ext
    intro j
    have : (c.diag.obj j).Additive := c.prop_diag_obj j
    change F.map (f+g) ≫ (c.π.app j).app Y = _ ≫ (c.π.app j).app Y
    rw [Preadditive.add_comp, NatTrans.naturality, NatTrans.naturality,
      NatTrans.naturality, Functor.map_add, Preadditive.comp_add]

local instance colim (J : Type) [SmallCategory J] :
    (additiveFunctor I AddCommGrpCat.{v}).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro F ⟨c⟩
    refine ⟨?_⟩
    intro X Y f g
    apply (isColimitOfPreserves ((evaluation I AddCommGrpCat).obj X) c.isColimit).hom_ext
    intro j
    have : (c.diag.obj j).Additive := c.prop_diag_obj j
    change (c.ι.app j).app X ≫ F.map (f+g) = (c.ι.app j).app X ≫ _
    erw [Preadditive.comp_add, ← (c.ι.app j).naturality (f+g), ← (c.ι.app j).naturality f,
      ← (c.ι.app j).naturality g, Functor.map_add, Preadditive.add_comp]

abbrev U (I : Type) [Category.{v} I] [Preadditive I] :=
  AdditiveFunctor.forget I AddCommGrpCat.{v}

local instance : HasFiniteLimits (GrMod I) := ⟨fun _ _ _ => by infer_instance⟩
local instance : HasFiniteColimits (GrMod I) := ⟨fun _ _ _ => by infer_instance⟩
local instance : PreservesFiniteLimits (U I) := ⟨fun _ _ _ => by infer_instance⟩
local instance : PreservesFiniteColimits (U I) := ⟨fun _ _ _ => by infer_instance⟩

@[instance_reducible] def gradedAb (I : Type) [Category.{v} I] [Preadditive I] :
    Abelian (GrMod I) := by
  have : ∀ {X Y : GrMod I} (f : X ⟶ Y), IsIso (coimageImageComparison f) := by
    intro X Y f
    have : IsIso ((U I).map (coimageImageComparison f)) := by
      rw [Arrow.isIso_iff_isIso_of_isIso (PreservesCoimageImageComparison.iso (U I) f).hom]
      infer_instance
    exact isIso_of_reflects_iso _ (U I)
  exact Abelian.ofCoimageImageComparisonIsIso

set_option backward.isDefEq.respectTransparency false
def fromGenerator (i : I) (X : GrMod I) (x : X.obj.obj i) : shifted i ⟶ X :=
  ObjectProperty.homMk
    { app := fun j => AddCommGrpCat.ofHom
        (show (i ⟶ j) →+ X.obj.obj j from
          { toFun := fun a => X.obj.map a x
            map_zero' := by simp
            map_add' := by intros; simp })
      naturality := by
        intro j k f
        apply AddCommGrpCat.ext
        intro a
        change X.obj.map (a ≫ f) x = X.obj.map f (X.obj.map a x)
        rw [Functor.map_comp]; rfl }

def atGenerator (i : I) (X : GrMod I) : (shifted i ⟶ X) ≃+ X.obj.obj i where
  toFun f := f.hom.app i (𝟙 i)
  invFun := fromGenerator i X
  left_inv f := by
    apply (U I).map_injective
    apply NatTrans.ext
    funext j
    apply AddCommGrpCat.ext
    intro a
    change X.obj.map a (f.hom.app i (𝟙 i)) = f.hom.app j a
    have e := ConcreteCategory.congr_hom (f.hom.naturality a) (𝟙 i)
    change f.hom.app j (𝟙 i ≫ a) = _ at e
    rw [Category.id_comp] at e
    exact e.symm
  right_inv x := by
    change X.obj.map (𝟙 i) x = x
    rw [CategoryTheory.Functor.map_id]; rfl
  map_add' _ _ := rfl

lemma shiftProjective (i : I) : Projective (shifted i) where
  factors {E X} f g _ := by
    have : Epi (g.hom.app i) := by
      change Epi (((evaluation I AddCommGrpCat).obj i).map ((U I).map g))
      infer_instance
    obtain ⟨x,hx⟩ := (AddCommGrpCat.epi_iff_surjective _).mp this (atGenerator i X f)
    refine ⟨(atGenerator i E).symm x, (atGenerator i X).injective ?_⟩
    change g.hom.app i (atGenerator i E ((atGenerator i E).symm x)) = _
    rwa [AddEquiv.apply_symm_apply]

def coind (i : I) (B : AddCommGrpCat.{v}) : GrMod I :=
  AdditiveFunctor.of ((preadditiveYoneda.obj i).rightOp ⋙ preadditiveYoneda.obj B)

def extend {i : I} {B : AddCommGrpCat.{v}} {X : GrMod I}
    (p : X.obj.obj i ⟶ B) : X ⟶ coind i B :=
  ObjectProperty.homMk
    { app := fun j => AddCommGrpCat.ofHom
        (show X.obj.obj j →+ (AddCommGrpCat.of (j ⟶ i) ⟶ B) from
          { toFun := fun x => AddCommGrpCat.ofHom
              (show (j ⟶ i) →+ B from
                { toFun := fun a => p (X.obj.map a x)
                  map_zero' := by simp
                  map_add' := by intros; simp })
            map_zero' := by apply AddCommGrpCat.ext; intro a; change p (X.obj.map a 0) = 0; simp
            map_add' := by
              intro x y
              apply AddCommGrpCat.ext
              intro a
              change p (X.obj.map a (x+y)) = p (X.obj.map a x) + p (X.obj.map a y)
              simp })
      naturality := by
        intro j k f
        apply AddCommGrpCat.ext
        intro x
        apply AddCommGrpCat.ext
        intro a
        change p (X.obj.map a (X.obj.map f x)) = p (X.obj.map (f ≫ a) x)
        rw [Functor.map_comp]; rfl }

def atId (i : I) (B : AddCommGrpCat.{v}) : (coind i B).obj.obj i ⟶ B :=
  AddCommGrpCat.ofHom
    (show (AddCommGrpCat.of (i ⟶ i) ⟶ B) →+ B from
      { toFun := fun f => f (𝟙 i)
        map_add' := by intros; rfl
        map_zero' := rfl })

lemma extend_atId {i : I} {B : AddCommGrpCat.{v}} {X : GrMod I}
    (p : X.obj.obj i ⟶ B) : (extend (X := X) (i := i) p).hom.app i ≫ atId i B = p := by
  apply AddCommGrpCat.ext
  intro x
  change p (X.obj.map (𝟙 i) x) = p x
  rw [CategoryTheory.Functor.map_id]; rfl

lemma recover {i : I} {B : AddCommGrpCat.{v}} {X : GrMod I} (f : X ⟶ coind i B) :
    extend (X := X) (i := i) (f.hom.app i ≫ atId i B) = f := by
  apply (U I).map_injective
  apply NatTrans.ext
  funext j
  apply AddCommGrpCat.ext
  intro x
  apply AddCommGrpCat.ext
  intro a
  have h := ConcreteCategory.congr_hom (f.hom.naturality a) x
  have h' := congrArg (fun q : (AddCommGrpCat.of (i ⟶ i) ⟶ B) => q (𝟙 i)) h
  change (show AddCommGrpCat.of (i ⟶ i) ⟶ B from f.hom.app i (X.obj.map a x)) (𝟙 i) =
    (show AddCommGrpCat.of (j ⟶ i) ⟶ B from f.hom.app j x) (a ≫ 𝟙 i) at h'
  rw [Category.comp_id] at h'
  exact h'

local instance coindInjective (i : I) (B : AddCommGrpCat.{v}) [Injective B] :
    Injective (coind i B) where
  factors {X Y} g f _ := by
    have : Mono (f.hom.app i) := by
      change Mono (((evaluation I AddCommGrpCat).obj i).map ((U I).map f))
      infer_instance
    obtain ⟨p,hp⟩ := Injective.factors (g.hom.app i ≫ atId i B) (f.hom.app i)
    refine ⟨extend (X := Y) (i := i) p, ?_⟩
    rw [← recover (f ≫ _)]
    change extend (X := X) (i := i)
      ((f.hom.app i ≫ (extend (X := Y) (i := i) p).hom.app i) ≫ atId i B) = g
    rw [Category.assoc, extend_atId, hp, recover]

lemma gradedEnough : EnoughInjectives (GrMod I) where
  presentation X := by
    let J := fun i => coind i (Injective.under (X.obj.obj i))
    let p : ∀ i, X ⟶ J i := fun i => extend (X := X) (i := i) (Injective.ι _)
    refine ⟨{ J := ∏ᶜ J, f := Pi.lift p, mono := ?_ }⟩
    constructor
    intro Y f g h
    apply (U I).map_injective
    apply NatTrans.ext
    funext i
    have he := congrArg (fun z => z ≫ Pi.π J i) h
    erw [Category.assoc, Category.assoc, Pi.lift_comp_π p i] at he
    apply (cancel_mono (Injective.ι (X.obj.obj i))).mp
    have hh := congrArg (fun z : Y ⟶ J i => z.hom.app i ≫ atId i _) he
    change (f.hom.app i ≫ (p i).hom.app i) ≫ _ =
      (g.hom.app i ≫ (p i).hom.app i) ≫ _ at hh
    dsimp only [p] at hh
    rw [Category.assoc, Category.assoc, extend_atId] at hh
    exact hh

def evaluateShift {X : GrMod I} {i : I} (e : X ≅ shifted i) (Y : GrMod I) :
    (X ⟶ Y) ≃+ Y.obj.obj i :=
  AddEquiv.trans
    (show (X ⟶ Y) ≃+ (shifted i ⟶ Y) from
      { toFun := fun f => e.inv ≫ f
        invFun := fun f => e.hom ≫ f
        left_inv := by intro; simp
        right_inv := by intro; simp
        map_add' := by intros; simp })
    (atGenerator i Y)

theorem gradedComparison : ComoduleSpec.gradedComparison.{v} := by
  intro R _ _ degree
  let := gradedAb R
  have : EnoughInjectives (GrMod R) := gradedEnough
  refine ⟨gradedAb R, this, ?_⟩
  intro G _ _ _
  obtain ⟨a,h₁,h₂,h₃,h₄,h₅,inj,ext,cmp⟩ := comparison (GrMod R) G
  refine ⟨a,h₁,h₂,h₃,h₄,h₅,inj,ext,?_⟩
  intro A e t
  have : ∀ k, Projective (G.forget.obj (A k)) :=
    fun k => Projective.of_iso (e k).symm (shiftProjective _)
  refine ⟨(cmp A t).1, fun M => ⟨((cmp A t).2 M).1, fun s =>
    ⟨((cmp A t).2 M).2 s, ?_⟩⟩⟩
  let : Preadditive G.Coalgebra := a.toPreadditive
  let Y := G.forget.obj (reduced _ G.adj.unit M s)
  exact ⟨(G.adj.homAddEquiv (A t) Y).symm.trans (evaluateShift (e t) Y)⟩

end

section
-- Use the preadditive structure supplied by the quantified abelian category.
attribute [-instance] Comonad.coalgebraPreadditive Comonad.forget_additive
set_option backward.isDefEq.respectTransparency false
section
variable {D : Type u} [Category.{v} D] [Abelian D] (G : Comonad D)
  [(G : D ⥤ D).Additive] [Abelian G.Coalgebra] [G.forget.Additive]
  [PreservesFiniteLimits G.forget] [PreservesFiniteColimits G.forget]
  (X : G.Coalgebra)

abbrev nextCoeff := cokernel (G.adj.unit.app X)
def proj : G.obj X.A ⟶ (nextCoeff G X).A := (cokernel.π (G.adj.unit.app X)).f
def incl : (nextCoeff G X).A ⟶ G.obj X.A := (counitSplitting G.adj X).s

omit [Abelian D] [(G : D ⥤ D).Additive] [Abelian G.Coalgebra] [G.forget.Additive] [PreservesFiniteLimits G.forget] [PreservesFiniteColimits G.forget] in
lemma unitF : (G.adj.unit.app X).f = X.a := by
  change X.a ≫ G.map (𝟙 X.A) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

omit [(G : D ⥤ D).Additive] in
lemma incl_proj : incl G X ≫ proj G X = 𝟙 _ :=
  (counitSplitting G.adj X).s_g

omit [(G : D ⥤ D).Additive] in
lemma pi_eq : proj G X ≫ incl G X = 𝟙 _ - G.ε.app X.A ≫ X.a := by
  have h := (counitSplitting G.adj X).g_s
  have hh : G.adj.counit.app X.A = G.ε.app X.A := by simp
  unfold ShortComplex.map step at h
  dsimp only [ShortComplex.mk] at h
  simp only [Comonad.forget_map, unitF] at h
  have hr : (counitSplitting G.adj X).r = G.ε.app X.A := hh
  erw [hr] at h
  exact h

omit [(G : D ⥤ D).Additive] in
lemma incl_counit : incl G X ≫ G.ε.app X.A = 0 := by
  have h : incl G X ≫ G.adj.counit.app X.A = 0 :=
    (counitSplitting G.adj X).s_r
  simpa using h

/-- Projecting the coproduct to the counit kernel subtracts the transported coaction. -/
lemma nextA : (nextCoeff G X).a ≫ G.map (incl G X) =
    incl G X ≫ ((show G.obj X.A ⟶ G.obj (G.obj X.A) from G.δ.app _) - G.map X.a) := by
  have h : G.δ.app X.A ≫ G.map (proj G X) = proj G X ≫ (nextCoeff G X).a :=
    (cokernel.π (G.adj.unit.app X)).h
  rw [← Category.id_comp (nextCoeff G X).a, ← incl_proj G X, Category.assoc (incl G X) (proj G X), ← h,
    Category.assoc, Category.assoc (G.δ.app _), ← Functor.map_comp, pi_eq, Functor.map_sub,
    CategoryTheory.Functor.map_id, Functor.map_comp, Preadditive.comp_sub ]
  erw [Category.comp_id,
    G.right_counit_assoc]

abbrev coeff (n : ℕ) := reduced _ G.adj.unit X n
def embed : (n : ℕ) → (coeff G X n).A ⟶ words G X n
  | 0 => 𝟙 X.A
  | n+1 => incl G (coeff G X n) ≫ G.map (embed n)
def retractWord : (n : ℕ) → words G X n ⟶ (coeff G X n).A
  | 0 => 𝟙 X.A
  | n+1 => G.map (retractWord n) ≫ proj G (coeff G X n)

omit [(G : D ⥤ D).Additive] in
lemma embed_retractWord (n : ℕ) : embed G X n ≫ retractWord G X n = 𝟙 _ := by
  induction n with
  | zero => exact Category.id_comp (𝟙 X.A)
  | succ n ih =>
    rw [embed, retractWord, Category.assoc, ← Category.assoc (G.map _),
      ← Functor.map_comp, ih, CategoryTheory.Functor.map_id, Category.id_comp, incl_proj]
    rfl


/-- Iterating the projection produces the alternating coproduct and coaction terms. -/
lemma embedA (n : ℕ) : (coeff G X n).a ≫ G.map (embed G X n) =
    embed G X n ≫ tail G X n := by
  induction n with
  | zero => change X.a ≫ G.map (𝟙 X.A) = 𝟙 X.A ≫ X.a; simp
  | succ n ih =>
    rw [embed, Functor.map_comp]
    erw [← Category.assoc, nextA, Category.assoc (incl G _), Preadditive.sub_comp,
      ← Functor.map_comp, ih, Functor.map_comp, ← G.delta_naturality,
      ← Preadditive.comp_sub, Category.assoc (incl G (coeff G X n)) (G.map (embed G X n))]
    rfl

omit [(G : D ⥤ D).Additive] in
lemma embedFirst (n : ℕ) :
    embed G X (n+1) ≫ G.ε.app (words G X n) = 0 := by
  erw [embed, Category.assoc, G.counit_naturality, ← Category.assoc, incl_counit, zero_comp]

lemma embedErase (n : ℕ) (i : Fin (n+1)) :
    embed G X (n+1) ≫ erase G X n i = 0 := by
  induction n with
  | zero => exact embedFirst G X 0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact embedFirst G X (n+1)
    | succ i =>
      change embed G X (n+2) ≫ G.map (erase G X n i) = 0
      erw [embed, Category.assoc, ← Functor.map_comp, ih, Functor.map_zero, comp_zero]

omit [(G : D ⥤ D).Additive] in
lemma factorFirst (H : D ⥤ D) [H.Additive] {Y : D}
    (x : Y ⟶ H.obj (G.obj X.A)) (hx : x ≫ H.map (G.ε.app X.A) = 0) :
    ∃ y, y ≫ H.map (incl G X) = x := by
  refine ⟨x ≫ H.map (proj G X), ?_⟩
  rw [Category.assoc, ← Functor.map_comp, pi_eq, Functor.map_sub,
    CategoryTheory.Functor.map_id, Functor.map_comp, Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc, hx, zero_comp, sub_zero]

/-- Keeping the outer functor variable lets the induction remove inner counits first. -/
lemma factorAll (n : ℕ) (H : D ⥤ D) [H.Additive] {Y : D}
    (x : Y ⟶ H.obj (G.obj (words G X n)))
    (hx : ∀ i, x ≫ H.map (erase G X n i) = 0) :
    ∃ y, y ≫ H.map (embed G X (n+1)) = x := by
  induction n generalizing H with
  | zero =>
    obtain ⟨y,hy⟩ := factorFirst G X H x (hx 0)
    refine ⟨y, ?_⟩
    erw [embed, embed, CategoryTheory.Functor.map_id, Category.comp_id]
    exact hy
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (G.toFunctor ⋙ H) x (fun i => hx i.succ)
    change z ≫ H.map (G.map (embed G X (n+1))) = x at hz
    have h0 : x ≫ H.map (G.ε.app (words G X (n+1))) = 0 := hx 0
    have he : z ≫ H.map (G.ε.app (coeff G X (n+1)).A) = 0 := by
      rw [← hz, Category.assoc, ← Functor.map_comp, G.counit_naturality,
        Functor.map_comp, ← Category.assoc] at h0
      have e := congrArg (fun w => w ≫ H.map (retractWord G X (n+1))) h0
      erw [Category.assoc, ← Functor.map_comp, embed_retractWord, CategoryTheory.Functor.map_id,
        Category.comp_id, zero_comp] at e
      exact e
    obtain ⟨y,hy⟩ := factorFirst G _ H z he
    refine ⟨y, ?_⟩
    erw [embed, Functor.map_comp, ← Category.assoc, hy, hz]

variable (P : G.Coalgebra)
def transposeTerm (n : ℕ) : (P ⟶ term _ G.adj.unit X n) ≃+ (P.A ⟶ (coeff G X n).A) :=
  (G.adj.homAddEquiv P (coeff G X n).A).symm

omit [(G : D ⥤ D).Additive] [PreservesFiniteLimits G.forget] [PreservesFiniteColimits G.forget] in
lemma transposeDiff (n : ℕ) (f : P ⟶ term _ G.adj.unit X n) :
    transposeTerm G X P (n+1) (f ≫ differential _ G.adj.unit X n) =
    (P.a ≫ G.map (transposeTerm G X P n f)) ≫ proj G (coeff G X n) := by
  have h : P.a ≫ G.map (transposeTerm G X P n f) = f.f := by
    have he := congrArg (fun w => w.f) ((transposeTerm G X P n).symm_apply_apply f)
    change (G.adj.unit.app P).f ≫ G.map (transposeTerm G X P n f) = f.f at he
    rwa [unitF] at he
  rw [h]
  let B := nextCoeff G (coeff G X n)
  change (f.f ≫ proj G (coeff G X n) ≫ (G.adj.unit.app B).f) ≫ G.adj.counit.app B.A = _
  have hc : G.adj.counit.app B.A = G.ε.app B.A := by simp
  erw [hc]
  erw [unitF, Category.assoc, Category.assoc (proj G _), B.counit, Category.comp_id]

omit [(G : D ⥤ D).Additive] [PreservesFiniteLimits G.forget] [PreservesFiniteColimits G.forget] in
lemma transposeCounit (n : ℕ) (f : P ⟶ term _ G.adj.unit X n) :
    (P.a ≫ G.map (transposeTerm G X P n f)) ≫ G.ε.app (coeff G X n).A =
    transposeTerm G X P n f := by
  rw [Category.assoc, G.counit_naturality, P.counit_assoc]

lemma cochain (n : ℕ) (f : P ⟶ term _ G.adj.unit X n) :
    transposeTerm G X P (n+1) (f ≫ differential _ G.adj.unit X n) ≫ embed G X (n+1) =
      alternating G P X n (transposeTerm G X P n f ≫ embed G X n) := by
  rw [transposeDiff, embed]
  unfold alternating
  erw [Category.assoc (P.a ≫ _), ← Category.assoc (proj G _), pi_eq,
    Preadditive.sub_comp, Category.id_comp, Category.assoc (G.ε.app _), embedA,
    Preadditive.comp_sub, ← Category.assoc (P.a ≫ _) (G.ε.app _), transposeCounit,
    CategoryTheory.Functor.map_comp G.toFunctor (transposeTerm G X P n f) (embed G X n), Category.assoc (P.a), Category.assoc (transposeTerm G X P n f)]

lemma wordIso : wordComparison G P X := by
  let j : ∀ n, (P ⟶ term _ G.adj.unit X n) →+ (P.A ⟶ words G X n) := fun n =>
    { toFun := fun f => transposeTerm G X P n f ≫ embed G X n
      map_zero' := by rw [map_zero, zero_comp]
      map_add' := by intros; rw [map_add, Preadditive.add_comp] }
  refine ⟨j, fun n => ⟨?_, ?_, cochain G X P n⟩⟩
  · intro f g h
    change transposeTerm G X P n f ≫ embed G X n = transposeTerm G X P n g ≫ embed G X n at h
    have e := congrArg (fun w => w ≫ retractWord G X n) h
    rw [Category.assoc, Category.assoc, embed_retractWord, Category.comp_id, Category.comp_id] at e
    exact (transposeTerm G X P n).injective e
  · intro x
    constructor
    · intro hx
      suffices ∃ y, y ≫ embed G X n = x by
        obtain ⟨y,hy⟩ := this
        obtain ⟨f,rfl⟩ := (transposeTerm G X P n).surjective y
        exact ⟨f,hy⟩
      cases n with
      | zero => exact ⟨x, Category.comp_id x⟩
      | succ n => exact factorAll G X n (𝟭 D) x hx
    · rintro ⟨f,rfl⟩
      cases n with
      | zero => trivial
      | succ n =>
        intro i
        change (transposeTerm G X P (n+1) f ≫ embed G X (n+1)) ≫ erase G X n i = 0
        erw [Category.assoc, embedErase, comp_zero]
end

theorem normalizedComparison : ComoduleSpec.normalizedComparison.{v} := by
  intro R _ _ degree
  let := gradedAb R
  have : EnoughInjectives (GrMod R) := gradedEnough
  refine ⟨gradedAb R, this, ?_⟩
  intro G ga _ _
  obtain ⟨b,h₁,h₂,h₃,h₄,h₅,inj,ext,h⟩ := comparison (GrMod R) G
  refine ⟨b,h₁,h₂,h₃,h₄,h₅,inj,ext,?_⟩
  intro A e t
  have : ∀ k, Projective (G.forget.obj (A k)) :=
    fun k => Projective.of_iso (e k).symm (shiftProjective _)
  refine ⟨(h A t).1, fun M => ⟨@wordIso _ _ (gradedAb R) G ga b h₁ h₂ h₃ M (A t),
    ((h A t).2 M).1, fun s => ⟨((h A t).2 M).2 s, ⟨evaluateShift (e t) (words G M s)⟩⟩⟩⟩

end

end IndexGeometry.TOP05.ComoduleExt
