import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Sites.SheafHom
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Module.Submodule.Pointwise

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry MonoidalCategory
open scoped AlgebraicGeometry TensorProduct

universe u

namespace SchemeFoundations.LineBundleSpecs

noncomputable section

variable {X Y : Scheme.{u}}

/-- The structure sheaf as a module over itself. -/
def unit (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

abbrev tensorPresheaf (M N : X.Modules) : PresheafOfModulesOfCommRing X.presheaf :=
  M.val ⊗ N.val

/-- Form the tensor product over the ring of sections on each open and sheafify. -/
def tensor (M N : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (tensorPresheaf M N)

def tensorToSheaf (M N : X.Modules) : tensorPresheaf M N ⟶ (tensor M N).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv _ _ (𝟙 _)

def tensorSection (M N : X.Modules) (U : X.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    Γ(tensor M N, U) :=
  (tensorToSheaf M N).app (.op U) (s ⊗ₜ[Γ(X, U)] t)

/-- Local freeness of rank one. -/
def IsLineBundle (M : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (M.restrict U.ι ≅ unit U.toScheme)

/-- The local rank may depend on the point. -/
def IsFiniteLocallyFree (M : X.Modules) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ),
    Nonempty (M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin n)))

def LineBundle (X : Scheme.{u}) := {M : X.Modules // IsLineBundle M}

def lineBundleIso (X : Scheme.{u}) : Setoid (LineBundle X) where
  r M N := Nonempty (M.val ≅ N.val)
  iseqv := ⟨fun M ↦ ⟨Iso.refl M.val⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ ↦ ⟨e ≪≫ f⟩⟩

/-- The isomorphism classes of line bundles. -/
def Pic (X : Scheme.{u}) := Quotient (lineBundleIso X)

def picClass (M : LineBundle X) : Pic X := Quotient.mk _ M

/-- Sections on an open of a sheaf of modules. -/
abbrev Section (M : X.Modules) (U : X.Opens) : Type u := Γ(M, U)


def restrictSection {M : X.Modules} {U V : X.Opens} (i : V ⟶ U) (s : Section M U) :
    Section M V := M.presheaf.map i.op s

/-- A global section viewed as a compatible family of sections. -/
def globalSectionFamily (M : X.Modules) (s : Section M ⊤) :
    (show SheafOfModules X.ringCatSheaf from M).sections where
  val U := M.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op s
  property {U V} f := by
    change M.presheaf.map f (M.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op s) =
      M.presheaf.map (homOfLE le_top : V.unop ⟶ ⊤).op s
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    congr 2

/-- Evaluation from the free sheaf on the indicated family of sections. -/
def sectionEvaluation (M : X.Modules) {ι : Type u} (s : ι → Section M ⊤) :
    (show X.Modules from SheafOfModules.free (R := X.ringCatSheaf) ι) ⟶ M :=
  (SheafOfModules.freeHomEquiv (show SheafOfModules X.ringCatSheaf from M)).symm
    (fun i ↦ globalSectionFamily M (s i))

def Generates (M : X.Modules) {ι : Type u} (s : ι → Section M ⊤) : Prop :=
  Epi (sectionEvaluation M s)

def GloballyGenerated (M : X.Modules) : Prop := Generates M (fun s : Section M ⊤ ↦ s)

/-- The section of the restriction to an open, over its top open. -/
def sectionOnOpen {M : X.Modules} {U : X.Opens} (s : Section M U) :
    Section (M.restrict U.ι) ⊤ :=
  (M.restrictAppIso U.ι ⊤).inv
    (M.presheaf.map (homOfLE (by simp) : U.ι ''ᵁ (⊤ : U.toScheme.Opens) ⟶ U).op s)

/-- The map sending the unit section to the given local section. -/
def sectionMap {M : X.Modules} {U : X.Opens} (s : Section M U) :
    unit U.toScheme ⟶ M.restrict U.ι :=
  (SheafOfModules.unitHomEquiv
    (show SheafOfModules U.toScheme.ringCatSheaf from M.restrict U.ι)).symm
    (globalSectionFamily _ (sectionOnOpen s))

/-- The union of the opens on which the given section is a frame. -/
def nonvanishing {M : X.Modules} {U : X.Opens} (s : Section M U) : X.Opens :=
  sSup {V | ∃ h : V ≤ U, IsIso (sectionMap (restrictSection (homOfLE h) s))}

/-- Nonnegative tensor powers, with the structure module in degree zero. -/
def tensorPower (M : X.Modules) : ℕ → X.Modules
  | 0 => unit X
  | n + 1 => tensor (tensorPower M n) M

/-- Additive morphisms of the restrictions to the category of opens below `U`. -/
abbrev AdditiveHomOn (M N : X.Modules) (U : X.Opens) :=
  (Over.forget U).op ⋙ M.presheaf ⟶ (Over.forget U).op ⋙ N.presheaf

/-- The component on a subopen, acting on a section over that subopen. -/
abbrev AdditiveHomOn.apply {M N : X.Modules} {U : X.Opens}
    (f : AdditiveHomOn M N U) (V : Over U) (m : Section M V.left) : Section N V.left :=
  f.app (op V) m

private def linearHomSubgroup (M N : X.Modules) (U : X.Opens) :
    AddSubgroup (AdditiveHomOn M N U) where
  carrier := {f | ∀ (V : Over U) (r : Γ(X, V.left)) (m : Section M V.left),
    AdditiveHomOn.apply f V (r • m) = r • AdditiveHomOn.apply f V m}
  zero_mem' := by
    intro V r m
    change (0 : Section N V.left) = r • 0
    simp
  add_mem' := by
    intro f g hf hg V r m
    change AdditiveHomOn.apply f V (r • m) + AdditiveHomOn.apply g V (r • m) =
      r • (AdditiveHomOn.apply f V m + AdditiveHomOn.apply g V m)
    rw [hf V r m, hg V r m, smul_add]
  neg_mem' := by
    intro f hf V r m
    change -AdditiveHomOn.apply f V (r • m) = r • (-AdditiveHomOn.apply f V m)
    rw [hf V r m, smul_neg]

/-- Morphisms of the restricted sheaves that are linear over the restricted structure sheaf. -/
abbrev HomOn (M N : X.Modules) (U : X.Opens) :=
  ↥(linearHomSubgroup M N U)

variable {M N : X.Modules} {U V W : X.Opens}

@[simp]
lemma HomOn.map_smul (f : HomOn M N U) (W : Over U) (r : Γ(X, W.left))
    (m : Section M W.left) :
    AdditiveHomOn.apply f.val W (r • m) = r • AdditiveHomOn.apply f.val W m :=
  f.property W r m

private def scalarOn (N : X.Modules) (U : X.Opens) (r : Γ(X, U)) : AdditiveHomOn N N U where
  app V := (N.smul (X.presheaf.map V.unop.hom.op r)).asHom
  naturality V W f := by
    apply AddCommGrpCat.ext
    intro (m : Section N V.unop.left)
    change X.presheaf.map W.unop.hom.op r • N.presheaf.map f.unop.left.op m =
      N.presheaf.map f.unop.left.op (X.presheaf.map V.unop.hom.op r • m)
    rw [N.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Over.w]

private def smulHomOn (r : Γ(X, U)) (f : HomOn M N U) : HomOn M N U :=
  ⟨f.val ≫ scalarOn N U r, by
    intro V a m
    change X.presheaf.map V.hom.op r • AdditiveHomOn.apply f.val V (a • m) =
      a • X.presheaf.map V.hom.op r • AdditiveHomOn.apply f.val V m
    rw [f.map_smul, smul_comm]⟩

private lemma homOn_ext (f g : HomOn M N U)
    (h : ∀ (V : Over U) (m : Section M V.left), AdditiveHomOn.apply f.val V m = AdditiveHomOn.apply g.val V m) :
    f = g :=
  Subtype.ext (NatTrans.ext (funext fun V ↦ AddCommGrpCat.ext (h V.unop)))

instance : Module Γ(X, U) (HomOn M N U) where
  smul := smulHomOn
  one_smul f := homOn_ext _ _ fun V m ↦ by
    change X.presheaf.map V.hom.op 1 • AdditiveHomOn.apply f.val V m = _
    simp
  mul_smul r s f := homOn_ext _ _ fun V m ↦ by
    change X.presheaf.map V.hom.op (r * s) • AdditiveHomOn.apply f.val V m =
      X.presheaf.map V.hom.op r • X.presheaf.map V.hom.op s • AdditiveHomOn.apply f.val V m
    rw [map_mul, mul_smul]
  smul_zero r := homOn_ext _ _ fun V m ↦ by
    change X.presheaf.map V.hom.op r • (0 : Section N V.left) = 0
    simp
  smul_add r f g := homOn_ext _ _ fun V m ↦ by
    change X.presheaf.map V.hom.op r • (AdditiveHomOn.apply f.val V m + AdditiveHomOn.apply g.val V m) =
      X.presheaf.map V.hom.op r • AdditiveHomOn.apply f.val V m +
        X.presheaf.map V.hom.op r • AdditiveHomOn.apply g.val V m
    rw [smul_add]
  add_smul r s f := homOn_ext _ _ fun V m ↦ by
    change X.presheaf.map V.hom.op (r + s) • AdditiveHomOn.apply f.val V m =
      X.presheaf.map V.hom.op r • AdditiveHomOn.apply f.val V m +
        X.presheaf.map V.hom.op s • AdditiveHomOn.apply f.val V m
    rw [map_add, add_smul]
  zero_smul f := homOn_ext _ _ fun V m ↦ by
    change X.presheaf.map V.hom.op 0 • AdditiveHomOn.apply f.val V m = 0
    simp

/-- Restriction of a local sheaf morphism along an open inclusion. -/
def HomOn.restrict (i : V ⟶ U) (f : HomOn M N U) : HomOn M N V :=
  ⟨(presheafHom M.presheaf N.presheaf).map i.op f.val,
    fun W r m ↦ f.map_smul ((Over.map i).obj W) r m⟩

/-- The underlying abelian presheaf of local linear morphisms. -/
def homAddPresheaf (M N : X.Modules) : TopCat.Presheaf Ab X where
  obj U := AddCommGrpCat.of (HomOn M N U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := HomOn.restrict i.unop
      map_zero' := homOn_ext _ _ fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ homOn_ext _ _ fun _ _ ↦ rfl }
  map_id _ := AddCommGrpCat.ext fun _ ↦ homOn_ext _ _ fun _ _ ↦ rfl
  map_comp _ _ := AddCommGrpCat.ext fun _ ↦ homOn_ext _ _ fun _ _ ↦ rfl

set_option backward.isDefEq.respectTransparency false in
/-- Presheaf of local linear morphisms. -/
def homPresheaf (M N : X.Modules) : X.PresheafOfModules :=
  letI (U : X.Opensᵒᵖ) : Module (X.ringCatSheaf.obj.obj U) ((homAddPresheaf M N).obj U) :=
    (inferInstance : Module Γ(X, U.unop) (HomOn M N U.unop))
  PresheafOfModules.ofPresheaf (homAddPresheaf M N) (by
      intro U V i r f
      apply homOn_ext
      intro W m
      let value : Section N W.left :=
        AdditiveHomOn.apply (show HomOn M N U.unop from f).val ((Over.map i.unop).obj W) m
      change X.presheaf.map (W.hom ≫ i.unop).op r • value =
        X.presheaf.map W.hom.op (X.presheaf.map i r) • value
      have h : X.presheaf.map W.hom.op (X.presheaf.map i r) =
          X.presheaf.map (W.hom ≫ i.unop).op r := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl
      rw [h])

/-- Internal Hom with the canonical map from the presheaf of local linear maps.
The latter already satisfies the sheaf condition. -/
def internalHom (M N : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (homPresheaf M N)

def dual (M : X.Modules) : X.Modules := internalHom M (unit X)

def intPower (M : X.Modules) : ℤ → X.Modules
  | .ofNat n => tensorPower M n
  | .negSucc n => tensorPower (dual M) (n + 1)

def ampleOpens (M : X.Modules) : Set X.Opens :=
  {U | IsAffineOpen U ∧ ∃ (n : ℕ) (_ : 0 < n) (s : Section (tensorPower M n) ⊤),
    nonvanishing s = U}

/-- Amplitude for a line bundle on a quasi-compact scheme. -/
def IsAmple [CompactSpace X] (L : LineBundle X) : Prop := Opens.IsBasis (ampleOpens L.val)

def homToSheaf (M N : X.Modules) : homPresheaf M N ⟶ (internalHom M N).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv _ _ (𝟙 _)

abbrev ModuleStalk (M : X.Modules) (x : X) := M.presheaf.stalk x
abbrev StalkRing (x : X) := X.presheaf.stalk x

instance (M : X.Modules) (x : X) : Module (StalkRing x) (ModuleStalk M x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) M.val x

def germ {M : X.Modules} {U : X.Opens} (x : X) (hx : x ∈ U) (s : Section M U) :
    ModuleStalk M x := M.presheaf.germ U x hx s

def GermGenerates {M : X.Modules} {U : X.Opens} (x : X) (hx : x ∈ U)
    (s : Section M U) : Prop :=
  Submodule.span (StalkRing x) {germ x hx s} = ⊤

/-- Reduction of the module stalk modulo the maximal ideal of the structure stalk. -/
abbrev residueFiber (M : X.Modules) (x : X) :=
  (ModuleStalk M x) ⧸
    (IsLocalRing.maximalIdeal (StalkRing x) • (⊤ : Submodule (StalkRing x) (ModuleStalk M x)))

def germInFiber {M : X.Modules} {U : X.Opens} (x : X) (hx : x ∈ U) (s : Section M U) :
    residueFiber M x :=
  Submodule.Quotient.mk (germ x hx s)

def HomSections : Prop :=
  ∀ (X : Scheme.{u}) (M N : X.Modules), IsIso (homToSheaf M N)

def UnitIsLineBundle : Prop := ∀ X : Scheme.{u}, IsLineBundle (unit X)

def TensorIsLineBundle : Prop :=
  ∀ (X : Scheme.{u}) (M N : X.Modules), IsLineBundle M → IsLineBundle N →
    IsLineBundle (tensor M N)

def DualIsLineBundle : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules), IsLineBundle M → IsLineBundle (dual M)

def PowerIsLineBundle : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules), IsLineBundle M → ∀ n : ℤ, IsLineBundle (intPower M n)

def PullbackIsLineBundle : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules), IsLineBundle M →
    IsLineBundle ((Scheme.Modules.pullback f).obj M)

def TensorRestriction : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (M N : Y.Modules),
    Nonempty ((tensor M N).restrict f ≅ tensor (M.restrict f) (N.restrict f))

def HomRestriction : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (M N : Y.Modules),
    Nonempty ((internalHom M N).restrict f ≅ internalHom (M.restrict f) (N.restrict f))

def PullbackUnit : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    Nonempty ((Scheme.Modules.pullback f).obj (unit Y) ≅ unit X)

def LinePullbackTensor : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules),
    IsLineBundle M → IsLineBundle N →
    Nonempty ((Scheme.Modules.pullback f).obj (tensor M N) ≅
      tensor ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N))

/-- The evaluation morphism is characterized by evaluation on local simple tensors. -/
def IsEvaluation (M N : X.Modules) (e : tensor (internalHom M N) M ⟶ N) : Prop :=
  ∀ (U : X.Opens) (a : HomOn M N U) (s : Section M U),
    e.app U (tensorSection (internalHom M N) M U ((homToSheaf M N).app (op U) a) s) =
      AdditiveHomOn.apply a.val (Over.mk (𝟙 U)) s

def Evaluation : Prop :=
  ∀ (X : Scheme.{u}) (M N : X.Modules), ∃! e, IsEvaluation M N e

def DualEvaluation : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules), IsLineBundle M →
    ∃ e : tensor (dual M) M ⟶ unit X, IsEvaluation M (unit X) e ∧ IsIso e

def TensorLaws : Prop :=
  ∀ (X : Scheme.{u}),
    (∀ M : X.Modules, Nonempty (tensor (unit X) M ≅ M)) ∧
    (∀ M N : X.Modules, Nonempty (tensor M N ≅ tensor N M)) ∧
    (∀ M N K : X.Modules, Nonempty (tensor (tensor M N) K ≅ tensor M (tensor N K)))

def PicGroup : Prop :=
  ∀ X : Scheme.{u}, ∃ G : CommGroup (Pic X),
    (∀ (h : IsLineBundle (unit X)), @One.one _ G.toOne = picClass ⟨unit X, h⟩) ∧
    (∀ (M N : LineBundle X) (h : IsLineBundle (tensor M.val N.val)),
      @Mul.mul _ G.toMul (picClass M) (picClass N) = picClass ⟨tensor M.val N.val, h⟩) ∧
    (∀ (M : LineBundle X) (h : IsLineBundle (dual M.val)),
      @Inv.inv _ G.toInv (picClass M) = picClass ⟨dual M.val, h⟩)

def PicPullback (group : ∀ X : Scheme.{u}, CommGroup (Pic X)) : Prop :=
  ∃ pull : ∀ {X Y : Scheme.{u}}, (X ⟶ Y) →
      @MonoidHom (Pic Y) (Pic X) (group Y).toMulOneClass.toMulOne (group X).toMulOneClass.toMulOne,
    (∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (M : LineBundle Y)
      (h : IsLineBundle ((Scheme.Modules.pullback f).obj M.val)),
        pull f (picClass M) = picClass ⟨(Scheme.Modules.pullback f).obj M.val, h⟩) ∧
    (∀ (X : Scheme.{u}) (M : Pic X), pull (𝟙 X) M = M) ∧
    (∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (M : Pic Z),
      pull (f ≫ g) M = pull f (pull g M))

def PicFunctorial : Prop :=
  ∃ group : ∀ X : Scheme.{u}, CommGroup (Pic X),
    (∀ (X : Scheme.{u}) (M N : LineBundle X) (h : IsLineBundle (tensor M.val N.val)),
      @Mul.mul _ (group X).toMul (picClass M) (picClass N) =
        picClass ⟨tensor M.val N.val, h⟩) ∧ PicPullback group

def SectionsAsMaps : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules) (U : X.Opens),
    Function.Bijective (sectionMap (M := M) (U := U))

def NonvanishingLe : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules) (U : X.Opens) (s : Section M U),
    nonvanishing s ≤ U

def NonvanishingTrivializes : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules) (U : X.Opens) (s : Section M U)
    (h : nonvanishing s ≤ U), IsIso (sectionMap (restrictSection (homOfLE h) s))

def NonvanishingGerm : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules), IsLineBundle M →
    ∀ (U : X.Opens) (s : Section M U) (x : X) (hx : x ∈ U),
      x ∈ nonvanishing s ↔ GermGenerates x hx s

def NonvanishingFiber : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules), IsLineBundle M →
    ∀ (U : X.Opens) (s : Section M U) (x : X) (hx : x ∈ U),
      x ∈ nonvanishing s ↔ germInFiber x hx s ≠ 0

def GenerationCover : Prop :=
  ∀ (X : Scheme.{u}) (L : LineBundle X) (ι : Type u) (s : ι → Section L.val ⊤),
    Generates L.val s ↔ (⨆ i, nonvanishing (s i)) = ⊤

def AmpleOpenIntersections : Prop :=
  ∀ (X : Scheme.{u}) (L : LineBundle X) (U V : X.Opens),
    U ∈ ampleOpens L.val → V ∈ ampleOpens L.val → IsAffineOpen (U ⊓ V)

def AmpleOpenCoverQuasiSeparated : Prop :=
  ∀ (X : Scheme.{u}) (L : LineBundle X),
    (∀ x : X, ∃ U ∈ ampleOpens L.val, x ∈ U) → QuasiSeparatedSpace X

-- Full types of the canonical definitions for independent checking.
def unitType := (X : Scheme.{u}) → X.Modules
def tensorType := {X : Scheme.{u}} → X.Modules → X.Modules → X.Modules
def tensorSectionType := {X : Scheme.{u}} → (M N : X.Modules) → (U : X.Opens) → Section M U → Section N U → Section (tensor M N) U
def IsLineBundleType := {X : Scheme.{u}} → X.Modules → Prop
def IsFiniteLocallyFreeType := {X : Scheme.{u}} → X.Modules → Prop
def LineBundleType := Scheme.{u} → Type (u + 1)
def PicType := Scheme.{u} → Type (u + 1)
def picClassType := {X : Scheme.{u}} → LineBundle X → Pic X
def SectionType := {X : Scheme.{u}} → X.Modules → X.Opens → Type u
def sectionMapType := {X : Scheme.{u}} → {M : X.Modules} → {U : X.Opens} → Section M U → (unit U.toScheme ⟶ M.restrict U.ι)
def GeneratesType := {X : Scheme.{u}} → (M : X.Modules) → {ι : Type u} → (ι → Section M ⊤) → Prop
def GloballyGeneratedType := {X : Scheme.{u}} → X.Modules → Prop
def nonvanishingType := {X : Scheme.{u}} → {M : X.Modules} → {U : X.Opens} → Section M U → X.Opens
def tensorPowerType := {X : Scheme.{u}} → X.Modules → ℕ → X.Modules
def internalHomType := {X : Scheme.{u}} → X.Modules → X.Modules → X.Modules
def dualType := {X : Scheme.{u}} → X.Modules → X.Modules
def intPowerType := {X : Scheme.{u}} → X.Modules → ℤ → X.Modules
def IsAmpleType := {X : Scheme.{u}} → [CompactSpace X] → LineBundle X → Prop

end

end SchemeFoundations.LineBundleSpecs
