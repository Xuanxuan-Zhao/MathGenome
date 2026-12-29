import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SolutionComplex
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SheafInjectives
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.OperatorSheaf

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 Opposite CategoryTheory.Limits
universe u
namespace JointExpansions.AN19
open SolutionSpec SheafSpec

abbrev sol := @SolutionSpec.sol.{u}

namespace Solution
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {U V : Opens X}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

abbrev germ (x : U) := (TopCat.Presheaf.germ O.ring.obj U x.val x.property).hom

lemma constant_eval (c : ℂ) : O.eval ⊤ (OperatorSpec.constant O c) = fun _ => c := by
  unfold OperatorSpec.constant
  exact Exists.choose_spec (p := fun a => O.eval ⊤ a = fun _ => c) _

def constRing : ℂ →+* Scalars O.ring ⊤ where
  toFun := OperatorSpec.constant O
  map_zero' := O.inj _ (by rw [constant_eval, map_zero]; rfl)
  map_one' := O.inj _ (by rw [constant_eval, map_one]; rfl)
  map_mul' c d := O.inj _ (by rw [constant_eval, map_mul, constant_eval, constant_eval]; rfl)
  map_add' c d := O.inj _ (by rw [constant_eval, map_add, constant_eval, constant_eval]; rfl)

def cg (x : X) := (TopCat.Presheaf.germ O.ring.obj ⊤ x trivial).hom.comp (constRing O)

lemma constant_res (x : U) (c : ℂ) :
    germ O x (O.ring.obj.map (homOfLE (le_top : U ≤ ⊤)).op (constRing O c)) = cg O x.val c :=
  TopCat.Presheaf.germ_res_apply O.ring.obj _ _ _ _

lemma central_germ (x : X) (c : ℂ) (a : OperatorSpec.Germ O x) :
    cg O x c * a = a * cg O x c := by
  obtain ⟨U,hx,t,rfl⟩ := TopCat.Presheaf.exists_germ_eq O.ring.obj a
  let y : U := ⟨x,hx⟩
  change cg O y.val c * germ O y t = germ O y t * cg O y.val c
  rw [← constant_res O y, ← map_mul, ← map_mul]
  congr 1
  apply O.inj U
  rw [map_mul, map_mul, mul_comm]

def constOp (U : Opens X) (c : ℂ) : OperatorSpec.operators O U :=
  ⟨fun x => AddMonoid.End.mulLeft (cg O x.val c),
   by
    change (OperatorSpec.bounded O).sheafify.pred (U := U) (fun x => AddMonoid.End.mulLeft (cg O x.val c))
    apply TopCat.PrelocalPredicate.sheafifyOf (P := OperatorSpec.bounded O)
    refine ⟨⟨?_, ?_⟩, 1, ?_⟩
    · intro x d a
      change cg O x.val c * (cg O x.val d * a) = cg O x.val d * (cg O x.val c * a)
      rw [← mul_assoc, ← mul_assoc, central_germ O x.val c]
    · intro V i t
      refine ⟨O.ring.obj.map (homOfLE le_top).op (constRing O c) * t, fun x => ?_⟩
      change cg O x.val c * germ O x t = germ O x (_ * t)
      rw [map_mul, constant_res]
    · intro x a
      change _ - _ = (0 : OperatorSpec.Action O x.val)
      apply sub_eq_zero.mpr
      ext b
      change cg O x.val c * (a * b) = a * (cg O x.val c * b)
      rw [← mul_assoc, ← mul_assoc, central_germ O x.val c]⟩

def central : CentralScalars (OperatorSpec.operatorSheaf O) where
  scalar U := {
    toFun := constOp O U
    map_zero' := by
      apply Subtype.ext; funext x; ext a
      change cg O x.val 0 * a = 0
      rw [map_zero, zero_mul]
    map_one' := by
      apply Subtype.ext; funext x; ext a
      change cg O x.val 1 * a = a
      rw [map_one, one_mul]
    map_add' := by
      intro c d; apply Subtype.ext; funext x; ext a
      change cg O x.val (c+d) * a = cg O x.val c * a + cg O x.val d * a
      rw [map_add, add_mul]
    map_mul' := by
      intro c d; apply Subtype.ext; funext x; ext a
      change cg O x.val (c*d) * a = cg O x.val c * (cg O x.val d * a)
      rw [map_mul, mul_assoc] }
  natural _ _ := rfl
  central U c P := by
    apply Subtype.ext
    funext x
    ext a
    exact ((operator_regular O P).1 x c a).symm

def act (P : OperatorSpec.operators O U) (t : Scalars O.ring U) : Scalars O.ring U :=
  ((operator_regular O P).2 (𝟙 U) t).choose

lemma act_germ (P : OperatorSpec.operators O U) (t : Scalars O.ring U) (x : U) :
    germ O x (act O P t) = P.val x (germ O x t) :=
  (((operator_regular O P).2 (𝟙 U) t).choose_spec x).symm

lemma germ_ext {a b : Scalars O.ring U} (h : ∀ x : U, germ O x a = germ O x b) : a = b :=
  TopCat.Presheaf.section_ext O.ring U a b (fun x hx => h ⟨x,hx⟩)

@[instance_reducible] def action (U : Opens X) : Module (OperatorSpec.operators O U) (Scalars O.ring U) where
  smul := act O
  one_smul := by
    intro t
    apply germ_ext O; intro x
    exact act_germ O 1 t x
  mul_smul := by
    intro P Q t
    apply germ_ext O; intro x
    change germ O x (act O (P*Q) t) = germ O x (act O P (act O Q t))
    rw [act_germ, act_germ, act_germ]; rfl
  smul_zero := by
    intro P
    apply germ_ext O; intro x
    change germ O x (act O P 0) = germ O x 0
    rw [act_germ, map_zero, map_zero]
  smul_add := by
    intro P t u
    apply germ_ext O; intro x
    change germ O x (act O P (t+u)) = germ O x (act O P t + act O P u)
    rw [act_germ, map_add, map_add, map_add, act_germ, act_germ]
  zero_smul := by
    intro t
    apply germ_ext O; intro x
    change germ O x (act O 0 t) = germ O x 0
    rw [act_germ, map_zero]; rfl
  add_smul := by
    intro P Q t
    apply germ_ext O; intro x
    change germ O x (act O (P+Q) t) = germ O x (act O P t + act O Q t)
    rw [act_germ, map_add, act_germ, act_germ]; rfl

lemma act_res (i : V ⟶ U) (P : OperatorSpec.operators O U) (t : Scalars O.ring U) :
    O.ring.obj.map i.op (act O P t) =
      act O (OperatorSpec.restrictOp O i P) (O.ring.obj.map i.op t) := by
  apply germ_ext O; intro x
  have h (u : Scalars O.ring U) : germ O x (O.ring.obj.map i.op u) = germ O (i x) u :=
    TopCat.Presheaf.germ_res_apply O.ring.obj i _ _ _
  rw [h, act_germ, act_germ, h]; rfl

def bundle (U : Opens X) : ModuleCat (Scalars (OperatorSpec.operatorSheaf O) U) :=
  letI := action O U
  ModuleCat.of (OperatorSpec.operators O U) (Scalars O.ring U)

def functions : Modules (OperatorSpec.operatorSheaf O) where
  val := {
    obj U := bundle O U.unop
    map {U V} i := ModuleCat.ofHom (X := bundle O U.unop)
      (Y := (ModuleCat.restrictScalars ((OperatorSpec.operatorSheaf O).obj.map i).hom).obj
        (bundle O V.unop)) {
        toFun := fun x => O.ring.obj.map i x
        map_add' := fun x y => map_add (O.ring.obj.map i).hom x y
        map_smul' := fun P t => act_res O i.unop P t }
    map_id U := by
      ext x
      exact ConcreteCategory.congr_hom (O.ring.obj.map_id U) x
    map_comp i j := by
      ext x
      exact ConcreteCategory.congr_hom (O.ring.obj.map_comp i j) x }
  isSheaf := (SheafOfModules.unit O.ring).isSheaf

def target : Target O where
  scalars := central O
  constants _ _ _ := rfl
  obj := functions O
  sections _ := AddEquiv.refl _
  natural _ _ := rfl
  action _ P t x := act_germ O P t x

end Solution

theorem solutionTargetExists : SolutionSpec.targetExists.{u} := by
  intro X A O
  let := enoughInjectivesModules (OperatorSpec.operatorSheaf O)
  exact ⟨Solution.target O, ⟨injectiveResolution _⟩⟩

namespace Solution
open HomologicalComplex₂

section
variable {C : Type*} [Category* C] [Preadditive C]
  (K : HomologicalComplex₂ C up up)

lemma hasTotal [HasFiniteCoproducts C] : K.HasTotal up := by
  intro n
  let S := (up.π up up ⁻¹' {n})
  have h (p : S) : p.val.1 + p.val.2 = n := p.property
  let f : S → Fin (n+1) := fun p => ⟨p.val.1, by have := h p; omega⟩
  have : Finite S := Finite.of_injective f (by
    intro a b e
    have he : a.val.1 = b.val.1 := congrArg Fin.val e
    have := h a
    have := h b
    exact Subtype.ext (Prod.ext he (by omega)))
  infer_instance

variable [K.HasTotal up]
set_option backward.isDefEq.respectTransparency false
lemma total_d (p q n : ℕ) (h : p+q=n) :
    K.ιTotal up p q n h ≫ (K.total up).d n (n+1) =
      (K.d p (p+1)).f q ≫ K.ιTotal up (p+1) q (n+1) (show p+1+q=n+1 by omega) +
      ((-1 : ℤˣ)^p) • ((K.X p).d q (q+1) ≫ K.ιTotal up p (q+1) (n+1)
        (show p+(q+1)=n+1 by omega)) := by
  change _ ≫ (K.D₁ up n (n+1) + K.D₂ up n (n+1)) = _
  rw [Preadditive.comp_add, ι_D₁, ι_D₂,
    K.d₁_eq up (show up.Rel p (p+1) from rfl) q (n+1) (show p+1+q=n+1 by omega),
    K.d₂_eq up p (show up.Rel q (q+1) from rfl) (n+1) (show p+(q+1)=n+1 by omega),
    show ComplexShape.ε₁ up up up (p,q) = 1 from rfl, one_smul]
  rfl

variable (B : CochainComplex C ℕ)

def columnMap (f : ∀ n, B.X n ⟶ (K.X 0).X n)
    (hz : ∀ n, f n ≫ (K.d 0 1).f n = 0)
    (hc : ∀ n, f n ≫ (K.X 0).d n (n+1) = B.d n (n+1) ≫ f (n+1)) :
    B ⟶ K.total up where
  f n := f n ≫ K.ιTotal up 0 n n (Nat.zero_add n)
  comm' i j h := by
    change i+1=j at h
    subst j
    rw [Category.assoc, total_d, pow_zero, one_smul, Preadditive.comp_add,
      ← Category.assoc, hz, zero_comp, zero_add, ← Category.assoc, hc, Category.assoc]

def rowMap (f : ∀ n, B.X n ⟶ (K.X n).X 0)
    (hz : ∀ n, f n ≫ (K.X n).d 0 1 = 0)
    (hc : ∀ n, f n ≫ (K.d n (n+1)).f 0 = B.d n (n+1) ≫ f (n+1)) :
    B ⟶ K.total up where
  f n := f n ≫ K.ιTotal up n 0 n (Nat.add_zero n)
  comm' i j h := by
    change i+1=j at h
    subst j
    rw [Category.assoc, total_d, Preadditive.comp_add, Linear.comp_units_smul,
      ← Category.assoc, hc, ← Category.assoc (f i), hz, zero_comp, smul_zero, add_zero,
      Category.assoc]
end

variable {X : TopCat.{u}} {R : Rings X} (s : CentralScalars R) {M N : Modules R}
    (P : Resolution M) (I : InjectiveResolution N)

local instance vectorFiltered : PreservesFilteredColimits (forget (ModuleCat.{u} ℂ)) :=
  inferInstanceAs (PreservesFilteredColimits (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u} ⋙ forget _))

theorem totalExists : (double s P.P I.cocomplex).HasTotal up :=
  hasTotal _

variable [(double s P.P I.cocomplex).HasTotal up]

def fromDerived : derived s M I ⟶ (double s P.P I.cocomplex).total up :=
  columnMap _ _ (fun n => pre s P.aug (I.cocomplex.X n))
    (by
      intro n
      change pre s P.aug _ ≫ pre s (P.P.d 1 0) _ = _
      rw [pre_comp, P.zero, pre_zero]; rfl)
    (fun _ => SolutionSpec.comm _ _ _)

def fromOrdinary : ordinary s P.P N ⟶ (double s P.P I.cocomplex).total up :=
  rowMap _ _ (fun n => post s (P.P.X n) (I.ι.f 0))
    (by
      intro n
      change post s (P.P.X n) (I.ι.f 0) ≫ post s _ (I.cocomplex.d 0 1) = _
      rw [post_comp, I.ι_f_zero_comp_complex_d, post_zero]; rfl)
    (fun _ => (SolutionSpec.comm _ _ _).symm)

end Solution
end JointExpansions.AN19

namespace JointExpansions.AN19.Solution
open SolutionSpec SheafSpec
variable {X : TopCat.{u}} (R : Rings X) (U : Opens X)

lemma cocontinuous : U.isOpenEmbedding.functor.IsCocontinuous
    (Opens.grothendieckTopology ((Opens.toTopCat X).obj U)) (Opens.grothendieckTopology X) where
  cover_lift {V S} h := by
    intro x hx
    obtain ⟨W,i,hi,hw⟩ := h x.val ⟨x,hx,rfl⟩
    let B := V ⊓ (Opens.map U.inclusion').obj W
    let j : U.isOpenEmbedding.functor.obj B ⟶ W := homOfLE (by
      rintro _ ⟨y,hy,rfl⟩
      exact hy.2)
    refine ⟨B, homOfLE inf_le_left, ?_, hx, hw⟩
    change S (U.isOpenEmbedding.functor.map _)
    exact (Subsingleton.elim (j ≫ i) _ ▸ S.downward_closed hi j : S _)

instance restrictionLeft : (restrictModules R U).IsLeftAdjoint := by
  let : U.isOpenEmbedding.functor.IsLeftAdjoint :=
    U.isOpenEmbedding.isOpenMap.adjunction.isLeftAdjoint
  let := cocontinuous U
  let := U.isOpenEmbedding.functor_isContinuous
  unfold restrictModules
  infer_instance

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
instance restrictionLimits : PreservesFiniteLimits (restrictModules R U) := by
  let F := SheafOfModules.toSheaf.{u} R ⋙ sheafToPresheaf _ _
  let G := (CategoryTheory.Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj
    U.isOpenEmbedding.functor.op
  let H := restrictModules R U ⋙ SheafOfModules.toSheaf (ringOn R U)
  have : PreservesFiniteLimits (H ⋙ sheafToPresheaf _ _) := preservesFiniteLimits_of_natIso
    (show F ⋙ G ≅ H ⋙ sheafToPresheaf _ _ from NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp; rfl))
  have : PreservesFiniteLimits H := preservesFiniteLimits_of_reflects_of_preserves H (sheafToPresheaf _ _)
  exact preservesFiniteLimits_of_reflects_of_preserves _ (SheafOfModules.toSheaf (ringOn R U))

instance restrictionAdd : (restrictModules R U).Additive where
  map_add := by intros; rfl

def restricted {N : Modules R} (I : InjectiveResolution N) :
    InjectiveResolution ((restrictModules R U).obj N) where
  cocomplex := ((restrictModules R U).mapHomologicalComplex up).obj I.cocomplex
  injective n := by
    let := restrictModules_preservesInjectives R U
    exact (restrictModules R U).injective_obj_of_injective (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex (restrictModules R U) up 0).inv.app N ≫
    ((restrictModules R U).mapHomologicalComplex up).map I.ι
  quasiIso := by
    have := HomologicalComplex.quasiIso_map_of_preservesHomology I.ι (restrictModules R U)
    exact quasiIso_comp _ _
end JointExpansions.AN19.Solution

namespace JointExpansions.AN19.Solution
open SolutionSpec SheafSpec PresheafOfModules
open private OpenExtension.lift imageClosed from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SheafInjectives
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

lemma cut_bijective {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [F.Full] (h : Function.Bijective F.op.obj)
    (R : Dᵒᵖ ⥤ RingCat.{u}) (E I : PresheafOfModules.{u} R) :
    Function.Bijective ((pushforward₀ F R).map (X := E) (Y := I)) := by
  constructor
  · intro f g e
    apply PresheafOfModules.hom_ext
    intro B
    obtain ⟨A,rfl⟩ := h.2 B
    exact congrArg (fun k => PresheafOfModules.Hom.app k A) e
  · intro f
    exact OpenExtension.lift F h.1 (fun {_ B} _ => h.2 B) R (E := E) (I := I)
      (fun B e => (e (h.2 B)).elim) f

variable {X : TopCat.{u}} (U : Opens X)
abbrev subspace := (Opens.toTopCat X).obj U
abbrev inc := U.isOpenEmbedding.functor

lemma over_left_inj {Y : TopCat.{u}} {V : Opens Y} : Function.Injective (fun a : Over V => a.left) := by
  rintro ⟨A,⟨⟩,f⟩ ⟨B,⟨⟩,g⟩ (h : A = B)
  subst B
  cases Subsingleton.elim f g
  rfl

lemma post_bijective (V : Opens (subspace U)) :
    Function.Bijective (Over.post (X := V) (inc U)).op.obj := by
  have : Mono U.inclusion' := (TopCat.mono_iff_injective _).mpr U.isOpenEmbedding.injective
  constructor
  · intro A B h
    apply unop_injective
    apply over_left_inj
    exact U.isOpenEmbedding.functor_obj_injective (congrArg (fun a => a.unop.left) h)
  · intro B
    obtain ⟨W,hW⟩ := imageClosed U B.unop.hom.op
    have e : (inc U).obj W.unop = B.unop.left := congrArg unop hW
    let i : W.unop ⟶ V := (inc U).preimage (eqToHom e ≫ B.unop.hom)
    refine ⟨op (Over.mk i), ?_⟩
    apply unop_injective
    apply over_left_inj
    exact e

variable {R : Rings X} (s : CentralScalars R)
local instance vectorFiltered' : PreservesFilteredColimits (forget (ModuleCat.{u} ℂ)) :=
  inferInstanceAs (PreservesFilteredColimits (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u} ⋙ forget _))

abbrev whisk := (CategoryTheory.Functor.whiskeringLeft _ _ (ModuleCat.{u} ℂ)).obj (inc U).op

def cutMap (M N : Modules R) : (whisk U).obj (homPresheaf s M N) ⟶
    homPresheaf (scalarsOn s U) ((restrictModules R U).obj M) ((restrictModules R U).obj N) where
  app V := ModuleCat.ofHom
    (X := space s M N ((inc U).obj V.unop))
    (Y := space (scalarsOn s U) ((restrictModules R U).obj M) ((restrictModules R U).obj N) V.unop) {
      toFun := fun a => (pushforward₀ (Over.post (X := V.unop) (inc U))
        ((Over.forget ((inc U).obj V.unop)).op ⋙ R.obj)).map
          (a : H M N ((inc U).obj V.unop))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

instance cutIso (M N : Modules R) : IsIso (cutMap U s M N) := by
  have : Mono U.inclusion' := (TopCat.mono_iff_injective _).mpr U.isOpenEmbedding.injective
  rw [NatTrans.isIso_iff_isIso_app]
  intro V
  rw [ConcreteCategory.isIso_iff_bijective]
  exact cut_bijective _ (post_bijective U V.unop)
    ((Over.forget ((inc U).obj V.unop)).op ⋙ R.obj)
    ((cut R _).obj M) ((cut R _).obj N)

abbrev J (X : TopCat.{u}) := Opens.grothendieckTopology X
abbrev VecPre (X : TopCat.{u}) := X.Presheaf (ModuleCat.{u} ℂ)
abbrev adj (X : TopCat.{u}) := sheafificationAdjunction (J X) (ModuleCat.{u} ℂ)

def restrictSh (P : VecPre X) :
    (sh (subspace U)).obj ((whisk U).obj P) ⟶ (restrictVectors X U).obj ((sh X).obj P) :=
  (sh (subspace U)).map ((whisk U).map (toSheafify (J X) P)) ≫
    (adj (subspace U)).counit.app ((restrictVectors X U).obj ((sh X).obj P))

instance restrictSh_iso (P : VecPre X) : IsIso (restrictSh U P) := by
  have := cocontinuous U
  have h : (J (subspace U)).W ((whisk U).map (toSheafify (J X) P)) := by
    have hi := Presheaf.isLocallyInjective_whisker (J (subspace U)) (J X) (inc U) (toSheafify (J X) P)
    have hs := Presheaf.isLocallySurjective_whisker (J (subspace U)) (J X) (inc U) (toSheafify (J X) P)
    exact ((J (subspace U)).W_iff_isLocallyBijective _).mpr ⟨hi,hs⟩
  have := ((J (subspace U)).W_iff _).mp h
  unfold restrictSh
  infer_instance

lemma restrictSh_nat {P Q : VecPre X} (f : P ⟶ Q) :
    restrictSh U P ≫ (restrictVectors X U).map ((sh X).map f) =
      (sh (subspace U)).map ((whisk U).map f) ≫ restrictSh U Q := by
  let g := (restrictVectors X U).map ((sh X).map f)
  have e := (adj (subspace U)).counit.naturality g
  unfold restrictSh
  change (sh (subspace U)).map ((whisk U).map (sheafifyMap (J X) f)) ≫
    (adj (subspace U)).counit.app ((restrictVectors X U).obj ((sh X).obj Q)) =
    (adj (subspace U)).counit.app ((restrictVectors X U).obj ((sh X).obj P)) ≫
      (restrictVectors X U).map ((sh X).map f) at e
  erw [Category.assoc, ← e, ← Category.assoc, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp (sh (subspace U)),
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, toSheafify_naturality]

def onOpen (M N : Modules R) :
    (restrictVectors X U).obj (ihom s M N) ≅
    ihom (scalarsOn s U) ((restrictModules R U).obj M) ((restrictModules R U).obj N) :=
  (asIso (restrictSh U (homPresheaf s M N))).symm ≪≫ (sh (subspace U)).mapIso
    (asIso (cutMap U s M N))

lemma onOpen_nat (M : Modules R) {N L : Modules R} (g : N ⟶ L) :
    (onOpen U s M N).hom ≫ post (scalarsOn s U) ((restrictModules R U).obj M)
      ((restrictModules R U).map g) =
    (restrictVectors X U).map (post s M g) ≫ (onOpen U s M L).hom := by
  have h : cutMap U s M N ≫ post₀ (scalarsOn s U) ((restrictModules R U).obj M)
      ((restrictModules R U).map g) = (whisk U).map (post₀ s M g) ≫ cutMap U s M L := rfl
  apply (cancel_epi (restrictSh U (homPresheaf s M N))).mp
  unfold post onOpen
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, CategoryTheory.Functor.mapIso_hom,
    asIso_hom, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp, restrictSh_nat]
  erw [Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h]

end JointExpansions.AN19.Solution

namespace JointExpansions.AN19
open Solution SolutionSpec SheafSpec
theorem solutionRestriction : SolutionSpec.restriction.{u} := by
  intro X R s M N I U
  refine ⟨restricted R U I, ⟨HomologicalComplex.Hom.isoOfComponents
    (fun n => onOpen U s M (I.cocomplex.X n)) ?_⟩⟩
  intro i j _
  exact onOpen_nat U s M (I.cocomplex.d i j)
end JointExpansions.AN19

open CategoryTheory TopologicalSpace FourVolumes.AN05 Opposite CategoryTheory.Limits
namespace JointExpansions.AN19.Solution
open SolutionSpec SheafSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {X : TopCat.{u}} (U : Opens X) {R : Rings X} (s : CentralScalars R)
open private imageClosed from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SheafInjectives

def belowOpen : Opens (subspace U) ⥤ Over U :=
  Over.lift (inc U) { app V := homOfLE (by rintro x ⟨y,_,rfl⟩; exact y.property) }

lemma belowBij : Function.Bijective (belowOpen U).op.obj := by
  have : Mono U.inclusion' := (TopCat.mono_iff_injective _).mpr U.isOpenEmbedding.injective
  constructor
  · intro A B h
    apply unop_injective
    exact U.isOpenEmbedding.functor_obj_injective (congrArg (fun a => a.unop.left) h)
  · intro B
    let V := (Opens.map U.inclusion').obj B.unop.left
    refine ⟨op V, unop_injective (over_left_inj ?_)⟩
    change (inc U).obj V = B.unop.left
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,B.unop.hom.le hx⟩,hx,rfl⟩

instance belowFull : (belowOpen U).Full where
  map_surjective {A B} f := by
    have : Mono U.inclusion' := (TopCat.mono_iff_injective _).mpr U.isOpenEmbedding.injective
    exact ⟨(inc U).preimage f.left, by ext; apply Subsingleton.elim⟩

variable {M N L : Modules R}
def toRestricted (f : H M N U) :
    (restrictModules R U).obj M ⟶ (restrictModules R U).obj N :=
  ⟨(PresheafOfModules.pushforward₀ (belowOpen U) ((Over.forget U).op ⋙ R.obj)).map f⟩

lemma onBij : Function.Bijective (toRestricted U (M := M) (N := N)) := by
  have h := cut_bijective _ (belowBij U) ((Over.forget U).op ⋙ R.obj)
    ((cut R U).obj M) ((cut R U).obj N)
  constructor
  · intro f g e
    exact h.1 (congrArg SheafOfModules.Hom.val e)
  · intro f
    obtain ⟨g,hg⟩ := h.2 f.val
    exact ⟨g, SheafOfModules.hom_ext hg⟩

theorem pre_exact_local (S : ShortComplex (Modules R)) (hS : S.Exact)
    (N : Modules R) [Injective N] (a : H S.X₂ N U) (ha : (cut R U).map S.f ≫ a = 0) :
    ∃ b : H S.X₃ N U, (cut R U).map S.g ≫ b = a := by
  let := restrictModules_preservesInjectives R U
  have h := hS.map (restrictModules R U)
  have e : (S.map (restrictModules R U)).f ≫ toRestricted U a = 0 :=
    congrArg (toRestricted U) ha
  obtain ⟨b,hb⟩ := (onBij U).2 (h.descToInjective (toRestricted U a) e)
  refine ⟨b, (onBij U).1 ?_⟩
  change (S.map (restrictModules R U)).g ≫ toRestricted U b = _
  rw [hb, h.comp_descToInjective]

local instance vf : PreservesFilteredColimits (forget (ModuleCat.{u} ℂ)) :=
  inferInstanceAs (PreservesFilteredColimits (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u} ⋙ forget _))

lemma exact_of_eval (S : ShortComplex ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} ℂ))
    (h : ∀ V, (S.map ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} ℂ)).obj V)).Exact) : S.Exact := by
  rw [S.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext V
  have hz := ((S.map ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} ℂ)).obj V)).exact_iff_isZero_homology).mp (h V)
  exact (IsZero.iff_id_eq_zero _).mp (IsZero.of_iso hz (S.mapHomologyIso ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} ℂ)).obj V)).symm)

def preComplex (S : ShortComplex (Modules R)) (N : Modules R) : ShortComplex ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} ℂ) :=
  ShortComplex.mk (pre₀ s S.g N) (pre₀ s S.f N) (by
    have h : pre₀ s S.g N ≫ pre₀ s S.f N = pre₀ s (S.f ≫ S.g) N := rfl
    rw [h,S.zero]
    apply NatTrans.ext; funext V; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact zero_comp (f := (x : H S.X₃ N V.unop)))

theorem pre_exact (S : ShortComplex (Modules R)) (hS : S.Exact)
    (N : Modules R) [Injective N] :
    (ShortComplex.mk (pre s S.g N) (pre s S.f N)
      (by rw [pre_comp, S.zero, pre_zero])).Exact := by
  have h : (preComplex s S N).Exact := by
    apply exact_of_eval
    intro V
    rw [ShortComplex.moduleCat_exact_iff]
    intro a ha
    exact pre_exact_local V.unop S hS N a ha
  exact h.map (sh X)

theorem pre_mono (f : M ⟶ L) [Epi f] (N : Modules R) : Mono (pre s f N) := by
  have h : Mono (pre₀ s f N) := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ ?_
    intro V
    rw [ModuleCat.mono_iff_injective]
    intro a b e
    apply (onBij V.unop (M := L) (N := N)).1
    apply (cancel_epi ((restrictModules R V.unop).map f)).mp
    exact congrArg (toRestricted V.unop (M := M) (N := N)) e
  exact (sh X).map_mono (pre₀ s f N)
end JointExpansions.AN19.Solution

open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace JointExpansions.AN19.Solution
section Edge
variable {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
local notation "uN" => ComplexShape.up ℕ
variable {B T : CochainComplex C ℕ} (f : B ⟶ T)

lemma exact_test (S : ShortComplex C)
    (h : ∀ (J : C) [Injective J] (a : S.X₂ ⟶ J), S.f ≫ a = 0 →
      ∃ b : S.X₃ ⟶ J, S.g ≫ b = a) : S.Exact := by
  rw [S.exact_iff_iCycles_pOpcycles_zero, ← cancel_mono (Injective.ι S.opcycles)]
  obtain ⟨b,hb⟩ := h _ (S.pOpcycles ≫ Injective.ι _) (by simp)
  rw [Category.assoc, ← hb, ← Category.assoc]
  simp

lemma quasi_test (hm : ∀ n, Mono (f.f n))
    (h : ∀ (n : ℕ) (J : C) [Injective J] (a : T.X n ⟶ J), f.f n ≫ a = 0 →
      (∀ k, k+1=n → T.d k n ≫ a = 0) →
      ∃ b : T.X (n+1) ⟶ J, f.f (n+1) ≫ b = 0 ∧ T.d n (n+1) ≫ b = a) : QuasiIso f := by
  let S := ShortComplex.cokernelSequence f
  have hf := mono_of_mono_f f hm
  have hs : S.ShortExact := { exact := ShortComplex.cokernelSequence_exact f, mono_f := hf, epi_g := by unfold S; infer_instance }
  have hz (n : ℕ) : IsZero (S.X₃.homology n) := by
    rw [← exactAt_iff_isZero_homology, exactAt_iff' _ ((uN).prev n) n (n+1) rfl
      (CochainComplex.next _ _)]
    apply exact_test
    intro J _ a ha
    have e (m : ℕ) := (shortExact_iff_degreewise_shortExact S).mp hs m
    obtain ⟨b,hb,hb'⟩ := h n J (S.g.f n ≫ a) (by
      erw [← Category.assoc]
      have eq : f.f n ≫ S.g.f n = 0 := congrArg (fun g => HomologicalComplex.Hom.f g n) S.zero
      erw [eq, zero_comp]) (by
        intro k hk
        have eq : (uN).prev n = k := hk ▸ CochainComplex.prev_nat_succ k
        subst k
        change S.X₂.d _ _ ≫ _ = _
        erw [← Category.assoc, ← S.g.comm, Category.assoc]
        exact (congrArg (S.g.f _ ≫ ·) ha).trans comp_zero)
    let c := (e (n+1)).exact.descToInjective b hb
    have hc : S.g.f (n+1) ≫ c = b := (e (n+1)).exact.comp_descToInjective b hb
    refine ⟨c, ?_⟩
    have : Epi (S.g.f n) := (e n).epi_g
    apply (cancel_epi (S.g.f n)).mp
    change S.g.f n ≫ S.X₃.d n (n+1) ≫ c = _
    erw [← Category.assoc, S.g.comm, Category.assoc, hc]
    exact hb'
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Epi (homologyMap f i) := (hs.homology_exact₂ i).epi_f ((hz i).eq_of_tgt _ _)
  have : Mono (homologyMap f i) := by
    cases i with
    | zero => exact mono_homologyMap_of_mono_of_not_rel f 0 (by simp)
    | succ i => exact (hs.homology_exact₁ i (i+1) rfl).mono_g ((hz i).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- Criterion for a first-quadrant total complex. The first index is
the direction in which the augmented complexes are exact. -/
lemma edge_quasi
    (A : ℕ → ℕ → C) (j : ∀ p q n, p+q=n → (A p q ⟶ T.X n))
    (ext : ∀ n (J : C) (a : T.X n ⟶ J), (∀ p q h, j p q n h ≫ a = 0) → a = 0)
    (desc : ∀ n (J : C) (g : ∀ p q, p+q=n → (A p q ⟶ J)),
      ∃ b : T.X n ⟶ J, ∀ p q h, j p q n h ≫ b = g p q h)
    (d : ∀ p q, A p q ⟶ A (p+1) q) (e : ∀ p q, A p q ⟶ A p (q+1))
    (u v : ℕ → ℕ → ℤˣ)
    (hd : ∀ p q n (h : p+q=n), j p q n h ≫ T.d n (n+1) =
      u p q • (d p q ≫ j (p+1) q (n+1) (by omega)) +
      v p q • (e p q ≫ j p (q+1) (n+1) (by omega)))
    (a : ∀ n, B.X n ⟶ A 0 n) (ha : ∀ n, f.f n = a n ≫ j 0 n n (Nat.zero_add n))
    (hm : ∀ n, Mono (a n))
    (z : ∀ n, a n ≫ d 0 n = 0)
    (h0 : ∀ n, (ShortComplex.mk _ _ (z n)).Exact)
    (zz : ∀ p q, d p q ≫ d (p+1) q = 0)
    (hs : ∀ p q, (ShortComplex.mk _ _ (zz p q)).Exact) : QuasiIso f := by
  have single (p q n : ℕ) (h : p+q=n) (J : C) (x : A p q ⟶ J) :
      ∃ b : T.X n ⟶ J, j p q n h ≫ b = x ∧
        ∀ r s k, q < s → j r s n k ≫ b = 0 := by
    let g (r s : ℕ) (_ : r+s=n) : A r s ⟶ J :=
      if h' : r = p ∧ s = q then eqToHom (by rw [h'.1, h'.2]) ≫ x else 0
    obtain ⟨b,hb⟩ := desc n J g
    refine ⟨b, by rw [hb]; simp [g], ?_⟩
    intro r s k hk
    rw [hb, show g r s k = 0 from dite_eq_right (by omega)]
  apply quasi_test
  · intro n
    obtain ⟨b,hb,-⟩ := single 0 n n (Nat.zero_add n) _ (𝟙 _)
    have : Mono (j 0 n n (Nat.zero_add n)) := mono_of_mono_fac hb
    rw [ha]
    infer_instance
  intro n J _ x hx hc
  suffices aux : ∀ m : ℕ, m ≤ n+1 →
      (∀ p q h, m ≤ q → j p q n h ≫ x = 0) →
      ∃ b : T.X (n+1) ⟶ J, f.f (n+1) ≫ b = 0 ∧ T.d n (n+1) ≫ b = x from
    aux (n+1) le_rfl (by intros; omega)
  intro m
  induction m generalizing x with
  | zero =>
    intro _ hz
    exact ⟨0,comp_zero, comp_zero.trans (ext n J x (fun p q h => hz p q h (Nat.zero_le q))).symm⟩
  | succ q ih =>
    intro hq hz
    let p := n-q
    have hp : p+q=n := by omega
    have factor (r : ℕ) (hr : r+q=n) :
        ∃ y : A (r+1) q ⟶ J, d r q ≫ y = j r q n hr ≫ x := by
      cases r with
      | zero =>
        obtain rfl : q = n := by omega
        rw [ha] at hx
        rw [Category.assoc] at hx
        exact ⟨(h0 _).descToInjective _ hx, (h0 _).comp_descToInjective _ hx⟩
      | succ r =>
        have eq : d r q ≫ j (r+1) q n hr ≫ x = 0 := by
          obtain rfl : n = r+q+1 := by omega
          have h := congrArg (j r q (r+q) rfl ≫ ·) (hc (r+q) rfl)
          rw [← Category.assoc, hd, Preadditive.add_comp, Linear.units_smul_comp,
            Linear.units_smul_comp, Category.assoc, Category.assoc, hz _ (q+1) _ le_rfl,
            comp_zero, smul_zero, add_zero, comp_zero] at h
          have h' := congrArg (fun t => u r q • t) h
          simpa only [smul_smul, Int.units_mul_self, one_smul, smul_zero] using h'
        exact ⟨(hs r q).descToInjective _ eq, (hs r q).comp_descToInjective _ eq⟩
    obtain ⟨y,hy⟩ := factor p hp
    obtain ⟨b,hb,hb0⟩ := single (p+1) q (n+1) (by omega) J (u p q • y)
    have hb' : f.f (n+1) ≫ b = 0 := by
      rw [ha, Category.assoc, hb0 _ _ _ (by omega), comp_zero]
    obtain ⟨b',hb'0,hb'1⟩ := ih (x - T.d n (n+1) ≫ b)
      (by rw [Preadditive.comp_sub, hx, ← Category.assoc, f.comm, Category.assoc, hb', comp_zero, sub_zero])
      (by intro k hk; rw [Preadditive.comp_sub, hc k hk, ← Category.assoc, T.d_comp_d, zero_comp, sub_zero])
      (by omega) (by
        intro r s k h
        rw [Preadditive.comp_sub, ← Category.assoc, hd, Preadditive.add_comp,
          Linear.units_smul_comp, Linear.units_smul_comp, Category.assoc, Category.assoc,
          hb0 _ (s+1) _ (by omega), comp_zero, smul_zero, add_zero]
        rcases h.eq_or_lt with h | h
        · subst s
          obtain rfl : p = r := by omega
          rw [hb, Linear.comp_units_smul, hy, smul_smul, Int.units_mul_self, one_smul, sub_self]
        · rw [hz _ _ _ h, hb0 _ _ _ h, comp_zero, smul_zero, sub_zero])
    exact ⟨b'+b, by rw [Preadditive.comp_add, hb'0, hb', add_zero],
      by rw [Preadditive.comp_add, hb'1, sub_add_cancel]⟩

end Edge
open SolutionSpec SheafSpec TopologicalSpace FourVolumes.AN05 HomologicalComplex₂
attribute [local instance] vf
variable {X : TopCat.{u}} {R : Rings X} (s : CentralScalars R) {M N : Modules R}
  (P : Resolution M) (I : InjectiveResolution N)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
section
variable [(double s P.P I.cocomplex).HasTotal up]

theorem derived_quasi : QuasiIso (fromDerived s P I) := by
  let := enoughInjectivesVectors X
  let K := double s P.P I.cocomplex
  refine edge_quasi (fromDerived s P I)
    (fun p q => ihom s (P.P.X p) (I.cocomplex.X q))
    (fun p q n h => K.ιTotal up p q n h) ?_ ?_
    (fun p q => pre s (P.P.d (p+1) p) (I.cocomplex.X q))
    (fun p q => post s (P.P.X p) (I.cocomplex.d q (q+1)))
    (fun _ _ => 1) (fun p _ => (-1)^p) ?_
    (fun n => pre s P.aug (I.cocomplex.X n)) (fun n => rfl) ?_
    (by intro n; rw [pre_comp, P.zero, pre_zero]) ?_
    (by intro p q; rw [pre_comp, P.P.d_comp_d, pre_zero]) ?_
  · intro n J a h
    apply total.hom_ext
    intro p q k
    rw [comp_zero]
    exact h p q k
  · intro n J g
    exact ⟨K.totalDesc (c₁₂ := up) (i₁₂ := n) g, fun p q h => K.ι_totalDesc (c₁₂ := up) (i₁₂ := n) g p q h⟩
  · intro p q n h
    rw [one_smul]
    exact total_d K p q n h
  · intro n
    let := P.epi
    exact pre_mono s P.aug _
  · intro n
    exact pre_exact s _ P.exactZero _
  · intro p q
    have h := (exactAt_iff' P.P (p+2) (p+1) p (ChainComplex.prev _ _) (ChainComplex.next_nat_succ _)).mp
      (P.exactSucc p)
    exact pre_exact s _ h _

theorem ordinary_quasi
    (hm : ∀ p, Mono (post s (P.P.X p) (I.ι.f 0)))
    (he : ∀ p (S : ShortComplex (Modules R)), S.Exact →
      (ShortComplex.mk (post s (P.P.X p) S.f) (post s (P.P.X p) S.g)
        (by rw [post_comp, S.zero, post_zero])).Exact) :
    QuasiIso (fromOrdinary s P I) := by
  let := enoughInjectivesVectors X
  let K := double s P.P I.cocomplex
  refine edge_quasi (fromOrdinary s P I)
    (fun q p => ihom s (P.P.X p) (I.cocomplex.X q))
    (fun q p n h => K.ιTotal up p q n (show p+q=n by omega)) ?_ ?_
    (fun q p => post s (P.P.X p) (I.cocomplex.d q (q+1)))
    (fun q p => pre s (P.P.d (p+1) p) (I.cocomplex.X q))
    (fun _ p => (-1)^p) (fun _ _ => 1) ?_
    (fun n => post s (P.P.X n) (I.ι.f 0)) (fun n => rfl) hm
    (by intro n; rw [post_comp, I.ι_f_zero_comp_complex_d, post_zero]) ?_
    (by intro q p; rw [post_comp, I.cocomplex.d_comp_d, post_zero]) ?_
  · intro n J a h
    apply total.hom_ext
    intro p q k
    rw [comp_zero]
    change p+q=n at k
    exact h q p (by omega)
  · intro n J g
    let g' (p q : ℕ) (h : p+q=n) := g q p (by omega)
    exact ⟨K.totalDesc (c₁₂ := up) (i₁₂ := n) g', fun q p h =>
      K.ι_totalDesc (c₁₂ := up) (i₁₂ := n) g' p q (show p+q=n by omega)⟩
  · intro q p n h
    rw [one_smul]
    refine Eq.trans ?_ (add_comm _ _)
    exact total_d K p q n (by omega)
  · intro n
    exact he n (ShortComplex.mk _ _ I.ι_f_zero_comp_complex_d)
      (ShortComplex.exact_of_f_is_kernel _ I.isLimitKernelFork)
  · intro q p
    exact he p _ (I.exact_succ q)
end
end JointExpansions.AN19.Solution

namespace JointExpansions.AN19.Solution
open SolutionSpec SheafSpec
attribute [local instance] vf
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {X : TopCat.{u}} {R : Rings X} (s : CentralScalars R) {M N L : Modules R}

lemma underlying_colimits (R : Rings X) :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{u} R) where
  preservesFiniteColimits J _ _ := by
    constructor
    intro D
    let F := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
    let G := SheafOfModules.toSheaf.{u} R
    let adj := PresheafOfModules.sheafificationAdjunction.{u} (R := R) (𝟙 R.obj)
    let E := D ⋙ (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj))
    have eq : E ⋙ F ≅ D := CategoryTheory.Functor.isoWhiskerLeft D (asIso adj.counit)
    have : PreservesColimit E (F ⋙ G) :=
      preservesColimit_of_natIso E
        (PresheafOfModules.sheafificationCompToSheaf.{u} (R := R) (𝟙 R.obj)).symm
    have : PreservesColimit (E ⋙ F) G :=
      preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves F (colimit.isColimit E))
        (isColimitOfPreserves (F ⋙ G) (colimit.isColimit E))
    exact preservesColimit_of_iso_diagram G eq

lemma epi_lift (f : M ⟶ N) [Epi f] (U : Opens X) (t : Sections N U) (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (i : V ⟶ U) (b : Sections M V),
      f.val.app (op V) b = N.val.map i.op t ∧ x ∈ V := by
  let := underlying_colimits R
  have h := (TopCat.Sheaf.isLocallySurjective_iff_epi
    ((SheafOfModules.toSheaf R).map f)).mpr (by infer_instance)
  obtain ⟨V,k,⟨b,hb⟩,hv⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp h U t x hx
  exact ⟨V,homOfLE k,b,hb,hv⟩

lemma post_mono (M : Modules R) (f : N ⟶ L) [Mono f] : Mono (post s M f) := by
  have : Mono (post₀ s M f) := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ ?_
    intro V
    rw [ModuleCat.mono_iff_injective]
    intro a b e
    apply (onBij V.unop (M := M) (N := N)).1
    apply (cancel_mono ((restrictModules R V.unop).map f)).mp
    exact congrArg (toRestricted V.unop (M := M) (N := L)) e
  exact (sh X).map_mono (post₀ s M f)

def postComplex (M : Modules R) (S : ShortComplex (Modules R)) :
    ShortComplex ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} ℂ) :=
  ShortComplex.mk (post₀ s M S.f) (post₀ s M S.g) (by
    have h : post₀ s M S.f ≫ post₀ s M S.g = post₀ s M (S.f ≫ S.g) := rfl
    rw [h,S.zero]
    apply NatTrans.ext; funext V; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact comp_zero (f := (x : H M S.X₁ V.unop)))

lemma post_left (M : Modules R) (S : ShortComplex (Modules R)) (h : S.Exact) [Mono S.f] :
    (ShortComplex.mk (post s M S.f) (post s M S.g)
      (by rw [post_comp, S.zero, post_zero])).Exact := by
  have he : (postComplex s M S).Exact := by
    apply exact_of_eval
    intro V
    rw [ShortComplex.moduleCat_exact_iff]
    intro a ha
    let F := restrictModules R V.unop
    have h' := h.map F
    have hz : toRestricted V.unop (a : H M S.X₂ V.unop) ≫ (S.map F).g = 0 :=
      congrArg (toRestricted V.unop (M := M) (N := S.X₃)) ha
    have : Mono (S.map F).f := F.map_mono S.f
    obtain ⟨b,hb⟩ := (onBij V.unop).2 (h'.lift _ hz)
    refine ⟨b, (onBij V.unop (M := M) (N := S.X₂)).1 ?_⟩
    change toRestricted V.unop b ≫ (S.map F).f = _
    rw [hb, h'.lift_f]
  exact he.map (sh X)
end JointExpansions.AN19.Solution

namespace JointExpansions.AN19.Solution
open SolutionSpec SheafSpec
attribute [local instance] vf
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {X : TopCat.{u}} {R : Rings X} (s : CentralScalars R) {M N L : Modules R}

abbrev unitSections (U : Opens X) (N : Modules R) :
    H (SheafOfModules.unit R) N U ≃ ((cut R U).obj N).sections :=
  PresheafOfModules.unitHomEquiv _

def sectionFamily {V : Opens X} (b : Sections M V) : ((cut R V).obj M).sections :=
  PresheafOfModules.sectionsMk (fun W => M.val.map W.unop.hom.op b) (by
    intro W Z i
    change M.val.map i.unop.left.op (M.val.map W.unop.hom.op b) =
      M.val.map Z.unop.hom.op b
    rw [← PresheafOfModules.map_comp_apply]
    exact PresheafOfModules.congr_map_apply _ (Subsingleton.elim _ _) _)

lemma unit_local (f : M ⟶ N) [Epi f] (U : Opens X)
    (t : H (SheafOfModules.unit R) N U) (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (k : V ≤ U) (a : H (SheafOfModules.unit R) M V),
      a ≫ (cut R V).map f = res (homOfLE k) t ∧ x ∈ V := by
  let top := op (Over.mk (𝟙 U))
  let c := unitSections U N t
  obtain ⟨V,i,b,hb,hv⟩ := epi_lift f U (c.val top) x hx
  refine ⟨V,i.le,(unitSections V M).symm (sectionFamily b), ?_,hv⟩
  apply (unitSections V N).injective
  change PresheafOfModules.sectionsMap ((cut R V).map f)
    (unitSections V M ((unitSections V M).symm (sectionFamily b))) = _
  rw [Equiv.apply_symm_apply]
  apply PresheafOfModules.sections_ext
  intro W
  let Z := (Over.map (homOfLE i.le)).op.obj W
  let k : top ⟶ Z := (Over.homMk Z.unop.hom (Subsingleton.elim _ _)).op
  change f.val.app (op W.unop.left) (M.val.map W.unop.hom.op b) = c.val Z
  rw [PresheafOfModules.naturality_apply, hb, ← PresheafOfModules.map_comp_apply]
  exact PresheafOfModules.sections_property c k

lemma post_unit_epi (f : M ⟶ N) [Epi f] :
    Epi (post s (SheafOfModules.unit R) f) := by
  have h : TopCat.Presheaf.IsLocallySurjective (post₀ s (SheafOfModules.unit R) f) := by
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro U t x hx
    obtain ⟨V,k,a,ha,hv⟩ := unit_local f U t x hx
    exact ⟨V,k,⟨a,ha⟩,hv⟩
  have h' : Sheaf.IsLocallySurjective (post s (SheafOfModules.unit R) f) :=
    (Presheaf.isLocallySurjective_presheafToSheaf_map_iff _ _).mpr h
  exact Sheaf.epi_of_isLocallySurjective _

def preAdd (M L N : Modules R) : (M ⟶ L) →+ (ihom s L N ⟶ ihom s M N) where
  toFun f := pre s f N
  map_zero' := pre_zero s N
  map_add' f g := by
    have h : pre₀ s (f+g) N = pre₀ s f N + pre₀ s g N := by
      apply NatTrans.ext; funext U; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact Preadditive.add_comp _ _ _ ((cut R U.unop).map f) ((cut R U.unop).map g)
        (x : H L N U.unop)
    unfold pre
    rw [h, CategoryTheory.Functor.map_add]

lemma pre_id (L N : Modules R) : pre s (𝟙 L) N = 𝟙 _ := by
  have e : pre₀ s (𝟙 L) N = 𝟙 _ := by
    apply NatTrans.ext; funext U; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact Category.id_comp (x : H L N U.unop)
  unfold pre
  rw [e, CategoryTheory.Functor.map_id]

lemma post_free_epi (L : Modules R) (hL : ∃ ι : Type u, Finite ι ∧
    Nonempty (L ≅ SheafOfModules.free ι)) (f : M ⟶ N) [Epi f] :
    Epi (post s L f) := by
  classical
  obtain ⟨ι,hι,⟨e⟩⟩ := hL
  let := Fintype.ofFinite ι
  let D : ι → Modules R := fun _ => SheafOfModules.unit R
  have := HasBiproduct.of_hasCoproduct D
  let a := e ≪≫ (biproduct.isoCoproduct D).symm
  let p (i : ι) := a.hom ≫ biproduct.π D i
  let j (i : ι) := biproduct.ι D i ≫ a.inv
  have eq : ∑ i, p i ≫ j i = 𝟙 L := by
    have h := congrArg (fun k => a.hom ≫ k ≫ a.inv) (biproduct.total (f := D))
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.id_comp,
      Iso.hom_inv_id] at h
    simpa only [p,j,Category.assoc] using h
  have he : ∑ i, pre s (j i) N ≫ pre s (p i) N = 𝟙 (ihom s L N) := by
    simp only [pre_comp]
    change ∑ i, preAdd s L L N (p i ≫ j i) = _
    rw [← map_sum, eq]
    exact pre_id s L N
  constructor
  intro Z g k h
  rw [← Category.id_comp g, ← Category.id_comp k, ← he, Preadditive.sum_comp, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [Category.assoc, Category.assoc]
  congr 1
  have : Epi (post s (D i) f) := post_unit_epi s f
  apply (cancel_epi (post s (D i) f)).mp
  rw [← Category.assoc, ← Category.assoc, ← SolutionSpec.comm, Category.assoc, Category.assoc, h]

lemma post_exact (L : Modules R) (hL : ∃ ι : Type u, Finite ι ∧
    Nonempty (L ≅ SheafOfModules.free ι)) (S : ShortComplex (Modules R)) (h : S.Exact) :
    (ShortComplex.mk (post s L S.f) (post s L S.g)
      (by rw [post_comp, S.zero, post_zero])).Exact := by
  let A := ShortComplex.mk (post s L S.f) (post s L S.g)
    (by rw [post_comp, S.zero, post_zero])
  let B := ShortComplex.mk (post s L S.iCycles) (post s L S.g)
    (by rw [post_comp, S.iCycles_g, post_zero])
  have hb : B.Exact :=
    post_left s L (ShortComplex.mk _ _ S.iCycles_g)
      (ShortComplex.exact_of_f_is_kernel _ S.cyclesIsKernel)
  let φ : A ⟶ B := {
    τ₁ := post s L S.toCycles
    τ₂ := 𝟙 _
    τ₃ := 𝟙 _
    comm₁₂ := by
      change post s L S.toCycles ≫ post s L S.iCycles = post s L S.f ≫ 𝟙 _
      rw [post_comp, S.toCycles_i, Category.comp_id]
    comm₂₃ := by rw [Category.id_comp, Category.comp_id] }
  have := h.epi_toCycles
  have : Epi φ.τ₁ := post_free_epi s L hL S.toCycles
  have : IsIso φ.τ₂ := by change IsIso (𝟙 _); infer_instance
  have : Mono φ.τ₃ := by change Mono (𝟙 _); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hb

end JointExpansions.AN19.Solution
namespace JointExpansions.AN19
open Solution SolutionSpec
attribute [local instance] Solution.vf
theorem solutionComparison : SolutionSpec.comparison.{u} := by
  intro X R s M N P I
  let := totalExists s P I
  exact ⟨inferInstance, fromDerived s P I, fromOrdinary s P I, derived_quasi s P I,
    ordinary_quasi s P I (fun _ => post_mono s _ _)
      (fun p => post_exact s _ (P.free p)), fun _ => rfl, fun _ => rfl⟩
end JointExpansions.AN19
