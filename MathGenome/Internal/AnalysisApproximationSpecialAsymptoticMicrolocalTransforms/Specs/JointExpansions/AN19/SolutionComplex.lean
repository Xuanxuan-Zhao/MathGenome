import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.OperatorSheaf
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SheafInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 Opposite CategoryTheory.Limits
universe u
namespace JointExpansions.AN19.SolutionSpec
open SheafSpec
variable {X : TopCat.{u}} {R : Rings X}

abbrev cut (R : Rings X) (U : Opens X) :=
  SheafOfModules.forget.{u} R ⋙ PresheafOfModules.pushforward₀ (Over.forget U) R.obj

abbrev H (M N : Modules R) (U : Opens X) :=
  ((cut R U).obj M ⟶ (cut R U).obj N)

variable {M N L : Modules R} {U V : Opens X}

def res (i : V ⟶ U) (f : H M N U) : H M N V where
  app W := f.app ((Over.map i).op.obj W)
  naturality j := f.naturality ((Over.map i).op.map j)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

def scalarEnd (s : CentralScalars R) (c : ℂ) (N : Modules R) : N ⟶ N where
  val := {
    app W := ModuleCat.ofHom {
      toFun := fun x => s.scalar W.unop c • x
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun r x => by
        change s.scalar W.unop c • (r • x) = r • s.scalar W.unop c • x
        rw [← mul_smul, ← mul_smul, (s.central _ c r).eq] }
    naturality := by
      intro W T j
      ext x
      change s.scalar T.unop c • (N.val.map j x : N.val.obj T) =
        N.val.map j (s.scalar W.unop c • x)
      rw [PresheafOfModules.map_smul, show R.obj.map j (s.scalar W.unop c) = _
        from s.natural j.unop c] }

def space (s : CentralScalars R) (M N : Modules R) (U : Opens X) : ModuleCat.{u} ℂ :=
  letI : Module ℂ (H M N U) := {
    smul := fun c f => f ≫ (cut R U).map (scalarEnd s c N)
    one_smul := by
      intro f
      have h : scalarEnd s 1 N = 𝟙 _ := by
        ext W x
        exact (congrArg (fun r => r • x) (map_one (s.scalar W.unop))).trans (one_smul _ _)
      change f ≫ (cut R U).map (scalarEnd s 1 N) = f
      rw [h, CategoryTheory.Functor.map_id, Category.comp_id]
    mul_smul := by
      intro a b f
      have h : scalarEnd s (a*b) N = scalarEnd s b N ≫ scalarEnd s a N := by
        ext W x
        exact (congrArg (fun r => r • x) (map_mul (s.scalar W.unop) a b)).trans (mul_smul _ _ _)
      change f ≫ (cut R U).map (scalarEnd s (a*b) N) = _
      rw [h, CategoryTheory.Functor.map_comp, ← Category.assoc]
      rfl
    smul_add := fun _ _ _ => Preadditive.add_comp _ _ _ _ _ _
    smul_zero := fun _ => zero_comp
    add_smul := by
      intro a b f
      have h : scalarEnd s (a+b) N = scalarEnd s b N + scalarEnd s a N := by
        ext W x
        exact (congrArg (fun r => r • x) ((map_add (s.scalar W.unop) a b).trans (add_comm _ _))).trans (add_smul _ _ _)
      change f ≫ (cut R U).map (scalarEnd s (a+b) N) = _
      rw [h]
      change f ≫ ((cut R U).map (scalarEnd s b N) + (cut R U).map (scalarEnd s a N)) = _
      rw [Preadditive.comp_add, add_comm]
      rfl
    zero_smul := by
      intro f
      have h : scalarEnd s 0 N = 0 := by
        ext W x
        exact (congrArg (fun r => r • x) (map_zero (s.scalar W.unop))).trans (zero_smul _ _)
      change f ≫ (cut R U).map (scalarEnd s 0 N) = _
      rw [h]
      exact comp_zero }
  ModuleCat.of ℂ (H M N U)

variable (s : CentralScalars R)

def homPresheaf (M N : Modules R) : X.Presheaf (ModuleCat.{u} ℂ) where
  obj U := space s M N U.unop
  map {U V} i := ModuleCat.ofHom (X := space s M N U.unop) (Y := space s M N V.unop) {
    toFun := res (M := M) (N := N) i.unop
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def pre₀ (f : L ⟶ M) (N : Modules R) : homPresheaf s M N ⟶ homPresheaf s L N where
  app U := ModuleCat.ofHom (X := space s M N U.unop) (Y := space s L N U.unop) {
    toFun := fun a => (cut R U.unop).map f ≫ (a : H M N U.unop)
    map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
    map_smul' := fun _ _ => (Category.assoc _ _ _).symm }
  naturality _ _ _ := rfl

def post₀ (M : Modules R) (g : N ⟶ L) : homPresheaf s M N ⟶ homPresheaf s M L where
  app U := ModuleCat.ofHom (X := space s M N U.unop) (Y := space s M L U.unop) {
    toFun := fun a => (a : H M N U.unop) ≫ (cut R U.unop).map g
    map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
    map_smul' := by
      intro c a
      have e : scalarEnd s c N ≫ g = g ≫ scalarEnd s c L := by
        ext W x
        exact map_smul (g.val.app W).hom (s.scalar W.unop c) x
      change ((a : H M N U.unop) ≫ (cut R U.unop).map (scalarEnd s c N)) ≫
        (cut R U.unop).map g = (a ≫ (cut R U.unop).map g) ≫ (cut R U.unop).map (scalarEnd s c L)
      rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, e,
        CategoryTheory.Functor.map_comp] }
  naturality _ _ _ := rfl

local instance vecFiltered : PreservesFilteredColimits (forget (ModuleCat.{u} ℂ)) :=
  inferInstanceAs (PreservesFilteredColimits (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u} ⋙ forget _))

abbrev sh (X : TopCat.{u}) := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} ℂ)
abbrev ihom (M N : Modules R) : VectorSheaf X := (sh X).obj (homPresheaf s M N)
abbrev pre (f : L ⟶ M) (N : Modules R) := (sh X).map (pre₀ s f N)
abbrev post (M : Modules R) (g : N ⟶ L) := (sh X).map (post₀ s M g)

set_option synthInstance.maxHeartbeats 25000

@[simp] lemma pre_zero (N : Modules R) : pre s (0 : L ⟶ M) N = 0 := by
  have h : pre₀ s (0 : L ⟶ M) N = 0 := by
    apply NatTrans.ext; funext U; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact zero_comp (f := (x : H M N U.unop))
  unfold pre
  rw [h, CategoryTheory.Functor.map_zero]

@[simp] lemma post_zero (M : Modules R) : post s M (0 : N ⟶ L) = 0 := by
  have h : post₀ s M (0 : N ⟶ L) = 0 := by
    apply NatTrans.ext; funext U; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact comp_zero (f := (x : H M N U.unop))
  unfold post
  rw [h, CategoryTheory.Functor.map_zero]

lemma pre_comp (f : L ⟶ M) (g : M ⟶ N) (T : Modules R) :
    pre s g T ≫ pre s f T = pre s (f ≫ g) T := by
  unfold pre
  rw [← CategoryTheory.Functor.map_comp]
  rfl

lemma post_comp (T : Modules R) (f : L ⟶ M) (g : M ⟶ N) :
    post s T f ≫ post s T g = post s T (f ≫ g) := by
  unfold post
  rw [← CategoryTheory.Functor.map_comp]
  rfl

lemma comm {T : Modules R} (f : L ⟶ M) (g : N ⟶ T) :
    pre s f N ≫ post s L g = post s M g ≫ pre s f T := by
  unfold pre post
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  rfl

abbrev up := ComplexShape.up ℕ

instance signs : ComplexShape.TensorSigns (ComplexShape.up ℕ) where
  ε' := MonoidHom.mk' (fun (i : ℕ) => (-1 : ℤˣ) ^ i) (pow_add (-1 : ℤˣ))
  rel_add p q r (hpq : p + 1 = q) := by change p + r + 1 = q + r; omega
  add_rel p q r (hpq : p + 1 = q) := by change r + p + 1 = r + q; omega
  ε'_succ := by
    rintro p _ rfl
    change (-1 : ℤˣ) ^ (p+1) = -((-1 : ℤˣ) ^ p)
    rw [pow_add, pow_one, mul_neg, mul_one]

def double (P : ChainComplex (Modules R) ℕ) (I : CochainComplex (Modules R) ℕ) :
    HomologicalComplex₂ (VectorSheaf X) up up :=
  HomologicalComplex₂.ofGradedObject up up (fun ij => ihom s (P.X ij.1) (I.X ij.2))
    (fun i j k => pre s (P.d j i) (I.X k))
    (fun i j k => post s (P.X i) (I.d j k))
    (by intro i j h k; rw [P.shape j i h, pre_zero])
    (by intro i j k h; rw [I.shape j k h, post_zero])
    (by intro i j k l; rw [pre_comp, P.d_comp_d, pre_zero])
    (by intro i j k l; rw [post_comp, I.d_comp_d, post_zero])
    (by intro i j k l; apply comm)

def derived (M : Modules R) (I : InjectiveResolution N) :
    CochainComplex (VectorSheaf X) ℕ where
  X n := ihom s M (I.cocomplex.X n)
  d i j := post s M (I.cocomplex.d i j)
  shape i j h := by rw [I.cocomplex.shape i j h, post_zero]
  d_comp_d' i j k _ _ := by rw [post_comp, I.cocomplex.d_comp_d, post_zero]

def ordinary (P : ChainComplex (Modules R) ℕ) (N : Modules R) :
    CochainComplex (VectorSheaf X) ℕ where
  X n := ihom s (P.X n) N
  d i j := pre s (P.d j i) N
  shape i j h := by rw [P.shape j i h, pre_zero]
  d_comp_d' i j k _ _ := by rw [pre_comp, P.d_comp_d, pre_zero]

structure Resolution (M : Modules R) where
  P : ChainComplex (Modules R) ℕ
  aug : P.X 0 ⟶ M
  epi : Epi aug
  zero : P.d 1 0 ≫ aug = 0
  exactZero : (ShortComplex.mk _ _ zero).Exact
  exactSucc : ∀ n : ℕ, P.ExactAt (n+1)
  free : ∀ n, ∃ ι : Type u, Finite ι ∧ Nonempty (P.X n ≅ SheafOfModules.free ι)
  bounded : ∃ k, ∀ n, k < n → IsZero (P.X n)


def comparison : Prop :=
  ∀ {X : TopCat.{u}} {R : Rings X} (s : CentralScalars R) {M N : Modules R}
    (P : Resolution M) (I : InjectiveResolution N),
    let K := double s P.P I.cocomplex
    ∃ _inst : K.HasTotal up,
    ∃ (a : derived s M I ⟶ K.total up) (b : ordinary s P.P N ⟶ K.total up),
      QuasiIso a ∧ QuasiIso b ∧
      (∀ n, a.f n = pre s P.aug (I.cocomplex.X n) ≫ K.ιTotal up 0 n n (Nat.zero_add n)) ∧
      (∀ n, b.f n = post s (P.P.X n) (I.ι.f 0) ≫ K.ιTotal up n 0 n (Nat.add_zero n))

instance restrictZero (X : TopCat.{u}) (U : Opens X) : (restrictVectors X U).PreservesZeroMorphisms where
  map_zero := by intros; rfl

def restriction : Prop :=
  ∀ {X : TopCat.{u}} {R : Rings X} (s : CentralScalars R) (M N : Modules R)
    (I : InjectiveResolution N) (U : Opens X),
    ∃ J : InjectiveResolution ((restrictModules R U).obj N),
      Nonempty (((restrictVectors X U).mapHomologicalComplex up).obj (derived s M I) ≅
        derived (scalarsOn s U) ((restrictModules R U).obj M) J)

variable {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
open OperatorSpec

structure Target where
  scalars : CentralScalars (operatorSheaf O)
  constants : ∀ (U : Opens X) (c : ℂ) (x : U),
    (scalars.scalar U c).val x = AddMonoid.End.mulLeft (germScalar O x.val c)
  obj : Modules (operatorSheaf O)
  sections : ∀ U, Sections obj U ≃+ Scalars O.ring U
  natural : ∀ {U V : Opens X} (i : V ⟶ U) (t : Sections obj U),
    sections V (restrict obj i.le t) = O.ring.obj.map i.op (sections U t)
  action : ∀ (U : Opens X) (P : operators O U) (t : Sections obj U) (x : U),
    TopCat.Presheaf.germ O.ring.obj U x.val x.property (sections U (P • t)) =
      P.val x (TopCat.Presheaf.germ O.ring.obj U x.val x.property (sections U t))

def targetExists : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A),
    ∃ T : Target O, Nonempty (InjectiveResolution T.obj)

def sol (T : Target O) (I : InjectiveResolution T.obj) (M : Modules (operatorSheaf O)) :=
  derived T.scalars M I

def solType := type_of% (@sol.{u})
end JointExpansions.AN19.SolutionSpec
