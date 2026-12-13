import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalFlagExtension
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalFlagResolution
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingEnriched
import Mathlib.CategoryTheory.Limits.Types.Pushouts

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite Limits
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSegalFlagExtension
open MotSegalFlagResolution MotCategoriesComparison
variable {X Y : Diagram.{u}} (R : Resolution X) {T U : SSet.{u}}

def start (A : Diagram.{u}) : A ⟶ (tensor A).obj Δ[1] where
  app _ := ι₀
  naturality _ _ _ := rfl

abbrev cyl (T : SSet.{u}) := pushout (R.project.app T) (start (R.W.obj T))
def base (T : SSet.{u}) : (tensor X).obj T ⟶ cyl R T := pushout.inl _ _
def wall (T : SSet.{u}) : (tensor (R.W.obj T)).obj Δ[1] ⟶ cyl R T := pushout.inr _ _
def stop (A : Diagram.{u}) : A ⟶ (tensor A).obj Δ[1] where
  app _ := ι₁
  naturality _ _ _ := rfl

def free (T : SSet.{u}) := stop (R.W.obj T) ≫ wall R T
lemma po (T : SSet.{u}) : IsPushout (R.project.app T) (start _) (base R T) (wall R T) :=
  IsPushout.of_hasPushout _ _

def cross {A B : Diagram.{u}} (f : A ⟶ B) :
    (tensor A).obj Δ[1] ⟶ (tensor B).obj Δ[1] where
  app j := f.app j ▷ _
  naturality i j g := by
    change (A.map g ▷ _) ≫ _ = _ ≫ (B.map g ▷ _)
    rw [← comp_whiskerRight,← comp_whiskerRight,f.naturality]

def move (i : U ⟶ T) : cyl R U ⟶ cyl R T :=
  (po R U).desc ((tensor X).map i ≫ base R T) (cross (R.W.map i) ≫ wall R T) (by
    rw [← Category.assoc,← R.project.naturality,Category.assoc,(po R T).w,← Category.assoc,
      ← Category.assoc]
    rfl)

@[reassoc] lemma move_base (i : U ⟶ T) :
    base R U ≫ move R i = (tensor X).map i ≫ base R T := (po R U).inl_desc _ _ _
@[reassoc] lemma move_wall (i : U ⟶ T) :
    wall R U ≫ move R i = cross (R.W.map i) ≫ wall R T := (po R U).inr_desc _ _ _
lemma move_free (i : U ⟶ T) : free R U ≫ move R i = R.W.map i ≫ free R T := by
  unfold free
  rw [Category.assoc,move_wall,← Category.assoc,← Category.assoc]
  rfl

def flatWall (T : SSet.{u}) : (tensor (R.W.obj T)).obj Δ[1] ⟶ R.W.obj T where
  app _ := fst _ _
  naturality _ _ _ := rfl

def flat (T : SSet.{u}) : cyl R T ⟶ (tensor X).obj T :=
  (po R T).desc (𝟙 _) (flatWall R T ≫ R.project.app T) (by
    rw [Category.comp_id,← Category.assoc]
    exact (Category.id_comp _).symm)
@[reassoc] lemma flat_base (T : SSet.{u}) : base R T ≫ flat R T = 𝟙 _ :=
  (po R T).inl_desc _ _ _
@[reassoc] lemma flat_wall (T : SSet.{u}) : wall R T ≫ flat R T = flatWall R T ≫ R.project.app T :=
  (po R T).inr_desc _ _ _
lemma flat_free (T : SSet.{u}) : free R T ≫ flat R T = R.project.app T := by
  rw [free,Category.assoc,flat_wall,← Category.assoc]
  exact Category.id_comp _

def track (T : SSet.{u}) : R.W.obj (T ⊗ Δ[1]) ⟶ (tensor (R.W.obj T)).obj Δ[1] where
  app j := lift ((R.W.map (fst _ _)).app j) ((R.project.app _).app j ≫ snd _ _ ≫ snd _ _)
  naturality i j g := by
    apply CartesianMonoidalCategory.hom_ext
    · erw [Category.assoc,lift_fst]
      exact (R.W.map (fst T Δ[1])).naturality g
    · erw [Category.assoc,lift_snd,(R.project.app _).naturality_assoc]
      rfl

lemma track_zero (T : SSet.{u}) : R.W.map (ι₀ (X := T)) ≫ track R T = start _ := by
  ext j : 1
  simp only [NatTrans.comp_app,track,start]
  apply CartesianMonoidalCategory.hom_ext
  · erw [Category.assoc,lift_fst,← NatTrans.comp_app,← Functor.map_comp,ι₀_fst,R.W.map_id]
    rfl
  · erw [Category.assoc,lift_snd,← Category.assoc,← NatTrans.comp_app,R.project.naturality]
    change (R.project.app T).app j ≫ (_ ◁ ι₀) ≫ snd _ _ ≫ snd _ _ = _
    erw [whiskerLeft_snd_assoc,ι₀_snd]

lemma track_one (T : SSet.{u}) : R.W.map (ι₁ (X := T)) ≫ track R T = stop _ := by
  ext j : 1
  simp only [NatTrans.comp_app,track,stop]
  apply CartesianMonoidalCategory.hom_ext
  · erw [Category.assoc,lift_fst,← NatTrans.comp_app,← Functor.map_comp,ι₁_fst,R.W.map_id]
    rfl
  · erw [Category.assoc,lift_snd,← Category.assoc,← NatTrans.comp_app,R.project.naturality]
    change (R.project.app T).app j ≫ (_ ◁ ι₁) ≫ snd _ _ ≫ snd _ _ = _
    erw [whiskerLeft_snd_assoc,ι₁_snd]

lemma track_natural (i : U ⟶ T) :
    R.W.map (i ▷ Δ[1]) ≫ track R T = track R U ≫ cross (R.W.map i) := by
  ext j : 1
  simp only [NatTrans.comp_app,track,cross]
  apply CartesianMonoidalCategory.hom_ext
  · erw [Category.assoc,lift_fst,Category.assoc,whiskerRight_fst,lift_fst_assoc,
      ← NatTrans.comp_app,← NatTrans.comp_app,← Functor.map_comp,← Functor.map_comp,
      whiskerRight_fst]
  · erw [Category.assoc,lift_snd,← Category.assoc,← NatTrans.comp_app,R.project.naturality,
      Category.assoc]

def side (i : U ⟶ T) := pushout.desc (move R i) (free R T) (move_free R i)

theorem rectify (liftY : ∀ (A B : Diagram.{u}) (f : A ⟶ B), (∀ j, anodyneExtensions (f.app j)) →
      ∀ q : A ⟶ Y, ∃ h : B ⟶ Y, f ≫ h = q)
    (i : U ⟶ T) (hi : ∀ j, anodyneExtensions ((side R i).app j))
    (a : (tensor X).obj U ⟶ Y) (b : R.W.obj T ⟶ Y)
    (e : R.W.map i ≫ b = R.project.app _ ≫ a) :
    ∃ (g : (tensor X).obj T ⟶ Y) (H : R.W.obj (T ⊗ Δ[1]) ⟶ Y),
      (tensor X).map i ≫ g = a ∧
      R.W.map SSet.ι₀ ≫ H = R.project.app _ ≫ g ∧
      R.W.map SSet.ι₁ ≫ H = b ∧
      R.W.map (i ▷ Δ[1]) ≫ H = R.W.map (fst _ _) ≫ R.project.app _ ≫ a := by
  let q := pushout.desc (flat R U ≫ a) b (by rw [← Category.assoc,flat_free,e] :
    free R U ≫ flat R U ≫ a = R.W.map i ≫ b)
  obtain ⟨L,h⟩ := liftY _ _ _ hi q
  have l : move R i ≫ L = flat R U ≫ a := by
    simpa only [side,q,pushout.inl_desc_assoc,pushout.inl_desc] using
      congrArg (pushout.inl (free R U) (R.W.map i) ≫ ·) h
  have r : free R T ≫ L = b := by
    simpa only [side,q,pushout.inr_desc_assoc,pushout.inr_desc] using
      congrArg (pushout.inr (free R U) (R.W.map i) ≫ ·) h
  refine ⟨base R T ≫ L,track R T ≫ wall R T ≫ L,?_,?_,?_,?_⟩
  · rw [← move_base_assoc,l,flat_base_assoc]
  · rw [← Category.assoc,track_zero,← Category.assoc,← (po R T).w,Category.assoc]
  · rw [← Category.assoc,track_one,← Category.assoc]
    exact r
  · rw [← Category.assoc,track_natural,Category.assoc,← move_wall_assoc,l,flat_wall_assoc,
      ← Category.assoc]
    have t : track R U ≫ flatWall R U = R.W.map (fst _ _) := by
      ext j : 1
      exact lift_fst _ _
    rw [t]

variable (j m : SimplexCategoryᵒᵖ)

lemma pointPO (T : SSet.{u}) :
    IsPushout ((R.project.app T).app j) ι₀ ((base R T).app j) ((wall R T).app j) :=
  (po R T).map ((evaluation _ _).obj j)

lemma pointPO' (T : SSet.{u}) :
    IsPushout (((R.project.app T).app j).app m) (ι₀.app m)
      (((base R T).app j).app m) (((wall R T).app j).app m) :=
  (pointPO R j T).map ((evaluation _ _).obj m)


variable {j m}
def zero (m : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u}).obj m :=
  stdSimplex.objEquiv.symm (m.unop.const ⦋1⦌ 0)

open Classical in
def readWall (T : SSet.{u}) (j m : SimplexCategoryᵒᵖ) :
    ((cyl R T).obj j).obj m ⟶ Option (((R.W.obj T).obj j ⊗ Δ[1]).obj m) :=
  (pointPO' R j m T).desc (↾fun _ => none)
    (↾fun z => if z.2 = zero m then none else some z) (by
      apply ConcreteCategory.hom_ext; intro z
      exact (ite_eq_left (show (ι₀.app m z).2 = zero m from rfl)).symm)

lemma read_base (x : (X.obj j ⊗ T).obj m) :
    readWall R T j m (((base R T).app j).app m x) = none :=
  ConcreteCategory.congr_hom ((pointPO' R j m T).inl_desc _ _ _) x

lemma read_wall (x : ((R.W.obj T).obj j).obj m) (t : (Δ[1] : SSet.{u}).obj m)
    (ht : t ≠ zero m) :
    readWall R T j m (((wall R T).app j).app m (x,t)) = some (x,t) := by
  classical
  unfold readWall
  erw [← types_comp_apply,IsPushout.inr_desc]
  exact ite_eq_right ht

lemma pieces (z : ((cyl R T).obj j).obj m) :
    (∃ x : (X.obj j ⊗ T).obj m, ((base R T).app j).app m x = z) ∨
    ∃ x t, t ≠ zero m ∧ ((wall R T).app j).app m (x,t) = z := by
  rcases Types.eq_or_eq_of_isPushout' (pointPO' R j m T) z with h|⟨⟨x,t⟩,e,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨x,t,fun eq => h ⟨x,by subst t; rfl⟩,e⟩

lemma base_inj : Function.Injective (((base R T).app j).app m) := by
  intro x y e
  have w := congrArg (((flat R T).app j).app m) e
  erw [← NatTrans.comp_app_apply,← NatTrans.comp_app_apply,← NatTrans.comp_app,
    flat_base] at w
  exact w

lemma mb (i : U ⟶ T) (x : (X.obj j ⊗ U).obj m) :
    ((move R i).app j).app m (((base R U).app j).app m x) =
      ((base R T).app j).app m (x.1,i.app m x.2) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (move_base R i) j) m) x
lemma mw (i : U ⟶ T) (x : ((R.W.obj U).obj j).obj m) (t : (Δ[1] : SSet.{u}).obj m) :
    ((move R i).app j).app m (((wall R U).app j).app m (x,t)) =
      ((wall R T).app j).app m (((R.W.map i).app j).app m x,t) :=
  by erw [← NatTrans.comp_app_apply,← NatTrans.comp_app,move_wall]; rfl

variable (A : T.Subcomplex)
lemma disjoint (x : (X.obj j ⊗ T).obj m) (y : ((R.W.obj T).obj j).obj m)
    {t : (Δ[1] : SSet.{u}).obj m} (ht : t ≠ zero m) :
    ((base R T).app j).app m x ≠ ((wall R T).app j).app m (y,t) := by
  intro e
  have h := congrArg (readWall R T j m) e
  rw [read_base,read_wall R _ _ ht] at h
  contradiction

lemma same {x y : ((R.W.obj T).obj j).obj m} {s t : (Δ[1] : SSet.{u}).obj m}
    (hs : s ≠ zero m) (ht : t ≠ zero m)
    (e : ((wall R T).app j).app m (x,s) = ((wall R T).app j).app m (y,t)) :
    x = y ∧ s = t := by
  have h := congrArg (readWall R T j m) e
  rw [read_wall R _ _ hs,read_wall R _ _ ht] at h
  exact Prod.mk.inj (Option.some.inj h)

lemma move_inj : Function.Injective (((move R A.ι).app j).app m) := by
  intro z w
  rcases pieces R z with ⟨x,rfl⟩|⟨x,s,hs,rfl⟩ <;>
    rcases pieces R w with ⟨y,rfl⟩|⟨y,t,ht,rfl⟩
  · rw [mb,mb]
    intro e
    have h := Prod.mk.inj (base_inj R e)
    rw [show x = y from Prod.ext h.1 (Subtype.ext h.2)]
  · rw [mb,mw]
    exact fun e => (disjoint R _ _ ht e).elim
  · rw [mw,mb]
    exact fun e => (disjoint R _ _ hs e.symm).elim
  · rw [mw,mw]
    intro e
    obtain ⟨h,rfl⟩ := same R hs ht e
    rw [R.inj A j m h]

instance move_mono : Mono ((move R A.ι).app j) := by
  have : ∀ m, Mono (((move R A.ι).app j).app m) :=
    fun m => (mono_iff_injective _).mpr (move_inj R A)
  exact NatTrans.mono_of_mono_app _

def part (j : SimplexCategoryᵒᵖ) := Subcomplex.range ((move R A.ι).app j)

lemma part_base (x : (X.obj j ⊗ T).obj m) :
    ((base R T).app j).app m x ∈ (part R A j).obj m ↔ x.2 ∈ A.obj m := by
  constructor
  · rintro ⟨z,e⟩
    rcases pieces R z with ⟨y,rfl⟩|⟨y,t,ht,rfl⟩
    · rw [mb] at e
      rw [← base_inj R e]
      exact y.2.property
    · rw [mw] at e
      exact (disjoint R _ _ ht e.symm).elim
  · intro hx
    exact ⟨_,mb R A.ι (j := j) (m := m) (x.1,⟨x.2,hx⟩)⟩

lemma part_wall (x : ((R.W.obj T).obj j).obj m) {t : (Δ[1] : SSet.{u}).obj m}
    (ht : t ≠ zero m) :
    ((wall R T).app j).app m (x,t) ∈ (part R A j).obj m ↔ included R.W A j m.unop x := by
  constructor
  · rintro ⟨z,e⟩
    rcases pieces R z with ⟨y,rfl⟩|⟨y,s,hs,rfl⟩
    · rw [mb] at e
      exact (disjoint R _ _ ht e).elim
    · rw [mw] at e
      exact ⟨y,(same R hs ht e).1⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,mw R A.ι y t⟩

lemma part_inf (B : T.Subcomplex) :
    part R (A ⊓ B) j = part R A j ⊓ part R B j := by
  ext m z
  change _ ↔ _ ∧ _
  rcases pieces R z with ⟨x,rfl⟩|⟨x,t,ht,rfl⟩
  · rw [part_base,part_base,part_base]; rfl
  · rw [part_wall R _ _ ht,part_wall R _ _ ht,part_wall R _ _ ht,R.inter]

lemma part_sup (B : T.Subcomplex) :
    part R (A ⊔ B) j = part R A j ⊔ part R B j := by
  ext m z
  change _ ↔ _ ∨ _
  rcases pieces R z with ⟨x,rfl⟩|⟨x,t,ht,rfl⟩
  · rw [part_base,part_base,part_base]; rfl
  · rw [part_wall R _ _ ht,part_wall R _ _ ht,part_wall R _ _ ht,R.union]

lemma part_bot : part R (⊥ : T.Subcomplex) j = ⊥ := by
  ext m z
  change _ ↔ False
  rcases pieces R z with ⟨x,rfl⟩|⟨x,t,ht,rfl⟩
  · rw [part_base]; rfl
  · rw [part_wall R _ _ ht]
    exact iff_false_intro (R.empty j _ x)

def one (m : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u}).obj m :=
  stdSimplex.objEquiv.symm (m.unop.const ⦋1⦌ 1)

lemma nz (m : SimplexCategoryᵒᵖ) : one.{u} m ≠ zero m :=
  fun e => (show (1 : Fin 2) ≠ 0 by decide) (congrArg (fun z : (Δ[1] : SSet.{u}).obj m =>
    stdSimplex.asOrderHom z 0) e)

lemma free_inj : Function.Injective (((free R T).app j).app m) :=
  fun _ _ h => (same R (nz m) (nz m) h).1

instance free_mono : Mono ((free R T).app j) := by
  have : ∀ m, Mono (((free R T).app j).app m) :=
    fun m => (mono_iff_injective _).mpr (free_inj R)
  exact NatTrans.mono_of_mono_app _

def top (T : SSet.{u}) (j : SimplexCategoryᵒᵖ) := Subcomplex.range ((free R T).app j)

lemma free_part (x : ((R.W.obj T).obj j).obj m) :
    ((free R T).app j).app m x ∈ (part R A j).obj m ↔ included R.W A j m.unop x :=
  part_wall R A x (nz m)

lemma side_po (i : U ⟶ T) (j : SimplexCategoryᵒᵖ) :
    IsPushout ((free R U).app j) ((R.W.map i).app j)
      ((pushout.inl (free R U) (R.W.map i)).app j)
      ((pushout.inr (free R U) (R.W.map i)).app j) :=
  (IsPushout.of_hasPushout (free R U) (R.W.map i)).map ((evaluation _ _).obj j)

lemma side_mono_app : Mono (((side R A.ι).app j).app m) := by
  let p := (side_po R A.ι j).map ((evaluation _ _).obj m)
  have w := NatTrans.congr_app (NatTrans.congr_app (move_free R A.ι) j) m
  simp only [NatTrans.comp_app] at w
  have pb : IsPullback (((free R A.toSSet).app j).app m) (((R.W.map A.ι).app j).app m)
      (((move R A.ι).app j).app m) (((free R T).app j).app m) := by
    rw [Types.isPullback_iff]
    refine ⟨w,fun _ _ e => free_inj R e.1,fun x y e => ?_⟩
    obtain ⟨z,rfl⟩ := (free_part R A y).mp ⟨x,e⟩
    exact ⟨z,move_inj R A ((ConcreteCategory.congr_hom w z).trans e.symm),rfl⟩
  refine Types.mono_of_isPushout_of_isPullback p pb ?_ ?_ (fun _ _ _ _ h => free_inj R h)
  · exact NatTrans.congr_app (NatTrans.congr_app (pushout.inl_desc _ _ (move_free R A.ι)) j) m
  · exact NatTrans.congr_app (NatTrans.congr_app (pushout.inr_desc _ _ (move_free R A.ι)) j) m

instance side_mono : Mono ((side R A.ι).app j) := by
  have : ∀ m, Mono (((side R A.ι).app j).app m) := fun _ => side_mono_app R A
  exact NatTrans.mono_of_mono_app _

lemma side_range : Subcomplex.range ((side R A.ι).app j) = top R T j ⊔ part R A j := by
  ext m z
  change _ ↔ _ ∨ _
  have l := NatTrans.congr_app (NatTrans.congr_app (pushout.inl_desc _ _ (move_free R A.ι)) j) m
  have r := NatTrans.congr_app (NatTrans.congr_app (pushout.inr_desc _ _ (move_free R A.ι)) j) m
  constructor
  · rintro ⟨x,rfl⟩
    rcases Types.eq_or_eq_of_isPushout ((side_po R A.ι j).map ((evaluation _ _).obj m)) x with
      ⟨y,rfl⟩|⟨y,rfl⟩
    · exact Or.inr ⟨y,(ConcreteCategory.congr_hom l y).symm⟩
    · exact Or.inl ⟨y,(ConcreteCategory.congr_hom r y).symm⟩
  · rintro (⟨y,rfl⟩|⟨y,rfl⟩)
    · exact ⟨_,ConcreteCategory.congr_hom r y⟩
    · exact ⟨_,ConcreteCategory.congr_hom l y⟩

open MotMappingEnriched
lemma covered (h : anodyneExtensions ((free R A.toSSet).app j)) :
    Faces.Covered (top R T j) (part R A j) := by
  let B := top R T j ⊓ part R A j
  let f := (free R A.toSSet).app j ≫ (move R A.ι).app j
  have eq : Subcomplex.range f = B := by
    ext m z
    have w := NatTrans.congr_app (NatTrans.congr_app (move_free R A.ι) j) m
    change _ ↔ _ ∧ _
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨_,(ConcreteCategory.congr_hom w x).symm⟩,⟨_,rfl⟩⟩
    · rintro ⟨⟨x,rfl⟩,hx⟩
      obtain ⟨y,rfl⟩ := (free_part R A x).mp hx
      exact ⟨y,ConcreteCategory.congr_hom w y⟩
  change Faces.Inc B _
  rw [← eq]
  have le : Subcomplex.range f ≤ part R A j := by
    rintro m _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  have : Mono (Subcomplex.homOfLE le) := mono_of_mono_fac (show Subcomplex.homOfLE le ≫ (part R A j).ι = (Subcomplex.range f).ι from rfl)
  refine ⟨le,?_⟩
  · apply cancel_anodyne (Subcomplex.toRange f) _ (anodyneExtensions.of_isIso _)
    exact anodyneExtensions.comp_mem _ (Subcomplex.toRange ((move R A.ι).app j)) h
      (anodyneExtensions.of_isIso _)


lemma move_comp {V : SSet.{u}} (i : U ⟶ T) (k : T ⟶ V) :
    move R i ≫ move R k = move R (i ≫ k) := by
  apply (po R U).hom_ext
  · rw [move_base_assoc,move_base,move_base,Functor.map_comp,Category.assoc]
  · rw [move_wall_assoc,move_wall,move_wall,Functor.map_comp,← Category.assoc]
    congr 1

lemma move_id (T : SSet.{u}) : move R (𝟙 T) = 𝟙 _ := by
  apply (po R T).hom_ext
  · rw [move_base,(tensor X).map_id,Category.id_comp,Category.comp_id]
  · rw [move_wall,R.W.map_id,Category.comp_id]
    have e : cross (𝟙 (R.W.obj T)) = 𝟙 _ := by ext j m z; rfl
    rw [e,Category.id_comp]

lemma transfer (e : U ≅ T) (h : anodyneExtensions ((free R U).app j)) :
    anodyneExtensions ((free R T).app j) := by
  let w : cyl R U ≅ cyl R T :=
    ⟨move R e.hom,move R e.inv,by rw [move_comp,e.hom_inv_id,move_id],
      by rw [move_comp,e.inv_hom_id,move_id]⟩
  have eq : free R T = R.W.map e.inv ≫ free R U ≫ w.hom := by
    change _ = _ ≫ _ ≫ move R e.hom
    rw [move_free,← Category.assoc,← Functor.map_comp,e.inv_hom_id,R.W.map_id,Category.id_comp]
  rw [eq,NatTrans.comp_app,NatTrans.comp_app]
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
    (anodyneExtensions.comp_mem _ _ h (anodyneExtensions.of_isIso (w.app j).hom))

lemma part_fin {I : Type} (F : I → T.Subcomplex) (s : Finset I) :
    part R (s.sup F) j = s.sup (fun i => part R (F i) j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty,part_bot]
  | insert a s _ ih => rw [Finset.sup_insert,Finset.sup_insert,part_sup,ih]


open Classical
lemma face_covered (d : ℕ) (h : ∀ n : ℕ, anodyneExtensions ((free R Δ[n]).app j))
    (s : Set (Fin (d+1))) :
    Faces.Covered (top R Δ[d] j) (part R (stdSimplex.face s.toFinset) j) := by
  classical
  cases e : s.toFinset.card with
  | zero =>
    rw [Finset.card_eq_zero.mp e,stdSimplex.face_empty,part_bot]
    simp only [Faces.Covered,inf_bot_eq]
    exact ⟨le_rfl,anodyneExtensions.of_isIso (𝟙 _)⟩
  | succ n =>
    exact covered R _ (transfer R (stdSimplex.isoOfRepresentableBy
      (stdSimplex.faceRepresentableBy _ n (s.toFinset.orderIsoOfFin e))) (h n))

lemma side_anodyne (d : ℕ) (h : ∀ n : ℕ, anodyneExtensions ((free R Δ[n]).app j)) :
    anodyneExtensions ((side R (boundary d).ι).app j) := by
  classical
  suffices anodyneExtensions (Subcomplex.range ((side R (boundary d).ι).app j)).ι from
    anodyneExtensions.comp_mem (Subcomplex.toRange ((side R (boundary d).ι).app j)) _
      (anodyneExtensions.of_isIso _) this
  let F := fun s : Set (Fin (d+1)) => stdSimplex.face.{u} s.toFinset
  let J := Finset.univ.image (fun i : Fin (d+1) => ({i}ᶜ : Set (Fin (d+1))))
  have e : boundary.{u} d = J.sup F := by
    unfold J
    rw [boundary_eq_iSup,Finset.sup_image,Finset.sup_eq_iSup]
    simp [F]
  rw [side_range,e,part_fin]
  apply Faces.relative
  · intro a b
    simp only [F,Set.toFinset_inter,← part_inf]
    exact congrArg (fun A => part R A j) (stdSimplex.face_inter_face _ _).symm
  · exact fun _ _ t _ => face_covered R d h t
  · unfold top
    exact cancel_anodyne (Subcomplex.toRange ((free R Δ[d]).app j)) (Subcomplex.range ((free R Δ[d]).app j)).ι
      (anodyneExtensions.of_isIso _) (h d)

def rise (n : ℕ) : Δ[n] ⊗ Δ[1] ⟶ (Δ[n] : SSet.{u}) where
  app _ := ↾fun z => stdSimplex.objMk
    ⟨fun k => if stdSimplex.asOrderHom z.2 k = 0 then stdSimplex.asOrderHom z.1 k else Fin.last n, by
      intro i j h
      have ht := (stdSimplex.asOrderHom z.2).monotone h
      dsimp only
      split_ifs with hi hj hj
      · exact (stdSimplex.asOrderHom z.1).monotone h
      · exact Fin.le_last _
      · exact (hi (le_antisymm (ht.trans_eq hj) (Fin.zero_le _))).elim
      · exact le_rfl⟩
  naturality := by intros; rfl

def lastPoint (d : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[d] :=
  SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last d))

lemma lastPoint_anodyne (d : ℕ) : anodyneExtensions (lastPoint.{u} d) := by
  apply Contraction.finish
  have h : Contraction.Movable (lastPoint.{u} d) (ι₁ ≫ rise d) := by
    have eq : ι₁ ≫ rise.{u} d = stdSimplex.isTerminalObj₀.from _ ≫ lastPoint d := by
      ext m z
      apply stdSimplex.ext
      intro k
      rfl
    rw [eq]
    apply Contraction.start
  have a : Contraction.Movable (lastPoint.{u} d) (ι₀ ≫ rise d) :=
    Contraction.step _ (rise d) (by
      ext m z
      apply stdSimplex.ext
      intro k
      change (if stdSimplex.asOrderHom z.2 k = 0 then Fin.last d else Fin.last d) = _
      simp only [ite_self]
      rfl) 1 0 h
  have e : ι₀ ≫ rise.{u} d = 𝟙 _ := by
    ext m z
    apply stdSimplex.ext
    intro k
    rfl
  rwa [e] at a

def corner (X : Diagram.{u}) (d : ℕ) (j m : SimplexCategoryᵒᵖ) (x : (X.obj j).obj m) :
    Raw X Δ[d] j m.unop :=
  ⟨⦋1⦌,(Functor.const _).obj j,𝟙 _,stdSimplex.objEquiv.symm (⦋1⦌.const _ (Fin.last d)),
    0,1,fun _ => Set.univ,
    ⟨monotone_const,fun _ => ⟨trivial,trivial,fun _k _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩,
    rfl,rfl,x,𝟙 _⟩

def sectionMap (d : ℕ) (j : SimplexCategoryᵒᵖ) : X.obj j ⟶ (R.W.obj Δ[d]).obj j where
  app m := ↾fun x => R.gen (corner X d j m x)
  naturality m l f := by
    ext x
    exact R.vert (corner X d j m x) f.unop

lemma section_formula (d : ℕ) (j : SimplexCategoryᵒᵖ) :
    sectionMap R d j ≫ (R.project.app Δ[d]).app j =
      lift (𝟙 (X.obj j)) (stdSimplex.isTerminalObj₀.from _ ≫ lastPoint d) := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
  have e := R.formula (corner X d j m x) (m.unop.const _ 0)
    (fun i => ⟨⟨trivial,rfl⟩,fun k h => le_of_eq h.2⟩)
  have w : (corner X d j m x).arrow = 𝟙 j := Category.id_comp _
  erw [w,X.map_id] at e
  exact e

lemma section_project_anodyne (d : ℕ) (j : SimplexCategoryᵒᵖ) :
    anodyneExtensions (sectionMap R d j ≫ (R.project.app Δ[d]).app j) := by
  rw [section_formula]
  let v : X.obj j ⟶ X.obj j ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have : IsIso v := by
    refine ⟨fst _ _,lift_fst _ _,?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp [v]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact anodyneExtensions.comp_mem v _ (anodyneExtensions.of_isIso _)
    ((lastPoint_anodyne d).whiskerLeft _)

lemma free_anodyne (d : ℕ) (j : SimplexCategoryᵒᵖ)
    (h : anodyneExtensions (sectionMap R d j)) :
    anodyneExtensions ((free R Δ[d]).app j) := by
  let p := pointPO R j Δ[d]
  let line := (sectionMap R d j ▷ Δ[1]) ≫ (wall R Δ[d]).app j
  let time := p.desc (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (snd _ _) (by erw [comp_const])
  let back := lift ((flat R Δ[d]).app j ≫ fst (X.obj j) Δ[d]) time
  have : Mono line := by
    have eq : line ≫ back = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · unfold line back
        erw [Category.assoc,lift_fst,Category.assoc,← Category.assoc ((wall R Δ[d]).app j),
          ← NatTrans.comp_app,flat_wall,NatTrans.comp_app]
        change (_ ▷ _) ≫ (fst _ _ ≫ _) ≫ _ = _
        erw [Category.assoc,whiskerRight_fst_assoc,← Category.assoc (sectionMap R d j),
          section_formula,lift_fst]
        simp
      · unfold line back time
        erw [Category.assoc,lift_snd,Category.assoc,p.inr_desc,whiskerRight_snd]
    exact mono_of_mono_fac eq
  have hl : anodyneExtensions line := by
    apply cancel_anodyne _ _ (endpoint_anodyne (X.obj j) 0)
    change anodyneExtensions (ι₀ ≫ (sectionMap R d j ▷ Δ[1]) ≫ (wall R Δ[d]).app j)
    erw [ι₀_comp_assoc,← p.w,← Category.assoc]
    exact anodyneExtensions.comp_mem _ _ (section_project_anodyne R d j)
      (anodyneExtensions.of_isPushout p (endpoint_anodyne _ 0))
  apply cancel_anodyne _ _ h
  exact anodyneExtensions.comp_mem _ line (endpoint_anodyne (X.obj j) 1) hl

theorem extension_of_sections
    (sections : ∀ (C : SSet.{u}) [C.Quasicategory] (R : Resolution (gamma.obj C))
      (d : ℕ) (j : SimplexCategoryᵒᵖ), anodyneExtensions (sectionMap R d j)) :
    Expected.extension.{u} := by
  intro C _ R Y liftY d a b e
  exact rectify R liftY _ (fun j => side_anodyne R d
    (fun n => free_anodyne R n j (sections C R n j))) a b e

namespace Attachment
open scoped SSet.modelCategoryQuillen

/-- Cells may identify simplices along their attaching subcomplex.
Away from it their parametrizations must be unique. -/
structure Cells {B Z : SSet.{u}} (v : B ⟶ Z) where
  I : Type u
  earlier : I → I → Prop
  wf : WellFounded earlier
  dom : I → SSet.{u}
  face : ∀ i, (dom i).Subcomplex
  anodyne : ∀ i, anodyneExtensions (face i).ι
  put : ∀ i, dom i ⟶ Z
  cover : ∀ {m} (z : Z.obj m), z ∈ Set.range (v.app m) ∨
    ∃ i x, x ∉ (face i).obj m ∧ (put i).app m x = z
  lower : ∀ i {m} (x : (dom i).obj m), x ∈ (face i).obj m →
    (put i).app m x ∈ Set.range (v.app m) ∨ ∃ k, earlier k i ∧
      (put i).app m x ∈ Set.range ((put k).app m)
  outside : ∀ i {m} (x : (dom i).obj m), x ∉ (face i).obj m →
    (put i).app m x ∉ Set.range (v.app m)
  separate : ∀ i k {m} (x : (dom i).obj m) (y : (dom k).obj m),
    x ∉ (face i).obj m → y ∉ (face k).obj m → (put i).app m x = (put k).app m y → i = k
  inj : ∀ i {m}, Set.InjOn ((put i).app m) ((face i).obj m)ᶜ

variable {B Z E S : SSet.{u}} {v : B ⟶ Z} (c : Cells v)
  (p : E ⟶ S) (a : B ⟶ E) (b : Z ⟶ S)

abbrev Graph (Z E : SSet.{u}) := ∀ m, Z.obj m → E.obj m → Prop

structure Valid (G : Graph Z E) : Prop where
  init : ∀ {m} x, G m (v.app m x) (a.app m x)
  single : ∀ {m z x y}, G m z x → G m z y → x = y
  over : ∀ {m z x}, G m z x → p.app m x = b.app m z
  restrict : ∀ {m l z x} (f : m ⟶ l), G m z x → G l (Z.map f z) (E.map f x)
  full : ∀ i {m} x, x ∉ (c.face i).obj m → (∃ y, G m ((c.put i).app m x) y) →
    ∀ {l} t, ∃ y, G l ((c.put i).app l t) y

variable {c p a b}
lemma maximal [Mono v] (c : Cells v) (sq : a ≫ p = v ≫ b) :
    ∃ G, Maximal (Valid c p a b) G := by
  let G₀ : Graph Z E := fun m z y => ∃ x, v.app m x = z ∧ a.app m x = y
  have h₀ : Valid c p a b G₀ := by
    constructor
    · exact fun x => ⟨x,rfl,rfl⟩
    · rintro m _ _ _ ⟨x,rfl,rfl⟩ ⟨y,e,rfl⟩
      rw [(mono_iff_injective (v.app m)).mp inferInstance e]
    · rintro m _ _ ⟨x,rfl,rfl⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq m) x
    · rintro m l _ _ f ⟨x,rfl,rfl⟩
      exact ⟨_,NatTrans.naturality_apply v f x,NatTrans.naturality_apply a f x⟩
    · rintro i m x hx ⟨_,y,e,_⟩
      exact (c.outside i x hx ⟨y,e⟩).elim
  obtain ⟨G,_,h⟩ := zorn_le_nonempty₀ {G | Valid c p a b G} (by
    intro D hd chain F hf
    let U : Graph Z E := fun m z x => ∃ G ∈ D, G m z x
    refine ⟨U,?_,fun G hg m z x e => ⟨G,hg,e⟩⟩
    change Valid c p a b U
    constructor
    · exact fun x => ⟨F,hf,(hd hf).init x⟩
    · rintro m z x y ⟨G,hg,u⟩ ⟨H,hh,w⟩
      rcases chain.total hg hh with t|t
      · exact (hd hh).single (t m z x u) w
      · exact (hd hg).single u (t m z y w)
    · rintro m z x ⟨G,hg,u⟩
      exact (hd hg).over u
    · rintro m l z x f ⟨G,hg,u⟩
      exact ⟨G,hg,(hd hg).restrict f u⟩
    · rintro i m x hx ⟨y,G,hg,u⟩ l t
      obtain ⟨w,e⟩ := (hd hg).full i x hx ⟨y,u⟩ t
      exact ⟨w,G,hg,e⟩) G₀ h₀
  exact ⟨G,h⟩

variable {G : Graph Z E}
def realize {D : SSet.{u}} (h : Valid c p a b G) (f : D ⟶ Z)
    (w : ∀ m x, ∃ y, G m (f.app m x) y) : D ⟶ E where
  app m := ↾fun x => (w m x).choose
  naturality m l g := by
    apply ConcreteCategory.hom_ext
    intro x
    have e := h.restrict g (w m x).choose_spec
    rw [← NatTrans.naturality_apply] at e
    exact h.single (w l _).choose_spec e

lemma realize_over {D : SSet.{u}} (h : Valid c p a b G) (f : D ⟶ Z)
    (w : ∀ m x, ∃ y, G m (f.app m x) y) :
    realize h f w ≫ p = f ≫ b := by
  ext m x
  exact h.over (w m x).choose_spec

lemma total_cell (hp : HomotopicalAlgebra.fibrations SSet.{u} p)
    (H : Maximal (Valid c p a b) G) (i : c.I) :
    ∀ m x, ∃ y, G m ((c.put i).app m x) y := by
  induction i using c.wf.induction with
  | h i ih =>
    have h := H.1
    have w : ∀ m x, ∃ y, G m (((c.face i).ι ≫ c.put i).app m x) y := by
      intro m x
      change ∃ y, G m ((c.put i).app m x.val) y
      rcases c.lower i x.val x.property with ⟨z,e⟩|⟨k,hk,z,e⟩
      · rw [← e]
        exact ⟨_,h.init z⟩
      · rw [← e]
        exact ih k hk m z
    by_cases done : ∃ m x, x ∉ (c.face i).obj m ∧ ∃ y, G m ((c.put i).app m x) y
    · obtain ⟨m,x,hx,e⟩ := done
      exact fun _ t => h.full i x hx e t
    let f := realize h _ w
    have sq : CommSq f (c.face i).ι p (c.put i ≫ b) :=
      ⟨(realize_over h _ w).trans (Category.assoc _ _ _)⟩
    have : HasLiftingProperty (c.face i).ι p := c.anodyne i p hp
    let d := sq.lift
    have old {m} {x : (c.dom i).obj m} (hx : x ∈ (c.face i).obj m) :
        G m ((c.put i).app m x) (d.app m x) := by
      have l := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m) (⟨x,hx⟩ :
        (c.face i).toSSet.obj m)
      change d.app m x = _ at l
      rw [l]
      exact (w m ⟨x,hx⟩).choose_spec
    let K : Graph Z E := fun m z y => G m z y ∨ ∃ x, x ∉ (c.face i).obj m ∧
      (c.put i).app m x = z ∧ d.app m x = y
    have allK (m) (x : (c.dom i).obj m) : K m ((c.put i).app m x) (d.app m x) := by
      by_cases hx : x ∈ (c.face i).obj m
      · exact Or.inl (old hx)
      · exact Or.inr ⟨x,hx,rfl,rfl⟩
    have valid : Valid c p a b K := by
      constructor
      · exact fun x => Or.inl (h.init x)
      · rintro m z x y (u|⟨t,ht,rfl,rfl⟩) (v|⟨s,hs,e,rfl⟩)
        · exact h.single u v
        · subst z
          exact (done ⟨m,s,hs,_,u⟩).elim
        · exact (done ⟨m,t,ht,_,v⟩).elim
        · rw [c.inj i hs ht e]
      · rintro m z x (u|⟨t,_,rfl,rfl⟩)
        · exact h.over u
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right m) t
      · rintro m l z x g (u|⟨t,_,rfl,rfl⟩)
        · exact Or.inl (h.restrict g u)
        · rw [← NatTrans.naturality_apply,← NatTrans.naturality_apply]
          exact allK _ _
      · rintro k m x hx ⟨y,u|⟨t,ht,e,_⟩⟩ l s
        · obtain ⟨y,hy⟩ := h.full k x hx ⟨y,u⟩ s
          exact ⟨y,Or.inl hy⟩
        · obtain rfl := c.separate i k t x ht hx e
          exact ⟨_,allK _ _⟩
    have sub := H.2 valid (show G ≤ K from fun _ _ _ => Or.inl)
    exact fun m x => ⟨_,sub _ _ _ (allK m x)⟩

theorem anodyne [Mono v] (c : Cells v) : anodyneExtensions v := by
  intro E S p hp
  constructor
  intro a b sq
  obtain ⟨G,H⟩ := maximal c sq.w
  have w : ∀ m x, ∃ y, G m x y := by
    intro m x
    rcases c.cover x with ⟨t,rfl⟩|⟨i,t,_,rfl⟩
    · exact ⟨_,H.1.init _⟩
    · exact total_cell hp H i m t
  refine ⟨⟨realize H.1 (𝟙 Z) w,?_,(realize_over H.1 (𝟙 Z) w).trans (Category.id_comp _)⟩⟩
  ext m x
  exact H.1.single (w m (v.app m x)).choose_spec (H.1.init x)

end Attachment

namespace Normal
open Mot
variable {d : ℕ} {n l k : SimplexCategory}

abbrev Labels (d : ℕ) : SSet.{0} := nerve SimplexCategoryᵒᵖ ⊗ Δ[1] ⊗ Δ[d]
abbrev Rep (X : Diagram.{u}) (d : ℕ) (j : SimplexCategoryᵒᵖ) (l : SimplexCategory) :=
  Raw X Δ[d] j l

def label (r : Rep X d j l) : (Labels d).obj (op r.n) :=
  (r.J,stdSimplex.objEquiv.symm r.p,stdSimplex.objEquiv.symm (stdSimplex.objEquiv r.t))

def reduced (r : Rep X d j l) : Prop :=
  label r ∈ (Labels d).nonDegenerate r.n.len

def visible (r : Rep X d j l) : Prop := ∀ x, ∃ i, x ∈ r.s i

structure Decode (r t : Rep X d j l) (u : r.n ⟶ t.n) : Prop where
  lab : (Labels d).map r.ret.f.op (label r) = (Labels d).map u.op (label t)
  lo : u.toOrderHom r.a = t.a
  hi : u.toOrderHom r.b = t.b
  flag : imageFlag u r.s = t.s
  input : HEq r.x t.x
  output : HEq r.g t.g

def Has (r t : Rep X d j l) : Prop := ∃ u, Decode r t u

variable {r q t : Rep X d j l}

lemma lab_over {f : r.n ⟶ q.n} (h : Over r q f) :
    label r = (Labels d).map f.op (label q) := by
  unfold label
  rw [h.string,h.cut,h.lab]
  rfl

lemma act {S : SSet.{0}} (x : S.obj (op k)) (f : n ⟶ l) (g : l ⟶ k) :
    S.map (f ≫ g).op x = S.map f.op (S.map g.op x) := by
  rw [op_comp,Functor.map_comp]; rfl

lemma epi_of_visible (ht : visible t) {u : r.n ⟶ t.n} (a : Decode r t u) : Epi u := by
  rw [SimplexCategory.epi_iff_surjective]
  intro x
  obtain ⟨i,hi⟩ := ht x
  rw [← a.flag] at hi
  obtain ⟨y,_,e⟩ := hi
  exact ⟨y,e⟩

lemma unique (ht : visible t) (nt : reduced t) {u : r.n ⟶ t.n} (a : Decode r t u)
    (v : r.n ⟶ t.n) (e : (Labels d).map r.ret.f.op (label r) = (Labels d).map v.op (label t)) :
    u = v := by
  have := epi_of_visible ht a
  exact (Labels d).unique_nonDegenerate_map _ u ⟨_,nt⟩ a.lab v ⟨_,nt⟩ e

lemma flag_comp (s : Flag n l) (f : n ⟶ k) {o : SimplexCategory} (g : k ⟶ o) :
    imageFlag (f ≫ g) s = imageFlag g (imageFlag f s) := by
  funext i
  exact (Set.image_image g.toOrderHom f.toOrderHom (s i)).symm

open MotMappingCore.LongHom (Fixes fix_image)
lemma restrict_over {f : r.n ⟶ q.n} (h : Over r q f) {v : q.n ⟶ t.n}
    (e : (Labels d).map q.ret.f.op (label q) = (Labels d).map v.op (label t)) :
    (Labels d).map r.ret.f.op (label r) =
      (Labels d).map ((r.ret.f ≫ f) ≫ v).op (label t) := by
  rw [lab_over h,← act,act _ _ v,← e,← act,h.absorb]

lemma decode_iff (ht : visible t) (nt : reduced t) {f : r.n ⟶ q.n} (h : Over r q f) :
    Has r t ↔ Has q t := by
  have lo := r.fix_a _ r.ret.fix
  have hi := r.fix_b _ r.ret.fix
  constructor
  · rintro ⟨u,a⟩
    obtain ⟨g,hg⟩ := r.ret.transport f
    rw [h.flag] at hg
    let v := (q.ret.f ≫ g) ≫ u
    have e : (Labels d).map q.ret.f.op (label q) = (Labels d).map v.op (label t) := by
      unfold v
      rw [act _ _ u,← a.lab,lab_over h,← act,← act]
      exact congrArg (fun z : q.n ⟶ q.n => (Labels d).map z.op (label q))
        (by rw [Category.assoc]; exact (q.ret.absorb hg).symm)
    have w := unique ht nt a _ (restrict_over h e)
    refine ⟨v,e,?_,?_,?_,h.input.symm.trans a.input,h.output.symm.trans a.output⟩
    · rw [← h.lo,← lo]
      exact (SimplexCategory.congr_toOrderHom_apply w r.a).symm.trans a.lo
    · rw [← h.hi,← hi]
      exact (SimplexCategory.congr_toOrderHom_apply w r.b).symm.trans a.hi
    · have z := a.flag
      rw [w,flag_comp,flag_comp _ r.ret.f f,fix_image r.ret.fix,h.flag] at z
      exact z
  · rintro ⟨v,a⟩
    refine ⟨_,restrict_over h a.lab,?_,?_,?_,h.input.trans a.input,h.output.trans a.output⟩
    · change v.toOrderHom (f.toOrderHom (r.ret.f.toOrderHom r.a)) = _
      rw [lo,h.lo,a.lo]
    · change v.toOrderHom (f.toOrderHom (r.ret.f.toOrderHom r.b)) = _
      rw [hi,h.hi,a.hi]
    · rw [flag_comp,flag_comp _ r.ret.f f,fix_image r.ret.fix,h.flag,a.flag]

lemma invariant (ht : visible t) (nt : reduced t) (h : Rel X Δ[d] j l r q) :
    Has r.core t ↔ Has q.core t := by
  cases h with
  | trim r c b hc hb ec vb hw eq =>
    rw [core_trim r c b hc hb ec vb hw eq]
  | image f J p x h e v y g =>
    let u := (Raw.mk (X := X) (T := Δ[d]) _ (f.toOrderHom.toFunctor ⋙ J) (f ≫ p)
      (Δ[d].map f.op x) _ _ _ h e v y g).ends
    rw [Raw.core_eq _ u,Raw.core_eq _ (Ends.push f u)]
    apply decode_iff ht nt (f := f)
    exact ⟨rfl,rfl,rfl,rfl,rfl,(Ends.crop_push f u h.1).symm,HEq.rfl,HEq.rfl⟩

def minimal (r : Rep X d j l) := ∀ i ∈ r.s 0, i = r.a ∨ i = r.b

lemma core_min (h : minimal r) : r.core = r := by
  have low : IsGreatest {i ∈ r.s 0 | r.p.toOrderHom i = 0} r.a := by
    refine ⟨⟨(r.h.2 0).1,r.e⟩,fun i hi => ?_⟩
    rcases h i hi.1 with e|e
    · exact e.le
    · exact ((Raw.separate hi.2 r.v).ne e).elim
  have high : IsLeast {i ∈ r.s 0 | r.p.toOrderHom i = 1} r.b := by
    refine ⟨⟨(r.h.2 0).2.1,r.v⟩,fun i hi => ?_⟩
    rcases h i hi.1 with e|e
    · exact ((Raw.separate r.e hi.2).ne e.symm).elim
    · exact e.ge
  rw [r.core_eq ⟨r.a,r.b,low,high⟩]
  unfold Raw.coreAt
  dsimp only
  simp only [homOfLE_refl,CategoryTheory.Functor.map_id,Category.id_comp,NatTrans.id_app,types_id_apply]
  exact raw_eq _ _ _ _ _ _ _ _ _ (funext fun i => Set.inter_eq_self_of_subset_left
    (r.h.2 i).2.2)

lemma ret_id (h : visible r) : r.ret.f = 𝟙 _ := by
  ext i : 3
  obtain ⟨a,ha⟩ := h i
  exact r.ret.fix a i ha

lemma has_self (h : visible r) : Has r r := by
  refine ⟨𝟙 _,?_,rfl,rfl,?_,HEq.rfl,HEq.rfl⟩
  · rw [ret_id h]
  · funext i
    exact Set.image_id _

lemma unique_raw (hr : visible r) (nr : reduced r) (ht : visible t) (a : Has r t) :
    r = t := by
  obtain ⟨u,a⟩ := a
  have eu := epi_of_visible ht a
  have lab := a.lab
  rw [ret_id hr,op_id,CategoryTheory.Functor.map_id,types_id_apply] at lab
  have mu : Mono u := (Labels d).mono_of_nonDegenerate ⟨_,nr⟩ u _ lab.symm
  have en : r.n = t.n := SimplexCategory.ext (le_antisymm
    (SimplexCategory.len_le_of_mono u) (SimplexCategory.len_le_of_epi u))
  obtain ⟨n,J,p,x,i,o,s,h,e,v,y,g⟩ := r
  obtain ⟨k,K,P,z,a',b',w,h',e',v',y',g'⟩ := t
  change n = k at en
  subst k
  change n ⟶ n at u
  have ue := SimplexCategory.eq_id_of_mono u
  subst u
  rw [op_id,CategoryTheory.Functor.map_id,types_id_apply] at lab
  obtain ⟨_,ha,hb,hs,hx,hg⟩ := a
  change i = a' at ha
  change o = b' at hb
  have es : s = w := (show imageFlag (𝟙 n) s = s from funext fun _ => Set.image_id _).symm.trans hs
  obtain ⟨eJ,epx⟩ := Prod.mk.inj lab
  obtain ⟨ep,ex⟩ := Prod.mk.inj epx
  have eJK : J = K := eJ
  have epp : p = P := congrArg (fun w : (Δ[1] : SSet.{0}).obj (op n) => stdSimplex.objEquiv w) ep
  have exz : x = z := congrArg (fun w : (Δ[d] : SSet.{0}).obj (op n) => stdSimplex.objEquiv.{u}.symm (stdSimplex.objEquiv w)) ex
  subst K P z a' b' w
  cases eq_of_heq hx
  cases eq_of_heq hg
  rfl

lemma gen_inj (R : Resolution X) (hr : visible r) (nr : reduced r) (mr : minimal r)
    (ht : visible t) (nt : reduced t) (mt : minimal t) (e : R.gen r = R.gen t) :
    r = t := by
  have H : ∀ u v : Rep X d j l, Relation.EqvGen (Rel X Δ[d] j l) u v →
      (Has u.core t ↔ Has v.core t) := by
    intro u v h
    induction h with
    | rel _ _ h => exact invariant ht nt h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  have w := H r t ((R.exact_rel _ _).mp e)
  rw [core_min mr,core_min mt] at w
  exact unique_raw hr nr ht (w.mpr (has_self ht))

lemma core_minimal (r : Rep X d j l) : minimal r.core := by
  intro i hi
  change i ∈ r.s 0 ∩ Set.Icc r.ends.c r.ends.d at hi
  rcases show r.p.toOrderHom i = 0 ∨ r.p.toOrderHom i = 1 from
    (by generalize r.p.toOrderHom i = k; change k = (0 : Fin 2) ∨ k = 1; fin_cases k <;> decide) with h|h
  · exact Or.inl (le_antisymm (r.ends.left.2 ⟨hi.1,h⟩) hi.2.1)
  · exact Or.inr (le_antisymm hi.2.2 (r.ends.right.2 ⟨hi.1,h⟩))

lemma normalize_min (R : Resolution X) (mr : minimal r) :
    ∃ t : Rep X d j l, visible t ∧ minimal t ∧ reduced t ∧ R.gen r = R.gen t ∧
      t.n.len ≤ r.n.len ∧ (t.n.len = r.n.len → visible r) := by
  let S := Labels d
  obtain ⟨k,f,hf,⟨⟨K,p,x⟩,nd⟩,e⟩ := S.exists_nonDegenerate
    (S.map r.ret.f.op (label r))
  let a := r.pull r.ret.f r.ret.fix (⊤ : (Δ[d] : SSet.{u}).Subcomplex) trivial
  let b := a.param (Subcomplex.ι ⊤)
  have over : Over b r r.ret.f :=
    ⟨rfl,rfl,rfl,r.fix_a _ r.ret.fix,r.fix_b _ r.ret.fix,fix_image r.ret.fix,
      r.pull_input _ r.ret.fix ⊤ trivial,r.pull_output _ r.ret.fix ⊤ trivial⟩
  have lab : label b = S.map f.op (K,p,x) := e
  have eg : R.gen b = R.gen r := by
    apply (R.exact_rel _ _).mpr
    exact Quot.eq.mp over.sound
  have eqf : f = r.ret.f ≫ f := by
    apply S.unique_nonDegenerate_map _ f ⟨_,nd⟩ e _ ⟨_,nd⟩
    rw [act,← e,← act,r.ret.absorb r.ret.fix]
  have vis : ∀ z, ∃ i, z ∈ imageFlag f r.s i := by
    intro z
    obtain ⟨y,rfl⟩ := SimplexCategory.epi_iff_surjective.mp hf z
    obtain ⟨i,hi⟩ := r.ret.im y
    exact ⟨i,_,hi,(SimplexCategory.congr_toOrderHom_apply eqf y).symm⟩
  have small : k ≤ r.n.len := SimplexCategory.len_le_of_epi f
  have full (h : k = r.n.len) : visible r := by
    have iso : IsIso f := (SimplexCategory.isIso_iff_of_epi f).mpr h.symm
    have er : r.ret.f = 𝟙 _ := (cancel_mono f).mp (by rw [← eqf,Category.id_comp])
    intro i
    have w := r.ret.im i
    rw [er] at w
    exact w
  have mb : minimal b := mr
  have vb : ∀ z, ∃ i, z ∈ imageFlag f b.s i := vis
  have : ∀ (q : Rep X d j l) (f : q.n ⟶ ⦋k⦌), minimal q →
      (∀ z, ∃ i, z ∈ imageFlag f q.s i) → label q = S.map f.op (K,p,x) →
      ∃ t : Rep X d j l, visible t ∧ minimal t ∧ reduced t ∧ R.gen q = R.gen t ∧
        t.n.len = k := by
    rintro ⟨n,J,P,y,a,b,s,h,ha,hb,z,g⟩ f m v lab
    change n ⟶ ⦋k⦌ at f
    obtain ⟨ej,ex⟩ := Prod.mk.inj lab
    obtain ⟨ep,ey⟩ := Prod.mk.inj ex
    have eJ : J = f.toOrderHom.toFunctor ⋙ K := ej
    have eP : P = f ≫ stdSimplex.objEquiv p := stdSimplex.objEquiv.symm.injective ep
    let u : (Δ[d] : SSet.{u}).obj (op ⦋k⦌) := stdSimplex.objEquiv.symm (stdSimplex.objEquiv x)
    have eY : y = Δ[d].map f.op u :=
      stdSimplex.objEquiv.injective (stdSimplex.objEquiv.symm.injective ey)
    clear lab ej ep ey ex
    subst J P y
    refine ⟨⟨⦋k⦌,K,stdSimplex.objEquiv p,u,_,_,_,admissible_image f h,ha,hb,z,g⟩,v,?_,nd,R.gen_rel (Rel.image f K _ u h ha hb z g),rfl⟩
    rintro i ⟨w,hw,rfl⟩
    exact (m w hw).imp (congrArg f.toOrderHom) (congrArg f.toOrderHom)
  obtain ⟨t,v,m,n,g,w⟩ := this b f mb vb lab
  exact ⟨t,v,m,n,eg.symm.trans g,w ▸ small,fun h => full (w.symm.trans h)⟩

lemma normalize (R : Resolution X) (r : Rep X d j l) :
    ∃ t : Rep X d j l, visible t ∧ minimal t ∧ reduced t ∧ R.gen r = R.gen t ∧
      t.n.len ≤ r.n.len ∧ (t.n.len = r.n.len → visible r.core) := by
  obtain ⟨t,v,m,n,g,w,h⟩ := normalize_min R (core_minimal r)
  have e : R.gen r.core = R.gen r := (R.exact_rel _ _).mpr (Quot.eq.mp r.cls_core)
  exact ⟨t,v,m,n,e.symm.trans g,w,h⟩

end Normal

instance section_mono (d : ℕ) (j : SimplexCategoryᵒᵖ) : Mono (sectionMap R d j) :=
  mono_of_mono_fac (show sectionMap R d j ≫ (R.project.app Δ[d]).app j ≫ fst _ _ = 𝟙 _ by
    erw [← Category.assoc,section_formula,lift_fst])

theorem extension_of_cells
    (cells : ∀ (C : SSet.{u}) [C.Quasicategory] (R : Resolution (gamma.obj C))
      (d : ℕ) (j : SimplexCategoryᵒᵖ), Nonempty (Attachment.Cells (sectionMap R d j))) :
    Expected.extension.{u} := by
  apply extension_of_sections
  intro C _ R d j
  exact Attachment.anodyne (cells C R d j).some

namespace Box
open Mot MotKan Normal
open scoped SSet.modelCategoryQuillen
variable {d : ℕ} {n l : SimplexCategory} {j : SimplexCategoryᵒᵖ}

structure String (d : ℕ) (j : SimplexCategoryᵒᵖ) where
  n : SimplexCategory
  J : Index n ⥤ SimplexCategoryᵒᵖ
  p : n ⟶ ⦋1⦌
  t : n ⟶ ⦋d⦌
  e : p.toOrderHom 0 = 0
  v : p.toOrderHom (Fin.last n.len) = 1
  g : J.obj (Fin.last n.len) ⟶ j

variable (c : String d j)

structure Point (X : Diagram.{u}) (c : String d j) (l : SimplexCategory) where
  s : Flag c.n l
  h : Admissible 0 (Fin.last _) s
  x : (X.obj (c.J.obj 0)).obj (op l)

def Point.raw (y : Point X c l) : Rep X d j l :=
  ⟨c.n,c.J,c.p,stdSimplex.objEquiv.symm c.t,_,_,y.s,y.h,c.e,c.v,y.x,c.g⟩

def cube (X : Diagram.{u}) : SSet.{u} where
  obj m := Point X c m.unop
  map f := ↾fun y =>
    ⟨y.s ∘ f.unop.toOrderHom,⟨y.h.1.comp f.unop.toOrderHom.monotone,fun _ => y.h.2 _⟩,
      (X.obj _).map f y.x⟩
  map_id := by
    intro m
    apply ConcreteCategory.hom_ext
    rintro ⟨s,h,x⟩
    dsimp
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp := by
    intro m k l f g
    apply ConcreteCategory.hom_ext
    rintro ⟨s,h,x⟩
    dsimp
    rw [CategoryTheory.Functor.map_comp]
    rfl

def put (R : Resolution X) : cube c X ⟶ (R.W.obj Δ[d]).obj j where
  app _ := ↾fun y => R.gen (Point.raw c y)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro y
    exact R.vert (Point.raw c y) f.unop

structure Mark (c : String d j) where
  k : Index c.n
  left : 0 ≠ k
  right : Fin.last c.n.len ≠ k

variable {c} (m : Mark c)

def interior (y : Point X c l) : Prop :=
  (∀ i, i ≠ m.k → ∃ a, i ∈ y.s a) ∧
  (∀ i ∈ y.s 0, i ≠ m.k → i = 0 ∨ i = Fin.last _) ∧
  (if c.p.toOrderHom m.k = 0 then m.k ∉ y.s 0 else ∃ a, m.k ∈ y.s a)

def face (X : Diagram.{u}) : (cube c X).Subcomplex where
  obj _ := {y | ¬interior m (X := X) y}
  map f y h w := by
    change ¬ interior m y at h
    apply h
    change interior m _ at w
    refine ⟨fun i hi => ?_,fun i hi => w.2.1 i (y.h.1 (Fin.zero_le _) hi),?_⟩
    · obtain ⟨a,ha⟩ := w.1 i hi
      exact ⟨_,ha⟩
    · have a := w.2.2
      split_ifs at a ⊢
      · exact fun e => a (y.h.1 (Fin.zero_le _) e)
      · obtain ⟨i,hi⟩ := a
        exact ⟨_,hi⟩

def sweepFlag (y : Point X c l) (t : (Δ[1] : SSet.{u}).obj (op l)) : Flag c.n l :=
  fun a => {i | if i = m.k then
    (if c.p.toOrderHom m.k = 0 then i ∈ y.s a ∨ stdSimplex.asOrderHom t a = 1
      else i ∈ y.s a ∧ stdSimplex.asOrderHom t a = 1)
    else i ∈ y.s a}

lemma sweep_ok (y : Point X c l) (t : (Δ[1] : SSet.{u}).obj (op l)) :
    Admissible 0 (Fin.last _) (sweepFlag m y t) := by
  constructor
  · intro a b ab i h
    have p := @y.h.1 a b ab
    have q : stdSimplex.asOrderHom t a = 1 → stdSimplex.asOrderHom t b = 1 := by
      intro e
      exact le_antisymm (Fin.le_last _) (e ▸ (stdSimplex.asOrderHom t).monotone ab)
    simp only [sweepFlag,Set.mem_ofPred_eq] at h ⊢
    split_ifs at h ⊢
    · exact h.imp (fun e => p e) q
    · exact ⟨p h.1,q h.2⟩
    · exact p h
  · intro a
    simp only [sweepFlag,Set.mem_ofPred_eq,ite_eq_right m.left,ite_eq_right m.right]
    exact ⟨(y.h.2 a).1,(y.h.2 a).2.1,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩

def sweep (X : Diagram.{u}) : cube c X ⊗ Δ[1] ⟶ cube c X where
  app _ := ↾fun z => ⟨_,sweep_ok m z.1 z.2,z.1.x⟩
  naturality _ _ _ := rfl

def fromEnd : Fin 2 := if c.p.toOrderHom m.k = 0 then 1 else 0
def toEnd : Fin 2 := if c.p.toOrderHom m.k = 0 then 0 else 1

lemma stable {i} (y : Point X c i) (t : (Δ[1] : SSet.{u}).obj (op i))
    (h : ¬interior m y) :
    ¬interior m (⟨_,sweep_ok m y t,y.x⟩ : Point X c i) := by
  intro u
  apply h
  refine ⟨fun a ha => ?_,fun a e ha => ?_,?_⟩
  · obtain ⟨k,hk⟩ := u.1 a ha
    exact ⟨k,by simpa only [sweepFlag,Set.mem_ofPred_eq,ite_eq_right ha] using hk⟩
  · apply u.2.1 a _ ha
    simpa only [sweepFlag,Set.mem_ofPred_eq,ite_eq_right ha] using e
  · have w := u.2.2
    simp only [sweepFlag,Set.mem_ofPred_eq,ite_true] at w
    split_ifs at w ⊢
    · exact fun e => w (Or.inl e)
    · obtain ⟨a,h,_⟩ := w
      exact ⟨a,h⟩

lemma reset (X : Diagram.{u}) : Subcomplex.range (endpoint _ (fromEnd m) ≫ sweep m X) ≤ face m X := by
  rintro i _ ⟨x,rfl⟩ h
  have w := h.2.2
  change (if c.p.toOrderHom m.k = 0 then
    m.k ∉ sweepFlag m x (stdSimplex.const 1 (fromEnd m) i) 0 else
      ∃ a, m.k ∈ sweepFlag m x (stdSimplex.const 1 (fromEnd m) i) a) at w
  simp only [sweepFlag,Set.mem_ofPred_eq,ite_true,fromEnd] at w
  split_ifs at w
  · exact w (Or.inr rfl)
  · obtain ⟨a,_,e⟩ := w
    exact (show (0 : Fin 2) ≠ 1 by decide) e

lemma finish (X : Diagram.{u}) : endpoint _ (toEnd m) ≫ sweep m X = 𝟙 _ := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext
  intro x
  have e : sweepFlag m (X := X) (l := i.unop) x (stdSimplex.const 1 (toEnd m) i) = x.s := by
    funext a
    ext k
    simp only [sweepFlag,Set.mem_ofPred_eq,toEnd]
    split_ifs
    · exact or_iff_left (show (0 : Fin 2) ≠ 1 by decide)
    · exact and_iff_left rfl
    · rfl
  exact (show ∀ s h, s = x.s → (⟨s,h,x.x⟩ : Point X c i.unop) = x by
    rintro s h rfl; rfl) _ _ e

lemma face_anodyne (X : Diagram.{u}) : anodyneExtensions (face m X).ι := by
  let A := face m X
  let H := sweep m X
  let d := Subcomplex.lift _ (reset m X)
  have w : Subcomplex.range ((A.ι ▷ Δ[1]) ≫ H) ≤ A := by
    rintro i _ ⟨⟨y,t⟩,rfl⟩
    exact stable m y.val t y.property
  let k := Subcomplex.lift _ w
  intro E S p hp
  have : HomotopicalAlgebra.Fibration p := (HomotopicalAlgebra.fibration_iff _).mpr hp
  constructor
  intro a b sq
  obtain ⟨L,_,e,v⟩ := prism A p (fromEnd m) (d ≫ a) (k ≫ a) (H ≫ b)
    (by rw [Category.assoc,sq.w,← Category.assoc]; rfl)
    (by rw [Category.assoc,sq.w,← Category.assoc]; rfl)
    (by rw [← Category.assoc,← Category.assoc]; rfl)
  refine ⟨⟨endpoint _ (toEnd m) ≫ L,?_,?_⟩⟩
  · change (endpoint _ (toEnd m) ≫ (A.ι ▷ Δ[1])) ≫ L = _
    rw [Category.assoc,e,← Category.assoc]
    have eq : endpoint _ (toEnd m) ≫ k = 𝟙 _ := by
      apply (cancel_mono A.ι).mp
      rw [Category.assoc,Subcomplex.lift_ι,← Category.assoc]
      change (A.ι ≫ endpoint _ (toEnd m)) ≫ sweep m X = _
      rw [Category.assoc,finish,Category.comp_id,Category.id_comp]
    rw [eq,Category.id_comp]
  · rw [Category.assoc,v,← Category.assoc,finish,Category.id_comp]

lemma full_of_visible (r : Rep X d j l) (h : visible r) :
    r.a = 0 ∧ r.b = Fin.last _ := by
  obtain ⟨a,ha⟩ := h 0
  obtain ⟨b,hb⟩ := h (Fin.last _)
  exact ⟨le_antisymm ((r.h.2 a).2.2 ha).1 (Fin.zero_le _),
    le_antisymm (Fin.le_last _) ((r.h.2 b).2.2 hb).2⟩

lemma as_point (r : Rep X d j l) (h : visible r) :
    ∃ c : String d j, ∃ x : Point X c l, Point.raw c x = r := by
  obtain ⟨ha,hb⟩ := full_of_visible r h
  clear h
  obtain ⟨n,J,p,t,a,b,s,h,e,v,x,g⟩ := r
  change a = 0 at ha
  change b = Fin.last _ at hb
  subst a b
  exact ⟨⟨n,J,p,stdSimplex.objEquiv t,e,v,g⟩,⟨s,h,x⟩,rfl⟩

lemma raw_inj {c q : String d j} {x : Point X c l} {y : Point X q l}
    (h : Point.raw c x = Point.raw q y) : c = q ∧ HEq x y := by
  obtain ⟨n,J,p,t,e,v,g⟩ := c
  obtain ⟨n',J',p',t',e',v',g'⟩ := q
  obtain ⟨s,hx,x⟩ := x
  obtain ⟨s',hy,y⟩ := y
  unfold Point.raw at h
  cases h
  exact ⟨rfl,HEq.rfl⟩

def good (c : String d j) : Prop :=
  (show (Labels d).obj (op c.n) from
    (c.J,stdSimplex.objEquiv.symm c.p,stdSimplex.objEquiv.symm c.t)) ∈
    (Labels d).nonDegenerate c.n.len

lemma big {y : Point X c l} (h : visible (Point.raw c y)) (u : minimal (Point.raw c y)) :
    interior m y := by
  refine ⟨fun i _ => h i,fun i hi _ => u i hi,?_⟩
  split
  · exact fun e => (u _ e).elim (fun a => m.left a.symm) (fun a => m.right a.symm)
  · exact h _

lemma full_or_short (R : Resolution X) (y : Point X c l) (h : ¬ interior m y) :
    ∃ t : Rep X d j l, visible t ∧ minimal t ∧ reduced t ∧
      R.gen (Point.raw c y) = R.gen t ∧ t.n.len < c.n.len := by
  let r := Point.raw c y
  obtain ⟨t,v,u,n,e,w,k⟩ := normalize R r
  refine ⟨t,v,u,n,e,w.lt_of_ne fun eq => h (big m ?_ ?_)⟩
  · intro i
    obtain ⟨a,ha⟩ := k eq i
    exact ⟨a,ha.1⟩
  · have a := (full_of_visible _ (k eq)).1
    have b := (full_of_visible _ (k eq)).2
    intro i hi
    have low : r.ends.c = r.a := a
    have high : r.ends.d = r.b := b
    have p := core_minimal r i ⟨hi,by rw [low,high]; exact (r.h.2 _).2.2 hi⟩
    exact p.imp (·.trans low) (·.trans high)

/-- The absent and persistent exceptional coordinates give the two kinds
of missing cube face. -/
def missing (x : Point X c l) : Prop :=
  if c.p.toOrderHom m.k = 0 then ∀ i, m.k ∉ x.s i else m.k ∈ x.s 0

lemma dichotomy (x : Point X c l) (h : interior m x) :
    missing m x ∨ (visible (Point.raw c x) ∧ minimal (Point.raw c x)) := by
  by_cases w : missing m x
  · exact Or.inl w
  right
  have k := h.2.2
  unfold missing at w
  constructor
  · intro i
    by_cases e : i = m.k
    · subst i
      split_ifs at w k
      · exact _root_.not_forall_not.mp w
      · exact k
    · exact h.1 i e
  · intro i hi
    refine h.2.1 i hi (fun e => ?_)
    subst i
    split_ifs at w k
    · exact k hi
    · exact w hi

lemma bounds (m : Mark c) : 2 ≤ c.n.len := by
  have a := m.left
  have b := m.right
  have h := m.k.isLt
  change (0 : Fin (c.n.len+1)) ≠ m.k at a
  have hb : m.k.val ≠ c.n.len := fun e => b (Fin.ext e.symm)
  have ha : m.k.val ≠ 0 := fun e => a (Fin.ext e.symm)
  omega

end Box

namespace Box
open Mot Normal
variable {d : ℕ} {l : SimplexCategory} {j : SimplexCategoryᵒᵖ}

def baseString (d : ℕ) (j : SimplexCategoryᵒᵖ) : String d j :=
  ⟨⦋1⦌,(Functor.const _).obj j,𝟙 _,⦋1⦌.const _ (Fin.last d),rfl,rfl,𝟙 _⟩

lemma base_good (d : ℕ) (j : SimplexCategoryᵒᵖ) : good (baseString d j) := by
  intro e
  obtain ⟨n,hn,f,x,h⟩ := e
  have t : f ≫ stdSimplex.objEquiv x.2.1 = 𝟙 ⦋1⦌ :=
    congrArg (fun a : (Labels d).obj (op ⦋1⦌) => stdSimplex.objEquiv a.2.1) h
  change ⦋1⦌ ⟶ ⦋n⦌ at f
  have : Mono f := mono_of_mono_fac t
  exact hn.not_ge (@SimplexCategory.len_le_of_mono _ _ f this)

lemma base_point (x : Point X (baseString d j) l) :
    Point.raw _ x = corner X d j (op l) x.x := by
  apply raw_eq
  funext i
  apply Set.eq_univ_of_forall
  intro k
  change Fin 2 at k
  fin_cases k
  · exact (x.h.2 i).1
  · exact (x.h.2 i).2.1

lemma base_range (R : Resolution X) (x : Point X (baseString d j) l) :
    R.gen (Point.raw _ x) ∈ Set.range ((sectionMap R d j).app (op l)) := by
  rw [base_point]
  exact ⟨_,rfl⟩

def NormalPoint {c : String d j} (x : Point X c l) :=
  visible (Point.raw c x) ∧ minimal (Point.raw c x)

lemma pt_inj (R : Resolution X) {c q : String d j} (hc : good c) (hq : good q)
    {x : Point X c l} {y : Point X q l} (hx : NormalPoint x) (hy : NormalPoint y)
    (e : R.gen (Point.raw c x) = R.gen (Point.raw q y)) :
    c = q ∧ HEq x y :=
  raw_inj (gen_inj R hx.1 hc hx.2 hy.1 hq hy.2 e)

lemma nonbase (R : Resolution X) {c : String d j} (hc : good c) (ne : c ≠ baseString d j)
    {x : Point X c l} (hx : NormalPoint x) :
    R.gen (Point.raw c x) ∉ Set.range ((sectionMap R d j).app (op l)) := by
  rintro ⟨y,e⟩
  let z : Point X (baseString d j) l := ⟨fun _ => Set.univ,
    ⟨monotone_const,fun _ => ⟨trivial,trivial,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩,y⟩
  have hz : NormalPoint z := by
    refine ⟨fun i => ⟨0,trivial⟩,fun i _ => ?_⟩
    change Fin 2 at i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact ne (pt_inj R hc (base_good _ _) hx hz e.symm).1

structure Pair (d : ℕ) (j : SimplexCategoryᵒᵖ) where
  high : String d j
  low : String d j
  mark : Mark high
  hg : good high
  lg : good low
  len : high.n.len = low.n.len + 1

namespace Pair
variable (p : Pair d j)

def rank := 2 * p.high.n.len + (p.high.p.toOrderHom p.mark.k).val

def onFace (x : Point X p.high l) := interior p.mark x ∧ missing p.mark x

/-- The missing face of this box parametrizes the normal simplices of
the lower-dimensional string, with the same image in the resolution. -/
structure Match (R : Resolution X) : Prop where
  onto : ∀ {l} (x : Point X p.low l), NormalPoint x →
    ∃ y : Point X p.high l, p.onFace y ∧ R.gen (Point.raw _ y) = R.gen (Point.raw _ x)
  into : ∀ {l} (y : Point X p.high l), p.onFace y →
    ∃ x : Point X p.low l, NormalPoint x ∧ R.gen (Point.raw _ y) = R.gen (Point.raw _ x)
  inj : ∀ {l} (y z : Point X p.high l), p.onFace y → p.onFace z →
    R.gen (Point.raw _ y) = R.gen (Point.raw _ z) → y = z

def contains (s : String d j) := p.high = s ∨ p.low = s

lemma label_of_interior (R : Resolution X) (h : p.Match R)
    (y : Point X p.high l) (hy : interior p.mark y) :
    ∃ s, p.contains s ∧ good s ∧ ∃ z : Point X s l, NormalPoint z ∧
      R.gen (Point.raw _ y) = R.gen (Point.raw _ z) := by
  rcases dichotomy p.mark y hy with e|e
  · exact ⟨_,Or.inr rfl,p.lg,h.into y ⟨hy,e⟩⟩
  · exact ⟨_,Or.inl rfl,p.hg,y,e,rfl⟩

lemma image (R : Resolution X) (h : p.Match R) {s : String d j} (hs : p.contains s)
    (z : Point X s l) (hz : NormalPoint z) :
    ∃ y : Point X p.high l, interior p.mark y ∧
      R.gen (Point.raw _ y) = R.gen (Point.raw _ z) := by
  rcases hs with rfl|rfl
  · exact ⟨z,big p.mark hz.1 hz.2,rfl⟩
  · obtain ⟨y,hy,e⟩ := h.onto z hz
    exact ⟨y,hy.1,e⟩

lemma inj (R : Resolution X) (h : p.Match R) (x y : Point X p.high l)
    (hx : interior p.mark x) (hy : interior p.mark y)
    (e : R.gen (Point.raw _ x) = R.gen (Point.raw _ y)) : x = y := by
  have ne : p.low ≠ p.high := fun w => by have := p.len; rw [w] at this; omega
  rcases dichotomy p.mark x hx with u|u <;> rcases dichotomy p.mark y hy with v|v
  · exact h.inj x y ⟨hx,u⟩ ⟨hy,v⟩ e
  · obtain ⟨z,hz,k⟩ := h.into x ⟨hx,u⟩
    exact (ne (pt_inj R p.lg p.hg hz v (k.symm.trans e)).1).elim
  · obtain ⟨z,hz,k⟩ := h.into y ⟨hy,v⟩
    exact (ne (pt_inj R p.lg p.hg hz u (k.symm.trans e.symm)).1).elim
  · exact eq_of_heq (pt_inj R p.hg p.hg u v e).2

end Pair

structure Matching (R : Resolution X) (d : ℕ) (j : SimplexCategoryᵒᵖ) where
  pairs : Set (Pair d j)
  matchFace : ∀ p ∈ pairs, p.Match R
  cover : ∀ s : String d j, good s → s ≠ baseString d j → ∃ p ∈ pairs, p.contains s
  nonbase : ∀ p ∈ pairs, ¬ p.contains (baseString d j)
  unique : ∀ p ∈ pairs, ∀ q ∈ pairs, ∀ s, p.contains s → q.contains s → p = q
  tie : ∀ p ∈ pairs, ∀ q ∈ pairs, p.high.n.len = q.high.n.len →
    ∀ {l} (x : Point X p.high l), ¬ interior p.mark x →
    ∀ y : Point X q.low l, NormalPoint y →
    R.gen (Point.raw _ x) = R.gen (Point.raw _ y) → q.rank < p.rank

def cells (R : Resolution X) (M : Matching R d j) : Attachment.Cells (sectionMap R d j) where
  I := ULift.{u} M.pairs
  earlier p q := p.down.val.rank < q.down.val.rank
  wf := measure (fun p : ULift.{u} M.pairs => p.down.val.rank) |>.wf
  dom p := cube p.down.val.high X
  face p := face p.down.val.mark X
  anodyne p := face_anodyne p.down.val.mark X
  put p := put p.down.val.high R
  cover := by
    intro m z
    obtain ⟨r,rfl⟩ := R.surj (T := Δ[d]) (j := j) (m := m.unop) z
    obtain ⟨t,v,h,g,e,_⟩ := normalize R r
    obtain ⟨s,x,rfl⟩ := as_point t v
    rw [e]
    by_cases w : s = baseString d j
    · subst s; exact Or.inl (base_range R x)
    obtain ⟨p,hp,u⟩ := M.cover s g w
    obtain ⟨y,hy,k⟩ := p.image R (M.matchFace p hp) u x ⟨v,h⟩
    exact Or.inr ⟨⟨⟨p,hp⟩⟩,y,not_not.mpr hy,k⟩
  lower := by
    rintro ⟨⟨p,hp⟩⟩ m y hy
    change ¬interior p.mark (X := X) y at hy
    obtain ⟨t,v,h,g,e,w⟩ := full_or_short p.mark R y hy
    obtain ⟨s,x,rfl⟩ := as_point t v
    change R.gen (Point.raw _ y) ∈ _ ∨ _
    by_cases a : s = baseString d j
    · subst s; exact Or.inl (e.symm ▸ base_range R x)
    obtain ⟨q,hq,u⟩ := M.cover s g a
    obtain ⟨z,_,k⟩ := q.image R (M.matchFace q hq) u x ⟨v,h⟩
    refine Or.inr ⟨⟨⟨q,hq⟩⟩,?_,z,k.trans e.symm⟩
    change q.rank < p.rank
    have bit : (q.high.p.toOrderHom q.mark.k).val < 2 := (q.high.p.toOrderHom q.mark.k).isLt
    change s.n.len < p.high.n.len at w
    rcases u with rfl|rfl
    · unfold Pair.rank; omega
    · rcases lt_or_eq_of_le (show q.high.n.len ≤ p.high.n.len by have := q.len; omega) with u|u
      · unfold Pair.rank; omega
      · exact M.tie p hp q hq u.symm y hy x ⟨v,h⟩ e
  outside := by
    rintro ⟨⟨p,hp⟩⟩ m y hy
    obtain ⟨s,hs,g,x,hx,e⟩ := p.label_of_interior R (M.matchFace p hp)
      (l := m.unop) y (not_not.mp hy)
    change R.gen (Point.raw _ y) ∉ _
    rw [e]
    exact nonbase R g (fun eq => M.nonbase p hp (eq ▸ hs)) hx
  separate := by
    rintro ⟨⟨p,hp⟩⟩ ⟨⟨q,hq⟩⟩ m x y hx hy e
    obtain ⟨s,hs,g,a,ha,k⟩ := p.label_of_interior R (M.matchFace p hp)
      (l := m.unop) x (not_not.mp hx)
    obtain ⟨t,ht,f,b,hb,w⟩ := q.label_of_interior R (M.matchFace q hq)
      (l := m.unop) y (not_not.mp hy)
    have z := (pt_inj R g f ha hb (k.symm.trans (e.trans w))).1
    exact ULift.ext (Subtype.ext (M.unique p hp q hq s hs (z.symm ▸ ht)))
  inj := by
    rintro ⟨⟨p,hp⟩⟩ m x hx y hy e
    exact p.inj R (M.matchFace p hp) (l := m.unop) x y (not_not.mp hx) (not_not.mp hy) e

end Box

theorem extension_of_matching
    (h : ∀ (C : SSet.{u}) [C.Quasicategory] (R : Resolution (gamma.obj C))
      (d : ℕ) (j : SimplexCategoryᵒᵖ), Nonempty (Box.Matching R d j)) :
    Expected.extension.{u} := by
  apply extension_of_cells
  intro C _ R d j
  exact ⟨Box.cells R (h C R d j).some⟩

namespace Box
open Mot Normal
variable {d : ℕ} {l : SimplexCategory} {j : SimplexCategoryᵒᵖ}
  {c q : String d j} {p : Pair d j}

abbrev last (c : String d j) : Index c.n := Fin.last _

/-- The low string embeds as all indices except the marked one on the
lower side, or all indices except the last on the upper side. -/
structure Step (p : Pair d j) where
  u : p.low.n ⟶ p.high.n
  inj : Function.Injective u.toOrderHom
  first : u.toOrderHom 0 = 0
  lastEq : u.toOrderHom (last p.low) =
    if p.high.p.toOrderHom p.mark.k = 0 then last p.high else p.mark.k
  excluded : (if p.high.p.toOrderHom p.mark.k = 0 then p.mark.k else last p.high)
    ∉ Set.range u.toOrderHom
  range : ∀ i, i ≠ p.mark.k → i ≠ last p.high → i ∈ Set.range u.toOrderHom
  J : p.low.J = u.toOrderHom.toFunctor ⋙ p.high.J
  cut : p.low.p = u ≫ p.high.p
  lab : p.low.t = u ≫ p.high.t
  post : HEq p.low.g
    (p.high.J.map (homOfLE (Fin.le_last (u.toOrderHom (last p.low)))) ≫ p.high.g)

namespace Step
variable (s : Step p)
def expand (x : Point X p.low l) : Flag p.high.n l :=
  fun i => insert (last p.high) (s.u.toOrderHom '' x.s i)

lemma expand_ok (x : Point X p.low l) :
    Admissible 0 (last p.high) (s.expand x) := by
  refine ⟨fun _ _ e => Set.insert_subset_insert (Set.image_mono (x.h.1 e)),fun i =>
    ⟨Or.inr ⟨0,(x.h.2 i).1,s.first⟩,Or.inl rfl,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩

lemma last_pre {i} (e : s.u.toOrderHom i = last p.high) : i = last p.low := by
  apply s.inj
  exact le_antisymm (s.u.toOrderHom.monotone (Fin.le_last _)) (e ▸ Fin.le_last _)

lemma pre {x : Point X p.low l} {i k} : s.u.toOrderHom k ∈ s.expand x i ↔ k ∈ x.s i := by
  refine ⟨?_,fun h => Or.inr ⟨k,h,rfl⟩⟩
  rintro (e|⟨a,ha,e⟩)
  · rw [s.last_pre e]; exact (x.h.2 i).2.1
  · rwa [← s.inj e]

lemma front {x : Point X p.low l} (h : NormalPoint x) {y : Point X p.high l}
    (e : y.s = s.expand x) : p.onFace y := by
  have k := s.lastEq
  have z := s.excluded
  have mem (i) : s.u.toOrderHom (last p.low) ∈ y.s i := by
    rw [e,s.pre]
    exact (x.h.2 i).2.1
  have miss (b : p.high.p.toOrderHom p.mark.k = 0) (i) : p.mark.k ∉ y.s i := by
    rw [ite_eq_left b] at z
    rw [e]
    rintro (w|⟨a,_,w⟩)
    · exact p.mark.right w.symm
    · exact z ⟨a,w⟩
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    by_cases w : i = last p.high
    · subst i; exact ⟨0,(y.h.2 0).2.1⟩
    obtain ⟨a,rfl⟩ := s.range i hi w
    obtain ⟨b,hb⟩ := h.1 a
    exact ⟨b,by rw [e,s.pre]; exact hb⟩
  · intro i hi hk
    rw [e] at hi
    rcases hi with w|⟨a,ha,rfl⟩
    · exact Or.inr w
    rcases h.2 a ha with r|r
    · exact Or.inl ((congrArg s.u.toOrderHom r).trans s.first)
    · have w := (congrArg s.u.toOrderHom r).trans k
      split at w
      · exact Or.inr w
      · exact (hk w).elim
  · split_ifs with b
    · exact miss b 0
    · rw [ite_eq_right b] at k
      exact ⟨0,k ▸ mem 0⟩
  · unfold missing
    split_ifs with b
    · exact miss b
    · rw [ite_eq_right b] at k
      exact k ▸ mem 0

def restrict (y : Point X p.high l) : Flag p.low.n l :=
  fun i => s.u.toOrderHom ⁻¹' y.s i

lemma last_mem {y : Point X p.high l} (h : p.onFace y) (i : Index l) :
    s.u.toOrderHom (last p.low) ∈ y.s i := by
  rw [s.lastEq]
  have e := h.2
  unfold missing at e
  split_ifs at e ⊢
  · exact (y.h.2 i).2.1
  · exact y.h.1 (Fin.zero_le _) e

lemma restrict_ok {y : Point X p.high l} (h : p.onFace y) :
    Admissible 0 (last p.low) (s.restrict y) := by
  refine ⟨fun _ _ e => Set.preimage_mono (y.h.1 e),fun i =>
    ⟨?_,s.last_mem h i,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
  change s.u.toOrderHom 0 ∈ y.s i
  rw [s.first]
  exact (y.h.2 i).1

lemma back {y : Point X p.high l} (h : p.onFace y) {x : Point X p.low l}
    (e : x.s = s.restrict y) : NormalPoint x ∧ y.s = s.expand x := by
  have eq (i k) : k ∈ x.s i ↔ s.u.toOrderHom k ∈ y.s i := by rw [e]; rfl
  have z (k) (hk : s.u.toOrderHom k = p.mark.k) : k = last p.low := by
    have w := s.lastEq
    split at w
    · have a := s.excluded
      simp_all only [ite_true]
      exact (a ⟨k,hk⟩).elim
    · exact s.inj (hk.trans w.symm)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k
    by_cases w : s.u.toOrderHom k = p.mark.k
    · rw [z k w]; exact ⟨0,(x.h.2 0).2.1⟩
    obtain ⟨a,ha⟩ := h.1.1 _ w
    exact ⟨a,(eq _ _).mpr ha⟩
  · intro k hk
    by_cases w : s.u.toOrderHom k = p.mark.k
    · exact Or.inr (z k w)
    rcases h.1.2.1 _ ((eq _ _).mp hk) w with a|a
    · exact Or.inl (s.inj (a.trans s.first.symm))
    · exact Or.inr (s.last_pre a)
  · funext i
    ext k
    constructor
    · intro hk
      by_cases b : k = last p.high
      · exact Or.inl b
      have u : k ∈ Set.range s.u.toOrderHom := by
        by_cases a : k = p.mark.k
        · subst k
          have t := h.2
          unfold missing at t
          split at t
          · exact (t i hk).elim
          · exact ⟨_,s.lastEq.trans (ite_eq_right (by assumption))⟩
        · exact s.range _ a b
      obtain ⟨a,rfl⟩ := u
      exact Or.inr ⟨a,(eq _ _).mpr hk,rfl⟩
    · rintro (rfl|⟨a,ha,rfl⟩)
      · exact (y.h.2 i).2.1
      · exact (eq _ _).mp ha

lemma gen (R : Resolution X) (x : Point X p.low l) (y : Point X p.high l)
    (e : y.s = s.expand x) (w : HEq x.x y.x) :
    R.gen (Point.raw _ y) = R.gen (Point.raw _ x) := by
  let a := s.u.toOrderHom 0
  let b := s.u.toOrderHom (last p.low)
  let r := Point.raw _ y
  have ea : a = 0 := s.first
  have ha : a ∈ r.s 0 := ea.symm ▸ (r.h.2 0).1
  have hb : b ∈ r.s 0 := by
    change s.u.toOrderHom _ ∈ y.s 0
    rw [e,s.pre]
    exact (x.h.2 0).2.1
  have ec : r.p.toOrderHom a = 0 :=
    (SimplexCategory.congr_toOrderHom_apply s.cut 0).symm.trans p.low.e
  have vb : r.p.toOrderHom b = 1 :=
    (SimplexCategory.congr_toOrderHom_apply s.cut _).symm.trans p.low.v
  have crop (i) : imageFlag s.u x.s i = r.s i ∩ Set.Icc a b := by
    change _ = y.s i ∩ _
    rw [e]
    ext k
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨Or.inr ⟨z,hz,rfl⟩,s.u.toOrderHom.monotone (Fin.zero_le _),
        s.u.toOrderHom.monotone (Fin.le_last _)⟩
    · rintro ⟨(rfl|h),_,h'⟩
      · exact ⟨_,(x.h.2 i).2.1,le_antisymm (Fin.le_last _) h'⟩
      · exact h
  let z := Raw.mk (X := X) (T := (Δ[d] : SSet.{u})) r.n r.J r.p r.t a b _
    (admissible_image s.u x.h) ec vb
    ((X.map (r.J.map (homOfLE ((r.h.2 0).2.2 ha).1))).app _ r.x)
    (r.J.map (homOfLE ((r.h.2 0).2.2 hb).2) ≫ r.g)
  have h : Over (Point.raw _ x) z s.u := by
    refine ⟨s.J,s.cut,congrArg stdSimplex.objEquiv.symm s.lab,rfl,rfl,rfl,?_,s.post⟩
    apply w.trans
    change HEq r.x ((X.map (r.J.map (homOfLE ((r.h.2 0).2.2 ha).1))).app _ r.x)
    generalize ((r.h.2 0).2.2 ha).1 = f
    have h0 : a = r.a := ea
    exact (show ∀ b (h : r.a ≤ b), b = r.a →
      HEq r.x ((X.map (r.J.map (homOfLE h))).app _ r.x) by
        rintro _ h rfl
        simp) a f h0
  exact (R.gen_rel (Rel.trim r a b ha hb ec vb (admissible_image s.u x.h) crop)).trans
    ((R.exact_rel _ _).mpr (Quot.eq.mp h.sound)).symm

include s in
lemma eq_obj : p.low.J.obj 0 = p.high.J.obj 0 := by
  rw [s.J]
  exact congrArg p.high.J.obj s.first

lemma point_eq {x y : Point X p.high l} (e : x.s = y.s) (w : x.x = y.x) : x = y := by
  cases x; cases y
  congr

def up (x : Point X p.low l) : Point X p.high l :=
  ⟨_,s.expand_ok x,cast (congrArg (fun j => (X.obj j).obj (op l)) s.eq_obj) x.x⟩
def down (y : Point X p.high l) (h : p.onFace y) : Point X p.low l :=
  ⟨_,s.restrict_ok h,cast (congrArg (fun j => (X.obj j).obj (op l)) s.eq_obj.symm) y.x⟩

include s in
lemma matching (R : Resolution X) : p.Match R := by
  have hd {l} (y : Point X p.high l) (h : p.onFace y) :
      NormalPoint (s.down y h) ∧ y.s = s.expand (s.down y h) ∧
      R.gen (Point.raw _ y) = R.gen (Point.raw _ (s.down y h)) := by
    obtain ⟨a,b⟩ := s.back h (x := s.down y h) rfl
    exact ⟨a,b,s.gen R _ _ b (cast_heq _ _)⟩
  constructor
  · intro l x hx
    exact ⟨s.up x,s.front hx rfl,s.gen R _ _ rfl (cast_heq _ _).symm⟩
  · intro l y hy
    exact ⟨s.down y hy,(hd y hy).1,(hd y hy).2.2⟩
  · intro l y z hy hz e
    obtain ⟨a,b,w⟩ := hd y hy
    obtain ⟨a',b',w'⟩ := hd z hz
    have u := eq_of_heq (pt_inj R p.lg p.lg a a' (w.symm.trans (e.trans w'))).2
    apply point_eq
    · rw [b,b',u]
    · exact eq_of_heq ((cast_heq _ y.x).symm.trans
        ((heq_of_eq (congrArg Point.x u)).trans (cast_heq _ z.x)))

end Step
end Box
namespace Box
open Mot Normal
variable {d : ℕ} {l : SimplexCategory} {j : SimplexCategoryᵒᵖ}
  {c q : String d j} {p : Pair d j}

def UnitArrow {A B : SimplexCategoryᵒᵖ} (f : A ⟶ B) := ∃ e : A = B, f = eqToHom e

lemma unit_comp {A B C : SimplexCategoryᵒᵖ} {f : A ⟶ B} {g : B ⟶ C}
    (h : UnitArrow g) : UnitArrow (f ≫ g) ↔ UnitArrow f := by
  obtain ⟨rfl,rfl⟩ := h
  simp

lemma unit_heq {A B A' B' : SimplexCategoryᵒᵖ} {f : A ⟶ B} {g : A' ⟶ B'}
    (e : A = A') (w : B = B') (h : HEq f g) : UnitArrow f ↔ UnitArrow g := by
  subst A' B'
  rw [eq_of_heq h]

def path (c : String d j) (a : Index c.n) : c.J.obj a ⟶ j :=
  c.J.map (homOfLE (Fin.le_last a)) ≫ c.g

def term (c : String d j) (a : Index c.n) : Prop :=
  c.t.toOrderHom a = Fin.last d ∧ UnitArrow (path c a)

def repeatAt (c : String d j) (a b : Index c.n) (h : a ≤ b) : Prop :=
  c.p.toOrderHom a = c.p.toOrderHom b ∧ c.t.toOrderHom a = c.t.toOrderHom b ∧
    UnitArrow (c.J.map (homOfLE h))

def Regular (c : String d j) := ∀ a b : Index c.n, a.val + 1 = b.val →
  ∀ h : a ≤ b, ¬ repeatAt c a b h

lemma repeat_term {a b : Index c.n} {h : a ≤ b} (hb : term c b)
    (e : c.p.toOrderHom a = c.p.toOrderHom b) :
    repeatAt c a b h ↔ term c a := by
  have k : path c a = c.J.map (homOfLE h) ≫ path c b := by
    unfold path
    rw [← Category.assoc,← c.J.map_comp]
    rfl
  unfold repeatAt term
  rw [k,unit_comp hb.2,hb.1]
  exact and_iff_right e

def word (c : String d j) : (Labels d).obj (op c.n) :=
  (c.J,stdSimplex.objEquiv.symm c.p,stdSimplex.objEquiv.symm c.t)

lemma good_regular (hc : good c) : Regular c := by
  rintro a b ab h ⟨ep,et,eq,w⟩
  let f : c.n ⟶ c.n := SimplexCategory.Hom.mk
    ⟨fun x => if x = a then b else x,by
      intro x y e
      dsimp
      split_ifs <;> omega⟩
  have le (i : Index c.n) : i ≤ f.toOrderHom i := by
    change i ≤ if i = a then b else i
    by_cases hi : i = a
    · rw [ite_eq_left hi,hi]; exact h
    · rw [ite_eq_right hi]
  have u (i : Index c.n) : UnitArrow (c.J.map (homOfLE (le i))) := by
    change UnitArrow (c.J.map (homOfLE (show i ≤ if i = a then b else i from le i)))
    by_cases e : i = a
    · subst i
      have z : (if a = a then b else a) = b := by simp
      exact ⟨eq.trans (congrArg c.J.obj z.symm),by
        rw [show homOfLE (show a ≤ if a = a then b else a from le a) =
          homOfLE h ≫ eqToHom z.symm from Subsingleton.elim _ _,c.J.map_comp,w,eqToHom_map,eqToHom_trans]⟩
    · have z : (if i = a then b else i) = i := ite_eq_right e
      exact ⟨congrArg c.J.obj z.symm,by
        rw [show homOfLE (show i ≤ if i = a then b else i from le i) =
          eqToHom z.symm from Subsingleton.elim _ _,eqToHom_map]⟩
  choose obj he using u
  have ej : c.J = f.toOrderHom.toFunctor ⋙ c.J := by
    apply CategoryTheory.Functor.ext_of_iso
      (NatIso.ofComponents (fun i => eqToIso (obj i)) ?_) obj (fun _ => rfl)
    intro i k g
    change c.J.map g ≫ eqToHom (obj k) = eqToHom (obj i) ≫ c.J.map _
    rw [← he,← he,← c.J.map_comp,← c.J.map_comp]
    rfl
  have ep' : c.p = f ≫ c.p := by
    ext i : 3
    change _ = c.p.toOrderHom (if i = a then b else i)
    split <;> subst_vars <;> first | rfl | assumption
  have et' : c.t = f ≫ c.t := by
    ext i : 3
    change _ = c.t.toOrderHom (if i = a then b else i)
    split <;> subst_vars <;> first | rfl | assumption
  have fix : (Labels d).map f.op (word c) = word c := by
    exact Prod.ext ej.symm (Prod.ext (congrArg stdSimplex.objEquiv.symm ep'.symm)
      (congrArg stdSimplex.objEquiv.symm et'.symm))
  have : Mono f := (Labels d).mono_of_nonDegenerate ⟨_,hc⟩ f _ fix
  have fa := SimplexCategory.congr_toOrderHom_apply (SimplexCategory.eq_id_of_mono f) a
  change (if a = a then b else a) = a at fa
  rw [ite_eq_left rfl] at fa
  rw [fa] at ab
  omega

lemma regular_good (hc : Regular c) : good c := by
  intro e
  obtain ⟨n,hn,f,⟨J,p,t⟩,h⟩ := e
  change c.n ⟶ ⦋n⦌ at f
  have ex : ∃ i : Fin c.n.len, f.toOrderHom i.castSucc = f.toOrderHom i.succ := by
    by_contra! he
    have sm : StrictMono f.toOrderHom := Fin.strictMono_iff_lt_succ.mpr
      fun i => lt_of_le_of_ne (f.toOrderHom.monotone i.castSucc_le_succ) (he i)
    have : Mono f := SimplexCategory.mono_iff_injective.mpr sm.injective
    exact hn.not_ge (SimplexCategory.len_le_of_mono f)
  obtain ⟨i,hi⟩ := ex
  obtain ⟨ej,k⟩ := Prod.mk.inj h.symm
  obtain ⟨ep,et⟩ := Prod.mk.inj k
  have eJ : c.J = f.toOrderHom.toFunctor ⋙ J := ej
  have eP : c.p = f ≫ stdSimplex.objEquiv p := congrArg stdSimplex.objEquiv ep
  have eT : c.t = f ≫ stdSimplex.objEquiv t := congrArg stdSimplex.objEquiv et
  apply hc i.castSucc i.succ rfl i.castSucc_le_succ
  unfold repeatAt
  rw [eP,eT,eJ]
  refine ⟨congrArg (stdSimplex.objEquiv p).toOrderHom hi,
    congrArg (stdSimplex.objEquiv t).toOrderHom hi,congrArg J.obj hi,?_⟩
  exact (congrArg J.map (show f.toOrderHom.toFunctor.map (homOfLE i.castSucc_le_succ) =
    eqToHom hi from Subsingleton.elim _ _)).trans (eqToHom_map J hi)
end Box
namespace Box
open Mot Normal
variable {d : ℕ} {l : SimplexCategory} {j : SimplexCategoryᵒᵖ}
  {c q : String d j} {p : Pair d j}

lemma pos (c : String d j) : 0 < c.n.len := by
  by_contra! h
  have e : (0 : Index c.n) = last c := Fin.ext (by change 0 = c.n.len; omega)
  have z := c.e
  rw [e,c.v] at z
  exact (by decide : (1 : Fin 2) ≠ 0) z

def prev (c : String d j) : Index c.n := ⟨c.n.len - 1, by omega⟩
lemma prev_val (c : String d j) : (prev c).val + 1 = c.n.len := Nat.sub_add_cancel (pos c)

def large (c : String d j) : Prop :=
  term c (last c) ∧ (c.p.toOrderHom (prev c) ≠ 0 ∨ term c (prev c))

lemma bit {i : Index c.n} (h : c.p.toOrderHom i ≠ 0) : c.p.toOrderHom i = 1 := by
  exact (show ∀ z : Fin 2, z ≠ 0 → z = 1 by decide) _ h

lemma path_last (c : String d j) : path c (last c) = c.g := by
  change c.J.map (𝟙 _) ≫ c.g = _
  rw [c.J.map_id,Category.id_comp]

lemma last_term (c : String d j) :
    term c (last c) ↔ c.t.toOrderHom (last c) = Fin.last d ∧ UnitArrow c.g := by
  rw [term,path_last]

lemma base_large (d : ℕ) (j : SimplexCategoryᵒᵖ) : large (baseString d j) := by
  refine ⟨⟨rfl,rfl,?_⟩,Or.inr ⟨rfl,rfl,?_⟩⟩ <;>
    change 𝟙 j ≫ 𝟙 j = 𝟙 j <;> rw [Category.id_comp]

structure Link (c q : String d j) where
  len : c.n.len = q.n.len + 1
  f : q.n ⟶ c.n
  val : ∀ i, (f.toOrderHom i).val = i.val
  J : q.J = f.toOrderHom.toFunctor ⋙ c.J
  lab : q.t = f ≫ c.t
  cut : ∀ i : Index q.n, i ≠ last q → q.p.toOrderHom i = c.p.toOrderHom (f.toOrderHom i)
  post : HEq q.g (path c (f.toOrderHom (last q)))
  endTerm : term c (last c)
  side : c.p.toOrderHom (prev c) = 0 ↔ term q (last q)

namespace Link
variable (s : Link c q)

lemma last_eq : s.f.toOrderHom (last q) = prev c := by
  apply Fin.ext
  rw [s.val]
  change q.n.len = _
  have := prev_val c
  have := s.len
  omega

lemma obj (i) : q.J.obj i = c.J.obj (s.f.toOrderHom i) := by rw [s.J]; rfl

lemma arrow (i k) (h : i ≤ k) :
    HEq (q.J.map (homOfLE h)) (c.J.map (homOfLE (s.f.toOrderHom.monotone h))) := by
  rw [s.J]
  rfl

lemma path_eq (i) : HEq (path q i) (path c (s.f.toOrderHom i)) := by
  have h := s.f.toOrderHom.monotone (Fin.le_last i)
  have e : path c (s.f.toOrderHom i) = c.J.map (homOfLE h) ≫ path c (s.f.toOrderHom (last q)) := by
    unfold path
    rw [← Category.assoc,← c.J.map_comp]
    rfl
  rw [e]
  exact (show ∀ {A B C D : SimplexCategoryᵒᵖ} (f : A ⟶ B) (g : C ⟶ D)
    (u : B ⟶ j) (v : D ⟶ j), A = C → B = D → HEq f g → HEq u v → HEq (f ≫ u) (g ≫ v) by
      rintro _ _ _ _ f g u v rfl rfl a b
      rw [eq_of_heq a,eq_of_heq b]) _ _ _ _ (s.obj i) (s.obj _) (s.arrow _ _ _) s.post

lemma term_iff (i) : term q i ↔ term c (s.f.toOrderHom i) := by
  unfold term
  rw [s.lab,unit_heq (s.obj i) rfl (s.path_eq i)]
  rfl

lemma repeated (i k) (h : i ≤ k) (e : q.p.toOrderHom i = c.p.toOrderHom (s.f.toOrderHom i))
    (w : q.p.toOrderHom k = c.p.toOrderHom (s.f.toOrderHom k)) :
    repeatAt q i k h ↔ repeatAt c _ _ (s.f.toOrderHom.monotone h) := by
  unfold repeatAt
  rw [e,w,s.lab,unit_heq (s.obj i) (s.obj k) (s.arrow _ _ h)]
  rfl

include s
lemma term_prev : term c (prev c) ↔ term q (last q) := by
  rw [← s.last_eq,← s.term_iff]

lemma high : large c :=
  ⟨s.endTerm,or_iff_not_imp_left.mpr fun e => s.term_prev.mpr (s.side.mp (not_not.mp e))⟩

lemma low (h : good c) : ¬ large q := by
  rintro ⟨t,z⟩
  have e := s.side.mpr t
  have w : q.p.toOrderHom (prev q) = 0 := by
    rw [s.cut _ (fun eq => by
      have v := prev_val q
      rw [eq] at v
      change q.n.len + 1 = q.n.len at v
      omega)]
    exact le_antisymm ((c.p.toOrderHom.monotone (s.f.toOrderHom.monotone
      (Fin.le_last _))).trans_eq (s.last_eq ▸ e)) (Fin.zero_le _)
  have a := (s.term_iff _).mp (z.resolve_left (not_not.mpr w))
  apply good_regular h (s.f.toOrderHom (prev q)) (prev c)
    (by rw [s.val,prev_val,← s.last_eq,s.val]; rfl)
    (s.last_eq ▸ s.f.toOrderHom.monotone (Fin.le_last _))
  exact (repeat_term (s.term_prev.mpr t) (le_antisymm
    ((c.p.toOrderHom.monotone (s.last_eq ▸ s.f.toOrderHom.monotone (Fin.le_last _))))
    (le_trans e.le (Fin.zero_le _)))).mpr a

omit s in
lemma prev_ne (c : String d j) : prev c ≠ last c := by
  intro e
  have w := prev_val c
  rw [e] at w
  exact Nat.succ_ne_self _ w

lemma low_good (h : good c) : good q := by
  apply regular_good
  intro a b e ab w
  have na : a ≠ last q := fun z => by
    rw [z] at e
    change q.n.len + 1 = b.val at e
    omega
  have ep : q.p.toOrderHom b = c.p.toOrderHom (s.f.toOrderHom b) := by
    by_cases z : b = last q
    · subst b; rw [s.last_eq]
      rw [← w.1,s.cut a na]
      apply le_antisymm
      · rw [← s.last_eq]
        exact c.p.toOrderHom.monotone (s.f.toOrderHom.monotone (Fin.le_last _))
      · rw [← s.cut a na,w.1,q.v]
        exact Fin.le_last _
    · exact s.cut b z
  exact good_regular h _ _ (by rw [s.val,s.val,e]) _
    ((s.repeated a b ab (s.cut a na) ep).mp w)

lemma pre (i : Index c.n) (hi : i ≠ last c) : ∃ k, s.f.toOrderHom k = i := by
  have v : i.val ≠ c.n.len := fun e => hi (Fin.ext e)
  have := s.len
  exact ⟨⟨i.val,by omega⟩,Fin.ext (s.val _)⟩

lemma high_good (h : good q) (a : ¬large q) : good c := by
  apply regular_good
  intro i k e ik w
  by_cases z : k = last c
  · subst k
    have ep : i = prev c := Fin.ext (Nat.add_right_cancel (e.trans (prev_val c).symm))
    subst i
    have t := s.term_prev.mp ((repeat_term s.endTerm w.1).mp w)
    exact (by decide : (0 : Fin 2) ≠ 1) ((s.side.mpr t).symm.trans (w.1.trans c.v))
  obtain ⟨b,rfl⟩ := s.pre k z
  obtain ⟨u,rfl⟩ := s.pre i (fun h => z (le_antisymm (Fin.le_last _) (h ▸ ik)))
  rw [s.val,s.val] at e
  have na : u ≠ last q := fun w => by
    rw [w] at e
    change q.n.len + 1 = b.val at e
    omega
  have nb : q.p.toOrderHom b = c.p.toOrderHom (s.f.toOrderHom b) := by
    by_cases hb : b = last q
    · subst b
      rw [q.v,s.last_eq]
      symm
      apply bit
      intro v
      have ueq : u = prev q := Fin.ext (Nat.add_right_cancel (e.trans (prev_val q).symm))
      have t := s.side.mp v
      exact a ⟨t,Or.inr (ueq ▸ (s.term_iff _).mpr
        ((repeat_term ((s.term_iff _).mp t) w.1).mp w))⟩
    · exact s.cut b hb
  have ub : u ≤ b := Fin.le_def.mpr (by omega)
  exact good_regular h u b e ub ((s.repeated u b ub (s.cut u na) nb).mpr w)

def emb : q.n ⟶ c.n := SimplexCategory.Hom.mk
  ⟨fun i => if i = last q ∧ c.p.toOrderHom (prev c) = 0 then last c else s.f.toOrderHom i,by
    intro a b h
    dsimp
    split_ifs with e g g
    · exact le_rfl
    · exact (g ⟨le_antisymm (Fin.le_last _) (e.1 ▸ h),e.2⟩).elim
    · exact Fin.le_last _
    · exact s.f.toOrderHom.monotone h⟩

lemma emb_apply (i) : s.emb.toOrderHom i =
    if i = last q ∧ c.p.toOrderHom (prev c) = 0 then last c else s.f.toOrderHom i := rfl

lemma emb_J : q.J = s.emb.toOrderHom.toFunctor ⋙ c.J := by
  rw [s.J]
  have h (i) : s.f.toOrderHom i ≤ s.emb.toOrderHom i := by
    rw [emb_apply]; split <;> first | exact Fin.le_last _ | exact le_rfl
  have z (i) : UnitArrow (c.J.map (homOfLE (h i))) := by
    suffices ∀ b (w : s.f.toOrderHom i ≤ b), b = s.emb.toOrderHom i →
        UnitArrow (c.J.map (homOfLE w)) from this _ (h i) rfl
    rw [emb_apply]
    by_cases e : i = last q ∧ c.p.toOrderHom (prev c) = 0
    · rw [ite_eq_left e]
      intro b w a
      subst b
      have t : term c (s.f.toOrderHom i) := by
        rw [e.1,s.last_eq]
        exact s.term_prev.mpr (s.side.mp e.2)
      exact (unit_comp ((last_term c).mp s.endTerm).2).mp t.2
    · rw [ite_eq_right e]
      intro b w a
      subst b
      exact ⟨rfl,c.J.map_id _⟩
  choose o r using z
  apply CategoryTheory.Functor.ext_of_iso
    (NatIso.ofComponents (fun i => eqToIso (o i)) ?_) o (fun _ => rfl)
  intro i k g
  change c.J.map _ ≫ eqToHom (o k) = eqToHom (o i) ≫ c.J.map _
  rw [← r,← r,← c.J.map_comp,← c.J.map_comp]
  rfl

abbrev pair (h : good c) : Pair d j where
  high := c
  low := q
  hg := h
  lg := s.low_good h
  len := s.len
  mark := ⟨prev c,by
    intro w
    have e := prev_val c
    rw [← w] at e
    change 0 + 1 = c.n.len at e
    have := s.len
    have := pos q
    omega,(prev_ne c).symm⟩

def step (h : good c) : Step (s.pair h) where
  u := s.emb
  inj := by
    intro i k e
    change s.emb.toOrderHom i = s.emb.toOrderHom k at e
    rw [emb_apply,emb_apply] at e
    have n (a) : s.f.toOrderHom a ≠ last c := by
      intro t
      have w := s.val a
      rw [t] at w
      change c.n.len = _ at w
      have := s.len
      omega
    split_ifs at e with b w w
    · exact b.1.trans w.1.symm
    · exact (n k e.symm).elim
    · exact (n i e).elim
    · exact Fin.ext ((s.val i).symm.trans ((congrArg Fin.val e).trans (s.val k)))
  first := by
    rw [emb_apply,ite_eq_right]
    · exact Fin.ext (s.val _)
    · intro e
      have t := q.e
      rw [e.1,q.v] at t
      exact (by decide : (1 : Fin 2) ≠ 0) t
  lastEq := by
    change s.emb.toOrderHom (last q) = if c.p.toOrderHom (prev c) = 0 then last c else prev c
    simp [emb_apply,s.last_eq]
  excluded := by
    rintro ⟨i,e⟩
    change s.emb.toOrderHom i = (if c.p.toOrderHom (prev c) = 0 then prev c else last c) at e
    rw [emb_apply] at e
    have len := s.len
    split_ifs at e with a b b
    · exact prev_ne c e.symm
    · exact b a.2
    · exact a ⟨Fin.ext ((s.val i).symm.trans ((congrArg Fin.val e).trans
        (by change _ = q.n.len; have := prev_val c; omega))),b⟩
    · have z := s.val i
      rw [e] at z
      change c.n.len = i.val at z
      have hi : i.val < q.n.len + 1 := i.isLt
      omega
  range := by
    intro i hi hj
    obtain ⟨k,rfl⟩ := s.pre i hj
    refine ⟨k,?_⟩
    change s.emb.toOrderHom k = _
    rw [emb_apply,ite_eq_right]
    exact fun a => hi ((congrArg s.f.toOrderHom a.1).trans s.last_eq)
  J := s.emb_J
  cut := by
    ext i : 3
    change q.p.toOrderHom i = c.p.toOrderHom (s.emb.toOrderHom i)
    rw [emb_apply]
    by_cases e : i = last q
    · subst i
      rw [q.v,s.last_eq]
      split_ifs with a
      · exact c.v.symm
      · exact (bit (fun e => a ⟨rfl,e⟩)).symm
    · rw [ite_eq_right (fun a => e a.1),s.cut _ e]
  lab := by
    rw [s.lab]
    ext i : 3
    change c.t.toOrderHom (s.f.toOrderHom i) = c.t.toOrderHom (s.emb.toOrderHom i)
    rw [emb_apply]; split
    · rename_i e
      rw [e.1,s.last_eq,(s.term_prev.mpr (s.side.mp e.2)).1,s.endTerm.1]
    · rfl
  post := by
    change HEq q.g (path c (s.emb.toOrderHom (last q)))
    rw [emb_apply,s.last_eq]
    by_cases he : c.p.toOrderHom (prev c) = 0
    · rw [ite_eq_left ⟨rfl,he⟩]
      obtain ⟨a,b⟩ := ((last_term q).mp (s.side.mp he)).2
      obtain ⟨d,w⟩ := s.endTerm.2
      rw [b,w]
      exact (eqToHom_heq_id_cod _ _ _).trans (eqToHom_heq_id_cod _ _ _).symm
    · rw [ite_eq_right (fun a => he a.2),← s.last_eq]
      exact s.post

end Link
end Box

namespace Box
open Mot Normal
variable {d : ℕ} {l : SimplexCategory} {j : SimplexCategoryᵒᵖ}
  {c q b : String d j} {p : Pair d j}

lemma string_ext (en : c.n.len = q.n.len)
    (obj : ∀ i k, i.val = k.val → c.J.obj i = q.J.obj k)
    (arr : ∀ i k u v, i.val = u.val → k.val = v.val → ∀ (h : i ≤ k) (w : u ≤ v),
      HEq (c.J.map (homOfLE h)) (q.J.map (homOfLE w)))
    (cut : ∀ i k, i.val = k.val → c.p.toOrderHom i = q.p.toOrderHom k)
    (lab : ∀ i k, i.val = k.val → c.t.toOrderHom i = q.t.toOrderHom k)
    (post : HEq c.g q.g) : c = q := by
  have w := SimplexCategory.ext en
  obtain ⟨n,J,p,t,e,v,g⟩ := c
  obtain ⟨m,K,u,y,a,b,z⟩ := q
  change n = m at w
  subst m
  have eq : J = K := CategoryTheory.Functor.hext (fun i => obj i i rfl)
    (fun i k f => arr i k i k rfl rfl (leOfHom f) (leOfHom f))
  have ep : p = u := by ext i : 3; exact cut i i rfl
  have et : t = y := by ext i : 3; exact lab i i rfl
  subst K u y
  cases eq_of_heq post
  rfl

lemma terminal_arrow (h : term c (last c)) (i : Index c.n) :
    HEq (c.J.map (homOfLE (Fin.le_last i))) (path c i) := by
  obtain ⟨e,w⟩ := ((last_term c).mp h).2
  unfold path
  rw [w]
  exact (comp_eqToHom_heq _ _).symm

lemma unit_end_eq (hc : term c (last c)) (hq : term q (last q)) : HEq c.g q.g := by
  obtain ⟨e,w⟩ := ((last_term c).mp hc).2
  obtain ⟨f,z⟩ := ((last_term q).mp hq).2
  rw [w,z]
  exact (eqToHom_heq_id_cod _ _ _).trans (eqToHom_heq_id_cod _ _ _).symm

namespace Link
variable (s : Link c q)
include s
lemma low_eq (t : Link c b) : q = b := by
  have len := s.len.symm.trans t.len
  have u (i : Index q.n) (k : Index b.n) (w : i.val = k.val) :
      s.f.toOrderHom i = t.f.toOrderHom k := Fin.ext (by rw [s.val,t.val,w])
  apply string_ext (Nat.add_right_cancel len)
  · intro i k e
    rw [s.obj,t.obj,u i k e]
  · intro i k a b e f h w
    apply (s.arrow _ _ h).trans
    apply HEq.trans _ (t.arrow _ _ w).symm
    exact (show ∀ (i k a b : Index c.n) (x : i ≤ k) (y : a ≤ b), i = a → k = b →
      HEq (c.J.map (homOfLE x)) (c.J.map (homOfLE y)) by
        rintro i k _ _ x y rfl rfl; rfl) _ _ _ _ _ _ (u i a e) (u k b f)
  · intro i k e
    by_cases z : i = last q
    · subst i
      have ek : k = last b := Fin.ext (e.symm.trans (Nat.add_right_cancel len))
      rw [ek,q.v,b.v]
    have ek : k ≠ last b := fun w => z (Fin.ext (e.trans
      ((congrArg Fin.val w).trans (Nat.add_right_cancel len).symm)))
    rw [s.cut i z,t.cut k ek,u i k e]
  · intro i k e
    rw [s.lab,t.lab]
    exact congrArg c.t.toOrderHom (u i k e)
  · apply s.post.trans
    rw [s.last_eq,← t.last_eq]
    exact t.post.symm

lemma high_eq (t : Link b q) : c = b := by
  have len := s.len.trans t.len.symm
  have split (i : Index c.n) (k : Index b.n) (e : i.val = k.val) :
      (i = last c ∧ k = last b) ∨
      ∃ a, s.f.toOrderHom a = i ∧ t.f.toOrderHom a = k := by
    by_cases z : i = last c
    · subst i
      exact Or.inl ⟨rfl,Fin.ext (e.symm.trans len)⟩
    obtain ⟨a,rfl⟩ := s.pre _ z
    exact Or.inr ⟨a,rfl,Fin.ext (by rw [t.val,← e,s.val])⟩
  apply string_ext len
  · intro i k e
    rcases split i k e with ⟨rfl,rfl⟩|⟨a,rfl,rfl⟩
    · exact ((last_term c).mp s.endTerm).2.choose.trans
        ((last_term b).mp t.endTerm).2.choose.symm
    · exact (s.obj a).symm.trans (t.obj a)
  · intro i k u v e f h w
    rcases split k v f with ⟨rfl,rfl⟩|⟨y,rfl,rfl⟩
    · apply (terminal_arrow s.endTerm i).trans
      apply HEq.trans _ (terminal_arrow t.endTerm u).symm
      rcases split i u e with ⟨rfl,rfl⟩|⟨a,rfl,rfl⟩
      · rw [path_last,path_last]
        exact unit_end_eq s.endTerm t.endTerm
      · exact (s.path_eq a).symm.trans (t.path_eq a)
    · rcases split i u e with ⟨rfl,rfl⟩|⟨a,rfl,rfl⟩
      · have z : c.n.len ≤ (s.f.toOrderHom y).val := h
        rw [s.val,s.len] at z
        exact (Nat.not_le.mpr y.isLt z).elim
      · have ay : a ≤ y := by
          rw [Fin.le_def,← s.val a,← s.val y]
          exact h
        exact (s.arrow a y ay).symm.trans (t.arrow a y ay)
  · intro i k e
    rcases split i k e with ⟨rfl,rfl⟩|⟨a,rfl,rfl⟩
    · rw [c.v,b.v]
    · by_cases z : a = last q
      · subst a
        rw [s.last_eq,t.last_eq]
        by_cases v : term q (last q)
        · rw [s.side.mpr v,t.side.mpr v]
        · rw [bit (mt s.side.mp v),bit (mt t.side.mp v)]
      · rw [← s.cut _ z,← t.cut _ z]
  · intro i k e
    rcases split i k e with ⟨rfl,rfl⟩|⟨a,rfl,rfl⟩
    · rw [s.endTerm.1,t.endTerm.1]
    · exact (SimplexCategory.congr_toOrderHom_apply (s.lab.symm.trans t.lab) a)
  · exact unit_end_eq s.endTerm t.endTerm
end Link

lemma base_of_short (h : large c) (e : c.n.len = 1) : c = baseString d j := by
  have v (i : Index c.n) : i = 0 ∨ i = last c := by
    have : i.val < 1+1 := by have := i.isLt; omega
    exact or_iff_not_imp_left.mpr fun a => Fin.ext (show i.val = c.n.len from by
      have w : i.val ≠ 0 := fun w => a (Fin.ext w)
      omega)
  have t (i : Index c.n) : term c i := by
    rcases v i with rfl|rfl
    · have z : prev c = 0 := Fin.ext (by change c.n.len - 1 = 0; omega)
      have w := h.2
      rw [z,c.e] at w
      exact w.resolve_left (by simp)
    · exact h.1
  have b := base_large d j
  apply string_ext e
  · intro i k _
    exact (t i).2.choose
  · intro i k a b _ _ w u
    have m : path c i = c.J.map (homOfLE w) ≫ path c k := by
      unfold path
      rw [← Category.assoc,← c.J.map_comp]; rfl
    have r := (t i).2
    rw [m,unit_comp (t k).2] at r
    obtain ⟨z,g⟩ := r
    rw [g]
    exact (eqToHom_heq_id_cod _ _ _).trans (by
      change HEq (𝟙 (c.J.obj k)) (𝟙 j)
      rw [(t k).2.choose])
  · intro i k w
    rcases v i with rfl|rfl
    · rw [c.e,show k = 0 from Fin.ext w.symm]
      rfl
    · rw [c.v,show k = last (baseString d j) from Fin.ext (w.symm.trans e)]
      rfl
  · exact fun i _ _ => (t i).1
  · exact unit_end_eq h.1 b.1

lemma drop (hc : good c) (h : large c) (ne : c ≠ baseString d j) :
    ∃ q, Nonempty (Link c q) := by
  have len : 1 < c.n.len := lt_of_le_of_ne (pos c) (fun e => ne (base_of_short h e.symm))
  let n := c.n.len - 1
  let f : ⦋n⦌ ⟶ c.n := SimplexCategory.Hom.mk
    ⟨fun i => ⟨i.val,by dsimp [n] at *; omega⟩,fun _ _ h => h⟩
  have z : (0 : Fin (n+1)) ≠ Fin.last n :=
    fun e => by have : 0 = n := congrArg Fin.val e; unfold n at this; omega
  let p : ⦋n⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
    ⟨fun i => if i = Fin.last n then 1 else c.p.toOrderHom (f.toOrderHom i),by
      intro i k ik
      dsimp only
      split_ifs with a b b
      · exact le_rfl
      · exact (b (le_antisymm (Fin.le_last _) (a ▸ ik))).elim
      · exact Fin.le_last _
      · exact c.p.toOrderHom.monotone (f.toOrderHom.monotone ik)⟩
  have e : p.toOrderHom 0 = 0 := (ite_eq_right z).trans c.e
  have w : p.toOrderHom (Fin.last n) = 1 := ite_eq_left rfl
  let q : String d j := ⟨⦋n⦌,f.toOrderHom.toFunctor ⋙ c.J,p,f ≫ c.t,e,w,path c (prev c)⟩
  refine ⟨q,⟨⟨(prev_val c).symm,f,fun _ => rfl,rfl,rfl,?_,HEq.rfl,h.1,?_⟩⟩⟩
  · intro i hi
    exact ite_eq_right hi
  · have a : term q (last q) ↔ term c (prev c) := by
      rw [last_term]; rfl
    rw [a]
    refine ⟨fun e => h.2.resolve_left (not_not.mpr e),fun t => ?_⟩
    by_contra v
    exact good_regular hc _ _ (prev_val c) (Fin.le_last _)
      ((repeat_term h.1 ((bit v).trans c.v.symm)).mpr t)

def inc (n : ℕ) : ⦋n⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.castSucc,fun _ _ h => h⟩

lemma appendJ {n : ℕ} (J : Fin (n+1) ⥤ SimplexCategoryᵒᵖ) (g : J.obj (Fin.last n) ⟶ j) :
    ∃ (K : Fin (n+2) ⥤ SimplexCategoryᵒᵖ) (a : K.obj (Fin.last (n+1)) = j),
      J = (inc n).toOrderHom.toFunctor ⋙ K ∧
      HEq g (K.map (homOfLE (Fin.le_last (Fin.last n).castSucc)) ≫ eqToHom a) := by
  let O : Fin (n+2) → SimplexCategoryᵒᵖ := Fin.snoc (α := fun _ => SimplexCategoryᵒᵖ) J.obj j
  have oi (i : Fin (n+1)) : O i.castSucc = J.obj i := Fin.snoc_castSucc _ _ _
  have ol : O (Fin.last (n+1)) = j := Fin.snoc_last _ _
  have os (i : Fin n) : O i.castSucc.succ = J.obj i.succ := oi i.succ
  have es : O (Fin.last n).succ = j := ol
  let M : ∀ i : Fin (n+1), O i.castSucc ⟶ O i.succ :=
    Fin.snoc (α := fun i => O i.castSucc ⟶ O i.succ)
      (fun i => eqToHom (oi i.castSucc) ≫ J.map (homOfLE i.castSucc_le_succ) ≫ eqToHom (os i).symm)
      (eqToHom (oi _) ≫ g ≫ eqToHom es.symm)
  let K := ComposableArrows.mkOfObjOfMapSucc O M
  have k (i : Fin (n+1)) : K.map (homOfLE i.castSucc_le_succ) = M i :=
    ComposableArrows.mkOfObjOfMapSucc_map_succ O M i.val i.isLt
  refine ⟨K,ol,?_,?_⟩
  · apply ComposableArrows.ext (fun i => (oi i).symm)
    intro r hr
    let i : Fin n := ⟨r,hr⟩
    change J.map (homOfLE i.castSucc_le_succ) = eqToHom (oi i.castSucc).symm ≫
      K.map (homOfLE i.castSucc.castSucc_le_succ) ≫ eqToHom (os i)
    rw [k]
    unfold M
    rw [Fin.snoc_castSucc]
    erw [Category.assoc,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
  · change HEq g (K.map (homOfLE (Fin.last n).castSucc_le_succ) ≫ eqToHom es)
    rw [k]
    unfold M
    rw [Fin.snoc_last]
    erw [Category.assoc,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]
    exact (eqToHom_comp_heq _ _).symm

def extendOrd {n d : ℕ} (f : ⦋n⦌ ⟶ ⦋d⦌) : ⦋n+1⦌ ⟶ ⦋d⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.snoc (α := fun _ => Fin (d+1)) f.toOrderHom (Fin.last d),by
    intro i k h
    induction i using Fin.lastCases <;> induction k using Fin.lastCases
    · exact le_rfl
    · exact (Fin.castSucc_lt_last _ |>.not_ge h).elim
    · rw [Fin.snoc_last]; exact Fin.le_last _
    · rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
      exact f.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mp h)⟩

lemma extend_init {n d : ℕ} (f : ⦋n⦌ ⟶ ⦋d⦌) : inc n ≫ extendOrd f = f := by
  ext i : 3
  exact Fin.snoc_castSucc (α := fun _ => Fin (d+1)) (Fin.last d) f.toOrderHom i

lemma extend_end {n d : ℕ} (f : ⦋n⦌ ⟶ ⦋d⦌) :
    (extendOrd f).toOrderHom (Fin.last (n+1)) = Fin.last d := Fin.snoc_last (α := fun _ => Fin (d+1)) (Fin.last d) f.toOrderHom

lemma grow (h : ¬ large q) : ∃ c, Nonempty (Link c q) := by
  classical
  let n := q.n.len
  let P : ⦋n⦌ ⟶ ⦋1⦌ := if term q (last q) then ⦋n⦌.const _ 0 else q.p
  have z : P.toOrderHom 0 = 0 := by unfold P; split; rfl; exact q.e
  have e : (extendOrd P).toOrderHom 0 = 0 :=
    (SimplexCategory.congr_toOrderHom_apply (extend_init P) 0).trans z
  obtain ⟨K,a,u,v⟩ := appendJ q.J q.g
  let c : String d j := ⟨⦋n+1⦌,K,extendOrd P,extendOrd q.t,e,extend_end P,eqToHom a⟩
  refine ⟨c,⟨⟨rfl,inc n,fun _ => rfl,u,(extend_init q.t).symm,?_,v,?_,?_⟩⟩⟩
  · intro i hi
    apply Eq.trans _ (SimplexCategory.congr_toOrderHom_apply (extend_init P) i).symm
    unfold P
    split
    · rename_i t
      have k : q.p.toOrderHom (prev q) = 0 :=
        by_contra fun b => h ⟨t,Or.inl b⟩
      have le : i ≤ prev q := by
        have w : i.val ≠ q.n.len := fun e => hi (Fin.ext e)
        have := prev_val q
        exact Fin.le_def.mpr (by omega)
      exact le_antisymm ((q.p.toOrderHom.monotone le).trans_eq k) (Fin.zero_le _)
    · rfl
  · exact (last_term _).mpr ⟨extend_end q.t,a,rfl⟩
  · change (inc n ≫ extendOrd P).toOrderHom (last q) = 0 ↔ _
    rw [extend_init]
    unfold P
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by rw [q.v]; decide) (by assumption)

def paired (p : Pair d j) : Prop :=
  ∃ (c q : String d j) (s : Link c q) (h : good c), p = s.pair h

lemma paired_cover (s : String d j) (g : good s) (w : s ≠ baseString d j) :
    ∃ p, paired p ∧ p.contains s := by
  by_cases h : large s
  · obtain ⟨q,⟨t⟩⟩ := drop g h w
    exact ⟨t.pair g,⟨_,_,t,g,rfl⟩,Or.inl rfl⟩
  · obtain ⟨c,⟨t⟩⟩ := grow h
    have k := t.high_good g h
    exact ⟨t.pair k,⟨_,_,t,k,rfl⟩,Or.inr rfl⟩

lemma paired_nonbase (h : paired p) : ¬p.contains (baseString d j) := by
  obtain ⟨c,q,s,g,rfl⟩ := h
  change ¬ (c = _ ∨ q = _)
  rintro (rfl|rfl)
  · have t : 1 = q.n.len + 1 := s.len
    have := pos q
    omega
  · exact s.low g (base_large d j)

lemma paired_unique {r : Pair d j} (hp : paired p) (hr : paired r) (b : String d j)
    (h : p.contains b) (k : r.contains b) : p = r := by
  obtain ⟨c,q,s,g,rfl⟩ := hp
  obtain ⟨a,u,t,f,rfl⟩ := hr
  change c = b ∨ q = b at h
  change a = b ∨ u = b at k
  rcases h with rfl|rfl <;> rcases k with k|k
  · subst a
    cases s.low_eq t
    rfl
  · subst u
    exact (t.low f s.high).elim
  · subst a
    exact (s.low g t.high).elim
  · subst u
    cases s.high_eq t
    rfl
end Box

namespace Box
open Mot Normal
variable {d : ℕ} {l : SimplexCategory} {j : SimplexCategoryᵒᵖ}
  {c q b : String d j} {p : Pair d j}

def seen (r : Rep X d j l) (i : Index r.n) : Prop := ∃ a, i ∈ r.s a

lemma minimal_except {y : Point X c l} {m : Mark c}
    (mk : m.k = prev c)
    (w : ∀ i : Index c.n, i ≠ (if c.p.toOrderHom m.k = 0 then m.k else last c) →
      seen (Point.raw c y).core i) : interior m y := by
  let r := Point.raw c y
  have first : seen r.core 0 := by
    apply w
    split
    · exact m.left
    · exact fun e => (Nat.ne_of_gt (pos c)) (Fin.ext_iff.mp e).symm
  have lo : r.ends.c = 0 := le_antisymm first.choose_spec.2.1 (Fin.zero_le _)
  have right (h : c.p.toOrderHom m.k = 0) : r.ends.d = last c := by
    have t := w (last c) (by rw [ite_eq_left h]; exact m.right)
    exact le_antisymm (Fin.le_last _) t.choose_spec.2.2
  have mark (h : c.p.toOrderHom m.k ≠ 0) : seen r.core m.k :=
    w _ (by rw [ite_eq_right h]; exact m.right.symm)
  refine ⟨fun i hi => ?_,fun i hi ne => ?_,?_⟩
  · by_cases z : i = last c
    · subst i; exact ⟨0,(y.h.2 0).2.1⟩
    obtain ⟨a,ha⟩ := w i (by split <;> assumption)
    exact ⟨a,ha.1⟩
  · by_cases a : c.p.toOrderHom i = 0
    · exact Or.inl (le_antisymm ((r.ends.left.2 ⟨hi,a⟩).trans_eq lo) (Fin.zero_le _))
    have e : r.ends.d ≤ i := r.ends.right.2 ⟨hi,bit a⟩
    by_cases z : c.p.toOrderHom m.k = 0
    · rw [right z] at e
      exact Or.inr (le_antisymm (Fin.le_last _) e)
    have b : m.k ≤ i := le_trans (mark z).choose_spec.2.2 e
    have k : m.k.val + 1 = c.n.len := mk.symm ▸ prev_val c
    have bi : m.k.val < i.val := (show m.k < i from lt_of_le_of_ne b ne.symm)
    exact Or.inr (Fin.ext (show i.val = c.n.len from by omega))
  · split_ifs with h
    · intro e
      have z : m.k ≤ r.ends.c := r.ends.left.2 ⟨e,h⟩
      exact m.left (le_antisymm (Fin.zero_le _) (z.trans_eq lo))
    · obtain ⟨a,ha⟩ := mark h
      exact ⟨a,ha.1⟩


lemma single_gap {r t : Rep X d j l} (len : r.n.len = t.n.len + 1)
    {u : r.n ⟶ t.n} (a : Decode r t u) (v : visible t)
    {z : Index r.n} (hz : ¬ seen r z) :
    (∀ i, i ≠ z → seen r i) ∧ Set.InjOn u.toOrderHom (seen r) := by
  classical
  have take (i : Index t.n) : ∃ x, seen r x ∧ u.toOrderHom x = i := by
    obtain ⟨k,hk⟩ := v i
    rw [← a.flag] at hk
    obtain ⟨x,h,e⟩ := hk
    exact ⟨x,⟨k,h⟩,e⟩
  choose f hf w using take
  let F := Finset.univ.image f
  have eq : Fᶜ = {z} := by
    have inj : Function.Injective f := Function.LeftInverse.injective (g := u.toOrderHom) w
    have e : Fᶜ.card = 1 := by
      rw [Finset.card_compl,Finset.card_image_of_injective _ inj,Finset.card_univ,
        Fintype.card_fin,Fintype.card_fin,len,Nat.add_sub_cancel_left]
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp e
    have h : z ∈ Fᶜ := by
      rw [Finset.mem_compl]
      rintro he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact hz (hf i)
    rw [hx,Finset.mem_singleton] at h
    rwa [h]
  have cover (i) (hi : i ≠ z) : ∃ k, f k = i := by
    have e : i ∉ Fᶜ := by rw [eq,Finset.mem_singleton]; exact hi
    obtain ⟨k,_,h⟩ := Finset.mem_image.mp (not_not.mp (Finset.mem_compl.mpr.mt e))
    exact ⟨k,h⟩
  constructor
  · intro i hi
    obtain ⟨k,rfl⟩ := cover i hi
    exact hf k
  · intro i hi k hk e
    obtain ⟨x,rfl⟩ := cover i (fun h => hz (h ▸ hi))
    obtain ⟨y,rfl⟩ := cover k (fun h => hz (h ▸ hk))
    rw [w,w] at e
    rw [e]

lemma decode_of_gen (R : Resolution X) (r t : Rep X d j l) (v : visible t)
    (g : reduced t) (h : minimal t) (e : R.gen r = R.gen t) : Has r.core t := by
  have H : ∀ u v : Rep X d j l, Relation.EqvGen (Rel X Δ[d] j l) u v →
      (Has u.core t ↔ Has v.core t) := by
    intro u w k
    induction k with
    | rel _ _ k => exact invariant v g k
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  have k := H r t ((R.exact_rel _ _).mp e)
  rw [core_min h] at k
  exact k.mpr (has_self v)

lemma retained {x : Point X c l} {y : Point X q l}
    {u : c.n ⟶ q.n} (a : Decode (Point.raw c x).core (Point.raw q y) u)
    (e : seen (Point.raw c x).core (last c))
    (i : Index c.n) (hi : seen (Point.raw c x).core i) (w : term c i) :
    term q (u.toOrderHom i) := by
  let r := Point.raw c x
  let f := r.core.ret.f
  have b : r.ends.d = last c := le_antisymm (Fin.le_last _) e.choose_spec.2.2
  have g : HEq r.core.g c.g := by
    have z : ∀ k (h : k ≤ last c), k = last c →
        HEq (c.J.map (homOfLE h) ≫ c.g) c.g := by
      rintro _ h rfl
      change HEq (c.J.map (𝟙 _) ≫ c.g) c.g
      rw [c.J.map_id,Category.id_comp]
    exact z _ _ b
  have post : HEq c.g q.g := g.symm.trans a.output
  have eq : (Labels d).map f.op (word c) = (Labels d).map u.op (word q) := a.lab
  obtain ⟨ej,ew⟩ := Prod.mk.inj eq
  have J : f.toOrderHom.toFunctor ⋙ c.J = u.toOrderHom.toFunctor ⋙ q.J := ej
  have T : f ≫ c.t = u ≫ q.t := congrArg stdSimplex.objEquiv (Prod.mk.inj ew).2
  have fi : f.toOrderHom i = i := r.core.ret.fix _ i hi.choose_spec
  have fl : f.toOrderHom (last c) = last c := r.core.ret.fix _ _ e.choose_spec
  have ul : u.toOrderHom (last c) = last q := by
    rw [← b]; exact a.hi
  have ep (k) : c.J.obj (f.toOrderHom k) = q.J.obj (u.toOrderHom k) :=
    congrArg (fun F => F.obj k) J
  have he : HEq (c.J.map (homOfLE (f.toOrderHom.monotone (Fin.le_last i))))
      (q.J.map (homOfLE (u.toOrderHom.monotone (Fin.le_last i)))) :=
    (show ∀ (F G : Index c.n ⥤ SimplexCategoryᵒᵖ), F = G →
      HEq (F.map (homOfLE (Fin.le_last i))) (G.map (homOfLE (Fin.le_last i))) by
        rintro _ _ rfl; rfl) _ _ J
  have trans {A B C D : SimplexCategoryᵒᵖ} (l : A ⟶ B) (k : C ⟶ D)
      (u : B ⟶ j) (v : D ⟶ j) (a : A = C) (b : B = D)
      (e : HEq l k) (w : HEq u v) : UnitArrow (l ≫ u) ↔ UnitArrow (k ≫ v) := by
    subst C D
    rw [eq_of_heq e,eq_of_heq w]
  constructor
  · have z := SimplexCategory.congr_toOrderHom_apply T i
    change c.t.toOrderHom (f.toOrderHom i) = q.t.toOrderHom (u.toOrderHom i) at z
    rw [fi] at z
    exact z.symm.trans w.1
  · have ho := ep i
    have hl := ep (last c)
    rw [fi] at ho
    rw [fl,ul] at hl
    apply (trans _ _ _ _ ho hl _ post).mp w.2
    exact (show ∀ (a b : Index c.n) (x y : Index q.n) (h : a ≤ b) (k : x ≤ y),
      HEq (c.J.map (homOfLE h)) (q.J.map (homOfLE k)) →
      a = i → b = last c → y = last q → x = u.toOrderHom i →
      HEq (c.J.map (homOfLE (Fin.le_last i))) (q.J.map (homOfLE (Fin.le_last (u.toOrderHom i)))) by
      rintro _ _ _ _ h k e rfl rfl rfl rfl; exact e) _ _ _ _ _ _ he fi fl ul rfl

lemma tie {p r : Pair d j} (R : Resolution X) (hp : paired p) (hr : paired r)
    (len : p.high.n.len = r.high.n.len)
    (x : Point X p.high l) (hx : ¬ interior p.mark x)
    (y : Point X r.low l) (hy : NormalPoint y)
    (e : R.gen (Point.raw _ x) = R.gen (Point.raw _ y)) : r.rank < p.rank := by
  obtain ⟨c,q,s,h,rfl⟩ := hp
  obtain ⟨a,b,t,g,rfl⟩ := hr
  change c.n.len = a.n.len at len
  change Point X c l at x
  change Point X b l at y
  let z := Point.raw c x
  have gap : ∃ i : Index c.n, i ≠ (if c.p.toOrderHom (prev c) = 0 then prev c else last c) ∧
      ¬ seen z.core i := by
    by_contra! w
    exact hx (minimal_except (m := (s.pair h).mark) rfl w)
  obtain ⟨i,hi,gi⟩ := gap
  obtain ⟨u,hu⟩ := decode_of_gen R z (Point.raw b y) hy.1 (t.low_good g) hy.2 e
  change c.n ⟶ b.n at u
  have size : z.core.n.len = (Point.raw b y).n.len + 1 := len.trans t.len
  obtain ⟨rest,inj⟩ := single_gap size hu hy.1 gi
  have right : seen z.core (last c) := by
    by_cases he : c.p.toOrderHom (prev c) = 0
    · have w := Raw.separate (p := c.p) he z.ends.right.1.2
      have v : (prev c).val < z.ends.d.val := w
      have heq : z.ends.d = last c := Fin.ext (show z.ends.d.val = c.n.len from by
        have ht : z.ends.d.val < c.n.len + 1 := z.ends.d.isLt
        have := prev_val c
        omega)
      rw [← heq]
      exact ⟨0,(z.core.h.2 0).2.1⟩
    · exact rest _ (by rw [ite_eq_right he] at hi; exact hi.symm)
  have last_u : u.toOrderHom (last c) = last b := by
    have eb : z.ends.d = last c := le_antisymm (Fin.le_last _) right.choose_spec.2.2
    rw [← eb]
    exact hu.hi
  have terminal : term b (last b) := last_u ▸ retained hu right _ right s.endTerm
  have up : c.p.toOrderHom (prev c) ≠ 0 := by
    intro he
    have k : seen z.core (prev c) := rest _ (by rw [ite_eq_left he] at hi; exact hi.symm)
    have ne : u.toOrderHom (prev c) ≠ last b := fun w =>
      Link.prev_ne c (inj k right (w.trans last_u.symm))
    have pre : u.toOrderHom (prev c) = prev b := by
      have sur := SimplexCategory.epi_iff_surjective.mp (epi_of_visible hy.1 hu)
      obtain ⟨w,hw⟩ := sur (prev b)
      have wl : w ≠ last c := fun z => Link.prev_ne b (hw.symm.trans
        ((congrArg u.toOrderHom z).trans last_u))
      have k1 : w.val ≠ c.n.len := fun e => wl (Fin.ext e)
      have le : w ≤ prev c := by
        have ht : w.val < c.n.len + 1 := w.isLt
        have := prev_val c
        exact Fin.le_def.mpr (by omega)
      refine le_antisymm ?_ (hw ▸ u.toOrderHom.monotone le)
      have k2 : (u.toOrderHom (prev c)).val ≠ b.n.len := fun e => ne (Fin.ext e)
      have ht : (u.toOrderHom (prev c)).val < b.n.len + 1 := (u.toOrderHom (prev c)).isLt
      have := prev_val b
      exact Fin.le_def.mpr (by omega)
    apply t.low g
    exact ⟨terminal,Or.inr (pre ▸ retained hu right _ k (s.term_prev.mpr (s.side.mp he)))⟩
  change 2 * a.n.len + (a.p.toOrderHom (prev a)).val <
    2 * c.n.len + (c.p.toOrderHom (prev c)).val
  rw [t.side.mpr terminal,bit up]
  change 2 * a.n.len + 0 < 2 * c.n.len + 1
  rw [len]
  exact Nat.add_lt_add_left (by decide) _

def matching (R : Resolution X) (d : ℕ) (j : SimplexCategoryᵒᵖ) : Matching R d j where
  pairs := {p | paired p}
  matchFace := by
    rintro _ ⟨c,q,s,g,rfl⟩
    exact (s.step g).matching R
  cover := paired_cover
  nonbase _ := paired_nonbase
  unique _ h _ k := paired_unique h k
  tie _ h _ k w _ := tie R h k w

end Box

theorem extension : Expected.extension.{u} := by
  apply extension_of_matching
  intro C _ R d j
  exact ⟨Box.matching R d j⟩

end GeoVolumeTwo.MotSegalFlagExtension
