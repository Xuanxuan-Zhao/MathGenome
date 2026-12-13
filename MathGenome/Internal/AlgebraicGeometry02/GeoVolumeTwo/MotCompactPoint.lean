import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactPoint
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMapping
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFiltered

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.CompactPoint
open SSet MotKan MotFilteredCompactClosure HomotopicalAlgebra
open MotMappingLimits.Mixed (smallD bigD)

/-! The comparison is tested on triangles coming from individual stages. We first
transfer homotopy group representatives across the universe lift. -/

abbrev up (A : SSet.{u}) := uliftFunctor.{u+1,u}.obj A
abbrev map {A B : SSet.{u}} (f : A ⟶ B) := uliftFunctor.{u+1,u}.map f

section
variable {A B : SSet.{u}} {x : Vertex A} {n : ℕ}

def lowerRep (a : sphereRep n (C := up A) ⟨x⟩) : sphereRep n x :=
  ⟨{ app := fun m => ↾fun z => (a.val.app m ⟨z.down⟩).down
     naturality := by
       intro m k f
       ext z
       exact congrArg ULift.down (NatTrans.naturality_apply a.val f ⟨z.down⟩) },by
    ext m z
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app a.property m)
      ⟨⟨z.val.down⟩,z.property⟩)⟩

def raiseRep (a : sphereRep n x) : sphereRep n (C := up A) ⟨x⟩ :=
  ⟨smallD n ≫ map a.val,by
    ext m z
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app a.property m)
      ⟨⟨z.val.down⟩,z.property⟩)⟩

def lowerGroup (n : ℕ) (x : Vertex A) :
    homotopyGroup n (C := up A) ⟨x⟩ → homotopyGroup n x :=
  Quot.map lowerRep (by
    rintro a b ⟨H,l,r,k⟩
    refine ⟨{ app := fun m => ↾fun z => (H.app m (⟨z.1.down⟩,⟨z.2.down⟩)).down
              naturality := by
                intro m j f
                apply ConcreteCategory.hom_ext; intro z
                exact (by have w := NatTrans.naturality_apply H f (show (Δ[n] ⊗ Δ[1] : SSet.{u+1}).obj m from (⟨z.1.down⟩,⟨z.2.down⟩)); exact congrArg ULift.down w) },?_,?_,?_⟩
    · ext m z; exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app l m) ⟨z.down⟩)
    · ext m z; exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app r m) ⟨z.down⟩)
    · ext m z; exact (by have w := ConcreteCategory.congr_hom (NatTrans.congr_app k m) (show (∂Δ[n].toSSet ⊗ Δ[1] : SSet.{u+1}).obj m from (⟨⟨z.1.val.down⟩,z.1.property⟩,⟨z.2.down⟩)); exact congrArg ULift.down w))

def raiseGroup (n : ℕ) (x : Vertex A) :
    homotopyGroup n x → homotopyGroup n (C := up A) ⟨x⟩ :=
  Quot.map raiseRep (by
    rintro a b ⟨H,l,r,k⟩
    refine ⟨{ app := fun m => ↾fun z => ⟨H.app m (⟨z.1.down⟩,⟨z.2.down⟩)⟩
              naturality := by
                intro m j f
                apply ConcreteCategory.hom_ext; intro z
                exact (by have w := NatTrans.naturality_apply H f (show (Δ[n] ⊗ Δ[1] : SSet.{u}).obj m from (⟨z.1.down⟩,⟨z.2.down⟩)); exact congrArg ULift.up w) },?_,?_,?_⟩
    · ext m z; exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app l m) ⟨z.down⟩)
    · ext m z; exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app r m) ⟨z.down⟩)
    · ext m z; exact (by have w := ConcreteCategory.congr_hom (NatTrans.congr_app k m) (show (∂Δ[n].toSSet ⊗ Δ[1] : SSet.{u}).obj m from (⟨⟨z.1.val.down⟩,z.1.property⟩,⟨z.2.down⟩)); exact congrArg ULift.up w))

lemma lower_inj (n : ℕ) (x : Vertex A) : Function.Injective (lowerGroup n x) := by
  apply Function.LeftInverse.injective (g := raiseGroup n x)
  intro a
  obtain ⟨a,rfl⟩ := Quot.exists_rep a
  rfl

lemma lower_map (f : A ⟶ B) (n : ℕ) (x : Vertex A) (a) :
    lowerGroup n (f.app _ x) (onGroup (map f) n ⟨x⟩ a) =
      onGroup f n x (lowerGroup n x a) := by
  obtain ⟨a,rfl⟩ := Quot.exists_rep a
  rfl
end

section
variable {A E Y : SSet.{v}} [A.KanComplex] [Y.KanComplex]
  (p : E ⟶ Y) [Fibration p] (i : A ⟶ E)

/-- It suffices to detect null spheres and lift spheres at the stage basepoints. -/
lemma stageGood
    (detect : ∀ (n : ℕ) (x : Vertex A) (a b : homotopyGroup n x),
      onGroup (i ≫ p) n x a = onGroup (i ≫ p) n x b →
      onGroup i n x a = onGroup i n x b)
    (surj : ∀ (n : ℕ) (x : Vertex A), Function.Surjective (onGroup p (n+1) (i.app _ x)))
    (n : ℕ) (a : (∂Δ[n+1] : SSet) ⟶ A) : Good p (a ≫ i) := by
  obtain ⟨H,x,r,l⟩ := normalize a
  apply (goodPath p (H ≫ i) (a := (ι₀ ≫ H) ≫ i)
    (Category.assoc _ _ _).symm (by rw [← Category.assoc,r])).mp
  let t := ι₀ ≫ H
  intro b e
  let d : sphereRep n x := ⟨front n ≫ t,by
    rw [← Category.assoc]
    change (rim n ≫ inc n) ≫ t = _
    rw [Category.assoc,show inc n ≫ t = _ from l,comp_const]⟩
  have w : (hornZero n).ι ≫ b = SSet.const ((i ≫ p).app _ x) := by
    change (inc n ≫ ∂Δ[n+1].ι) ≫ b = _
    rw [Category.assoc,← e,Category.assoc,← Category.assoc,l,const_comp]
  have h := zeroClass b w (onRep (i ≫ p) d) (by
    change (front n ≫ t) ≫ i ≫ p = _
    rw [Category.assoc,← Category.assoc t]
    rw [show (t ≫ i) ≫ p = _ from e,← Category.assoc]
    rfl)
  have z := detect n x (Quot.mk _ d) (Quot.mk _ (nullSphere n x))
    (h.trans (congrArg (Quot.mk _) (Subtype.ext (const_comp x (i ≫ p)).symm)))
  have z' : Quot.mk relHomotopic (onRep i d) = Quot.mk _ (nullSphere n (i.app _ x)) :=
    z.trans (congrArg (Quot.mk _) (Subtype.ext (const_comp x i)))
  have g := pastedGood (𝟙 E) p (t ≫ i)
    (by rw [← Category.assoc, show inc n ≫ t = _ from l,const_comp])
    (onRep i d) (Category.assoc _ _ _).symm z' (goodConst p _ (surj n x))
  rw [Category.comp_id] at g
  exact g b e
end

section
variable {X Y E A : SSet.{v}} {n : ℕ}

def Solves (p : E ⟶ Y) (x : Vertex E) (a : Δ[n] ⟶ Y) :=
  ∃ d : Δ[n] ⟶ E, ∂Δ[n].ι ≫ d = SSet.const x ∧ d ≫ p = a

lemma solvesAlong (p : E ⟶ Y) [Fibration p] (r : Δ[1] ⟶ E)
    (x y : Vertex E) (l : ∀ T : SSet.{v}, ι₀ ≫ snd T Δ[1] ≫ r = SSet.const x)
    (h : ∀ T : SSet.{v}, ι₁ ≫ snd T Δ[1] ≫ r = SSet.const y)
    (a b : Δ[n] ⟶ Y) (H : Δ[n] ⊗ Δ[1] ⟶ Y)
    (ha : ι₀ ≫ H = a) (hb : ι₁ ≫ H = b)
    (k : (∂Δ[n].ι ▷ _) ≫ H = snd _ _ ≫ r ≫ p) :
    Solves p x a ↔ Solves p y b := by
  constructor
  · rintro ⟨d,hd,hp⟩
    obtain ⟨L,_,u,v⟩ := MotKan.prism (SSet.boundary n) p 0 d (snd _ _ ≫ r) H
      (hp.trans ha.symm) ((Category.assoc _ _ _).trans k.symm) ((l _).trans hd.symm)
    exact ⟨ι₁ ≫ L,by rw [← ι₁_comp_assoc,u,h],by rw [Category.assoc,v,hb]⟩
  · rintro ⟨d,hd,hp⟩
    obtain ⟨L,_,u,v⟩ := MotKan.prism (SSet.boundary n) p 1 d (snd _ _ ≫ r) H
      (hp.trans hb.symm) ((Category.assoc _ _ _).trans k.symm) ((h _).trans hd.symm)
    exact ⟨ι₀ ≫ L,by rw [← ι₀_comp_assoc,u,l],by rw [Category.assoc,v,ha]⟩

lemma moveThroughWeak [A.KanComplex] [X.KanComplex] [Y.KanComplex]
    (e : A ⟶ X) (he : SphereIso e) (i : X ⟶ E) (p : E ⟶ Y) [Fibration p]
    (h : ∀ a : (∂Δ[n] : SSet) ⟶ A, Good p (a ≫ e ≫ i)) (b : (∂Δ[n] : SSet) ⟶ X) :
    Good p (b ≫ i) := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{v}) := MotKan.factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{v})
  let q := F.factorizationData e
  have : Fibration q.p := (fibration_iff _).mpr q.hp
  have : q.Z.KanComplex := isFibrant_of_fibration q.p
  have ht := liftComposite q.i q.p q.hi (by rw [q.fac]; exact he)
  have : HasLiftingProperty (Limits.initial.to X) q.p :=
    ht _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (Limits.initial.to _) (Limits.initial.to X) q.p (𝟙 X) := ⟨by simp⟩
  obtain ⟨r,H,_,l,k,_⟩ := deform q.i q.hi
  apply (goodPath p (((b ≫ sq.lift) ▷ _) ≫ H ≫ q.p ≫ i)
    (b := (b ≫ sq.lift ≫ r) ≫ e ≫ i) ?_ ?_).mpr (h _)
  · rw [ι₀_comp_assoc,← Category.assoc ι₀,l,Category.id_comp,Category.assoc,
      ← Category.assoc sq.lift,sq.fac_right,Category.id_comp]
  · simp only [ι₁_comp_assoc,← Category.assoc ι₁ H,k,Category.assoc]
    rw [← Category.assoc q.i,q.fac]
end

lemma liftEnds {A X Y : SSet.{v}} (p : X ⟶ Y) (hp : Kan.Trivial p)
    (a b : A ⟶ X) (H : A ⊗ Δ[1] ⟶ Y) (l : ι₀ ≫ H = a ≫ p) (r : ι₁ ≫ H = b ≫ p) :
    ∃ K : A ⊗ Δ[1] ⟶ X, ι₀ ≫ K = a ∧ ι₁ ≫ K = b ∧ K ≫ p = H := by
  have : Mono (A ◁ ∂Δ[1].ι) := (tensorLeft A).map_mono _
  have : HasLiftingProperty (A ◁ ∂Δ[1].ι) p :=
    hp _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (both a b) (A ◁ ∂Δ[1].ι) p H := by
    constructor
    apply both_ext
    · exact l.symm
    · exact r.symm
  exact ⟨sq.lift,congrArg (ins A 0 ≫ ·) sq.fac_left,congrArg (ins A 1 ≫ ·) sq.fac_left,
    sq.fac_right⟩

open MotMappingCore.Pointwise
section
variable {C J : SSet.{v}} [C.Quasicategory] (x : Vertex C) (F : J ⟶ C)
  (c : Vertex (cocones F))

lemma preserveByStages {κ : Cardinal.{u}} (reg : κ.IsRegular) (hf : FilteredAt κ J)
    (A : Vertex J → SSet.{v}) [∀ j, (A j).KanComplex]
    (e : ∀ j, A j ⟶ mappingSpace x (F.app _ j)) (he : ∀ j, SphereIso (e j))
    (d : ∀ j, A j ⟶ triangles x F c)
    (hd : ∀ j, d j ≫ incoming x F c = e j ≫ enter x F j)
    (solve : ∀ {E : SSet.{v}} [E.KanComplex] (p : E ⟶ mappingSpace x (apex F c))
      [Fibration p] (i : triangles x F c ⟶ E), i ≫ p = comparison x F c →
      ∀ (j : Vertex J) n (a : (∂Δ[n] : SSet) ⟶ A j), Good p (a ≫ d j ≫ i)) :
    PreservesAt x F c := by
  have := mappingKan x (apex F c)
  have ht := incomingTrivial x F c
  obtain ⟨s,hs⟩ := splitTrivial _ ht
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{v}) := MotKan.factorization
  let R := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{v})
  let z := R.factorizationData (s ≫ comparison x F c)
  have : Fibration z.p := (fibration_iff _).mpr z.hp
  have : z.Z.KanComplex := isFibrant_of_fibration z.p
  have : HasLiftingProperty s z.p :=
    MotMappingExistence.sectionAnodyne _ ht _ hs _ z.hp
  let sq : CommSq z.i s z.p (comparison x F c) := ⟨z.fac⟩
  rw [testSection x F c s hs,← stageTest_iff x F c reg hf _ R]
  intro j n a
  have := mappingKan x (F.app _ j)
  apply moveThroughWeak (e j) (he j) (enter x F j ≫ z.i) z.p _ a
  intro b
  obtain ⟨H,l,r,_⟩ := liftEnds _ ht (d j) (e j ≫ enter x F j ≫ s)
    (fst _ _ ≫ e j ≫ enter x F j) (by rw [ι₀_fst_assoc,hd])
    (by rw [ι₁_fst_assoc,Category.assoc,Category.assoc,hs,Category.comp_id])
  apply (goodPath z.p ((b ▷ _) ≫ H ≫ sq.lift) (a := b ≫ d j ≫ sq.lift) ?_ ?_).mp
    (solve z.p sq.lift sq.fac_right j n b)
  · rw [ι₀_comp_assoc,← Category.assoc ι₀,l]
  · rw [ι₁_comp_assoc,← Category.assoc ι₁,r,Category.assoc,Category.assoc,sq.fac_left]
end

lemma raise_components {A B : SSet.{u}} (f : A ⟶ B) (x : Vertex A) (y : Vertex B)
    (h : π₀.mk (f.app _ x) = π₀.mk y) :
    π₀.mk ((map f).app _ ⟨x⟩) = π₀.mk (X := up B) ⟨y⟩ := by
  apply (point_eq (E := up B) ⟨f.app _ x⟩ _ _).mp
  exact congrArg (raiseGroup 0 (f.app _ x)) ((point_eq _ _ _).mpr h)

open MotFiltered.Pieces (Identifies)
section
variable {J : SSet.{u+1}} {F : J ⟶ Spaces.{u}} {c : Vertex (cocones F)}
  (hj : Small.{u} J.N) (hf : FilteredAt Cardinal.aleph0.{u} J) (hc : IsColimit F c)
  (l : ∀ j, Edge (F.app _ j) (apex F c)) (hl : ∀ j, Filtered.Leg c j (l j))
  {E Y : SSet.{u+1}} [E.KanComplex] (p : E ⟶ Y)
  (d : ∀ j, up (Filtered.Obj (F.app _ j)) ⟶ E)
  (v : up (Filtered.Obj (apex F c)) ⟶ Y) (hv : SphereIso v)
  (comm : ∀ j, d j ≫ p = map (Filtered.action (l j)) ≫ v)

omit [E.KanComplex] in
include hj hc hl hv comm in
lemma onto : Function.Surjective (mapπ₀ p) := by
  intro a
  obtain ⟨b,rfl⟩ := hv.1.2 a
  obtain ⟨⟨y⟩,rfl⟩ := π₀.mk_surjective b
  obtain ⟨j,z,w⟩ := MotFiltered.Pieces.componentSurj F hj c hc l hl (π₀.mk y)
  obtain ⟨x,rfl⟩ := π₀.mk_surjective z
  refine ⟨mapπ₀ (d j) (π₀.mk ⟨x⟩),?_⟩
  rw [← mapπ₀_comp_apply,comm,mapπ₀_comp_apply]
  exact congrArg (mapπ₀ v) (raise_components _ _ _ w)

include hj hf hc hl hv comm in
lemma stageDetect
    (move : ∀ {j k : Vertex J} (e : Edge j k),
      ∃ H : Δ[1] ⊗ up (Filtered.Obj (F.app _ j)) ⟶ E,
        MappingCore.atEnd 0 _ ≫ H = d j ∧
        MappingCore.atEnd 1 _ ≫ H = map (Filtered.action (e.map F)) ≫ d k)
    (j : Vertex J) (n : ℕ) (z : Vertex (up (Filtered.Obj (F.app _ j))))
    (a b : homotopyGroup n z) (w : onGroup (d j ≫ p) n z a = onGroup (d j ≫ p) n z b) :
    onGroup (d j) n z a = onGroup (d j) n z b := by
  obtain ⟨x⟩ := z
  erw [comm,groupComp] at w
  have eq := (hv.all n ((map (Filtered.action (l j))).app _ ⟨x⟩)).1 w
  have : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  obtain ⟨k,e,he⟩ := MotFiltered.Pieces.eventualEquality F hj Cardinal.aleph0 hf c hc j
    (l j) (hl j) (lowerGroup n x a) (lowerGroup n x b)
    (by erw [← lower_map,← lower_map,eq])
  obtain ⟨H,s,t⟩ := move e
  apply (Identifies.homotopy a b _ _ H s t).mpr
  apply Identifies.post
  apply lower_inj n ((Filtered.action (e.map F)).app _ x)
  erw [lower_map,lower_map,he]

omit [E.KanComplex] in
include hj hf hc hl hv comm in
lemma stageSurj
    (move : ∀ {j k : Vertex J} (e : Edge j k) (x : Vertex (Filtered.Obj (F.app _ j)))
      {n : ℕ} (a b : Δ[n] ⟶ Filtered.Obj (apex F c)), Filtered.Represents c e x a b →
        Solves p ((d k).app _ ⟨(Filtered.action (e.map F)).app _ x⟩) (smallD n ≫ map b ≫ v) →
        Solves p ((d j).app _ ⟨x⟩) (smallD n ≫ map a ≫ v))
    (j : Vertex J) (n : ℕ) (z : Vertex (up (Filtered.Obj (F.app _ j)))) :
    Function.Surjective (onGroup p (n+1) ((d j).app _ z)) := by
  obtain ⟨x⟩ := z
  intro y
  have aux : ∀ w : Vertex Y, w = v.app _ ⟨(Filtered.action (l j)).app _ x⟩ →
      ∀ a : homotopyGroup (n+1) w, ∃ b : Δ[n+1] ⟶ Y, Solves p ((d j).app _ ⟨x⟩) b ∧
        ∃ h, a = Quot.mk relHomotopic (⟨b,h⟩ : sphereRep (n+1) w) := by
    rintro _ rfl a
    obtain ⟨u,rfl⟩ := (hv.all (n+1) ⟨(Filtered.action (l j)).app _ x⟩).2 a
    obtain ⟨t,rfl⟩ := Quot.exists_rep u
    obtain ⟨k,e,b,r⟩ := MotFiltered.Pieces.positiveRepresentatives hj hf c hc l hl j x n
      (lowerRep t)
    refine ⟨_,move e x _ _ r ?_,(onRep v t).property,rfl⟩
    refine ⟨_,(onRep (d k) (raiseRep b)).property,?_⟩
    change (_ ≫ d k) ≫ p = _
    rw [Category.assoc,comm]
    rfl
  obtain ⟨_,⟨u,hu,rfl⟩,h,rfl⟩ := aux _ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (comm j) _) (show Vertex (up (Filtered.Obj (F.app _ j))) from ⟨x⟩)) y
  exact ⟨Quot.mk _ ⟨u,hu⟩,rfl⟩
end

open MotMappingEnriched
open MotFilteredLimits.Tails.Descent (into intoRun)
open MotMappingExistence.Crossing
variable (t : Vertex Spaces.{u})

def points (y : Vertex Spaces.{u}) : up (Filtered.Obj y) ⟶ mappingSpace t y :=
  into (t.ob 0) (y.ob 0) ≫ reverse t y

lemma pointIso (ht : Diagram.objectSpace t = 𝟙_ SSet) (y : Vertex Spaces.{u}) :
    SphereIso (points t y) := by
  have iso (A B : SSet.{u}) (h : A = 𝟙_ SSet) : IsIso (curry (snd A B)) := by
    subst A
    let r := (λ_ (Mapping (𝟙_ SSet) B)).inv ≫ uncurry (𝟙 (Mapping (𝟙_ SSet) B))
    refine ⟨r,?_,?_⟩
    · unfold r
      rw [← Category.assoc,show curry (snd _ B) ≫ (λ_ _).inv =
        (λ_ B).inv ≫ (_ ◁ curry (snd (𝟙_ SSet) B)) from rfl,Category.assoc,
        ← uncurry_natural_left,Category.comp_id,uncurry_curry]
      rfl
    · apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry]
      rfl
  have := iso (t.ob 0).val (y.ob 0).val ht
  have : IsIso (into (t.ob 0) (y.ob 0)) := by
    unfold into
    infer_instance
  have := kan t y
  have := liftedKan (t.ob 0) (y.ob 0)
  have : (y.ob 0).val.KanComplex := (y.ob 0).property
  have := liftKan (y.ob 0).val
  exact (anodyneIso (into (t.ob 0) (y.ob 0)) (anodyneExtensions.of_isIso _)).comp
    ((weakIso _).mp (weak_of_boundary _ (Resolution.reverse_test t y)))

open MotMappingCore MotMappingCore.LongHom
variable {X Y : Vertex Spaces.{u}}

def strict {U V : Space.{u}} (f : U.val ⟶ V.val) :
    Bridge (fixed Coend.pt U) (fixed Coend.pt V) Coend.pt where
  send _ _ _ _ _ _ _ _ := fun x => f.app _ x
  nat _ _ _ _ _ _ _ _ _ g x := NatTrans.naturality_apply f g.op x
  reindex := by intros; rfl
  before := by intros; rfl
  after := by intros; rfl

abbrev legDiagram (e : Edge X Y) :=
  strict (U := X.ob 0) (V := Y.ob 0) (Filtered.action e)

lemma unitRow {n m : SimplexCategory} {a : Index n} {s : Flag n m}
    (T U : CoherentSimplex KanComplex.{u} false n) (h : Admissible a a s)
    (e : T.ob a = U.ob a) : HEq (row T h) (row U h) := by
  have aux (W : CoherentSimplex KanComplex.{u} false n) :
      row W h = id := funext (W.unit _ _ _ h (singletonFlag h))
  rw [aux,aux]
  have aux₂ {A B : Type u} (q : A = B) : HEq (@_root_.id A) (@_root_.id B) := by subst B; rfl
  exact aux₂ (congrArg (fun A : Space.{u} => A.val.obj (op m)) e)
lemma strictEdge (e : Edge X Y) :
    (encode (legDiagram e)).val = snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
  suffices w : (λ_ (Δ[1] ⊗ Coend.pt)).inv ≫ (encode (legDiagram e)).val =
      fst _ _ ≫ SSet.yonedaEquiv.symm e.edge by
    have g := congrArg ((λ_ _).hom ≫ ·) w
    rw [Iso.hom_inv_id_assoc] at g
    exact g
  rw [← cancel_epi (ρ_ Δ[1]).inv]
  apply SSet.yonedaEquiv.injective
  change cell (legDiagram e) (n := ⦋1⦌)
      (PUnit.unit,stdSimplex.objEquiv.symm (𝟙 _),PUnit.unit) =
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)
  rw [Equiv.apply_symm_apply]
  apply row_ext
  · funext i
    change Fin 2 at i
    fin_cases i
    · exact congrArg (fun z : Vertex Spaces => z.ob 0) e.src_eq.symm
    · exact congrArg (fun z : Vertex Spaces => z.ob 0) e.tgt_eq.symm
  intro a b m s h
  change Fin 2 at a b
  fin_cases a <;> fin_cases b
  · exact unitRow _ _ h (congrArg (fun z : Vertex Spaces => z.ob 0) e.src_eq.symm)
  · have w : s = fun _ => Set.univ := allFlag h
    subst s
    exact (MotFilteredTriangle.Square.run_edge e m).symm
  · have bad : (1 : Fin 2) ≤ 0 := ((h.2 0).2.2 (h.2 0).1).2
    contradiction
  · exact unitRow _ _ h (congrArg (fun z : Vertex Spaces => z.ob 0) e.tgt_eq.symm)

lemma pointRow (e : Edge X Y) {n} (z : At Coend.pt (up (Filtered.Obj X)) n) :
    cell (Limit.precompose (legDiagram e) (t.ob 0))
      (z.1,z.2.1,(into (t.ob 0) (X.ob 0)).app _ z.2.2) =
    (MotMappingEnriched.prism (t.ob 0) (Y.ob 0)).app _
      (z.2.1,(into (t.ob 0) (Y.ob 0)).app _ ((map (Filtered.action e)).app _ z.2.2)) := by
  apply row_ext
  · rfl
  intro a b m s h
  apply heq_of_eq
  let w : At Coend.pt (lifted (t.ob 0) (X.ob 0)) n :=
    (z.1,z.2.1,(into (t.ob 0) (X.ob 0)).app _ z.2.2)
  let v := (into (t.ob 0) (Y.ob 0)).app _ ((map (Filtered.action e)).app _ z.2.2)
  refine combine_select (t.ob 0) (Y.ob 0) _ _ (ordered (label z) h)
    (fun i _ => (stdSimplex.map (lastLower (label z) h i) ▷ _) ≫ family (t.ob 0) (Y.ob 0) v.down)
    ((Limit.precompose (legDiagram e) (t.ob 0)).send w h) ?_
  intro i j x
  erw [Limit.pre_run]
  unfold w v
  erw [intoRun,intoRun]
  exact NatTrans.naturality_apply (Filtered.action e) _ _

def stageTriangle (e : Edge X Y) : up (Filtered.Obj X) ⟶ Mapping Δ[2] Spaces :=
  into (t.ob 0) (X.ob 0) ≫ Limit.triangle (legDiagram e) (t.ob 0) ≫
    (ihom Δ[2]).map (MappingCore.evaluate Spaces (PUnit.unit : Vertex Coend.pt))

lemma evalTriangle {A B C : SSet.{v}} (f : A ⟶ B)
    (g : B ⟶ Mapping Δ[2] (Mapping (𝟙_ SSet) C)) (k : Fin 3) :
    uncurry ((f ≫ g ≫ (ihom Δ[2]).map (MappingCore.evaluate C (PUnit.unit : Vertex (𝟙_ SSet)))) ≫ edgeRestriction _ k) =
    (λ_ _).inv ≫ ((𝟙_ SSet) ◁ (Δ[1] ◁ f)) ≫ uncurry (uncurry (g ≫ edgeRestriction _ k)) := by
  rw [Category.assoc,faceAct,MappingUniversal.act,uncurry_natural_left f,uncurry_natural_right]
  unfold MappingCore.evaluate
  have w := uncurry_natural_left (uncurry (g ≫ edgeRestriction _ k)) (𝟙 _)
  rw [Category.comp_id] at w
  rw [w]; rfl

lemma alongDiag {A C : SSet.{v}} (f : A ⟶ Mapping Δ[1] C) :
    uncurry (uncurry (f ≫ MappingUniversal.act (diagonal (𝟙_ SSet) C))) =
    snd _ _ ≫ uncurry f := by
  unfold MappingUniversal.act diagonal
  rw [uncurry_natural_right,uncurry_natural_left,uncurry_curry]
  rfl
lemma readStage (e : Edge X Y) (k : Fin 3) :
    uncurry (stageTriangle t e ≫ edgeRestriction _ k) =
    (λ_ _).inv ≫ (Coend.pt ◁ (Δ[1] ◁ into (t.ob 0) (X.ob 0))) ≫
      uncurry (uncurry (Limit.triangle (legDiagram e) (t.ob 0) ≫ edgeRestriction _ k)) := by
  exact evalTriangle _ _ _

lemma pointsEdge (y : Vertex Spaces.{u}) :
    uncurry (points t y ≫ forgetEndpoints _ _) =
      (Δ[1] ◁ into (t.ob 0) (y.ob 0)) ≫ MotMappingEnriched.prism (t.ob 0) (y.ob 0) := by
  change uncurry (into _ _ ≫ curry _) = _
  rw [uncurry_natural_left,uncurry_curry]

lemma stageLeft (e : Edge X Y) :
    stageTriangle t e ≫ edgeRestriction _ 2 = points t X ≫ forgetEndpoints _ _ := by
  apply uncurry_injective
  rw [readStage,Limit.triangle_left,pointsEdge]
  rw [← Category.assoc (reverse _ _)]
  erw [alongDiag]
  change _ ≫ _ ≫ _ ≫ uncurry (curry (MotMappingEnriched.prism (t.ob 0) (X.ob 0))) = _
  erw [uncurry_curry]
  rfl

lemma stageDiag (e : Edge X Y) :
    stageTriangle t e ≫ edgeRestriction _ 1 =
      map (Filtered.action e) ≫ points t Y ≫ forgetEndpoints _ _ := by
  apply uncurry_injective
  rw [readStage,Limit.triangle_diag,uncurry_natural_left (map _),pointsEdge]
  change _ ≫ _ ≫ uncurry (uncurry (curry (curry (encode _).val))) = _
  rw [uncurry_curry,uncurry_curry]
  ext m z
  exact pointRow t e (PUnit.unit,z)

lemma stageRight (e : Edge X Y) :
    uncurry (stageTriangle t e ≫ edgeRestriction _ 0) = fst _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
  rw [readStage,Limit.triangle_top,Limit.leg,uncurry_natural_left,uncurry_curry,
    uncurry_natural_left,uncurry_curry,strictEdge]
  rfl

section
variable {J : SSet.{u+1}} {F : J ⟶ Spaces.{u}} (c : Vertex (cocones F))
  (j : Vertex J) (e : Edge (F.app _ j) (apex F c)) (he : Filtered.Leg c j e)

include he in
lemma legAtPoint (A : SSet.{u+1}) :
    uncurry (SSet.const (X := A) j ≫ legs F c) = fst _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
  have l : SSet.yonedaEquiv.symm e.edge =
      CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const j) ≫ Filtered.prism c := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply,SSet.yonedaEquiv_comp]
    have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by decide
    unfold Filtered.Leg at he
    rw [he,← show J.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op j = J.σ 0 j
      from by rw [hσ]; rfl]
    rfl
  rw [l,uncurry_natural_left]
  rfl

def entry (he : Filtered.Leg c j e) : up (Filtered.Obj (F.app _ j)) ⟶ triangles t F c :=
  pairOver (SSet.const j) (stageTriangle t e) (by
    apply CartesianMonoidalCategory.hom_ext
    · change SSet.const j ≫ SSet.const t = stageTriangle t e ≫ evalAt _ 2 0
      rw [comp_const,← edgeSrc,stageLeft,(MappingUniversal.mem _).1]
    · change SSet.const j ≫ legs F c = stageTriangle t e ≫ edgeRestriction _ 0
      apply uncurry_injective
      rw [legAtPoint c j e he,stageRight])

include he in
lemma entryIncoming :
    entry t c j e he ≫ incoming t F c = points t _ ≫ enter t F j := by
  apply over_ext
  · exact (comp_const (points t (F.app _ j)) j).symm
  · exact stageLeft t e

include he in
lemma entryComparison :
    entry t c j e he ≫ comparison t F c = map (Filtered.action e) ≫ points t (apex F c) := by
  apply MappingUniversal.mapExt
  exact stageDiag t e
end
open MappingUniversal MappingUniversal.Square MotMappingCore.Pointwise.Comparison

section
variable {J : SSet.{u+1}} {F : J ⟶ Spaces.{u}} (c : Vertex (cocones F))
  (l : ∀ j, Edge (F.app _ j) (apex F c)) (hl : ∀ j, Filtered.Leg c j (l j))

abbrev stage (j : Vertex J) := entry t c j (l j) (hl j)

lemma edgeSide {K : SSet.{v}} {j k : Vertex K} (e : Edge j k)
    (A : SSet.{v}) (r : Fin 2) (x : Vertex K) (h : K.δ r.rev e.edge = x) :
    MappingCore.atEnd r A ≫ fst _ _ ≫ SSet.yonedaEquiv.symm e.edge = SSet.const x := by
  have q : SimplexCategory.const ⦋0⦌ ⦋1⦌ r = SimplexCategory.δ r.rev := by
    fin_cases r <;> decide
  rw [← Category.assoc]
  change SSet.const (X := A) (Y := Δ[1]) (stdSimplex.const 1 r _) ≫ SSet.yonedaEquiv.symm e.edge = _
  rw [const_comp,← h]
  change _ = SSet.const (K.map (SimplexCategory.δ r.rev).op e.edge)
  rw [← q]
  rfl

lemma transition {j k : Vertex J} (e : Edge j k) :
    ∃ H : Δ[1] ⊗ up (Filtered.Obj (F.app _ j)) ⟶ triangles t F c,
      MappingCore.atEnd 0 _ ≫ H = stage t c l hl j ∧
      MappingCore.atEnd 1 _ ≫ H = map (Filtered.action (e.map F)) ≫ stage t c l hl k := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  let A := up (Filtered.Obj (F.app _ j))
  let a : A ⟶ Tri Spaces := stageTriangle t (e.map F)
  let r := a ≫ edgeRestriction _ 1
  let b : A ⟶ Arr J := curry (fst _ _ ≫ SSet.yonedaEquiv.symm e.edge)
  have bs : b ≫ src J = SSet.const j := by
    rw [src,← end_uncurry,show b = _ from rfl]
    unfold b
    rw [uncurry_curry]
    exact edgeSide e A 0 j e.src_eq
  have bt : b ≫ tgt J = SSet.const k := by
    unfold b tgt
    rw [← end_uncurry,uncurry_curry]
    exact edgeSide e A 1 k e.tgt_eq
  have m : a ≫ edgeRestriction _ 0 = b ≫ act F := by
    apply uncurry_injective
    unfold a b act
    rw [stageRight,uncurry_natural_right,uncurry_curry,Category.assoc,SSet.yonedaEquiv_symm_comp]
    rfl
  have s : r ≫ src _ = SSet.const t := by
    unfold r a
    rw [(faceEnds _).1,stageLeft,(MappingUniversal.mem _).1]
  obtain ⟨w,w₀,w₁⟩ := Square.glue a (deg 0 r) (degId 0 r 1 (.inr rfl)).symm
  obtain ⟨g,gb,gw⟩ := bundle (f := SSet.const t) (g := F) b w
    (by rw [← Square.left,w₁]; exact degConst 0 r b t 2 s (.inl ⟨rfl,rfl⟩))
    (by rw [← Square.right,w₀,m])
  have g₀ : g ≫ src _ = stage t c l hl j ≫ incoming t F c := by
    rw [stage,entryIncoming]
    apply over_ext
    · change (g ≫ src _) ≫ base (SSet.const t) F = points t _ ≫ SSet.const j
      rw [src,← ev,gb,bs,comp_const]
    · change (g ≫ src _) ≫ leg (SSet.const t) F = points t _ ≫ forgetEndpoints _ _
      rw [src,← ev,gw,← bottom,w₀]
      exact stageLeft t (e.map F)
  have g₁ : g ≫ tgt _ = (map (Filtered.action (e.map F)) ≫ stage t c l hl k) ≫ incoming t F c := by
    rw [Category.assoc,stage,entryIncoming]
    apply over_ext
    · change (g ≫ tgt _) ≫ base (SSet.const t) F = (map (Filtered.action (e.map F)) ≫ points t (F.app _ k)) ≫ SSet.const k
      rw [tgt,← ev,gb,bt,comp_const]
    · change (g ≫ tgt _) ≫ leg (SSet.const t) F = map (Filtered.action (e.map F)) ≫ points t (F.app _ k) ≫ forgetEndpoints _ _
      rw [tgt,← ev,gw,← top,w₁,degId 0 r 0 (.inl rfl)]
      exact stageDiag t (e.map F)
  obtain ⟨H,h₀,h₁,_⟩ := liftEnds _ (incomingTrivial t F c) _ _ ((β_ _ _).hom ≫ uncurry g)
    ((end_uncurry g 0).trans g₀) ((end_uncurry g 1).trans g₁)
  exact ⟨(β_ _ _).hom ≫ H,h₀,h₁⟩

/-- Transport of lifting problems with moving boundary along a represented transition. -/
def Compatible : Prop :=
  ∀ {E : SSet.{u+1}} [E.KanComplex] (p : E ⟶ mappingSpace t (apex F c)) [Fibration p]
    (i : triangles t F c ⟶ E), i ≫ p = comparison t F c →
  ∀ {j k : Vertex J} (e : Edge j k) (x : Vertex (Filtered.Obj (F.app _ j)))
    {n : ℕ} (a b : Δ[n] ⟶ Filtered.Obj (apex F c)), Filtered.Represents c e x a b →
    Solves p ((stage t c l hl k ≫ i).app _ ⟨(Filtered.action (e.map F)).app _ x⟩)
      (smallD n ≫ map b ≫ points t (apex F c)) →
    Solves p ((stage t c l hl j ≫ i).app _ ⟨x⟩) (smallD n ≫ map a ≫ points t (apex F c))

lemma preservePoint (ht : Diagram.objectSpace t = 𝟙_ SSet)
    (hj : Small.{u} J.N) (hf : FilteredAt Cardinal.aleph0.{u} J)
    (hc : IsColimit F c) (hm : Compatible t c l hl) :
    PreservesAt t F c := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  let A (j : Vertex J) := up (Filtered.Obj (F.app _ j))
  have inst (j : Vertex J) : (A j).KanComplex := by
    have : (Filtered.Obj (F.app _ j)).KanComplex := ((F.app _ j).ob 0).property
    exact MotMappingEnriched.liftKan _
  apply preserveByStages t F c Cardinal.isRegular_aleph0 hf A
    (fun j => points t (F.app _ j)) (fun j => pointIso t ht _) (stage t c l hl)
    (fun j => entryIncoming t c j _ (hl j))
  intro E _ p _ i hi
  let d (j : Vertex J) := stage t c l hl j ≫ i
  have := MotMappingCore.Pointwise.mappingKan t (apex F c)
  have w (j : Vertex J) : d j ≫ p = map (Filtered.action (l j)) ≫ points t (apex F c) := by
    unfold d
    rw [Category.assoc,hi]
    exact entryComparison t c j _ (hl j)
  have hv := pointIso t ht (apex F c)
  intro j n a
  cases n with
  | zero =>
    intro b _
    obtain ⟨z,hz⟩ := vertexLift p (onto hj hc l hl p d _ hv w) (SSet.yonedaEquiv b)
    exact ⟨SSet.const z,emptyBoundary _ _,by rw [const_comp,hz,← zeroSimplex]⟩
  | succ n =>
    exact stageGood p (d j) (stageDetect hj hf hc l hl p d _ hv w (by
      intro j k e
      obtain ⟨H,u,v⟩ := transition t c l hl e
      exact ⟨H ≫ i, by rw [← Category.assoc,u],by rw [← Category.assoc,v,Category.assoc]⟩) j)
      (stageSurj hj hf hc l hl p d _ hv w (hm p i hi) j) n a
end

lemma compactOfCompatibility (t : Vertex Spaces.{u}) (ht : Diagram.objectSpace t = 𝟙_ SSet)
    (h : ∀ {J : SSet.{u+1}} {F : J ⟶ Spaces.{u}} (c : Vertex (cocones F))
      (l : ∀ j, Edge (F.app _ j) (apex F c)) (hl : ∀ j, Filtered.Leg c j (l j)),
      Compatible t c l hl) : Compact.{u+1,u} t := by
  intro J hj hf F c hc
  obtain ⟨l,hl⟩ := MotFiltered.generalLegs c
  exact preservePoint t c l hl ht hj hf hc (h c l hl)

/-! Deform a coherent triangle by inserting its middle vertex into the flags.
The long edge then traces the marked path used by the filtered comparison. -/

namespace Motion
open MotMappingEnriched MotFilteredTriangle.Mark
open MotMappingExistence.Crossing MotMappingCore.LongHom
abbrev Two := CoherentSimplex KanComplex.{u} false ⦋2⦌
variable {n m l : SimplexCategory} {a b c : Index n} {s t r : Flag n m}
  (f : n ⟶ ⦋2⦌) (v : n ⟶ ⦋1⦌)

abbrev clockOf (f : n ⟶ ⦋2⦌) := f ≫ SimplexCategory.σ 1

def timing (h : Admissible a b s) : m ⟶ ⦋1⦌ :=
  if e : (clockOf f).toOrderHom a = 0 then lastLower (clockOf f) h e ≫ v
  else m.const ⦋1⦌ 0

def changed (h : Admissible a b s) : Flag ⦋2⦌ m :=
  add (imageFlag f s) (timing f v h)

lemma valid (h : Admissible a b s) :
    Admissible (f.toOrderHom a) (f.toOrderHom b) (changed f v h) :=
  ok (admissible_image f h) _

lemma changeShort (h : Admissible a b s) (u : (f.toOrderHom b).val ≤ (f.toOrderHom a).val + 1) :
    changed f v h = imageFlag f s := add_eq (admissible_image f h) _ u

lemma changeUnion (h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r)
    (e : ∀ i, r i = s i ∪ t i) (i : Index m) :
    changed f v d i = changed f v h i ∪ changed f v g i := by
  have w (i) : imageFlag f r i = imageFlag f s i ∪ imageFlag f t i := by
    simp only [imageFlag,e,Set.image_union]
  have small (x y : Index n) (p : (clockOf f).toOrderHom y = 0 ∨
      (clockOf f).toOrderHom x = 1) : (f.toOrderHom y).val ≤ (f.toOrderHom x).val + 1 :=
    (show ∀ x y : Fin 3, (SimplexCategory.σ 1).toOrderHom y = 0 ∨
      (SimplexCategory.σ 1).toOrderHom x = 1 → y.val ≤ x.val+1 by decide) _ _ p
  unfold changed
  rw [MotFilteredTriangle.Mark.join (admissible_image f h) (admissible_image f g)
    (admissible_image f d) w]
  congr 1
  · by_cases j : (clockOf f).toOrderHom b = 0
    · rw [add_eq (admissible_image f h) _ (small a b (.inl j)),
        add_eq (admissible_image f h) _ (small a b (.inl j))]
    · unfold timing
      split
      next p =>
        rw [(last_union _ h g d e p).2 ((show ∀ i : Fin 2, i ≠ 0 → i = 1 by decide) _ j)]
      · rfl
  · by_cases j : (clockOf f).toOrderHom b = 0
    · have p : (clockOf f).toOrderHom a = 0 :=
        le_antisymm ((ordered _ h).trans_eq j) (Fin.zero_le _)
      rw [timing,timing,dite_eq_left p,dite_eq_left j,(last_union _ h g d e p).1 j]
    · have u := small b c (.inr ((show ∀ i : Fin 2, i ≠ 0 → i = 1 by decide) _ j))
      rw [add_eq (admissible_image f g) _ u,add_eq (admissible_image f g) _ u]

lemma changed_pre (h : Admissible a b s) (p : l ⟶ m) :
    changed f v (preFlag h p) = changed f v h ∘ p.toOrderHom := by
  have e : timing f v (preFlag h p) = p ≫ timing f v h := by
    unfold timing
    split
    next e =>
      have w : lastLower (clockOf f) (preFlag h p) e = p ≫ lastLower (clockOf f) h e := by
        ext i : 3
        exact (last_spec _ (preFlag h p) e i).unique (last_spec _ h e _)
      rw [w,Category.assoc]
    · rfl
  unfold changed
  rw [e]
  rfl

lemma changed_map (p : l ⟶ n) {a b : Index l} {s : Flag l m} (h : Admissible a b s) :
    changed (p ≫ f) (p ≫ v) h = changed f v (admissible_image p h) := by
  have w : timing (p ≫ f) (p ≫ v) h = timing f v (admissible_image p h) := by
    unfold timing
    split
    next e =>
      erw [dite_eq_left (show (clockOf f).toOrderHom (p.toOrderHom a) = 0 from e),
        last_image (clockOf f) p h e,Category.assoc]
      rfl
    next e => rw [dite_eq_right (show (clockOf f).toOrderHom (p.toOrderHom a) ≠ 0 from e)]
  have u : imageFlag (p ≫ f) s = imageFlag f (imageFlag p s) :=
    funext fun i => (Set.image_image f.toOrderHom p.toOrderHom (s i)).symm
  unfold changed
  rw [w,u]

def deform (T : Two.{u}) : CoherentSimplex KanComplex.{u} false n where
  ob := (T.restrict f).ob
  act _ _ _ _ h := T.act _ _ _ _ (valid f v h)
  inv _ _ _ _ _ h := by contradiction
  natural _ _ _ _ h _ p k := by
    have w := T.natural _ _ _ _ (valid f v h) _ p (preFlag (valid f v h) p)
    refine Eq.trans ?_ w
    congr 1
    exact changed_pre f v h p
  unit i m s h e := T.unit _ _ _ (valid f v h) (by
    intro t
    rw [changeShort _ _ _ (by omega)]
    simp [imageFlag,e])
  comp _ _ _ _ _ _ _ h g d e := T.comp _ _ _ _ _ _ _ (valid f v h) (valid f v g)
    (valid f v d) (changeUnion f v h g d e)

lemma deform_map (T : Two.{u}) (p : l ⟶ n) :
    deform (p ≫ f) (p ≫ v) T = (deform f v T).restrict p := by
  apply row_ext
  · rfl
  intro a b m s h
  exact row_congr (valid _ _ h) (valid _ _ (admissible_image p h)) rfl rfl rfl
    (changed_map f v p h)

def motion (T : Two.{u}) : Δ[2] ⊗ Δ[1] ⟶ Spaces.{u} where
  app _ := ↾fun z => deform (stdSimplex.objEquiv z.1) (stdSimplex.objEquiv z.2) T
  naturality := by
    intro n m p
    ext z
    exact deform_map _ _ T p.unop

lemma start (T : Two.{u}) :
    deform f (n.const ⦋1⦌ 0) T = T.restrict f := by
  apply row_ext
  · rfl
  intro a b m s h
  refine row_congr (valid _ _ h) (admissible_image f h) rfl rfl rfl ?_
  have w : timing f (n.const ⦋1⦌ 0) h = m.const ⦋1⦌ 0 := by unfold timing; split <;> rfl
  unfold changed
  rw [w]
  funext i
  ext k
  rw [MotFilteredTriangle.Mark.mem (admissible_image f h)]
  exact or_iff_left_of_imp (fun q => False.elim ((lt_irrefl (0 : Fin 2)) q.1))

lemma short (T : Two.{u}) (w : ∀ i j, (f.toOrderHom j).val ≤ (f.toOrderHom i).val+1) :
    deform f v T = T.restrict f := by
  apply row_ext
  · rfl
  intro a b m s h
  exact row_congr (valid _ _ h) (admissible_image f h) rfl rfl rfl (changeShort f v h (w _ _))

open MotFiltered.Pieces (route routeOK routeMap)
lemma crossFlag (h : Admissible a b s) (i : f.toOrderHom a = 0)
    (j : f.toOrderHom b = 2) (q : ∀ k, f.toOrderHom k ≠ 1) :
    changed f v h = route ∘ (lastLower (clockOf f) h
      (show (clockOf f).toOrderHom a = 0 by change (SimplexCategory.σ 1).toOrderHom (f.toOrderHom a) = 0; rw [i]; rfl) ≫ v).toOrderHom := by
  have u : (clockOf f).toOrderHom a = 0 := by
    change (SimplexCategory.σ 1).toOrderHom (f.toOrderHom a) = 0
    rw [i]; rfl
  unfold changed timing
  rw [dite_eq_left u]
  funext k
  ext x
  rw [MotFilteredTriangle.Mark.mem (admissible_image f h)]
  change (x ∈ f.toOrderHom '' s k ∨ _ ∧ _ ∧ _) ↔ x = 0 ∨ x = 2 ∨ _
  constructor
  · rintro (⟨t,_,rfl⟩|g)
    · exact (show ∀ i : Fin 3, i ≠ 1 → i = 0 ∨ i = 2 by decide) _ (q t) |>.imp_right Or.inl
    · exact Or.inr (Or.inr g.1)
  · rintro (rfl|rfl|p)
    · exact Or.inl ⟨a,(h.2 k).1,i⟩
    · exact Or.inl ⟨b,(h.2 k).2.1,j⟩
    · exact Or.inr ⟨p,i.trans_le (Fin.zero_le _),(Fin.le_last _).trans_eq j.symm⟩

lemma fullFlag (h : Admissible a b s) (i : f.toOrderHom a = 0)
    (j : f.toOrderHom b = 2) :
    changed f (n.const ⦋1⦌ 1) h = route ∘ (m.const ⦋1⦌ 1).toOrderHom := by
  have u : (clockOf f).toOrderHom a = 0 := by
    change (SimplexCategory.σ 1).toOrderHom (f.toOrderHom a) = 0
    rw [i]; rfl
  unfold changed timing
  rw [dite_eq_left u]
  funext k
  ext x
  rw [MotFilteredTriangle.Mark.mem (admissible_image f h),i,j]
  exact iff_of_true (Or.inr ⟨show (0 : Fin 2) < 1 by decide, Fin.zero_le _,Fin.le_last _⟩)
    (Or.inr (Or.inr (show (0 : Fin 2) < 1 by decide)))

end Motion

namespace Motion
open MotMappingEnriched MotMappingExistence.Crossing MotMappingCore.LongHom
open MotFilteredLimits.Tails.Descent (into intoRun)
open MotFilteredTriangle.Square (merge firstTime lastTime merge_back)
open MotMappingExistence.Crossing.Limit (meetTime)
abbrev I := (Δ[1] : SSet.{u+1})
abbrev D := (Δ[2] : SSet.{u+1})
variable {n m : SimplexCategory} {X Y : Space.{u}} {P Q : SSet.{u+1}}
abbrev cn (i : Fin 2) (n : SimplexCategory) : I.obj (op n) := stdSimplex.const 1 i _
abbrev base (n : SimplexCategory) : D.obj (op n) := stdSimplex.const 2 0 _
def Low (X : Space.{u}) (H : D ⊗ P ⟶ Spaces.{u}) :=
  ∀ {n : SimplexCategory} (p : P.obj (op n)), H.app _ (base n,p) = spaceSimplex X n
def top (H : D ⊗ P ⟶ Spaces.{u}) := (stdSimplex.δ 0 ▷ P) ≫ H

def expand (P : SSet.{u+1}) : Cell (I ⊗ P) Coend.pt ⟶ D ⊗ P where
  app _ := ↾fun z => (merge.{u,u,u} z.2.1 (meetTime.{u,u,u} z.1.1 z.2.1),z.1.2)
  naturality := by intros; rfl

def cone {H : D ⊗ P ⟶ Spaces.{u}} (l : Low X H) :
    MappingCore.Prism Coend.pt (fixed (I ⊗ P) X) (top H) := by
  refine ⟨expand P ≫ H,?_,?_⟩
  · ext n z
    change H.app _ (merge.{u,u,u} (cn.{u} 0 _) (meetTime.{u,u,u} z.1.1 (cn.{u} 0 _)),z.1.2) = _
    erw [Limit.meet_zero]
    exact l z.1.2
  · ext n z
    change H.app _ (merge.{u,u,u} (cn.{u} 1 _) (meetTime.{u,u,u} z.1.1 (cn.{u} 1 _)),z.1.2) = _
    erw [Limit.meet_one]
    have e : merge.{u,u,u} (cn.{u} 1 _) z.1.1 = (stdSimplex.δ 0).app _ z.1.1 := by
      apply stdSimplex.ext
      intro i
      exact (show ∀ i : Fin 2, max (1 : Fin 3)
        (Fin.lastCases (2 : Fin 3) (fun _ : Fin 1 => 0) i) =
          (SimplexCategory.δ 0).toOrderHom i by decide) _
    rw [e]
    rfl

abbrev atX (x : Vertex X.val) (n : SimplexCategory) :=
  (into (t.ob 0) X).app (op n) ⟨X.val.map (n.const ⦋0⦌ 0).op x⟩

def data (x : Vertex X.val) (P : SSet.{u+1}) :
    D ⊗ P ⟶ Cell (I ⊗ P) (lifted (t.ob 0) X) where
  app n := ↾fun z => ((lastTime.{u} z.1,z.2),firstTime.{u} z.1,atX (X := X) t x n.unop)
  naturality := by
    intro n m f
    ext z
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have h := NatTrans.naturality_apply (SSet.const (X := D ⊗ P) (Y := lifted (t.ob 0) X) ((into (t.ob 0) X).app _ ⟨x⟩)) f z
    exact (NatTrans.naturality_apply (into (t.ob 0) X) (m.unop.const ⦋0⦌ 0).op ⟨x⟩).trans (h.trans (congrArg ((lifted (t.ob 0) X).map f) (NatTrans.naturality_apply (into (t.ob 0) X) (n.unop.const ⦋0⦌ 0).op ⟨x⟩).symm))

def specialize {H : D ⊗ P ⟶ Spaces.{u}} (l : Low X H) (x : Vertex X.val) :=
  data (X := X) t x P ≫ (encode (Limit.precompose (decode (cone l)) (t.ob 0))).val

lemma original {H : D ⊗ P ⟶ Spaces.{u}} (l : Low X H) (x : Vertex X.val)
    (s : D.obj (op n)) (p : P.obj (op n)) :
    (encode (decode (cone l))).val.app _
      (Limit.srcOrigin (t.ob 0) ((data (X := X) t x P).app _ (s,p))) = H.app _ (s,p) := by
  rw [encode_decode]
  change H.app _ (merge.{u,u,u} (firstTime.{u} s) (meetTime.{u,u,u} (lastTime.{u} s) (firstTime.{u} s)),p) = _
  have e : meetTime.{u,u,u} (lastTime.{u} s) (firstTime.{u} s) = lastTime.{u} s := by
    apply stdSimplex.ext
    intro i
    exact (show ∀ i : Fin 3, min ((SimplexCategory.σ 0).toOrderHom i)
      ((SimplexCategory.σ 1).toOrderHom i) = (SimplexCategory.σ 0).toOrderHom i by decide) _
  erw [e,merge_back]

lemma locality {H : D ⊗ P ⟶ Spaces.{u}} {G : D ⊗ Q ⟶ Spaces.{u}}
    (l : Low X H) (k : Low X G) (x : Vertex X.val)
    {s r : D.obj (op n)} {p : P.obj (op n)} {q : Q.obj (op n)}
    (h : firstTime.{u} s = firstTime.{u} r) (w : H.app _ (s,p) = G.app _ (r,q)) :
    (specialize t l x).app _ (s,p) = (specialize t k x).app _ (r,q) := by
  refine Limit.pre_congr (decode (cone l)) (decode (cone k)) (t.ob 0)
    ((data (X := X) t x P).app _ (s,p)) ((data (X := X) t x Q).app _ (r,q))
    (Prod.ext h rfl) ?_
  rw [original,original,w]

lemma specTop {H : D ⊗ P ⟶ Spaces.{u}} (l : Low X H) (x : Vertex X.val) :
    top (specialize t l x) = top H := by
  ext n z
  exact atHigh (K := I ⊗ P)
    ((data (X := X) t x P).app _ ((stdSimplex.δ 0).app _ z.1,z.2))
    (encode (Limit.precompose (decode (cone l)) (t.ob 0))) (by
      intro i
      exact (show ∀ i : Fin 2, (SimplexCategory.σ 1).toOrderHom
        ((SimplexCategory.δ 0).toOrderHom i) = 1 by decide) (stdSimplex.asOrderHom z.1 i)) |>.trans (by
        change H.app _ ((stdSimplex.δ 0).app _ (lastTime ((stdSimplex.δ 0).app _ z.1)),z.2) = _
        have w : lastTime ((stdSimplex.δ 0).app _ z.1) = z.1 := by
          apply stdSimplex.ext
          intro i
          exact (show ∀ i : Fin 2, (SimplexCategory.σ 0).toOrderHom
            ((SimplexCategory.δ 0).toOrderHom i) = i by decide) _
        erw [w]; rfl)

lemma specLow {H : D ⊗ P ⟶ Spaces.{u}} (l : Low X H) (x : Vertex X.val) :
    Low (t.ob 0) (specialize t l x) := by
  intro n p
  exact atLow (K := I ⊗ P)
    ((data (X := X) t x P).app _ (base n,p))
    (encode (Limit.precompose (decode (cone l)) (t.ob 0))) (fun _ => rfl)

variable {a b : Index n} {s : Flag n m}

abbrev constAt (X : Space.{u}) (x : Vertex X.val) (m : SimplexCategory) :=
  X.val.map (m.const ⦋0⦌ 0).op x

lemma evalRow {A B C D : Type u} {f : A → B} {g : C → D} (e : A = C) (k : B = D)
    (w : HEq f g) {x : A} {y : C} (h : HEq x y) : HEq (f x) (g y) := by
  subst C
  subst D
  cases w; cases h; rfl

lemma specRow {H : D ⊗ P ⟶ Spaces.{u}} (l : Low X H) (x : Vertex X.val)
    (r : D.obj (op n)) (p : P.obj (op n)) (h : Admissible a b s)
    (i : stdSimplex.asOrderHom (firstTime r) a = 0)
    (j : stdSimplex.asOrderHom (firstTime r) b = 1)
    {B : Type u} (y : B)
    (w : ∀ z : ((H.app _ (r,p)).ob a).val.obj (op m),
      HEq z (constAt X x m) → HEq (row (H.app _ (r,p)) h z) y) :
    HEq (row ((specialize t l x).app _ (r,p)) h)
      (fun _ : (t.ob 0).val.obj (op m) => y) := by
  let z := (data (X := X) t x P).app _ (r,p)
  let R := decode (cone l)
  let o := Limit.srcOrigin (t.ob 0) z
  let d := R.send o h i j (constAt X x m)
  have k : (H.app _ (r,p)).ob a = X :=
    (congrArg (fun W : Spaces.obj (op n) => W.ob a) (original t l x r p).symm).trans
      (lowEndpoint o (encode R) i)
  have he : HEq d y := by
    have v := (Limit.send_read R o h i j).trans
      (row_congr h h (original t l x r p) rfl rfl rfl)
    let u := congrArg (fun U : Space.{u} => U.val.obj (op m)) k
    exact (evalRow u.symm (congrArg (fun U : Space.{u} => U.val.obj (op m)) ((highEndpoint o (encode R) j).symm.trans (congrArg (fun W : Spaces.obj (op n) => W.ob b) (original t l x r p)))) v (cast_heq u.symm (constAt X x m)).symm).trans
      (w _ (cast_heq u.symm _))
  refine (cross (Limit.precompose R (t.ob 0)) z h i j).trans (HEq.trans ?_
    (show HEq (fun _ : (t.ob 0).val.obj (op m) => d) (fun _ : (t.ob 0).val.obj (op m) => y)
      from by have aux {C D : Type u} {c : C} {d : D} (e : HEq c d) :
                HEq (fun _ : (t.ob 0).val.obj (op m) => c) (fun _ : (t.ob 0).val.obj (op m) => d) := by cases e; rfl
              exact aux he))
  apply heq_of_eq
  funext v
  erw [Limit.pre_run]
  change R.send o h i j (run ((stdSimplex.map _ ▷ _) ≫
    family (t.ob 0) X ((into (t.ob 0) X).app _ ⟨constAt X x n⟩).down) v) = _
  erw [intoRun]
  unfold constAt
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

lemma sameOuter {H : D ⊗ P ⟶ Spaces.{u}} {G : D ⊗ Q ⟶ Spaces.{u}}
    (l : Low X H) (k : Low Y G) (x : Vertex X.val) (y : Vertex Y.val)
    {r z : D.obj (op n)} {p : P.obj (op n)} {q : Q.obj (op n)}
    (e : firstTime r = firstTime z)
    (u : (top H).app _ (lastTime r,p) = (top G).app _ (lastTime z,q))
    (w : ∀ {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s),
      stdSimplex.asOrderHom (firstTime r) a = 0 → stdSimplex.asOrderHom (firstTime r) b = 1 →
      HEq (row ((specialize t l x).app _ (r,p)) h) (row ((specialize t k y).app _ (z,q)) h)) :
    (specialize t l x).app _ (r,p) = (specialize t k y).app _ (z,q) := by
  let a₀ := (data (X := X) t x P).app _ (r,p)
  let b₀ := (data (X := Y) t y Q).app _ (z,q)
  let L := Limit.precompose (decode (cone l)) (t.ob 0)
  let R := Limit.precompose (decode (cone k)) (t.ob 0)
  have tm (i) : time a₀ i = time b₀ i := congrArg (fun j => stdSimplex.asOrderHom j i) e
  apply row_ext
  · funext i
    change MotMappingExistence.Crossing.objects _ _ a₀ i = MotMappingExistence.Crossing.objects _ _ b₀ i
    unfold MotMappingExistence.Crossing.objects
    rw [tm, show obj (top H) a₀ = obj (top G) b₀ from congrArg (fun T : Spaces.obj (op n) => T.ob) u]
    rfl
  intro a b m s h
  rcases cuts a₀ h with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact (low L a₀ h i j).trans (low R b₀ h ((tm _).symm.trans i) ((tm _).symm.trans j)).symm
  · exact w h i j
  · exact (high L a₀ h i j).trans ((row_congr h h u rfl rfl rfl).trans
      (high R b₀ h ((tm _).symm.trans i) ((tm _).symm.trans j)).symm)

lemma sameLow {H : D ⊗ P ⟶ Spaces.{u}} (l : Low X H) (x : Vertex X.val)
    (A B : Vertex Spaces.{u}) (e : Edge A B)
    (r : D.obj (op n)) (p : P.obj (op n)) (eq : X = A.ob 0)
    (h : H.app _ (r,p) = (SSet.yonedaEquiv.symm e.edge).app _ (lastTime r)) :
    (specialize t l x).app _ (r,p) =
      (uncurry (stageTriangle t e)).app _ (r,⟨cast (congrArg (fun T : Space => T.val.obj (op n)) eq) (constAt X x n)⟩) := by
  subst X
  unfold stageTriangle
  erw [← Category.assoc (into _ _),uncurry_natural_right,uncurry_natural_left (into _ _)]
  let a := (into (t.ob 0) (A.ob 0)).app _ ⟨constAt (A.ob 0) x n⟩
  have w : uncurry (Limit.triangle (legDiagram e) (t.ob 0)) ≫
      MappingCore.evaluate Spaces (PUnit.unit : Vertex Coend.pt) =
      (λ_ _).inv ≫ Limit.triangleMap Coend.pt _ ≫ Limit.square (legDiagram e) (t.ob 0) := by
    have q := uncurry_natural_left (uncurry (Limit.triangle (legDiagram e) (t.ob 0))) (𝟙 _)
    rw [Category.comp_id] at q
    unfold MappingCore.evaluate
    conv_rhs => rw [← uncurry_curry (Limit.triangleMap _ _ ≫ _),← uncurry_curry (curry _)]
    change _ = (λ_ _).inv ≫ uncurry (uncurry (Limit.triangle (legDiagram e) (t.ob 0)))
    rw [q]
    rfl
  erw [Category.assoc,w]
  refine Limit.pre_congr (decode (cone l)) (decode (Limit.stretch (legDiagram e))) (t.ob 0)
    ((data (X := A.ob 0) t x P).app _ (r,p)) ((PUnit.unit,lastTime r),firstTime r,a) rfl ?_
  rw [original,h,encode_decode]
  change _ = (encode (legDiagram e)).val.app _
    (PUnit.unit,meetTime.{u,u,u} (lastTime r) (firstTime r),PUnit.unit)
  have g : meetTime.{u,u,u} (lastTime r) (firstTime r) = lastTime r := by
    apply stdSimplex.ext
    intro i
    exact (show ∀ i : Fin 3, min ((SimplexCategory.σ 0).toOrderHom i)
      ((SimplexCategory.σ 1).toOrderHom i) = (SimplexCategory.σ 0).toOrderHom i by decide) _
  erw [g,strictEdge]
  rfl
end Motion

namespace Motion
open MotMappingEnriched MotMappingExistence.Crossing MotMappingCore.LongHom
open MotFilteredLimits.Tails.Descent (into intoRun)
open MotFilteredTriangle.Square (merge firstTime lastTime merge_back)
open MotFiltered.Pieces (route routeOK routeOne routeMap arrow edge_apply)
variable {n m : SimplexCategory} {a b : Index n} {s : Flag n m}
variable (T : Two.{u})

lemma constant (n : SimplexCategory) (i : Fin 3) :
    T.restrict (n.const ⦋2⦌ i) = spaceSimplex (T.ob i) n := by
  have h := vertex_eq (T.restrict (SimplexCategory.const ⦋0⦌ ⦋2⦌ i))
  exact (CoherentSimplex.restrict_comp (n.const ⦋0⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) T).trans (congrArg (CoherentSimplex.restrict (n.const ⦋0⦌ 0)) h)

lemma lowMotion : Low (T.ob 0) (motion T) := by
  intro n p
  exact (short (n.const ⦋2⦌ 0) (stdSimplex.objEquiv p) T (fun _ _ => Nat.le_succ _)).trans (constant T n 0)

lemma highMotion (r v : I.obj (op n)) :
    (top (motion T)).app _ (r,v) = T.restrict (stdSimplex.objEquiv r ≫ SimplexCategory.δ 0) := by
  apply short
  intro i j
  exact (show ∀ i j : Fin 2, ((SimplexCategory.δ (0 : Fin 3)).toOrderHom j).val ≤
    ((SimplexCategory.δ (0 : Fin 3)).toOrderHom i).val + 1 by decide)
      (stdSimplex.asOrderHom r i) (stdSimplex.asOrderHom r j)

lemma rowAt {i j : Index ⦋2⦌} {f : n ⟶ ⦋2⦌} {v : n ⟶ ⦋1⦌} (h : Admissible a b s)
    {r : Flag ⦋2⦌ m} (k : Admissible i j r)
    (u : f.toOrderHom a = i) (w : f.toOrderHom b = j)
    (e : changed f v h = r)
    {z : ((deform f v T).ob a).val.obj (op m)}
    {x : (T.ob i).val.obj (op m)} (hx : HEq z x) :
    HEq (row (deform f v T) h z) (row T k x) := by
  subst i; subst j; subst r
  cases hx; rfl

lemma routeRead (g : m ⟶ ⦋1⦌) (x : Vertex (T.ob 0).val) :
    row T (preFlag routeOK g) (constAt (T.ob 0) x m) =
      (Filtered.track T x).app _ (stdSimplex.objEquiv.symm g) := by
  unfold row
  rw [T.natural _ _ _ _ routeOK m g (preFlag routeOK g)]
  change (routeMap T).app _ (stdSimplex.objEquiv.symm (𝟙 m ≫ g),constAt (T.ob 0) x m) = _
  rw [Category.id_comp]; rfl

abbrev edge01 := T.restrict (SimplexCategory.δ (2 : Fin 3))
abbrev edge12 := T.restrict (SimplexCategory.δ (0 : Fin 3))

lemma routeComposite (x : Vertex (T.ob 0).val) :
    row T (preFlag routeOK (m.const ⦋1⦌ 1)) (constAt (T.ob 0) x m) =
    (MotFiltered.Pieces.arrow (edge12 T)).app _ (constAt (T.ob 1) ((MotFiltered.Pieces.arrow (edge01 T)).app _ x) m) := by
  rw [routeRead]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (routeOne T) (op m))
    (constAt (T.ob 0) x m)
  refine h.trans ?_
  exact congrArg ((MotFiltered.Pieces.arrow (edge12 T)).app _) (NatTrans.naturality_apply (MotFiltered.Pieces.arrow (edge01 T)) _ x)
abbrev finish := (edge12 T).restrict (SimplexCategory.σ 0)
abbrev send (x : Vertex (T.ob 0).val) := (MotFiltered.Pieces.arrow (edge01 T)).app _ x
abbrev runAt (x : Vertex (T.ob 0).val) := specialize t (lowMotion T) x

lemma firstZero (r : D.obj (op n)) (i : stdSimplex.asOrderHom (firstTime r) a = 0) :
    (stdSimplex.objEquiv r).toOrderHom a = 0 :=
  (show ∀ i : Fin 3, (SimplexCategory.σ 1).toOrderHom i = 0 → i = 0 by decide) _ i

lemma nextStep (r : D.obj (op n)) (j : stdSimplex.asOrderHom (firstTime r) b = 1) :
    (stdSimplex.objEquiv r).toOrderHom b = 1 ∨ (stdSimplex.objEquiv r).toOrderHom b = 2 :=
  (show ∀ i : Fin 3, (SimplexCategory.σ 1).toOrderHom i = 1 → i = 1 ∨ i = 2 by decide) _ j

lemma read01 {f : n ⟶ ⦋2⦌} (h : Admissible a b s)
    (i : f.toOrderHom a = 0) (j : f.toOrderHom b = 1) :
    changed f (n.const ⦋1⦌ 1) h = imageFlag (SimplexCategory.δ 2) (fun _ : Index m => Set.univ) := by
  rw [changeShort _ _ _ (by rw [i,j]; decide)]
  have d := admissible_image f h
  rw [i,j] at d
  funext k
  ext x
  have aux : x ∈ imageFlag f s k ↔ x = 0 ∨ x = 1 := by
    refine ⟨fun hx => ?_,by rintro (rfl|rfl); exact (d.2 k).1; exact (d.2 k).2.1⟩
    exact (show ∀ x : Fin 3, x ≤ 1 → x = 0 ∨ x = 1 by decide) _ ((d.2 k).2.2 hx).2
  rw [aux]
  change _ ↔ ∃ z : Fin 2, z ∈ (Set.univ : Set (Fin 2)) ∧ (SimplexCategory.δ 2).toOrderHom z = x
  simp only [Set.mem_univ,true_and]
  clear aux; revert x; decide

lemma lastRow {f : n ⟶ ⦋2⦌} (h : Admissible a b s) (i : f.toOrderHom a = 0)
    (j : f.toOrderHom b = 1 ∨ f.toOrderHom b = 2) (x : Vertex (T.ob 0).val)
    (z : ((deform f (n.const ⦋1⦌ 1) T).ob a).val.obj (op m))
    (hz : HEq z (constAt (T.ob 0) x m)) :
    HEq (row (deform f (n.const ⦋1⦌ 1) T) h z)
      (row ((finish T).restrict f) h
        (cast (congrArg (fun W : Space.{u} => W.val.obj (op m))
          (show T.ob 1 = (finish T).ob (f.toOrderHom a) by rw [i]; rfl))
          (constAt (T.ob 1) (send T x) m))) := by
  let g := f ≫ SimplexCategory.σ 0
  have l : g.toOrderHom a = 0 := by
    change (SimplexCategory.σ 0).toOrderHom (f.toOrderHom a) = 0
    rw [i]; rfl
  let y := constAt (T.ob 1) (send T x) m
  generalize_proofs e
  have eq : imageFlag (SimplexCategory.σ 0) (imageFlag f s) = imageFlag g s :=
    funext fun _ => Set.image_image _ _ _
  rcases j with j|j
  · have u : g.toOrderHom b = 0 := by
      change (SimplexCategory.σ 0).toOrderHom (f.toOrderHom b) = _
      rw [j]; rfl
    refine (rowAt T h (admissible_image (SimplexCategory.δ 2) (edgeFlag m)) i j
      (read01 h i j) hz).trans ?_
    have w : row (edge01 T) (edgeFlag m) (constAt (T.ob 0) x m) = y :=
      (edge_apply _ _ _).symm.trans (NatTrans.naturality_apply (MotFiltered.Pieces.arrow (edge01 T)) _ x)
    have r := admissible_image (SimplexCategory.σ 0) (admissible_image f h)
    have v : (SimplexCategory.σ 0).toOrderHom (f.toOrderHom a) =
        (SimplexCategory.σ 0).toOrderHom (f.toOrderHom b) := l.trans u.symm
    generalize_proofs
    refine (heq_of_eq w).trans ?_
    have aux {a b : Index ⦋1⦌} {s : Flag ⦋1⦌ m} (k : Admissible a b s) (l : a = b)
        (z : ((edge12 T).ob a).val.obj (op m)) : HEq (row (edge12 T) k z) z := by
      subst b; exact heq_of_eq ((edge12 T).unit _ _ _ k (singletonFlag k) z)
    exact ((aux r v _).trans (cast_heq _ _)).symm
  · have u : g.toOrderHom b = 1 := by
      change (SimplexCategory.σ 0).toOrderHom (f.toOrderHom b) = _
      rw [j]; rfl
    refine (rowAt T h (preFlag routeOK (m.const ⦋1⦌ 1)) i j (fullFlag f h i j) hz).trans ?_
    refine (heq_of_eq (routeComposite T x)).trans ?_
    have w := admissible_image g h
    rw [l,u] at w
    have er := row_congr (X := edge12 T) (admissible_image (SimplexCategory.σ 0)
      (admissible_image f h)) (edgeFlag m) rfl l u (eq.trans (allFlag w))
    refine HEq.symm ?_
    refine (evalRow (congrArg (fun a => ((edge12 T).ob a).val.obj (op m)) l)
      (congrArg (fun a => ((edge12 T).ob a).val.obj (op m)) u) er (cast_heq _ _)).trans ?_
    exact heq_of_eq (edge_apply _ _ _).symm

lemma normalized (x : Vertex (T.ob 0).val) (r : D.obj (op n)) :
    (runAt t T x).app _ (r,cn 1 n) =
      (runAt t (finish T) (send T x)).app _ (r,cn 0 n) := by
  apply sameOuter t (lowMotion T) (lowMotion (finish T)) x (send T x) rfl
  · rw [highMotion,highMotion]
    let f := stdSimplex.objEquiv (lastTime r)
    have h : (f ≫ SimplexCategory.δ 0) ≫ SimplexCategory.σ 0 = f := by
      rw [Category.assoc,show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ 0 = 𝟙 _ by decide,
        Category.comp_id]
    unfold finish edge12
    rw [← CoherentSimplex.restrict_comp _ (SimplexCategory.σ _),h,CoherentSimplex.restrict_comp]
  intro a b m s h i j
  let f := stdSimplex.objEquiv r
  have l := firstZero r i
  let w := congrArg (fun W : Space.{u} => W.val.obj (op m))
    (show T.ob 1 = (finish T).ob (f.toOrderHom a) by unfold f; rw [l]; rfl)
  let y := row ((finish T).restrict f) h (cast w (constAt (T.ob 1) (send T x) m))
  refine (specRow t (lowMotion T) x r (cn 1 n) h i j y
    (lastRow T h l (nextStep r j) x)).trans ?_
  symm
  refine specRow t (lowMotion (finish T)) (send T x) r (cn 0 n) h i j y ?_
  change ∀ z : ((deform f (n.const ⦋1⦌ 0) (finish T)).ob a).val.obj (op m),
    HEq z (constAt (T.ob 1) (send T x) m) →
    HEq (row (deform f (n.const ⦋1⦌ 0) (finish T)) h z) y
  rw [start]
  intro z hz
  have ex := eq_of_heq (hz.trans (cast_heq w _).symm)
  subst z; rfl

lemma firstLong (r : I.obj (op n)) : firstTime ((stdSimplex.δ 1).app _ r) = r := by
  apply stdSimplex.ext
  intro i
  exact (show ∀ a : Fin 2, (SimplexCategory.σ 1).toOrderHom
    ((SimplexCategory.δ 1).toOrderHom a) = a by decide) _

lemma lastLong (r : I.obj (op n)) : lastTime ((stdSimplex.δ 1).app _ r) = r := by
  apply stdSimplex.ext
  intro i
  exact (show ∀ a : Fin 2, (SimplexCategory.σ 0).toOrderHom
    ((SimplexCategory.δ 1).toOrderHom a) = a by decide) _

lemma longRow (r v : I.obj (op n)) (x : Vertex (T.ob 0).val) (h : Admissible a b s)
    (i : stdSimplex.asOrderHom r a = 0) (j : stdSimplex.asOrderHom r b = 1) :
    HEq (row ((runAt t T x).app _ ((stdSimplex.δ 1).app _ r,v)) h)
      (fun _ : (t.ob 0).val.obj (op m) =>
        (Filtered.track T x).app _ (stdSimplex.objEquiv.symm
          (lastLower (stdSimplex.objEquiv r) h i ≫ stdSimplex.objEquiv v))) := by
  let f := stdSimplex.objEquiv r ≫ SimplexCategory.δ 1
  have l : f.toOrderHom a = 0 := by
    change (SimplexCategory.δ 1).toOrderHom (stdSimplex.asOrderHom r a) = _
    rw [i]; rfl
  have k : f.toOrderHom b = 2 := by
    change (SimplexCategory.δ 1).toOrderHom (stdSimplex.asOrderHom r b) = _
    rw [j]; rfl
  have q : ∀ k, f.toOrderHom k ≠ 1 := fun k =>
    (show ∀ z : Fin 2, (SimplexCategory.δ (1 : Fin 3)).toOrderHom z ≠ 1 by decide) _
  refine specRow t (lowMotion T) x _ _ h (by rw [firstLong]; exact i)
    (by rw [firstLong]; exact j) _ ?_
  intro z hz
  have d : clockOf f = stdSimplex.objEquiv r := congrArg stdSimplex.objEquiv (firstLong r)
  have eq : changed f (stdSimplex.objEquiv v) h =
      route ∘ (lastLower (stdSimplex.objEquiv r) h i ≫ stdSimplex.objEquiv v).toOrderHom := by
    rw [crossFlag _ _ _ l k q]
    congr 4
    exact (show ∀ (u w : n ⟶ ⦋1⦌) (e : u = w) (a b), lastLower u h a = lastLower w h b by
      rintro u _ rfl _ _; rfl) _ _ d _ _
  exact (rowAt T h (preFlag routeOK _) l k eq hz).trans (heq_of_eq (routeRead T _ x))

def thin : D ⊗ I ⟶ Spaces.{u} :=
  ((stdSimplex.σ 1 ≫ stdSimplex.δ 1) ▷ _) ≫ motion T

lemma thinLow : Low (T.ob 0) (thin T) := by
  intro n p
  exact lowMotion T p

lemma longCell (r v : I.obj (op n)) (x : Vertex (T.ob 0).val) :
    (runAt t T x).app _ ((stdSimplex.δ 1).app _ r,v) =
      (MotMappingEnriched.prism (t.ob 0) (T.ob 2)).app _
        (r,(into (t.ob 0) (T.ob 2)).app _
          ⟨(Filtered.track T x).app _ ⟨v.down⟩⟩) := by
  let u := (stdSimplex.δ 1).app (op n) r
  let z := (data (X := T.ob 0) t x I).app _ (u,v)
  let L := Limit.precompose (decode (cone (thinLow T))) (t.ob 0)
  let w : At Coend.pt (lifted (t.ob 0) (T.ob 2)) n :=
    (PUnit.unit,r,(into (t.ob 0) (T.ob 2)).app _ ⟨(Filtered.track T x).app _ ⟨v.down⟩⟩)
  let R := Limit.precompose (identBridge Coend.pt (T.ob 2)) (t.ob 0)
  have tm (i) : time z i = time w i :=
    congrArg (fun j => stdSimplex.asOrderHom j i) (firstLong r)
  have eq : (top (thin T)).app _ z.1 = (fixed Coend.pt (T.ob 2)).app _ w.1 := by
    let f := stdSimplex.objEquiv (lastTime u) ≫ SimplexCategory.δ 0 ≫
      SimplexCategory.σ 1 ≫ SimplexCategory.δ 1
    have e : f = n.const ⦋2⦌ 2 := by
      ext a : 3
      exact (show ∀ i : Fin 2, (SimplexCategory.δ 1).toOrderHom
        ((SimplexCategory.σ 1).toOrderHom ((SimplexCategory.δ 0).toOrderHom i)) = 2 by decide)
        (stdSimplex.asOrderHom (lastTime u) a)
    change deform f (stdSimplex.objEquiv v) T = _
    rw [e,short _ _ _ (fun _ _ => Nat.le_succ _)]
    exact constant T n 2
  have cmp : (runAt t T x).app _ (u,v) = cell L z := by
    refine locality t (lowMotion T) (thinLow T) x (r := u) (q := v) rfl ?_
    change _ = (motion T).app _ ((stdSimplex.δ 1).app _ (firstTime u),v)
    rw [show firstTime u = r from firstLong r]
  refine cmp.trans (Eq.trans ?_ (Limit.pre_ident (t.ob 0) w))
  apply row_ext
  · funext i
    change MotMappingExistence.Crossing.objects _ _ z i = MotMappingExistence.Crossing.objects _ _ w i
    unfold MotMappingExistence.Crossing.objects
    rw [tm,show obj (top (thin T)) z = obj (fixed Coend.pt (T.ob 2)) w from
      congrArg (fun T : Spaces.obj (op n) => T.ob) eq]
    rfl
  intro a b m s h
  rcases cuts w h with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact (low L z h ((tm _).trans i) ((tm _).trans j)).trans (low R w h i j).symm
  · rw [← cmp]
    refine (longRow t T r v x h i j).trans (HEq.trans ?_ (cross R w h i j).symm)
    apply heq_of_eq
    funext y
    unfold R
    erw [Limit.pre_run]
    unfold w
    erw [intoRun]
    exact (NatTrans.naturality_apply (Filtered.track T x)
      (lastLower (stdSimplex.objEquiv r) h i).op ⟨v.down⟩)
  · exact (high L z h ((tm _).trans i) ((tm _).trans j)).trans
      ((row_congr h h eq rfl rfl rfl).trans (high R w h i j).symm)

abbrev liftPath {B : SSet.{u}} (p : Δ[1] ⟶ B) := smallD 1 ≫ CompactPoint.map p

lemma diagMap (x : Vertex (T.ob 0).val) (Y : Vertex Spaces.{u}) (p : Δ[1] ⟶ Filtered.Obj Y)
    (hy : T.ob 2 = Y.ob 0) (hp : HEq p (Filtered.track T x)) :
    (stdSimplex.δ 1 ▷ I) ≫ runAt t T x =
      uncurry (liftPath p ≫ points t Y ≫ forgetEndpoints _ _) := by
  rw [uncurry_natural_left (liftPath p),pointsEdge]
  ext m z
  refine (longCell t T z.1 z.2 x).trans ?_
  have aux {U V : Space.{u}} (e : U = V) (p : Δ[1] ⟶ U.val) (q : Δ[1] ⟶ V.val)
      (w : HEq q p) :
      (MotMappingEnriched.prism (t.ob 0) U).app m (z.1,(into (t.ob 0) U).app _
        ⟨p.app _ ⟨z.2.down⟩⟩) =
      (MotMappingEnriched.prism (t.ob 0) V).app m (z.1,(into (t.ob 0) V).app _
        ⟨q.app _ ⟨z.2.down⟩⟩) := by subst V; cases w; rfl
  exact aux hy _ _ hp

lemma endpointCell (x : Vertex (T.ob 0).val)
    {A B : Vertex Spaces.{u}} (e : Edge A B) (y : Vertex (Filtered.Obj A))
    (h : edge12 T = e.edge) (hy : HEq y (send T x)) (r : D.obj (op n)) :
    (runAt t T x).app _ (r,cn 1 n) =
      (uncurry (stageTriangle t e)).app _ (r,⟨constAt (A.ob 0) y n⟩) := by
  rw [normalized]
  have u : T.ob 1 = A.ob 0 := (congrArg (fun E : Spaces.obj (op ⦋1⦌) => E.ob 0) h).trans
    (congrArg (fun z : Vertex Spaces => z.ob 0) e.src_eq)
  have w : (motion (finish T)).app _ (r,cn 0 n) =
      (SSet.yonedaEquiv.symm e.edge).app _ (lastTime r) := by
    change deform (stdSimplex.objEquiv r) (n.const ⦋1⦌ 0) (finish T) = _
    erw [start,finish,h,← CoherentSimplex.restrict_comp]
    rfl
  refine (sameLow t (lowMotion (finish T)) (send T x) A B e r (cn 0 n) u w).trans ?_
  have aux {U V : Space.{u}} (g : U = V) {x : Vertex U.val} {y : Vertex V.val}
      (e : HEq y x) : cast (congrArg (fun W : Space.{u} => W.val.obj (op n)) g)
        (constAt U x n) = constAt V y n := by subst V; cases e; rfl
  erw [aux u hy]

lemma sameEnd (x : Vertex (T.ob 0).val) (r s : D.obj (op n))
    (eq : firstTime r = firstTime s) (Y : Vertex Spaces.{u})
    (h : edge12 T = (Edge.id Y).edge) :
    (runAt t T x).app _ (r,cn 1 n) = (runAt t T x).app _ (s,cn 1 n) := by
  rw [normalized,normalized]
  refine locality t (lowMotion (finish T)) (lowMotion (finish T)) (send T x) eq ?_
  change deform (stdSimplex.objEquiv r) (n.const ⦋1⦌ 0) (finish T) =
    deform (stdSimplex.objEquiv s) (n.const ⦋1⦌ 0) (finish T)
  rw [start,start,finish,h]
  let g : ⦋2⦌ ⟶ ⦋0⦌ := SimplexCategory.σ 0 ≫ SimplexCategory.σ 0
  have u : (Edge.id Y).edge.restrict (SimplexCategory.σ 0) = Y.restrict g :=
    (CoherentSimplex.restrict_comp _ _ Y).symm
  erw [u,← CoherentSimplex.restrict_comp,← CoherentSimplex.restrict_comp]
  have v : stdSimplex.objEquiv r ≫ g = stdSimplex.objEquiv s ≫ g := by
    ext i : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [v]

lemma fixedShort (r : I.obj (op n)) (v w : I.obj (op n)) (x : Vertex (T.ob 0).val) :
    (runAt t T x).app _ ((stdSimplex.δ 2).app _ r,v) =
    (runAt t T x).app _ ((stdSimplex.δ 2).app _ r,w) := by
  refine locality t (lowMotion T) (lowMotion T) x rfl ?_
  let f := stdSimplex.objEquiv r ≫ SimplexCategory.δ 2
  have e (i j) : (f.toOrderHom j).val ≤ (f.toOrderHom i).val+1 :=
    (show ∀ i j : Fin 2, ((SimplexCategory.δ (2 : Fin 3)).toOrderHom j).val ≤
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i).val + 1 by decide)
      (stdSimplex.asOrderHom r i) (stdSimplex.asOrderHom r j)
  exact (short f (stdSimplex.objEquiv v) T e).trans (short f (stdSimplex.objEquiv w) T e).symm

lemma edgeImage (x : Vertex (T.ob 0).val)
    {A B : Vertex Spaces.{u}} (e : Edge A B) (y : Vertex (Filtered.Obj A))
    (h : edge01 T = e.edge) (hy : HEq y x) :
    HEq ((Filtered.action e).app _ y) (send T x) := by
  have u : T.ob 0 = A.ob 0 := (congrArg (fun E : Spaces.obj (op ⦋1⦌) => E.ob 0) h).trans
    (congrArg (fun z : Vertex Spaces => z.ob 0) e.src_eq)
  have w : T.ob 1 = B.ob 0 := (congrArg (fun E : Spaces.obj (op ⦋1⦌) => E.ob 1) h).trans
    (congrArg (fun z : Vertex Spaces => z.ob 0) e.tgt_eq)
  have er := (MotFilteredTriangle.Square.run_edge e ⦋0⦌).symm.trans
    (row_congr (edgeFlag _) (edgeFlag _) h.symm rfl rfl rfl)
  exact (evalRow (congrArg (fun U : Space => Vertex U.val) u.symm)
    (congrArg (fun U : Space => Vertex U.val) w.symm) er hy).trans
    (heq_of_eq (edge_apply (edge01 T) _ _).symm)
end Motion

namespace Motion
variable {Y E : SSet.{u+1}} {n : ℕ}
abbrev val (a : I ⟶ E) (i : Fin 2) := a.app _ (cn i ⦋0⦌)

lemma valZero (a : I ⟶ E) (B : SSet.{u+1}) :
    ι₀ ≫ snd B I ≫ a = SSet.const (val a 0) := const_comp (cn 0 _) a
lemma valOne (a : I ⟶ E) (B : SSet.{u+1}) :
    ι₁ ≫ snd B I ≫ a = SSet.const (val a 1) := const_comp (cn 1 _) a

lemma constMove (p : E ⟶ Y) [Fibration p] (r : I ⟶ E) (a : Δ[n] ⟶ Y)
    (w : r ≫ p = SSet.const (val r 0) ≫ p) (h : Solves p (val r 1) a ∨ Solves p (val r 0) a) :
    Solves p (val r 0) a ∧ Solves p (val r 1) a := by
  have eq : ∂Δ[n].ι ≫ a = SSet.const (val r 0) ≫ p := by
    rcases h with ⟨d,k,rfl⟩|⟨d,k,rfl⟩ <;> rw [← Category.assoc,k]
    have e := congrArg (SSet.const (X := (∂Δ[n] : SSet)) (cn 1 _) ≫ ·) w
    rw [← Category.assoc,← Category.assoc,comp_const,const_comp] at e
    exact e
  have e := solvesAlong p r _ _ (valZero r) (valOne r) a a (fst _ _ ≫ a)
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (by
      rw [w,← Category.assoc (snd _ _),comp_const]
      change fst (∂Δ[n] : SSet) I ≫ ∂Δ[n].ι ≫ a = _
      rw [eq,← Category.assoc,comp_const])
  exact h.elim (fun g => ⟨e.mpr g,g⟩) (fun g => ⟨g,e.mp g⟩)

lemma across (p : E ⟶ Y) [Fibration p] (r : I ⟶ E) (a b : Δ[n] ⟶ Y)
    (S : I ⊗ I ⟶ Y) (w : ι₀ ≫ S = r ≫ p)
    (l : MappingCore.atEnd 0 I ≫ S = SSet.const (val r 0) ≫ p)
    (k : ι₁ ≫ S = SSet.const (val r 0) ≫ p)
    (H : Δ[n] ⊗ I ⟶ Y) (h₀ : ι₀ ≫ H = b) (h₁ : ι₁ ≫ H = a)
    (h : (∂Δ[n].ι ▷ _) ≫ H = snd _ _ ≫ MappingCore.atEnd 1 I ≫ S)
    (hb : Solves p (val r 1) b) : Solves p (val r 0) a := by
  obtain ⟨L,f,g⟩ := MotKan.transport p I 0 r S w.symm
  let left := MappingCore.atEnd 0 I ≫ L
  let right := MappingCore.atEnd 1 I ≫ L
  let last := ι₁ ≫ L
  have a₀ : val left 0 = val r 0 := by rw [← f]; rfl
  have a₁ : val right 0 = val r 1 := by rw [← f]; rfl
  have b₀ : val last 0 = val left 1 := rfl
  have b₁ : val last 1 = val right 1 := rfl
  have hp : Solves p (val last 1) a := by
    rw [b₁]
    apply (solvesAlong p right _ _ (valZero right) (valOne right) b a H h₀ h₁
      (by unfold right; rw [Category.assoc _ L,g,h])).mp
    rwa [a₁]
  have lp : left ≫ p = SSet.const (val left 0) ≫ p := by
    rw [a₀]; unfold left; rw [Category.assoc,g,l]
  have tp : last ≫ p = SSet.const (val last 0) ≫ p := by
    have e := congrArg (SSet.const (X := I) (cn 1 _) ≫ ·) lp
    rw [← Category.assoc _ left,← Category.assoc _ (SSet.const (val left 0)),comp_const,const_comp,a₀] at e
    rw [b₀,show SSet.const (X := I) (val left 1) ≫ p = _ from e]
    unfold last; rw [Category.assoc,g,k]
  rw [← a₀]
  exact (constMove p left a lp (.inl (b₀ ▸ (constMove p last a tp (.inl hp)).1))).1

abbrev test {B : SSet.{u}} (g : CompactPoint.up B ⟶ Y) (a : Δ[n] ⟶ B) :=
  smallD n ≫ CompactPoint.map a ≫ g

lemma testAlong {B : SSet.{u}} (g : CompactPoint.up B ⟶ Y)
    {d : Δ[1] ⟶ B} {a b : Δ[n] ⟶ B} (h : Filtered.Along d a b) :
    ∃ H : Δ[n] ⊗ I ⟶ Y, ι₀ ≫ H = test g a ∧ ι₁ ≫ H = test g b ∧
      (∂Δ[n].ι ▷ _) ≫ H = snd _ _ ≫ liftPath d ≫ g := by
  obtain ⟨H,l,r,k⟩ := h
  let f : Δ[n] ⊗ I ⟶ CompactPoint.up B :=
    { app := fun m => ↾fun z => ⟨H.app m (⟨z.1.down⟩,⟨z.2.down⟩)⟩
      naturality := by
        intro m j u
        apply ConcreteCategory.hom_ext; intro z
        have w := NatTrans.naturality_apply H u (show (Δ[n] ⊗ Δ[1] : SSet.{u}).obj m from (⟨z.1.down⟩,⟨z.2.down⟩))
        exact congrArg ULift.up w }
  have l' : ι₀ ≫ f = smallD n ≫ CompactPoint.map a := by
    ext m z; exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app l m) ⟨z.down⟩)
  have r' : ι₁ ≫ f = smallD n ≫ CompactPoint.map b := by
    ext m z; exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app r m) ⟨z.down⟩)
  have k' : (∂Δ[n].ι ▷ _) ≫ f = snd _ _ ≫ liftPath d := by
    ext m z
    have w := ConcreteCategory.congr_hom (NatTrans.congr_app k m)
      (show (∂Δ[n].toSSet ⊗ Δ[1] : SSet.{u}).obj m from (⟨⟨z.1.val.down⟩,z.1.property⟩,⟨z.2.down⟩))
    exact congrArg ULift.up w
  exact ⟨f ≫ g,by rw [← Category.assoc,l',Category.assoc],
    by rw [← Category.assoc,r',Category.assoc],by rw [← Category.assoc,k',Category.assoc]⟩

lemma coupled {X : SSet.{u+1}} {B : SSet.{u}} (g : CompactPoint.up B ⟶ Y)
    (q : X ⟶ Y) (r s : I ⟶ X) (j k : Vertex X)
    (r₀ : val r 0 = j) (rs : val r 1 = val s 0) (s₁ : val s 1 = k)
    (S : I ⊗ I ⟶ Y) (d e : Δ[1] ⟶ B)
    (w : ι₀ ≫ S = r ≫ q) (l : MappingCore.atEnd 0 I ≫ S = SSet.const (val r 0) ≫ q)
    (v : ι₁ ≫ S = SSet.const (val r 0) ≫ q)
    (u : MappingCore.atEnd 1 I ≫ S = liftPath d ≫ g) (f : s ≫ q = liftPath e ≫ g)
    (p : E ⟶ Y) [Fibration p] (i : X ⟶ E) (hi : i ≫ p = q)
    (z a b : Δ[n] ⟶ B) (ha : Filtered.Along d z a) (hb : Filtered.Along e z b)
    (sol : Solves p (i.app _ k) (test g b)) :
    Solves p (i.app _ j) (test g a) := by
  obtain ⟨H,h₀,h₁,h⟩ := testAlong g ha
  obtain ⟨K,k₀,k₁,hk⟩ := testAlong g hb
  rw [← u] at h
  rw [← f,← hi,← Category.assoc s] at hk
  rw [← r₀]
  apply across p (r ≫ i) _ (test g z) S
    (by rw [Category.assoc,hi,w])
    (by rw [l,← hi,← Category.assoc,const_comp]; rfl)
    (by rw [v,← hi,← Category.assoc,const_comp]; rfl) H h₀ h₁ h
  have t := (solvesAlong p (s ≫ i) _ _ (valZero _) (valOne _) _ _ K k₀ k₁ hk).mpr
    (show Solves p (i.app _ (val s 1)) _ by rw [s₁]; exact sol)
  change Solves p (i.app _ (val r 1)) _
  rw [rs]; exact t
end Motion
end GeoVolumeTwo.Mot.CompactPoint

namespace GeoVolumeTwo.Mot.CompactPoint
open SSet MotKan MotFilteredCompactClosure HomotopicalAlgebra
open MotMappingLimits.Mixed (smallD bigD)
open MotMappingCore
variable (t : Vertex Spaces.{u})

namespace Motion
open MotFilteredTriangle.Square (merge firstTime lastTime merge_back)
open MotMappingExistence.Crossing.Limit (meetTime meet_one meet_zero meet_self)
open MappingUniversal Pointwise.Comparison
open MotMappingEnriched (vertex_eq)
variable {n : SimplexCategory}

lemma localHEq {X Y : Space.{u}} {P Q : SSet.{u+1}} {H : D ⊗ P ⟶ Spaces.{u}}
    {G : D ⊗ Q ⟶ Spaces.{u}} (l : Low X H) (k : Low Y G)
    (x : Vertex X.val) (y : Vertex Y.val) (u : HEq x y)
    {s r : D.obj (op n)} {p : P.obj (op n)} {q : Q.obj (op n)}
    (h : firstTime s = firstTime r) (w : H.app _ (s,p) = G.app _ (r,q)) (e : X = Y) :
    (specialize t l x).app _ (s,p) = (specialize t k y).app _ (r,q) := by
  subst Y; cases u; exact locality t l k x h w

lemma firstMerge (r s : I.obj (op n)) :
    firstTime (merge.{u,u,u} r (meetTime.{u,u,u} s r)) = r := by
  apply stdSimplex.ext
  intro i
  exact (show ∀ r s : Fin 2, (SimplexCategory.σ 1).toOrderHom
    (max r.castSucc (Fin.lastCases 2 (fun _ => 0) (min s r))) = r by decide)
      (stdSimplex.asOrderHom r i) (stdSimplex.asOrderHom s i)

lemma lastMerge (r s : I.obj (op n)) :
    lastTime (merge.{u,u,u} r (meetTime.{u,u,u} s r)) = meetTime.{u,u,u} s r := by
  apply stdSimplex.ext
  intro i
  exact (show ∀ r s : Fin 2, (SimplexCategory.σ 0).toOrderHom
    (max r.castSucc (Fin.lastCases 2 (fun _ => 0) (min s r))) = min s r by decide)
      (stdSimplex.asOrderHom r i) (stdSimplex.asOrderHom s i)

abbrev edgeIn {K : SSet.{v}} {j k : Vertex K} (e : Edge j k) := SSet.yonedaEquiv.symm e.edge

variable {J : SSet.{u+1}} {F : J ⟶ Spaces.{u}} (c : Vertex (cocones F))
  {j k : Vertex J} (e : Edge j k)

def box : I ⊗ I ⟶ Spaces.{u} := (I ◁ edgeIn e) ≫ Filtered.prism c
def upper : Two.{u} := (Filtered.prism c).app _
  ((Δ[1] : SSet.{u+1}).σ 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),J.σ 0 e.edge)
def lower : Two.{u} := (Filtered.prism c).app _
  ((Δ[1] : SSet.{u+1}).σ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),J.σ 1 e.edge)

lemma upperEval (r : D.obj (op n)) :
    (upper c e).restrict (stdSimplex.objEquiv r) = (box c e).app _ (firstTime r,lastTime r) := by
  have h : upper c e = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ box c e) := by
    change _ = (box c e).app _ (_, _)
    unfold box edgeIn
    simp only [CategoryTheory.NatTrans.comp_app]
    rfl
  have w := SSet.yonedaEquiv.symm_apply_apply
    (CartesianMonoidalCategory.lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ box c e)
  rw [← h] at w
  exact ConcreteCategory.congr_hom (NatTrans.congr_app w _) r

lemma lowerEval (r : D.obj (op n)) :
    (lower c e).restrict (stdSimplex.objEquiv r) = (box c e).app _ (lastTime r,firstTime r) := by
  have h : lower c e = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ box c e) := by
    change _ = (box c e).app _ (_, _)
    unfold box edgeIn
    simp only [CategoryTheory.NatTrans.comp_app]
    rfl
  have w := SSet.yonedaEquiv.symm_apply_apply
    (CartesianMonoidalCategory.lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ box c e)
  rw [← h] at w
  exact ConcreteCategory.congr_hom (NatTrans.congr_app w _) r

def link : D ⊗ I ⟶ Spaces.{u} :=
  (show D ⊗ I ⟶ I ⊗ I from
    {app := fun _ => ↾fun z => (lastTime z.1,meetTime z.2 (firstTime z.1))
     naturality := by intros; rfl}) ≫ box c e

lemma linkOne (r : D.obj (op n)) :
    (link c e).app _ (r,cn 1 n) = (lower c e).restrict (stdSimplex.objEquiv r) := by
  change (box c e).app _ (lastTime r,meetTime.{u,u,u} (cn 1 n) (firstTime r)) = _
  have g : meetTime.{u,u,u} (cn 1 n) (firstTime r) = firstTime r := by
    apply stdSimplex.ext; intro i; exact min_eq_right (Fin.le_last _)
  erw [g,lowerEval]

lemma linkLow : Low ((lower c e).ob 0) (link c e) := by
  intro n p
  have q : (link c e).app _ (base n,p) = (link c e).app _ (base n,cn 1 n) := by
    change (box c e).app _ (cn 0 _,meetTime.{u,u,u} p (cn 0 _)) =
      (box c e).app _ (cn 0 _,meetTime.{u,u,u} (cn 1 _) (cn 0 _))
    erw [meet_zero,meet_zero]
  exact q.trans ((linkOne c e _).trans (constant (lower c e) n 0))

lemma boxLeft (l : Edge (F.app _ j) (apex F c)) (hl : Filtered.Leg c j l) :
    ι₀ ≫ box c e = edgeIn l := by
  have h := legAtPoint c j l hl I
  rw [uncurry_natural_left] at h
  have a : SSet.const (X := I) (cn 0 ⦋0⦌) ≫ edgeIn e = SSet.const j :=
    edgeSide e I 0 j e.src_eq
  unfold box Filtered.prism
  rw [← Category.assoc]
  have w : ι₀ ≫ (I ◁ edgeIn e) =
      CartesianMonoidalCategory.lift (𝟙 I) (SSet.const j) := by
    rw [← a]; rfl
  rw [w]
  exact congrArg (CartesianMonoidalCategory.lift (𝟙 I) (𝟙 I) ≫ ·) h

lemma boxRight (l : Edge (F.app _ k) (apex F c)) (hl : Filtered.Leg c k l) :
    ι₁ ≫ box c e = edgeIn l := by
  have h := legAtPoint c k l hl I
  rw [uncurry_natural_left] at h
  have a : SSet.const (X := I) (cn 1 ⦋0⦌) ≫ edgeIn e = SSet.const k :=
    edgeSide e I 1 k e.tgt_eq
  unfold box Filtered.prism
  rw [← Category.assoc]
  have w : ι₁ ≫ (I ◁ edgeIn e) =
      CartesianMonoidalCategory.lift (𝟙 I) (SSet.const k) := by
    rw [← a]; rfl
  rw [w]
  exact congrArg (CartesianMonoidalCategory.lift (𝟙 I) (𝟙 I) ≫ ·) h

lemma boxEnd (i : Fin 2) :
    MappingCore.atEnd i I ≫ box c e = edgeIn e ≫ legs F c ≫ evalAt _ 1 i := by
  rw [← end_uncurry]
  rfl

lemma boxTop : MappingCore.atEnd 1 I ≫ box c e = SSet.const (apex F c) := by
  rw [boxEnd,show legs F c ≫ evalAt _ 1 1 = _ from (legEnds _ _).2,comp_const]

lemma boxBot : MappingCore.atEnd 0 I ≫ box c e = edgeIn (e.map F) := by
  rw [boxEnd,show legs F c ≫ evalAt _ 1 0 = _ from (legEnds _ _).1]
  exact SSet.yonedaEquiv_symm_comp _ _

lemma shortL : edge01 (lower c e) = (e.map F).edge := by
  let r : D.obj (op ⦋1⦌) := stdSimplex.objEquiv.symm (SimplexCategory.δ 2)
  have q := lowerEval c e r
  have l : lastTime r = cn 0 ⦋1⦌ := by apply stdSimplex.objEquiv.injective; decide
  have z : firstTime r = stdSimplex.objEquiv.symm (𝟙 _) := by apply stdSimplex.objEquiv.injective; decide
  erw [l,z] at q
  refine q.trans ?_
  exact (congrArg SSet.yonedaEquiv (boxBot c e)).trans (Equiv.apply_symm_apply _ _)

lemma topL (l : Edge (F.app _ k) (apex F c)) (hl : Filtered.Leg c k l) :
    edge12 (lower c e) = l.edge := by
  let r : D.obj (op ⦋1⦌) := stdSimplex.objEquiv.symm (SimplexCategory.δ 0)
  have q := lowerEval c e r
  have z : lastTime r = stdSimplex.objEquiv.symm (𝟙 _) := by apply stdSimplex.objEquiv.injective; decide
  have a : firstTime r = cn 1 ⦋1⦌ := by apply stdSimplex.objEquiv.injective; decide
  erw [z,a] at q
  exact q.trans ((congrArg SSet.yonedaEquiv (boxRight c e l hl)).trans (Equiv.apply_symm_apply _ _))

lemma topU : edge12 (upper c e) = (Edge.id (apex F c)).edge := by
  let r : D.obj (op ⦋1⦌) := stdSimplex.objEquiv.symm (SimplexCategory.δ 0)
  have q := upperEval c e r
  have z : lastTime r = stdSimplex.objEquiv.symm (𝟙 _) := by apply stdSimplex.objEquiv.injective; decide
  have a : firstTime r = cn 1 ⦋1⦌ := by apply stdSimplex.objEquiv.injective; decide
  erw [z,a] at q
  refine q.trans ((congrArg SSet.yonedaEquiv (boxTop c e)).trans ?_)
  have h : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by decide
  change Spaces.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (apex F c) = _
  rw [h]; rfl

lemma startEq : (lower c e).ob 0 = (F.app _ j).ob 0 :=
  (congrArg (fun m : Spaces _⦋1⦌ => m.ob 0) (shortL c e)).trans
    (congrArg (fun m : Vertex Spaces => m.ob 0) (e.map F).src_eq)

lemma sameStart : (lower c e).ob 0 = (upper c e).ob 0 := by
  have l := lowerEval c e (base ⦋0⦌)
  have u := upperEval c e (base ⦋0⦌)
  exact congrArg (fun m : Vertex Spaces => m.ob 0) (l.trans u.symm)

lemma topLink : top (link c e) = uncurry (edgeIn e ≫ legs F c) := by
  rw [uncurry_natural_left]
  ext n z
  have a : lastTime ((stdSimplex.δ 0).app _ z.1) = z.1 := by
    apply stdSimplex.ext; intro i
    exact (show ∀ a : Fin 2, (SimplexCategory.σ 0).toOrderHom
      ((SimplexCategory.δ 0).toOrderHom a) = a by decide) _
  have b : firstTime ((stdSimplex.δ 0).app _ z.1) = cn 1 n.unop := by
    apply stdSimplex.ext; intro i
    exact (show ∀ a : Fin 2, (SimplexCategory.σ 1).toOrderHom
      ((SimplexCategory.δ 0).toOrderHom a) = 1 by decide) _
  change (box c e).app _ (lastTime ((stdSimplex.δ 0).app _ z.1),
    meetTime.{u,u,u} z.2 (firstTime ((stdSimplex.δ 0).app _ z.1))) = _
  erw [a,b,meet_one]
  rfl

lemma topMotion (l : Edge (F.app _ k) (apex F c)) (hl : Filtered.Leg c k l) :
    top (motion (lower c e)) = uncurry (SSet.const (X := I) k ≫ legs F c) := by
  rw [legAtPoint c k l hl]
  ext n z
  refine (highMotion _ z.1 z.2).trans ?_
  rw [CoherentSimplex.restrict_comp]
  change (edge12 (lower c e)).restrict _ = _
  rw [topL c e l hl]
  rfl

def curve (g : I ⟶ J) (H : D ⊗ I ⟶ Spaces.{u}) (a : Low (t.ob 0) H)
    (b : top H = uncurry (g ≫ legs F c)) : I ⟶ triangles t F c :=
  pairOver g (curry H) (by
    apply CartesianMonoidalCategory.hom_ext
    · change g ≫ SSet.const t = curry H ≫ evalAt _ 2 0
      rw [comp_const,← edgeSrc,src,← end_uncurry,edgeRestriction,uncurry_pre_app,uncurry_curry]
      ext n z
      have w := a z
      have k : (SSet.const t).app _ z = spaceSimplex (t.ob 0) n.unop :=
        congrArg (CoherentSimplex.restrict (n.unop.const ⦋0⦌ 0)) (vertex_eq t)
      refine k.trans ?_
      have eq : (stdSimplex.δ 2).app n (cn 0 n.unop) = base n.unop := by
        apply stdSimplex.ext; intro i; rfl
      change _ = H.app _ ((stdSimplex.δ 2).app _ (cn 0 _),z)
      rw [eq]; exact w.symm
    · change g ≫ legs F c = curry H ≫ edgeRestriction _ 0
      apply uncurry_injective
      rw [edgeRestriction,uncurry_pre_app,uncurry_curry]
      exact b.symm)

lemma project (g : I ⟶ J) (H : D ⊗ I ⟶ Spaces.{u}) (a : Low (t.ob 0) H)
    (b : top H = uncurry (g ≫ legs F c)) :
    uncurry (curve t c g H a b ≫ comparison t F c ≫ forgetEndpoints _ _) =
    (stdSimplex.δ 1 ▷ I) ≫ H := by
  change uncurry (curry H ≫ edgeRestriction _ 1) = _
  rw [edgeRestriction,uncurry_pre_app,uncurry_curry]
  rfl

variable (l : ∀ j, Edge (F.app _ j) (apex F c)) (hl : ∀ j, Filtered.Leg c j (l j))

def firstPath (x : Vertex ((lower c e).ob 0).val) : I ⟶ triangles t F c :=
  curve t c (edgeIn e) (specialize t (linkLow c e) x)
    (specLow t _ _) ((specTop t _ _).trans (topLink c e))

def lastPath (x : Vertex ((lower c e).ob 0).val) : I ⟶ triangles t F c :=
  curve t c (SSet.const k) (runAt t (lower c e) x)
    (specLow t _ _) ((specTop t _ _).trans (topMotion c e (l k) (hl k)))

lemma valExt (a b : Vertex (triangles t F c))
    (h : a.val.1 = b.val.1)
    (w : uncurry (SSet.const (X := 𝟙_ SSet) a.val.2) =
      uncurry (SSet.const (X := 𝟙_ SSet) b.val.2)) : a = b := by
  apply Subtype.ext
  apply Prod.ext h
  have z := ConcreteCategory.congr_hom (NatTrans.congr_app (uncurry_injective w) (op ⦋0⦌)) PUnit.unit
  exact (constVertex _ _).symm.trans (z.trans (constVertex _ _))

lemma edgeVal {K : SSet.{v}} {j k : Vertex K} (e : Edge j k) (i : Fin 2) :
    (edgeIn e).app _ (stdSimplex.const 1 i _) = K.δ i.rev e.edge := by
  have q : SimplexCategory.const ⦋0⦌ ⦋1⦌ i = SimplexCategory.δ i.rev := by fin_cases i <;> decide
  change K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e.edge = K.map (SimplexCategory.δ _).op e.edge
  rw [q]

lemma compareAt {A B : SSet.{u+1}} (H : D ⊗ A ⟶ Spaces.{u}) (R : B ⟶ Mapping D Spaces)
    (x : Vertex A) (y : Vertex B)
    (h : ∀ {n : SimplexCategory} (r : D.obj (op n)),
      H.app _ (r,A.map (n.const ⦋0⦌ 0).op x) =
        (uncurry R).app _ (r,B.map (n.const ⦋0⦌ 0).op y)) :
    uncurry (SSet.const (X := 𝟙_ SSet) ((curry H).app _ x)) =
      uncurry (SSet.const (X := 𝟙_ SSet) (R.app _ y)) := by
  rw [← const_comp,← const_comp,uncurry_natural_left,uncurry_curry,uncurry_natural_left]
  ext n z
  exact h z.1

lemma boxRead {A : SSet.{u+1}} (a : I ⊗ I ⟶ A) (b : I ⟶ A) (h : ι₀ ≫ a = b) (r : I.obj (op n)) :
    a.app _ (r,cn 0 n) = b.app _ r := ConcreteCategory.congr_hom (NatTrans.congr_app h (op n)) r

lemma linkLeft (l : Edge (F.app _ j) (apex F c)) (hl : Filtered.Leg c j l)
    (r : D.obj (op n)) :
    (link c e).app _ (r,cn 0 _) = (edgeIn l).app _ (lastTime r) := by
  change (box c e).app _ (lastTime r,meetTime.{u,u,u} (cn 0 _) (firstTime r)) = _
  have q : meetTime.{u,u,u} (cn 0 _) (firstTime r) = cn 0 n := by
    apply stdSimplex.ext; intro i; exact min_eq_left (Fin.zero_le _)
  erw [q]
  exact boxRead _ _ (boxLeft c e l hl) (lastTime r)

lemma valFirst (x : Vertex ((lower c e).ob 0).val) (y : Vertex (Filtered.Obj (F.app _ j)))
    (hy : HEq x y) :
    val (firstPath t c e x) 0 = (stage t c l hl j).app _ ⟨y⟩ := by
  apply valExt
  · exact ((edgeVal e 0).trans e.src_eq).trans (constVertex _ _).symm
  · change uncurry (SSet.const (X := 𝟙_ SSet)
        ((curry (specialize t (linkLow c e) x)).app _ (cn 0 _))) =
      uncurry (SSet.const (X := 𝟙_ SSet) ((stageTriangle t (l j)).app _ ⟨y⟩))
    refine compareAt _ (stageTriangle t (l j)) _ _ ?_
    intro n z
    refine (sameLow t (linkLow c e) x _ _ (l j) z (cn 0 _) (startEq c e)
      (linkLeft c e _ (hl j) z)).trans ?_
    have aux {U V : Space.{u}} (g : U = V) {x : Vertex U.val} {y : Vertex V.val}
        (e : HEq x y) : cast (congrArg (fun W : Space.{u} => W.val.obj (op n)) g)
          (constAt U x n) = constAt V y n := by subst V; cases e; rfl
    erw [aux (startEq c e) hy]
    rfl

lemma valMid (x : Vertex ((lower c e).ob 0).val) :
    val (firstPath t c e x) 1 = val (lastPath t c e l hl x) 0 := by
  apply valExt
  · exact ((edgeVal e 1).trans e.tgt_eq).trans (constVertex _ _).symm
  · change uncurry (SSet.const (X := 𝟙_ SSet)
        ((curry (specialize t (linkLow c e) x)).app _ (cn 1 _))) =
      uncurry (SSet.const (X := 𝟙_ SSet) ((curry (runAt t (lower c e) x)).app _ (cn 0 _)))
    refine compareAt _ _ _ _ ?_
    rw [uncurry_curry]
    intro n z
    refine locality t (linkLow c e) (lowMotion (lower c e)) x
      (s := z) (r := z) (p := cn 1 _) (q := cn 0 _) rfl ?_
    exact (linkOne c e z).trans (start _ _).symm

lemma valLast (x : Vertex ((lower c e).ob 0).val) (y : Vertex (Filtered.Obj (F.app _ j)))
    (hy : HEq x y) :
    val (lastPath t c e l hl x) 1 =
      (stage t c l hl k).app _ ⟨(Filtered.action (e.map F)).app _ y⟩ := by
  apply valExt
  · exact (constVertex _ _).trans (constVertex _ _).symm
  · change uncurry (SSet.const (X := 𝟙_ SSet)
        ((curry (runAt t (lower c e) x)).app _ (cn 1 _))) =
      uncurry (SSet.const (X := 𝟙_ SSet) ((stageTriangle t (l k)).app _ ⟨(Filtered.action (e.map F)).app _ y⟩))
    refine compareAt _ (stageTriangle t (l k)) _ _ ?_
    intro n z
    exact endpointCell t (lower c e) x (l k) _ (topL c e _ (hl k))
      (edgeImage (lower c e) x (e.map F) y (shortL c e) hy.symm) z

lemma lastProj (x : Vertex ((lower c e).ob 0).val) (q : Δ[1] ⟶ Filtered.Obj (apex F c))
    (hq : HEq q (Filtered.track (lower c e) x)) :
    lastPath t c e l hl x ≫ comparison t F c = liftPath q ≫ points t (apex F c) := by
  apply mapExt
  apply uncurry_injective
  unfold lastPath
  rw [Category.assoc,project t c _ _ (specLow t (lowMotion (lower c e)) x),Category.assoc]
  exact diagMap t _ _ _ _ ((congrArg (fun E : Spaces _⦋1⦌ => E.ob 1) (topL c e _ (hl k))).trans
    (congrArg (fun z : Vertex Spaces => z.ob 0) (l k).tgt_eq)) hq

def wedge : I ⊗ (I ⊗ I) ⟶ D ⊗ I where
  app _ := ↾fun z => (merge.{u,u,u} z.1 (meetTime.{u,u,u} z.2.1 z.1),z.2.2)
  naturality := by intros; rfl

def sweep (x : Vertex ((upper c e).ob 0).val) : I ⊗ I ⟶ Mapping I Spaces :=
  curry (wedge ≫ runAt t (upper c e) x)

lemma sweepStart (x : Vertex ((upper c e).ob 0).val) (y : Vertex ((lower c e).ob 0).val)
    (h : HEq y x) :
    ι₀ ≫ sweep t c e x = firstPath t c e y ≫ comparison t F c ≫ forgetEndpoints _ _ := by
  apply uncurry_injective
  unfold sweep firstPath
  rw [uncurry_natural_left,uncurry_curry,project t c _ _ (specLow t (linkLow c e) y)]
  ext n z
  symm
  let r := merge.{u,u,u} z.1 (meetTime.{u,u,u} z.2 z.1)
  refine localHEq t (linkLow c e) (lowMotion (upper c e)) y x h
    (s := (stdSimplex.δ 1).app _ z.1) (r := r) (p := z.2) (q := cn 0 _)
    ((firstLong z.1).trans (firstMerge z.1 z.2).symm) ?_ (sameStart c e)
  refine Eq.trans ?_ (start (stdSimplex.objEquiv r) (upper c e)).symm
  rw [upperEval]
  change (box c e).app _ (lastTime ((stdSimplex.δ 1).app _ z.1),
    meetTime.{u,u,u} z.2 (firstTime ((stdSimplex.δ 1).app _ z.1))) = _
  unfold r
  erw [lastLong,firstLong,firstMerge,lastMerge]

lemma sweepEnd (x : Vertex ((upper c e).ob 0).val) (p : Δ[1] ⟶ Filtered.Obj (apex F c))
    (hp : HEq p (Filtered.track (upper c e) x)) :
    MappingCore.atEnd 1 I ≫ sweep t c e x = liftPath p ≫ points t (apex F c) ≫ forgetEndpoints _ _ := by
  apply uncurry_injective
  unfold sweep
  rw [uncurry_natural_left,uncurry_curry,← diagMap t (upper c e) x _ _ _ hp]
  · ext n z
    have a : meetTime.{u,u,u} (cn 1 _) z.1 = z.1 := by
      apply stdSimplex.ext; intro i; exact min_eq_right (Fin.le_last _)
    have b : merge.{u,u,u} z.1 z.1 = (stdSimplex.δ 1).app _ z.1 := by
      have b := merge_back ((stdSimplex.δ 1).app _ z.1)
      erw [firstLong,lastLong] at b
      exact b
    change (runAt t (upper c e) x).app _ (merge.{u,u,u} z.1 (meetTime.{u,u,u} (cn 1 _) z.1),z.2) = _
    erw [a,b]; rfl
  · exact congrArg (fun E : Spaces _⦋1⦌ => E.ob 1) (topU c e)

lemma sweepSrc (x : Vertex ((upper c e).ob 0).val) :
    sweep t c e x ≫ src _ = SSet.const t := by
  rw [src,← end_uncurry,sweep,uncurry_curry]
  ext n z
  change (runAt t (upper c e) x).app _ (merge.{u,u,u} (cn 0 _) (meetTime.{u,u,u} z.1 (cn 0 _)),z.2) = _
  erw [meet_zero]
  exact (specLow t (lowMotion (upper c e)) x z.2).trans
    (congrArg (CoherentSimplex.restrict (n.unop.const ⦋0⦌ 0)) (vertex_eq t)).symm

lemma topRead (A B : D ⊗ I ⟶ Spaces.{u}) (h : top A = top B) (n : SimplexCategoryᵒᵖ) (z : (I ⊗ I).obj n) :
    A.app n ((stdSimplex.δ 0).app _ z.1,z.2) = (top B).app n (z.1,z.2) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h n) z

lemma runTop (T : Two.{u}) (Y : Vertex Spaces.{u}) (ht : edge12 T = (Edge.id Y).edge)
    (x : Vertex (T.ob 0).val) (n : SimplexCategoryᵒᵖ) (z : (I ⊗ I).obj n) :
    (runAt t T x).app _ ((stdSimplex.δ 0).app _ z.1,z.2) = (SSet.const (X := I ⊗ I) Y).app n z := by
  refine (topRead _ _ (specTop t (lowMotion T) x) n z).trans ?_
  refine (highMotion T z.1 z.2).trans ?_
  rw [CoherentSimplex.restrict_comp]
  change (edge12 T).restrict _ = _
  rw [ht]
  exact (CoherentSimplex.restrict_comp _ (SimplexCategory.σ 0) Y).symm.trans
    (congrArg (fun a => Y.restrict a)
      (show stdSimplex.objEquiv z.1 ≫ SimplexCategory.σ 0 = n.unop.const ⦋0⦌ 0 by
        ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _))

lemma sweepTgt (x : Vertex ((upper c e).ob 0).val) :
    sweep t c e x ≫ tgt _ = SSet.const (apex F c) := by
  rw [tgt,← end_uncurry,sweep,uncurry_curry]
  ext n z
  have h : merge.{u,u,u} (cn 1 _) z.1 = (stdSimplex.δ 0).app _ z.1 := by
    apply stdSimplex.ext
    intro i
    exact (show ∀ i : Fin 2, max (1 : Fin 3)
      (Fin.lastCases (2 : Fin 3) (fun _ : Fin 1 => 0) i) =
        (SimplexCategory.δ 0).toOrderHom i by decide) (stdSimplex.asOrderHom z.1 i)
  change (runAt t (upper c e) x).app _ (merge.{u,u,u} (cn 1 _) (meetTime.{u,u,u} z.1 (cn 1 _)),z.2) = _
  erw [meet_one,h]
  exact runTop t _ _ (topU c e) x n z

lemma sweepFixed (x : Vertex ((upper c e).ob 0).val) :
    MappingCore.atEnd 0 I ≫ sweep t c e x =
      SSet.const (cn 0 ⦋0⦌) ≫ ι₀ ≫ sweep t c e x := by
  apply uncurry_injective
  unfold sweep
  rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_natural_left,uncurry_curry]
  ext n z
  have h : meetTime.{u,u,u} (cn 0 _) z.1 = cn 0 n.unop := by
    apply stdSimplex.ext; intro i; exact min_eq_left (Fin.zero_le _)
  let r := merge.{u,u,u} z.1 (meetTime.{u,u,u} (cn 0 _) z.1)
  change (runAt t (upper c e) x).app _ (r,z.2) = (runAt t (upper c e) x).app _ (r,cn 0 _)
  have w : r = (stdSimplex.δ 2).app _ z.1 := by
    unfold r; erw [h]; exact MotFilteredTriangle.Square.merge_zero _
  rw [w]
  exact fixedShort t _ _ _ _ _

lemma sweepFlat (x : Vertex ((upper c e).ob 0).val) :
    ι₁ ≫ sweep t c e x = SSet.const (cn 1 ⦋0⦌) ≫ MappingCore.atEnd 0 I ≫ sweep t c e x := by
  apply uncurry_injective
  unfold sweep
  rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_natural_left,uncurry_curry]
  ext n z
  exact sameEnd t _ x _ _ ((firstMerge z.1 z.2).trans (firstMerge z.1 (cn 0 _)).symm)
    _ (topU c e)

def panel (x : Vertex ((upper c e).ob 0).val) : I ⊗ I ⟶ mappingSpace t (apex F c) :=
  MappingUniversal.restrictTo (sweep t c e x) (sweepSrc t c e x) (sweepTgt t c e x)

lemma panelStart (x : Vertex ((upper c e).ob 0).val) (y : Vertex ((lower c e).ob 0).val)
    (h : HEq y x) :
    ι₀ ≫ panel t c e x = firstPath t c e y ≫ comparison t F c := by
  apply MappingUniversal.mapExt
  exact sweepStart t c e x y h

lemma panelEnd (x : Vertex ((upper c e).ob 0).val) (p : Δ[1] ⟶ Filtered.Obj (apex F c))
    (hp : HEq p (Filtered.track (upper c e) x)) :
    MappingCore.atEnd 1 I ≫ panel t c e x = liftPath p ≫ points t (apex F c) := by
  apply MappingUniversal.mapExt
  exact sweepEnd t c e x p hp

lemma panelFixed (x : Vertex ((upper c e).ob 0).val) (y : Vertex ((lower c e).ob 0).val)
    (h : HEq y x) :
    MappingCore.atEnd 0 I ≫ panel t c e x =
      SSet.const (val (firstPath t c e y) 0) ≫ comparison t F c := by
  have g : MappingCore.atEnd 0 I ≫ panel t c e x =
      SSet.const (X := I) (cn 0 ⦋0⦌) ≫ ι₀ ≫ panel t c e x := by
    apply MappingUniversal.mapExt
    exact sweepFixed t c e x
  rw [g,panelStart t c e x y h,← Category.assoc,const_comp]

lemma panelFlat (x : Vertex ((upper c e).ob 0).val) (y : Vertex ((lower c e).ob 0).val)
    (h : HEq y x) :
    ι₁ ≫ panel t c e x = SSet.const (val (firstPath t c e y) 0) ≫ comparison t F c := by
  have g : ι₁ ≫ panel t c e x =
      SSet.const (X := I) (cn 1 ⦋0⦌) ≫ MappingCore.atEnd 0 I ≫ panel t c e x := by
    apply MappingUniversal.mapExt
    exact sweepFlat t c e x
  rw [g,panelFixed t c e x y h,← Category.assoc,comp_const]

lemma compatible : Compatible t c l hl := by
  intro E inst p fib i hi j k e x n a b rep sol
  obtain ⟨z,d,f,r,s,hr,hs,hd,hf,ha,hb⟩ := rep
  have h := hs.trans hr.symm
  exact coupled (points t (apex F c)) (comparison t F c)
    (firstPath t c e s) (lastPath t c e l hl s)
    ((stage t c l hl j).app _ ⟨x⟩) ((stage t c l hl k).app _ ⟨(Filtered.action (e.map F)).app _ x⟩)
    (valFirst t c e l hl s x hs) (valMid t c e l hl s) (valLast t c e l hl s x hs)
    (panel t c e r) d f (panelStart t c e r s h) (panelFixed t c e r s h) (panelFlat t c e r s h)
    (panelEnd t c e r d hd) (lastProj t c e l hl s f hf)
    p i hi z a b ha hb sol
end Motion

theorem compactPoint : ∀ t : Vertex Spaces.{u}, Diagram.objectSpace t = 𝟙_ SSet →
    Compact.{u+1,u} t := by
  intro t ht
  exact compactOfCompatibility t ht (fun c l hl => Motion.compatible t c l hl)
end GeoVolumeTwo.Mot.CompactPoint
