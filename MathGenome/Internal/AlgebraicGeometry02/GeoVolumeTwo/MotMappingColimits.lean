import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingColimits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingExistenceCore

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotMappingColimits
open GeoVolumeTwo.Mot MotMappingExistence.Crossing MotMappingEnriched SSet
open Coend

variable {K P R T : SSet.{u+1}} {F : K ⟶ Spaces.{u}} {X Y : Space.{u}}
  {n m : SimplexCategory} {a b : Index n} {s : Flag n m}

def changeWeight (F : K ⟶ Spaces.{u}) (p : R ⟶ P) : weight F R ⟶ weight F P where
  app m := ↾fun v => ⟨fun q => v.val ⟨q.1,q.2.change p⟩,by
    obtain ⟨l,z,a,b,s,h,i,j,x,rfl⟩ := generated v
    exact ⟨⟨l,baseChange p z,a,b,s,x,h,i,j⟩,rfl⟩⟩
  naturality := by intros; rfl

lemma changeWeight_comp (p : R ⟶ P) (q : P ⟶ T) :
    changeWeight F (p ≫ q) = changeWeight F p ≫ changeWeight F q := rfl

lemma changeWeight_id : changeWeight F (𝟙 P) = 𝟙 _ := rfl

def classify (F : K ⟶ Spaces.{u}) (P : SSet.{u+1}) (Y : Space.{u}) :=
  (represent F P Y).trans (maps F (fixed K Y) P)

lemma classify_change (p : R ⟶ P) (g : weight F P ⟶ up Y.val) :
    classify F R Y (changeWeight F p ≫ g) = p ≫ classify F P Y g :=
  maps_change (B := Coend.read g) p

def evaluate (f : P ⟶ lifted X Y) : P ⊗ up X.val ⟶ up Y.val :=
  (f ▷ _) ≫ evaluateFamily X Y

def slice (g : P ⊗ up X.val ⟶ up Y.val) (z : P.obj (op n)) : Family n X.val Y.val where
  app _ := ↾fun t => (g.app _ (P.map (stdSimplex.objEquiv t.1).op z,⟨t.2⟩)).down
  naturality := by
    intro l k f
    ext t
    let v : (P ⊗ up X.val).obj l := (P.map (stdSimplex.objEquiv t.1).op z,⟨t.2⟩)
    have e := NatTrans.naturality_apply g f v
    change (g.app k (P.map (f.unop ≫ stdSimplex.objEquiv t.1).op z,⟨X.val.map f t.2⟩)).down = _
    rw [op_comp,P.map_comp]
    exact congrArg ULift.down e

def transpose (g : P ⊗ up X.val ⟶ up Y.val) : P ⟶ lifted X Y where
  app m := ↾fun z => Resolution.pack X Y (slice (X := X) (Y := Y) g z)
  naturality := by
    intro l k f
    ext z
    apply Resolution.family_inj k.unop X Y
    change family X Y (Resolution.pack X Y _).down =
      family X Y ((Mapping X.val Y.val).map f.unop.op (Resolution.pack X Y _).down)
    rw [family_natural _ _ _ f.unop,Resolution.unpack,Resolution.unpack]
    ext j t
    change (g.app _ (P.map (stdSimplex.objEquiv t.1).op (P.map f z),⟨t.2⟩)).down =
      (g.app _ (P.map (stdSimplex.objEquiv t.1 ≫ f.unop).op z,⟨t.2⟩)).down
    rw [op_comp,P.map_comp]; rfl

lemma evaluate_transpose (g : P ⊗ up X.val ⟶ up Y.val) :
    evaluate (transpose (X := X) (Y := Y) g) = g := by
  ext l z
  apply ULift.ext
  change run (family X Y (Resolution.pack X Y (slice (X := X) (Y := Y) g z.1)).down) z.2.down = _
  rw [Resolution.unpack]
  change (g.app _ (P.map (𝟙 l.unop).op z.1,z.2)).down = _
  rw [op_id,P.map_id]; rfl

def atPoint (g : P ⊗ up X.val ⟶ up Y.val) (z : P.obj (op m)) (x : X.val.obj (op m)) :=
  (g.app _ (z,⟨x⟩)).down

lemma evaluated (f : P ⟶ lifted X Y) (z : P.obj (op m)) (x : X.val.obj (op m)) :
    atPoint (X := X) (Y := Y) (evaluate f) z x = run (family X Y (f.app _ z).down) x := rfl

lemma evaluate_inj {f g : P ⟶ lifted X Y} (h : evaluate f = evaluate g) : f = g := by
  apply Resolution.lifted_ext
  intro m z
  funext x
  rw [← evaluated,← evaluated,h]

def sample (g : weight F P ⊗ T ⟶ up Y.val) (p : P ⟶ T) :
    Bridge F (fixed K Y) P where
  send z _ _ _ _ h i j x :=
    (g.app _ (gen (F := F) z h i j x,p.app _ (stamp z h i))).down
  nat z _ _ m _ h i j _ f x := by
    rw [stamp_nat z h i f,NatTrans.naturality_apply,← gen_nat z h i j x f]
    let v : (weight F P ⊗ T).obj (op m) := (gen (F := F) z h i j x,p.app _ (stamp z h i))
    exact congrArg ULift.down (NatTrans.naturality_apply g f.op v)
  reindex z _ f _ _ _ _ h i j := by
    rw [stamp_pre]
    have aux {A B : Type u} {m : SimplexCategory} (u : A → Level F P m) (v : B → Level F P m)
        (e : HEq u v) (w : A = B) (t : T.obj (op m)) :
        HEq (fun x => (g.app _ (u x,t)).down) (fun y => (g.app _ (v y,t)).down) := by
      subst B; cases e; rfl
    exact aux _ _ (gen_pre (F := F) z f h i j)
      (congrArg (fun X : Space.{u} => X.val.obj _) (obj_pull F z f _)) _
  before z _ _ _ _ _ _ _ h k d u i j l x := by
    rw [stamp,(last_union _ h k d u i).1 j]
    apply congrArg (fun v => (g.app _ (v,p.app _ (stamp z k j))).down)
    apply Subtype.ext
    funext q
    exact q.2.before z h k d u i j l x
  after z _ _ _ _ _ _ _ h k d u i j l x := by
    rw [stamp,(last_union _ h k d u i).2 j]
    apply congrArg (fun v => (g.app _ (v,p.app _ (stamp z h i))).down)
    apply Subtype.ext
    funext q
    exact q.2.after z h k d u i j l x

def traceMap (g : weight F P ⊗ T ⟶ up Y.val) (p : P ⟶ T) :=
  maps F (fixed K Y) P (sample g p)

lemma trace_change (g : weight F P ⊗ T ⟶ up Y.val) (p : P ⟶ T) (r : R ⟶ P) :
    r ≫ traceMap g p = traceMap ((changeWeight F r ▷ T) ≫ g) (r ≫ p) := by
  unfold traceMap
  rw [← maps_change]
  apply congrArg (maps _ _ _)
  apply Bridge.ext
  intro n z a b m s h i j x
  have e : stamp (baseChange r z) h i = r.app _ (stamp z h i) :=
    (NatTrans.naturality_apply r (lastLower (label z) h i).op z.2.2).symm
  dsimp only [Bridge.change,sample]
  rw [e]; rfl

lemma trace_fst (g : weight F P ⟶ up Y.val) (p : P ⟶ T) :
    traceMap (fst _ _ ≫ g) p = classify F P Y g := rfl

def external (H : weight F P ⊗ Δ[1] ⟶ up Y.val) :=
  traceMap ((changeWeight F (fst P Δ[1]) ▷ _) ≫ H) (snd _ _)

lemma external_change (H : weight F P ⊗ Δ[1] ⟶ up Y.val) (r : R ⟶ P) :
    (r ▷ _) ≫ external H = external ((changeWeight F r ▷ _) ≫ H) := by
  unfold external
  rw [trace_change]
  rfl

lemma external_zero (H : weight F P ⊗ Δ[1] ⟶ up Y.val) :
    ι₀ ≫ external H = classify F P Y (ι₀ ≫ H) := by
  unfold external
  rw [trace_change]
  rfl

lemma external_one (H : weight F P ⊗ Δ[1] ⟶ up Y.val) :
    ι₁ ≫ external H = classify F P Y (ι₁ ≫ H) := by
  unfold external
  rw [trace_change]
  rfl

lemma external_const (g : weight F P ⟶ up Y.val) :
    external (fst _ _ ≫ g) = fst _ _ ≫ classify F P Y g := by
  rw [← classify_change]
  rfl

def realize (D : Bridge F (fixed K X) pt) (f : P ⊗ up X.val ⟶ up Y.val) :=
  Coend.eval ((D.change (toUnit _)).post (Y := Y) f)

lemma realize_change (D : Bridge F (fixed K X) pt) (r : R ⟶ P)
    (f : P ⊗ up X.val ⟶ up Y.val) :
    changeWeight F r ≫ realize (Y := Y) D f = realize (Y := Y) D ((r ▷ _) ≫ f) := by
  ext l v
  obtain ⟨n,z,a,b,s,h,i,j,x,rfl⟩ := generated v
  have e : stamp (baseChange r z) h i = r.app _ (stamp z h i) :=
    (NatTrans.naturality_apply r (lastLower (label z) h i).op z.2.2).symm
  change ULift.up (applyAt (X := X) (Y := Y) f (stamp (baseChange r z) h i)
    (D.send (baseChange (toUnit _) z) h i j x)) = _
  rw [e]; rfl

lemma classify_realize (D : Bridge F (fixed K X) pt) (f : P ⟶ lifted X Y) :
    classify F P Y (realize (Y := Y) D (evaluate f)) = f ≫ comparison D Y := by
  change _ = f ≫ maps _ _ _ (postcompose D Y)
  rw [← maps_change]
  change maps _ _ _ (Coend.read _) = _
  apply congrArg (maps _ _ _)
  apply Bridge.ext
  intro n z a b m s h i j x
  have e : stamp (baseChange f z) h i = f.app _ (stamp z h i) :=
    (NatTrans.naturality_apply f (lastLower (label z) h i).op z.2.2).symm
  dsimp only [Bridge.change,postcompose,Bridge.post]
  rw [e]; rfl

/-- The ordinary relative extension problem on the weights. -/
def WeightTest (D : Bridge F (fixed K X) pt) (Y : Space.{u}) : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n+1] : SSet) ⊗ up X.val ⟶ up Y.val)
    (b : weight F Δ[n+1] ⟶ up Y.val),
    realize (Y := Y) D a = changeWeight F ∂Δ[n+1].ι ≫ b →
    ∃ (d : Δ[n+1] ⊗ up X.val ⟶ up Y.val) (H : weight F Δ[n+1] ⊗ Δ[1] ⟶ up Y.val),
      (∂Δ[n+1].ι ▷ _) ≫ d = a ∧ ι₀ ≫ H = realize (Y := Y) D d ∧ ι₁ ≫ H = b ∧
      (changeWeight F ∂Δ[n+1].ι ▷ _) ≫ H = fst _ _ ≫ realize (Y := Y) D a

lemma positive (D : Bridge F (fixed K X) pt) (h : WeightTest D Y) :
    PositiveTest (comparison D Y) := by
  intro n a b e
  obtain ⟨q,rfl⟩ := (classify F _ Y).surjective b
  rw [← classify_realize,← classify_change] at e
  obtain ⟨d,H,r,s,t,w⟩ := h n (evaluate a) q ((classify F _ Y).injective e)
  refine ⟨transpose d, external H,?_,?_,?_,?_⟩
  · apply evaluate_inj
    change (∂Δ[n+1].ι ▷ _) ≫ evaluate (transpose (X := X) (Y := Y) d) = _
    rw [evaluate_transpose,r]
  · rw [external_zero,s,← classify_realize,evaluate_transpose]
  · rw [external_one,t]
  · rw [external_change,w,external_const,classify_realize]

theorem colimitsOfWeights
    (test : ∀ (K : SSet.{u+1}) (h : Small.{u} K.N) (F : K ⟶ Spaces.{u})
      (X : Space.{u}) (i : rawColimit F h ⟶ X.val), anodyneExtensions i →
      ∀ Y : Space.{u}, WeightTest (coconeEquiv F h X i) Y) :
    HasSmallColimits.{u+1,u} Spaces.{u} := by
  intro K h F
  apply colimitReduction F h
  intro X i hi Y
  exact weakOfPositive _ (comparison_surjective F h X Y i hi)
    (positive _ (test K h F X i hi Y))

open MotMappingCore MotMappingExistence

variable {A B C D Z : SSet.{u}}

lemma fillProduct (j : C ⟶ D) [Mono j] (i : A ⟶ B) (hi : anodyneExtensions i)
    [Z.KanComplex] (a : C ⊗ B ⟶ Z) (b : D ⊗ A ⟶ Z)
    (e : C ◁ i ≫ a = (j ▷ A) ≫ b) :
    ∃ d : D ⊗ B ⟶ Z, (j ▷ B) ≫ d = a ∧ D ◁ i ≫ d = b := by
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j i
  obtain ⟨d,w⟩ := extendKan t.ι (anodyneExtensions_pushoutObjObjι t hi)
    (t.isPushout.desc _ _ e.symm)
  refine ⟨d,?_,?_⟩
  · change ((curriedTensor SSet).map j).app B ≫ _ = _
    rw [← t.inr_ι,Category.assoc,w,t.isPushout.inr_desc]
  · change ((curriedTensor SSet).obj D).map i ≫ _ = _
    rw [← t.inl_ι,Category.assoc,w,t.isPushout.inl_desc]

def lowerProd (f : up C ⊗ up A ⟶ up Z) : C ⊗ A ⟶ Z where
  app _ := ↾fun z => (f.app _ (⟨z.1⟩,⟨z.2⟩)).down
  naturality := by
    intro m l g
    ext z
    let x : (up C ⊗ up A).obj m := (⟨z.1⟩,⟨z.2⟩)
    exact congrArg ULift.down (NatTrans.naturality_apply f g x)

def raiseProd (f : C ⊗ A ⟶ Z) : up C ⊗ up A ⟶ up Z where
  app _ := ↾fun z => ⟨f.app _ (z.1.down,z.2.down)⟩
  naturality := by
    intro m l g
    ext z
    let x : (C ⊗ A).obj m := (z.1.down,z.2.down)
    exact congrArg ULift.up (NatTrans.naturality_apply f g x)

abbrev liftS := SSet.uliftFunctor.{u+1,u}

lemma fillLarge (j : R ⟶ P) [Mono j] (e : up C ≅ R) (f : up D ≅ P)
    (i : A ⟶ B) (hi : anodyneExtensions i) [Z.KanComplex]
    (a : R ⊗ up B ⟶ up Z) (b : P ⊗ up A ⟶ up Z)
    (w : R ◁ liftS.map i ≫ a = (j ▷ _) ≫ b) :
    ∃ d : P ⊗ up B ⟶ up Z, (j ▷ _) ≫ d = a ∧ P ◁ liftS.map i ≫ d = b := by
  let k := lowerMap (e.hom ≫ j ≫ f.inv)
  have mk : Mono k := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y h
    have inj := (mono_iff_injective ((e.hom ≫ j ≫ f.inv).app m)).mp
      ((NatTrans.mono_iff_mono_app _).mp inferInstance m)
    have hh : (e.hom ≫ j ≫ f.inv).app m ⟨x⟩ = (e.hom ≫ j ≫ f.inv).app m ⟨y⟩ := ULift.ext h
    exact congrArg ULift.down (inj hh)
  have eq : liftS.map k ≫ f.hom = e.hom ≫ j := by
    change (e.hom ≫ j ≫ f.inv) ≫ f.hom = _
    simp
  let v := (e.hom ▷ up B) ≫ a
  let u := (f.hom ▷ up A) ≫ b
  have ew : up C ◁ liftS.map i ≫ v = (liftS.map k ▷ up A) ≫ u := by
    change (e.hom ▷ up A) ≫ R ◁ liftS.map i ≫ a = (liftS.map k ▷ up A) ≫ (f.hom ▷ up A) ≫ b
    rw [w,← Category.assoc,← comp_whiskerRight,← Category.assoc,← comp_whiskerRight,eq]
  obtain ⟨d,h,l⟩ := fillProduct k i hi (lowerProd v) (lowerProd u)
    (congrArg lowerProd ew)
  refine ⟨(f.inv ▷ _) ≫ raiseProd d,?_,?_⟩
  · apply (cancel_epi (e.hom ▷ up B)).mp
    rw [← Category.assoc,← comp_whiskerRight,← eq,comp_whiskerRight,Category.assoc,
      ← Category.assoc (f.hom ▷ _),← comp_whiskerRight,f.hom_inv_id,id_whiskerRight,
      Category.id_comp]
    exact congrArg raiseProd h
  · apply (cancel_epi (f.hom ▷ up A)).mp
    have h' : (f.hom ▷ up B) ≫ (f.inv ▷ up B) ≫ raiseProd d = raiseProd d := by
      rw [← Category.assoc,← comp_whiskerRight,f.hom_inv_id,id_whiskerRight,Category.id_comp]
    change up D ◁ liftS.map i ≫ (f.hom ▷ up B) ≫ (f.inv ▷ up B) ≫ raiseProd d = _
    rw [h']
    exact congrArg raiseProd l

def rawEval (g : P ⊗ weight F pt ⟶ up Y.val) : weight F P ⟶ up Y.val :=
  Coend.eval (sample (Y := Y)
    ((changeWeight F (toUnit P) ▷ P) ≫ (β_ _ _).hom ≫ g) (𝟙 P))

def RawTest (F : K ⟶ Spaces.{u}) (Y : Space.{u}) : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n+1] : SSet) ⊗ weight F pt ⟶ up Y.val)
    (b : weight F Δ[n+1] ⟶ up Y.val),
    rawEval (Y := Y) a = changeWeight F ∂Δ[n+1].ι ≫ b →
    ∃ (d : Δ[n+1] ⊗ weight F pt ⟶ up Y.val) (H : weight F Δ[n+1] ⊗ Δ[1] ⟶ up Y.val),
      (∂Δ[n+1].ι ▷ _) ≫ d = a ∧ ι₀ ≫ H = rawEval (Y := Y) d ∧ ι₁ ≫ H = b ∧
      (changeWeight F ∂Δ[n+1].ι ▷ _) ≫ H = fst _ _ ≫ rawEval (Y := Y) a

lemma realize_read (i : weight F pt ⟶ up X.val) (g : P ⊗ up X.val ⟶ up Y.val) :
    realize (Y := Y) (Coend.read (X := X) i) g = rawEval (Y := Y) (P ◁ i ≫ g) := by
  ext l v
  obtain ⟨n,z,a,b,s,h,l,r,x,rfl⟩ := generated v
  rfl

lemma removeReplacement (h : Small.{u} K.N) (i : rawColimit F h ⟶ X.val)
    (hi : anodyneExtensions i) (test : RawTest F Y) :
    WeightTest (coconeEquiv F h X i) Y := by
  rw [coconeEquiv_eq]
  intro n a b w
  rw [realize_read] at w
  obtain ⟨d,H,r,s,t,k⟩ := test n _ b w
  let e := shrinkIso (smallWeight F pt h unitSmall)
  let j := (∂Δ[n+1] : (Δ[n+1] : SSet.{u+1}).Subcomplex).ι
  have hs : FunctorToTypes.Small.{u} (Δ[n+1] : SSet.{u+1}) :=
    fun _ => small_of_injective stdSimplex.objEquiv.injective
  have hr : FunctorToTypes.Small.{u} (∂Δ[n+1] : SSet.{u+1}) := by
    intro m
    have := hs m
    exact small_of_injective ((mono_iff_injective (j.app m)).mp inferInstance)
  have : Y.val.KanComplex := Y.property
  have wr : _ ◁ liftS.map i ≫ a = (j ▷ _) ≫ Δ[n+1] ◁ e.hom ≫ d := by
    change _ = (∂Δ[n+1] : SSet) ◁ e.hom ≫ (j ▷ _) ≫ d
    rw [show (j ▷ _) ≫ d = _ from r]
    change _ = (∂Δ[n+1] : SSet) ◁ e.hom ≫
      (∂Δ[n+1] : SSet) ◁ (e.inv ≫ liftS.map i) ≫ a
    rw [← Category.assoc,← MonoidalCategory.whiskerLeft_comp,e.hom_inv_id_assoc]; rfl
  obtain ⟨g,hg,gg⟩ := fillLarge j (shrinkIso hr) (shrinkIso hs) i hi a _ wr
  refine ⟨g,H,hg,?_,t,?_⟩
  · rw [realize_read,s]
    have eq : Δ[n+1] ◁ (e.inv ≫ liftS.map i) ≫ g = d := by
      erw [MonoidalCategory.whiskerLeft_comp,Category.assoc,gg,← Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp,e.inv_hom_id,whiskerLeft_id,Category.id_comp]
    rw [show (shrinkIso (smallWeight F pt h unitSmall)).inv = e.inv from rfl]
    exact congrArg (rawEval (Y := Y)) eq.symm
  · rw [realize_read]; exact k

theorem colimitsOfRaw
    (test : ∀ (K : SSet.{u+1}), Small.{u} K.N → ∀ (F : K ⟶ Spaces.{u})
      (Y : Space.{u}), RawTest F Y) :
    GeoVolumeTwo.Mot.MappingColimits.Expected.colimits.{u} :=
  colimitsOfWeights fun K h F _ i hi Y => removeReplacement h i hi (test K h F Y)

open MorphismProperty

lemma anodyneMono : anodyneExtensions.{u} ≤ monomorphisms SSet := by
  rw [anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape]
  refine le_trans (retracts_monotone ?_) (retracts_le _)
  refine le_trans (transfiniteCompositionsOfShape_monotone ℕ ?_) (transfiniteCompositionsOfShape_le _ ℕ)
  refine le_trans (pushouts_monotone ?_) pushouts_le
  refine le_trans (coproducts_monotone ?_) (coproducts_le _)
  intro _ _ _ h
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
  obtain ⟨n,⟨i⟩⟩ := h
  exact monomorphisms.infer_property _

lemma embedSmall (hp : FunctorToTypes.Small.{u} P) :
    ∃ (Z : Space.{u}) (i : P ⟶ up Z.val), Mono i := by
  obtain ⟨L,η,h⟩ := MotKan.replacement.{u}
  let e := shrinkIso hp
  let C := FunctorToTypes.shrink.{u} P
  have inj : Mono (η.app C) := anodyneMono _ (h C).1
  refine ⟨⟨_,(h C).2.1⟩,e.inv ≫ liftS.map (η.app C),?_⟩
  suffices Mono (liftS.map (η.app C)) by infer_instance
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro x y hxy
  apply ULift.ext
  exact (mono_iff_injective ((η.app C).app m)).mp inferInstance (congrArg ULift.down hxy)

def Stamped (π : weight F P ⟶ P) : Prop :=
  ∀ {n} (z : At K P n) {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s)
    (i : time z a = 0) (j : time z b = 1) x,
    π.app _ (gen (F := F) z h i j x) = stamp z h i

lemma stampExists (F : K ⟶ Spaces.{u}) (hp : FunctorToTypes.Small.{u} P) :
    ∃ π : weight F P ⟶ P, Stamped π := by
  obtain ⟨Z,i,hi⟩ := embedSmall hp
  let g := Coend.eval (sample (F := F) (Y := Z) (snd _ _ ≫ i) (𝟙 P))
  have ex (m) (v : (weight F P).obj m) : ∃ x, i.app m x = g.app m v := by
    obtain ⟨n,z,a,b,s,h,l,r,x,rfl⟩ := generated v
    exact ⟨stamp z h l,rfl⟩
  choose p he using ex
  have inj (m) := (mono_iff_injective (i.app m)).mp inferInstance
  refine ⟨{ app m := ↾p m
            naturality := ?_ },?_⟩
  · intro m l f
    ext v
    apply inj l
    change i.app _ (p _ _) = i.app _ (P.map f (p _ _))
    rw [he,NatTrans.naturality_apply,he]
    exact NatTrans.naturality_apply g f v
  · intro n z a b m s h l r x
    apply inj _
    exact he _ _

def project (F : K ⟶ Spaces.{u}) (hp : FunctorToTypes.Small.{u} P) :
    weight F P ⟶ P ⊗ weight F pt :=
  lift (stampExists F hp).choose (changeWeight F (toUnit _))

lemma project_natural (F : K ⟶ Spaces.{u}) (hr : FunctorToTypes.Small.{u} R)
    (hp : FunctorToTypes.Small.{u} P) (r : R ⟶ P) :
    changeWeight F r ≫ project F hp = project F hr ≫ (r ▷ _) := by
  apply CartesianMonoidalCategory.hom_ext
  · ext m v
    obtain ⟨n,z,a,b,s,h,i,j,x,rfl⟩ := generated v
    exact ((stampExists F hp).choose_spec (baseChange r z) h i j x).trans
      (((NatTrans.naturality_apply r (lastLower (label z) h i).op z.2.2).symm).trans
        (congrArg (r.app _) ((stampExists F hr).choose_spec z h i j x).symm))
  · rfl

lemma project_eval (hp : FunctorToTypes.Small.{u} P) (g : P ⊗ weight F pt ⟶ up Y.val) :
    project F hp ≫ g = rawEval (Y := Y) g := by
  ext m v
  obtain ⟨n,z,a,b,s,h,i,j,x,rfl⟩ := generated v
  exact congrArg (fun t => g.app _ (t,(changeWeight F (toUnit P)).app _
    (gen (F := F) z h i j x))) ((stampExists F hp).choose_spec z h i j x)

open CategoryTheory.Limits
namespace Cyl
variable {U V W : SSet.{u}} {q : U ⟶ V} {b : V ⟶ W} {c : U ⊗ Δ[1] ⟶ W}

lemma freeMono (po : IsPushout q ι₀ b c) : Mono (ι₁ ≫ c) := by
  classical
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  have sq : IsPushout (q.app m) (ι₀.app m) (b.app m) (c.app m) :=
    po.map ((evaluation _ (Type u)).obj m)
  let a : V.obj m ⟶ Option (U.obj m) := ↾fun _ => none
  let d : (U ⊗ Δ[1]).obj m ⟶ Option (U.obj m) :=
    ↾fun z => if z.2 = stdSimplex.const 1 1 m then some z.1 else none
  have e : q.app m ≫ a = ι₀.app m ≫ d := by
    apply ConcreteCategory.hom_ext; intro x
    change none = if stdSimplex.const 1 0 m = stdSimplex.const 1 1 m then some x else none
    rw [ite_eq_right]
    intro h
    exact zero_ne_one (congrArg (fun v => stdSimplex.asOrderHom v 0) h)
  let r := sq.desc a d e
  have eq (x : U.obj m) : r ((ι₁ ≫ c).app m x) = some x := by
    change (c.app m ≫ r) (ι₁.app m x) = _
    rw [show c.app m ≫ r = d from sq.inr_desc _ _ _]
    exact ite_eq_left rfl
  intro x y h
  exact Option.some.inj ((eq x).symm.trans ((congrArg (fun z => r z) h).trans (eq y)))

def flat (po : IsPushout q ι₀ b c) : W ⟶ V :=
  po.desc (𝟙 _) (fst _ _ ≫ q) (by rw [Category.comp_id,ι₀_fst_assoc])

lemma freeAnodyne {L : SSet.{u}} (po : IsPushout q ι₀ b c) (v : L ⟶ U)
    (hv : anodyneExtensions v) (hq : anodyneExtensions (v ≫ q)) :
    anodyneExtensions (ι₁ ≫ c) := by
  have := freeMono po
  have hb : anodyneExtensions b :=
    anodyneExtensions.of_isPushout po (endpoint_anodyne U 0)
  let t : W ⟶ Δ[1] := po.desc (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (snd _ _) (by rw [comp_const]; rfl)
  let l := (v ▷ Δ[1]) ≫ c
  have h : Mono (v ≫ q) := anodyneMono _ hq
  have ml : Mono l := by
    constructor
    intro A x y e
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono (v ≫ q)).mp
      have w : l ≫ flat po = fst _ _ ≫ v ≫ q := by
        unfold l flat
        rw [Category.assoc,po.inr_desc]; rfl
      rw [Category.assoc,Category.assoc,← w,← Category.assoc,e,Category.assoc]
    · have w : l ≫ t = snd _ _ := by
        unfold l t
        rw [Category.assoc,po.inr_desc]; rfl
      rw [← w,← Category.assoc,e,Category.assoc]
  have hl : anodyneExtensions l := by
    apply cancel_anodyne _ _ (endpoint_anodyne L 0)
    change anodyneExtensions (ι₀ ≫ (v ▷ _) ≫ c)
    rw [ι₀_comp_assoc,← po.w,← Category.assoc]
    exact anodyneExtensions.comp_mem _ _ hq hb
  apply cancel_anodyne v _ hv
  rw [← ι₁_comp_assoc]
  exact anodyneExtensions.comp_mem _ _ (endpoint_anodyne L 1) hl

variable (act : (n ⟶ n) → (W ⟶ W))

def face (s : Set (Index n)) : W.Subcomplex where
  obj m := {z | ∀ f g : n ⟶ n, (∀ i ∈ s, f.toOrderHom i = g.toOrderHom i) →
    (act f).app m z = (act g).app m z}
  map f z hz a b h := by rw [NatTrans.naturality_apply,NatTrans.naturality_apply,hz a b h]

lemma face_inter (s t : Set (Index n)) :
    face act (s ∩ t) = face act s ⊓ face act t := by
  ext m z
  constructor
  · intro h
    exact ⟨fun f g e => h f g (fun i hi => e i hi.1),
      fun f g e => h f g (fun i hi => e i hi.2)⟩
  rintro ⟨hs,ht⟩ f g e
  let r := SimplexCategory.Hom.mk (f.toOrderHom ⊔ g.toOrderHom)
  have aux (p : n ⟶ n) (le : p.toOrderHom ≤ r.toOrderHom)
      (eq : ∀ i ∈ s ∩ t, p.toOrderHom i = r.toOrderHom i) :
      (act p).app m z = (act r).app m z := by
    let a (k : ℕ) : n ⟶ n := SimplexCategory.Hom.mk
      ⟨fun i => if i.val < k then p.toOrderHom i else r.toOrderHom i,by
        intro i j ij
        dsimp only
        split_ifs with hi hj
        · exact p.toOrderHom.monotone ij
        · exact (le i).trans (r.toOrderHom.monotone ij)
        · omega
        · exact r.toOrderHom.monotone ij⟩
    have step (k : ℕ) : (act (a k)).app m z = (act r).app m z := by
      induction k with
      | zero =>
        have h : a 0 = r := by ext i : 3; change (if i.val < 0 then p.toOrderHom i else r.toOrderHom i) = _; simp
        rw [h]
      | succ k ih =>
        rw [← ih]
        have diff (i : Index n) (h : i.val = k → i ∈ s ∩ t) :
            (a (k+1)).toOrderHom i = (a k).toOrderHom i := by
          change (if i.val < k+1 then p.toOrderHom i else r.toOrderHom i) = (if i.val < k then p.toOrderHom i else r.toOrderHom i)
          split_ifs <;> first | rfl | exact eq i (h (by omega)) | omega
        by_cases y : ∃ i ∈ s, i.val = k
        · obtain ⟨i,hi,ki⟩ := y
          apply ht
          intro j hj
          exact diff j (fun hjk => ⟨(Fin.ext (ki.trans hjk.symm) : i = j) ▸ hi,hj⟩)
        · exact hs _ _ fun i hi => diff i (fun h => False.elim (y ⟨i,hi,h⟩))
    have h : a (n.len+1) = p := by
      ext i : 3
      change (if i.val < n.len+1 then p.toOrderHom i else r.toOrderHom i) = _
      exact ite_eq_left i.isLt
    rw [← h]
    exact step _
  exact (aux f le_sup_left (fun i hi => (sup_eq_left.mpr (e i hi).ge).symm)).trans
    (aux g le_sup_right (fun i hi => (sup_eq_right.mpr (e i hi).le).symm)).symm

lemma retract_covered (T P : W.Subcomplex) (h : anodyneExtensions T.ι)
    (r : W ⟶ W) (im : ∀ m z, r.app m z ∈ P.obj m)
    (fix : ∀ m z, z ∈ P.obj m → r.app m z = z)
    (pres : ∀ m z, z ∈ T.obj m → r.app m z ∈ T.obj m) : Faces.Covered T P := by
  let a : W ⟶ (P : SSet) :=
    { app m := ↾fun z => ⟨r.app m z,im m z⟩
      naturality := by
        intro l m f
        ext z
        apply Subtype.ext
        exact NatTrans.naturality_apply r f z }
  let b : (T : SSet) ⟶ ((T ⊓ P : W.Subcomplex) : SSet) :=
    { app m := ↾fun z => ⟨r.app m z.val,pres m _ z.property,im m z.val⟩
      naturality := by
        intro l m f
        ext z
        apply Subtype.ext
        exact NatTrans.naturality_apply r f z.val }
  let i := Subcomplex.homOfLE (inf_le_left : T ⊓ P ≤ T)
  have ib : i ≫ b = 𝟙 _ := by ext m z; exact Subtype.ext (fix m _ z.property.2)
  have pa : P.ι ≫ a = 𝟙 _ := by ext m z; exact Subtype.ext (fix m _ z.property)
  refine ⟨inf_le_right,?_⟩
  intro E S p hp
  have := h p hp
  constructor
  intro x y e
  have sq : CommSq (b ≫ x) T.ι p (a ≫ y) := ⟨by rw [Category.assoc,e.w]; rfl⟩
  refine ⟨⟨P.ι ≫ sq.lift,?_,by rw [Category.assoc,sq.fac_right,← Category.assoc,pa,Category.id_comp]⟩⟩
  change (i ≫ T.ι) ≫ sq.lift = _
  rw [Category.assoc,sq.fac_left,← Category.assoc,ib,Category.id_comp]

variable {d : ℕ}

def sides (a : (⦋d⦌ ⟶ ⦋d⦌) → (W ⟶ W)) : W.Subcomplex := by
  classical
  exact (Finset.univ.filter (fun s : Set (Index ⦋d⦌) => s ≠ Set.univ)).sup (face a)

lemma memSides {a : (⦋d⦌ ⟶ ⦋d⦌) → (W ⟶ W)} {m} {z : W.obj m} :
    z ∈ (sides a).obj m ↔ ∃ s ≠ Set.univ, z ∈ (face a s).obj m := by
  classical
  let S : W.Subcomplex :=
    { obj m := {z | ∃ s ≠ Set.univ, z ∈ (face a s).obj m}
      map f z h := by
        obtain ⟨s,e,h⟩ := h
        exact ⟨s,e,(face a s).map f h⟩ }
  have le : sides a ≤ S :=
    Finset.sup_le fun s hs m z h => ⟨s,(Finset.mem_filter.mp hs).2,h⟩
  refine ⟨fun h => le _ h,?_⟩
  rintro ⟨s,e,h⟩
  exact (Finset.le_sup (f := face a) (Finset.mem_filter.mpr ⟨Finset.mem_univ s,e⟩)
    : face a s ≤ sides a) _ h

lemma sides_anodyne (a : (⦋d+1⦌ ⟶ ⦋d+1⦌) → (W ⟶ W)) (T : W.Subcomplex)
    (p : W ⟶ Δ[d+1]) (ha : a (𝟙 _) = 𝟙 _)
    (hc : ∀ f g, a (f ≫ g) = a f ≫ a g)
    (hp : ∀ f, a f ≫ p = p ≫ stdSimplex.map f)
    (ht : ∀ f m z, z ∈ T.obj m → (a f).app m z ∈ T.obj m)
    (h : anodyneExtensions T.ι) : anodyneExtensions (T ⊔ sides a).ι := by
  classical
  apply Faces.relative T _ (face_inter a) _ _ h
  intro s _ t _
  by_cases ne : t.Nonempty
  · obtain ⟨r,fix,im⟩ := Resolution.Cylinder.retract_set t ne
    apply retract_covered T _ h (a r) _ _ (ht r)
    · intro m z f g e
      have w : r ≫ f = r ≫ g := by ext i : 3; exact e _ (im ⟨i,rfl⟩)
      rw [← NatTrans.comp_app_apply,← NatTrans.comp_app_apply,← hc,← hc,w]
    · intro m z hz
      exact (hz r (𝟙 _) fix).trans (by rw [ha]; rfl)
  · have emp : face a t = ⊥ := by
      apply le_bot_iff.mp
      intro m z hz
      let f (i : Fin (d+2)) := SimplexCategory.const ⦋d+1⦌ ⦋d+1⦌ i
      have e := hz (f 0) (f 1) (fun i hi => False.elim (ne ⟨i,hi⟩))
      have w := congrArg (fun x => p.app m x) e
      rw [← NatTrans.comp_app_apply,← NatTrans.comp_app_apply,hp,hp] at w
      exact False.elim (zero_ne_one (congrArg (fun x => stdSimplex.asOrderHom x 0) w))
    rw [emp]
    simp only [Faces.Covered,inf_bot_eq]
    exact ⟨le_rfl,anodyneExtensions.of_isIso (𝟙 _)⟩

variable (po : IsPushout q ι₀ b c)
  (α : (n ⟶ n) → (U ⟶ U)) (γ : (n ⟶ n) → (V ⟶ V))
  (eq : ∀ f, α f ≫ q = q ≫ γ f)

def induced (f : n ⟶ n) : W ⟶ W :=
  po.desc (γ f ≫ b) ((α f ▷ _) ≫ c) (by
    rw [← Category.assoc,← eq f,Category.assoc,po.w,ι₀_comp_assoc])

lemma base_act (f : n ⟶ n) : b ≫ induced po α γ eq f = γ f ≫ b :=
  po.inl_desc _ _ _

lemma wall_act (f : n ⟶ n) : c ≫ induced po α γ eq f = (α f ▷ _) ≫ c :=
  po.inr_desc _ _ _

lemma top_act (f : n ⟶ n) : (ι₁ ≫ c) ≫ induced po α γ eq f = α f ≫ ι₁ ≫ c := by
  rw [Category.assoc,wall_act,ι₁_comp_assoc]

lemma flat_act (f : n ⟶ n) : induced po α γ eq f ≫ flat po = flat po ≫ γ f := by
  apply po.hom_ext
  · rw [← Category.assoc,base_act,Category.assoc]
    unfold flat
    simp only [po.inl_desc,← Category.assoc,Category.id_comp,Category.comp_id]
  · rw [← Category.assoc,wall_act,Category.assoc,← Category.assoc c]
    unfold flat
    rw [po.inr_desc,Category.assoc,← eq f]; rfl

lemma induced_id (h : α (𝟙 _) = 𝟙 _) (k : γ (𝟙 _) = 𝟙 _) :
    induced po α γ eq (𝟙 _) = 𝟙 _ := by
  apply po.hom_ext
  · rw [base_act,k,Category.id_comp,Category.comp_id]
  · rw [wall_act,h,id_whiskerRight,Category.id_comp,Category.comp_id]

lemma induced_comp (h : ∀ f g, α (f ≫ g) = α f ≫ α g)
    (k : ∀ f g, γ (f ≫ g) = γ f ≫ γ g) (f g : n ⟶ n) :
    induced po α γ eq (f ≫ g) = induced po α γ eq f ≫ induced po α γ eq g := by
  apply po.hom_ext
  · rw [base_act,← Category.assoc,base_act,Category.assoc,base_act,k,Category.assoc]
  · rw [wall_act,← Category.assoc,wall_act,Category.assoc,wall_act,h,comp_whiskerRight,
      Category.assoc]

lemma sides_map {M N : SSet.{u}} (a : (⦋d⦌ ⟶ ⦋d⦌) → (M ⟶ M))
    (g : (⦋d⦌ ⟶ ⦋d⦌) → (N ⟶ N)) (p : M ⟶ N) (w : ∀ f, a f ≫ p = p ≫ g f)
    {m} {z : M.obj m} (h : z ∈ (sides a).obj m) : p.app m z ∈ (sides g).obj m := by
  obtain ⟨s,e,h⟩ := memSides.mp h
  apply memSides.mpr
  refine ⟨s,e,?_⟩
  intro f k hk
  rw [← NatTrans.comp_app_apply,← NatTrans.comp_app_apply,← w,← w,
    NatTrans.comp_app_apply,NatTrans.comp_app_apply,h f k hk]

end Cyl

namespace Param
open Cyl
variable {d : ℕ}

abbrev Disc (d : ℕ) := (Δ[d] : SSet.{u+1})
abbrev Rim (d : ℕ) := (∂Δ[d] : SSet.{u+1})
abbrev E (d : ℕ) := ⦋d⦌ ⟶ ⦋d⦌
abbrev simplexAct (f : E d) : Disc.{u} d ⟶ Disc d := stdSimplex.map f
abbrev wt (F : K ⟶ Spaces.{u}) (f : E d) := changeWeight F (simplexAct f)
abbrev prod (F : K ⟶ Spaces.{u}) (f : E d) := simplexAct f ▷ weight F pt

lemma smallD (d : ℕ) : FunctorToTypes.Small.{u} (Disc.{u} d) :=
  fun _ => small_of_injective stdSimplex.objEquiv.injective

lemma smallB (d : ℕ) : FunctorToTypes.Small.{u} (Rim.{u} d) := by
  intro m
  have := smallD.{u} d m
  exact small_of_injective ((mono_iff_injective (∂Δ[d].ι.app m)).mp inferInstance)

lemma boundary_side {m} (z : (Rim.{u} d).obj m) :
    ∃ s ≠ Set.univ, ∀ f g : E d, (∀ i ∈ s, f.toOrderHom i = g.toOrderHom i) →
      (simplexAct f).app m z.val = (simplexAct g).app m z.val := by
  obtain ⟨i,hi⟩ := (mem_boundary_iff_notMem_range _).mp z.property
  refine ⟨Set.range (stdSimplex.objEquiv z.val).toOrderHom,fun h => hi
    (show i ∈ Set.range (stdSimplex.objEquiv z.val).toOrderHom from h.symm ▸ Set.mem_univ i),?_⟩
  intro f g e
  apply stdSimplex.objEquiv.injective
  ext j : 3
  exact e _ ⟨j,rfl⟩

lemma weight_side (F : K ⟶ Spaces.{u}) {m} (v : (weight F (Rim d)).obj m) :
    (changeWeight F ∂Δ[d].ι).app m v ∈ (sides (wt F)).obj m := by
  obtain ⟨n,z,a,b,s,h,i,j,x,rfl⟩ := generated v
  obtain ⟨S,e,w⟩ := boundary_side z.2.2
  apply memSides.mpr
  refine ⟨S,e,?_⟩
  intro f g p
  exact congrArg (fun y => gen (F := F) (P := Disc d) (n := n)
    (z.1,z.2.1,y) h i j x) (w f g p)

lemma factor_side {U : SSet.{u+1}} (a : E (d+1) → (U ⟶ U)) (π : U ⟶ Disc (d+1))
    (id : a (𝟙 _) = 𝟙 _) (eq : ∀ f, a f ≫ π = π ≫ simplexAct f)
    {m} {z : U.obj m} (h : z ∈ (sides a).obj m) :
    ∃ r : Disc (d+1) ⟶ Rim (d+1), ∃ f : E (d+1),
      r ≫ ∂Δ[d+1].ι = simplexAct f ∧ (a f).app m z = z := by
  obtain ⟨s,e,hs⟩ := memSides.mp h
  have ne : s.Nonempty := by
    by_contra hn
    let f (i : Fin (d+2)) := SimplexCategory.const ⦋d+1⦌ ⦋d+1⦌ i
    have h := hs (f 0) (f 1) (fun i hi => False.elim (hn ⟨i,hi⟩))
    have w := congrArg (fun x => π.app m x) h
    rw [← NatTrans.comp_app_apply,← NatTrans.comp_app_apply,eq,eq] at w
    exact zero_ne_one (congrArg (fun x => stdSimplex.asOrderHom x 0) w)
  obtain ⟨f,fix,im⟩ := Resolution.Cylinder.retract_set s ne
  have mem (m) (x : (Disc (d+1)).obj m) :
      (simplexAct f).app m x ∈ ∂Δ[d+1].obj m := by
    apply (mem_boundary_iff_notMem_range _).mpr
    by_contra! h
    apply e
    apply Set.eq_univ_of_forall
    intro i
    obtain ⟨j,rfl⟩ := h i
    exact im ⟨(stdSimplex.objEquiv x).toOrderHom j,rfl⟩
  refine ⟨{app m := ↾fun x => ⟨_,mem m x⟩
           naturality := ?_},f,rfl,(hs f (𝟙 _) fix).trans (by rw [id];rfl)⟩
  intro m n g
  ext x
  apply Subtype.ext
  exact NatTrans.naturality_apply (simplexAct f) g x

lemma glue {U V W : SSet.{u}} [V.KanComplex] (i : U ⟶ W) [Mono i]
    (S : W.Subcomplex) (h : anodyneExtensions (Subcomplex.range i ⊔ S).ι)
    (x : U ⟶ V) (y : (S : SSet) ⟶ V)
    (e : ∀ m z (hz : i.app m z ∈ S.obj m), x.app m z = y.app m ⟨_,hz⟩) :
    ∃ L : W ⟶ V, i ≫ L = x ∧ S.ι ≫ L = y := by
  let T := Subcomplex.range i
  let j := asIso (Subcomplex.toRange i)
  have sq : Subcomplex.BicartSq (T ⊓ S) T S (T ⊔ S) := ⟨rfl,rfl⟩
  let po := Subcomplex.BicartSq.isPushout sq
  have w : Subcomplex.homOfLE sq.le₁₂ ≫ j.inv ≫ x =
      Subcomplex.homOfLE sq.le₁₃ ≫ y := by
    ext m z
    obtain ⟨u,hu⟩ := z.property.1
    have hz : i.app m u ∈ S.obj m := hu.symm ▸ z.property.2
    have eq : (Subcomplex.homOfLE sq.le₁₂).app _ z = j.hom.app m u := Subtype.ext hu.symm
    have eq' : (Subcomplex.homOfLE sq.le₁₃).app _ z =
        (⟨_,hz⟩ : (S : SSet).obj m) := Subtype.ext hu.symm
    change x.app _ (j.inv.app m ((Subcomplex.homOfLE sq.le₁₂).app _ z)) =
      y.app _ ((Subcomplex.homOfLE sq.le₁₃).app _ z)
    rw [eq,eq',← NatTrans.comp_app_apply,← NatTrans.comp_app_apply,j.hom_inv_id_assoc]
    exact e _ _ _
  obtain ⟨L,r⟩ := extendKan _ h (po.desc _ _ w)
  refine ⟨L,?_,?_⟩
  · change j.hom ≫ Subcomplex.homOfLE sq.le₂₄ ≫ (T ⊔ S).ι ≫ L = _
    erw [r,po.inl_desc,j.hom_inv_id_assoc]
  · change (Subcomplex.homOfLE sq.le₃₄ ≫ (T ⊔ S).ι) ≫ L = _
    erw [Category.assoc,r,po.inr_desc]

variable {W : SSet.{u+1}}
  {b : Disc (d+1) ⊗ weight F pt ⟶ W} {c : weight F (Disc (d+1)) ⊗ Δ[1] ⟶ W}
  (po : IsPushout (project F (smallD (d+1))) ι₀ b c)

abbrev act := induced po (wt F) (prod F) (fun f => project_natural F (smallD _) (smallD _) (simplexAct f))

lemma act_id : act po (𝟙 _) = 𝟙 _ := by
  apply induced_id
  · unfold wt simplexAct; rw [CategoryTheory.Functor.map_id]; rfl
  · unfold prod simplexAct; rw [CategoryTheory.Functor.map_id,id_whiskerRight]

lemma act_comp (f g : E (d+1)) : act po (f ≫ g) = act po f ≫ act po g := by
  apply induced_comp
  · intro f g
    unfold wt simplexAct
    rw [Functor.map_comp]; rfl
  · intro f g
    unfold prod simplexAct
    rw [Functor.map_comp,comp_whiskerRight]

lemma act_proj (f : E (d+1)) :
    act po f ≫ flat po ≫ fst _ _ = (flat po ≫ fst _ _) ≫ simplexAct f := by
  unfold act
  rw [← Category.assoc,flat_act,Category.assoc,Category.assoc]
  rfl

lemma relative (h : anodyneExtensions (ι₁ ≫ c)) :
    anodyneExtensions (Subcomplex.range (ι₁ ≫ c) ⊔ sides (act po)).ι := by
  apply sides_anodyne _ _ (flat po ≫ fst _ _) (act_id po) (act_comp po) (act_proj po)
  · rintro f m z ⟨x,rfl⟩
    refine ⟨(wt F f).app m x,?_⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (top_act po (wt F) (prod F) (fun f => project_natural F (smallD _) (smallD _) (simplexAct f)) f).symm m) x
  · exact cancel_anodyne (Subcomplex.toRange (ι₁ ≫ c)) _
      (by have := freeMono po; exact anodyneExtensions.of_isIso _) h

def sideFlat : (sides (act po) : SSet) ⟶ Rim (d+1) ⊗ weight F pt where
  app m := ↾fun z => (⟨((flat po).app m z.val).1,by
    obtain ⟨r,f,e,h⟩ := factor_side _ _ (act_id po) (act_proj po) z.property
    let x := ((flat po).app m z.val).1
    have hx : (∂Δ[d+1].ι).app m (r.app m x) = x := by
      rw [← NatTrans.comp_app_apply,e]
      change ((flat po ≫ fst _ _) ≫ simplexAct f).app m z.val = _
      rw [← act_proj,NatTrans.comp_app_apply,h];rfl
    exact Eq.mp (congrArg (fun y => y ∈ ∂Δ[d+1].obj m) hx) (r.app m x).property⟩,((flat po).app m z.val).2)
  naturality := by
    intro m l f
    ext z
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (NatTrans.naturality_apply (flat po) f z.val)
    · have e := congrArg Prod.snd (NatTrans.naturality_apply (flat po) f z.val)
      exact e

def sideBase : Rim (d+1) ⊗ weight F pt ⟶ (sides (act po) : SSet) where
  app m := ↾fun z => ⟨b.app _ (z.1.val,z.2),by
    apply sides_map (prod F) _ b (fun f => (base_act po _ _ _ f).symm)
    obtain ⟨s,e,h⟩ := boundary_side z.1
    apply memSides.mpr
    exact ⟨s,e,fun f g w => Prod.ext (h f g w) rfl⟩⟩
  naturality := by
    intro m l f
    ext z
    apply Subtype.ext
    exact NatTrans.naturality_apply b f ((∂Δ[d+1].ι ▷ weight F pt).app _ z)

def sideWall : weight F (Rim (d+1)) ⊗ Δ[1] ⟶ (sides (act po) : SSet) where
  app m := ↾fun z => ⟨c.app _ ((changeWeight F ∂Δ[d+1].ι).app m z.1,z.2),by
    apply sides_map (fun f => wt F f ▷ Δ[1]) _ c (fun f => (wall_act po _ _ _ f).symm)
    obtain ⟨s,e,h⟩ := memSides.mp (weight_side F z.1)
    apply memSides.mpr
    exact ⟨s,e,fun f g w => Prod.ext (h f g w) rfl⟩⟩
  naturality := by
    intro m l f
    ext z
    apply Subtype.ext
    exact NatTrans.naturality_apply c f ((changeWeight F ∂Δ[d+1].ι ▷ Δ[1]).app _ z)

lemma monoBoundary (F : K ⟶ Spaces.{u}) (d : ℕ) : Mono (∂Δ[d].ι ▷ weight F pt) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro x y e
  have h := congrArg Prod.snd e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) h

lemma side_base_flat : sideBase po ≫ sideFlat po = 𝟙 _ := by
  have := monoBoundary F (d+1)
  apply (cancel_mono (∂Δ[d+1].ι ▷ weight F pt)).mp
  change (∂Δ[d+1].ι ▷ _) ≫ b ≫ flat po = _
  unfold flat
  rw [po.inl_desc,Category.comp_id,Category.id_comp]

lemma side_wall_flat :
    sideWall po ≫ sideFlat po = fst _ _ ≫ project F (smallB (d+1)) := by
  have := monoBoundary F (d+1)
  apply (cancel_mono (∂Δ[d+1].ι ▷ weight F pt)).mp
  change (changeWeight F ∂Δ[d+1].ι ▷ _) ≫ c ≫ flat po = _
  unfold flat
  rw [po.inr_desc,Category.assoc,← project_natural F (smallB _) (smallD _)];rfl

lemma top_side {m} {x : (weight F (Disc (d+1))).obj m}
    (hx : (ι₁ ≫ c).app m x ∈ (sides (act po)).obj m) :
    ∃ v, (changeWeight F ∂Δ[d+1].ι).app m v = x := by
  obtain ⟨r,f,e,w⟩ := factor_side _ _ (act_id po) (act_proj po) hx
  refine ⟨(changeWeight F r).app _ x,?_⟩
  rw [← NatTrans.comp_app_apply,← changeWeight_comp,e]
  have := freeMono po
  apply (mono_iff_injective ((ι₁ ≫ c).app m)).mp inferInstance
  rw [← NatTrans.comp_app_apply]
  change (wt F f ≫ ι₁ ≫ c).app m x = _
  rw [← top_act po (wt F) (prod F) (fun f => project_natural F (smallD _) (smallD _) (simplexAct f))]
  exact w

lemma extend (h : anodyneExtensions (ι₁ ≫ c))
    (a : Rim (d+1) ⊗ weight F pt ⟶ up Y.val) (u : weight F (Disc (d+1)) ⟶ up Y.val)
    (w : project F (smallB _) ≫ a = changeWeight F ∂Δ[d+1].ι ≫ u) :
    ∃ L : W ⟶ up Y.val, (ι₁ ≫ c) ≫ L = u ∧
      (sides (act po)).ι ≫ L = sideFlat po ≫ a := by
  have := freeMono po
  have : Y.val.KanComplex := Y.property
  have := liftKan Y.val
  apply glue _ _ (relative po h)
  intro m z hz
  obtain ⟨x,rfl⟩ := top_side po hz
  have e : (ι₁ ≫ sideWall po ≫ sideFlat po ≫ a) = changeWeight F ∂Δ[d+1].ι ≫ u := by
    rw [← Category.assoc (sideWall po),side_wall_flat,Category.assoc,ι₁_fst_assoc,w]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e.symm m) x

def zero (d : ℕ) : pt ⟶ Disc.{u} d := SSet.const (stdSimplex.obj₀Equiv.symm 0)

lemma zero_anodyne (d : ℕ) : anodyneExtensions (zero.{u} d) := by
  let j := stdSimplex.isTerminalObj₀.from pt
  have : IsIso j := by
    refine ⟨toUnit _,SemiCartesianMonoidalCategory.toUnit_unique _ _,
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  unfold zero
  rw [← comp_const j]
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) (Contraction.simplex d)

lemma zero_project (F : K ⟶ Spaces.{u}) (d : ℕ) :
    anodyneExtensions (changeWeight F (zero d) ≫ project F (smallD d)) := by
  rw [project_natural F unitSmall (smallD _) (zero d)]
  have e : project F unitSmall = (λ_ (weight F pt)).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · exact SemiCartesianMonoidalCategory.toUnit_unique _ _
    · rfl
  rw [e]
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
    ((zero_anodyne d).whiskerRight _)

lemma raw (h : ∀ d : ℕ, anodyneExtensions (changeWeight F (zero (d+1)))) :
    RawTest F Y := by
  intro n a u w
  let q := project F (smallD (n+1))
  let po := IsPushout.of_hasPushout q ι₀
  rw [← project_eval (smallB _)] at w
  obtain ⟨L,e,k⟩ := extend (Y := Y) po
    (freeAnodyne po _ (h n) (zero_project F _)) a u w
  refine ⟨pushout.inl q ι₀ ≫ L,pushout.inr q ι₀ ≫ L,?_,?_,?_,?_⟩
  · change sideBase po ≫ (sides (act po)).ι ≫ L = _
    rw [k,← Category.assoc,side_base_flat,Category.id_comp]
  · rw [← project_eval (smallD _),← Category.assoc,← po.w,Category.assoc]
  · rw [← Category.assoc]; exact e
  · change sideWall po ≫ (sides (act po)).ι ≫ L = _
    rw [k,← Category.assoc,side_wall_flat,Category.assoc,project_eval]

end Param

theorem colimitsOfVertex
    (h : ∀ (K : SSet.{u+1}), Small.{u} K.N → ∀ (F : K ⟶ Spaces.{u}) (d : ℕ),
      anodyneExtensions (changeWeight F (Param.zero (d+1)))) :
    GeoVolumeTwo.Mot.MappingColimits.Expected.colimits.{u} :=
  colimitsOfRaw fun K s F _ => Param.raw (h K s F)

/-- A contraction in the parameter lifts relatively if the inclusion of
its initial end induces an anodyne map on the weights. The side over
the chosen vertex is a retract preserving that end. -/
lemma relativeContraction {L M N : SSet.{u}} (v : L ⟶ M) (r : M ⟶ L)
    (i j : M ⟶ N) (p q : N ⟶ M) (s : N ⟶ N)
    (vr : v ≫ r = 𝟙 L) (ip : i ≫ p = 𝟙 M) (iq : i ≫ q = r ≫ v)
    (jq : j ≫ q = 𝟙 M) (is' : i ≫ s = (r ≫ v) ≫ i)
    (ss : s ≫ s = s) (sq : s ≫ q = (s ≫ p ≫ r) ≫ v)
    (vj : (v ≫ j) ≫ s = v ≫ j) (jp : j ≫ p = 𝟙 M)
    (hi : anodyneExtensions i) : anodyneExtensions v := by
  let T := Subcomplex.range i
  let S := Subcomplex.range s
  have : Mono i := mono_of_mono_fac ip
  have ht : anodyneExtensions T.ι :=
    cancel_anodyne (Subcomplex.toRange i) _ (anodyneExtensions.of_isIso _) hi
  have cov : Faces.Covered T S := by
    apply Cyl.retract_covered T S ht s
    · exact fun _ z => ⟨z,rfl⟩
    · rintro m _ ⟨z,rfl⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app ss m) z
    · rintro m _ ⟨z,rfl⟩
      exact ⟨(r ≫ v).app m z,ConcreteCategory.congr_hom (NatTrans.congr_app is'.symm m) z⟩
  have hu : anodyneExtensions (T ⊔ S).ι :=
    cancel_anodyne _ _ (Faces.attach cov).choose_spec ht
  have bic : Subcomplex.BicartSq (T ⊓ S) T S (T ⊔ S) := ⟨rfl,rfl⟩
  let into : L ⟶ (S : SSet) := Subcomplex.lift (v ≫ j) (by
    rintro m _ ⟨z,rfl⟩
    exact ⟨(v ≫ j).app m z,ConcreteCategory.congr_hom (NatTrans.congr_app vj m) z⟩)
  have es : S.ι ≫ s = S.ι := by
    ext m z
    obtain ⟨w,e⟩ := z.property
    change s.app m z.val = z.val
    rw [← e,← NatTrans.comp_app_apply,ss]
  have er : S.ι ≫ q = S.ι ≫ p ≫ r ≫ v := by
    rw [← es,Category.assoc,sq]
    simp only [Category.assoc]
  intro E Z f hf
  have := hu f hf
  constructor
  intro a b w
  have h : CommSq ((T ⊔ S).ι ≫ p ≫ r ≫ a) (T ⊔ S).ι f (q ≫ b) := by
    constructor
    apply (Subcomplex.BicartSq.isPushout bic).hom_ext
    · change (T.ι ≫ p ≫ r ≫ a) ≫ f = T.ι ≫ q ≫ b
      apply (cancel_epi (Subcomplex.toRange i)).mp
      change i ≫ p ≫ r ≫ a ≫ f = i ≫ q ≫ b
      rw [w.w,← Category.assoc,ip,Category.id_comp,← Category.assoc i,iq,Category.assoc]
    · change (S.ι ≫ p ≫ r ≫ a) ≫ f = S.ι ≫ q ≫ b
      rw [Category.assoc,Category.assoc,Category.assoc,w.w,← Category.assoc S.ι q,er]
      simp only [Category.assoc]
  refine ⟨⟨j ≫ h.lift,?_,by rw [Category.assoc,h.fac_right,← Category.assoc,jq,Category.id_comp]⟩⟩
  change into ≫ Subcomplex.homOfLE bic.le₃₄ ≫ (T ⊔ S).ι ≫ h.lift = _
  rw [h.fac_left]
  change v ≫ j ≫ p ≫ r ≫ a = _
  rw [← Category.assoc j,jp,Category.id_comp,← Category.assoc,vr,Category.id_comp]

lemma vertexOfInterval (F : K ⟶ Spaces.{u}) (d : ℕ)
    (h : anodyneExtensions (changeWeight F (ι₀ : Δ[d] ⟶ Δ[d] ⊗ Δ[1]))) :
    anodyneExtensions (changeWeight F (Param.zero d)) := by
  let v := Param.zero.{u} d
  let r := toUnit (Param.Disc.{u} d)
  let s := (r ≫ v) ▷ (Δ[1] : SSet.{u+1})
  have e : s ≫ MotKan.shrink d = (s ≫ fst _ _ ≫ r) ≫ v := by
    ext m z
    apply stdSimplex.ext
    intro k
    change (if stdSimplex.asOrderHom z.2 k = 0 then (0 : Fin (d+1)) else 0) = 0
    simp
  refine relativeContraction _ (changeWeight F r) _ (changeWeight F ι₁)
    (changeWeight F (fst _ _)) (changeWeight F (MotKan.shrink d)) (changeWeight F s)
    rfl rfl ?_ ?_ rfl rfl ?_ rfl rfl h
  · rw [← changeWeight_comp,MotKan.shrink_zero];rfl
  · rw [← changeWeight_comp,MotKan.shrink_one];rfl
  · rw [← changeWeight_comp,e];rfl

theorem colimitsOfInterval
    (h : ∀ (K : SSet.{u+1}), Small.{u} K.N → ∀ (F : K ⟶ Spaces.{u}) (d : ℕ),
      anodyneExtensions (changeWeight F (ι₀ : Δ[d+1] ⟶ Δ[d+1] ⊗ Δ[1]))) :
    GeoVolumeTwo.Mot.MappingColimits.Expected.colimits.{u} :=
  colimitsOfVertex fun K s F d => vertexOfInterval F (d+1) (h K s F d)

/-- A crossing family with arbitrary target, without a fibrancy
or universe-smallness requirement on the target. -/
structure FamilyOver (F : K ⟶ Spaces.{u}) (P Z : SSet.{u+1}) where
  send : ∀ {n} (z : At K P n) {a b : Index n} {m} {s : Flag n m},
    Admissible a b s → time z a = 0 → time z b = 1 →
      (obj F z a).val.obj (op m) → Z.obj (op m)
  nat : ∀ {n} (z : At K P n) {a b : Index n} {m} {s : Flag n m}
    (h : Admissible a b s) i j {l} (f : l ⟶ m) x,
    send z (preFlag h f) i j ((obj F z a).val.map f.op x) = Z.map f.op (send z h i j x)
  reindex : ∀ {n} (z : At K P n) {l} (f : l ⟶ n) {a b : Index l} {m} {s : Flag l m}
    (h : Admissible a b s) i j, HEq (send (pull z f) h i j)
      (send z (admissible_image f h) i j)
  before : ∀ {n} (z : At K P n) {a b c : Index n} {m} {s t r : Flag n m}
    (h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r),
    (∀ k, r k = s k ∪ t k) → ∀ i (j : time z b = 0) k x,
      send z d i k x = send z g j k (along F z h x)
  after : ∀ {n} (z : At K P n) {a b c : Index n} {m} {s t r : Flag n m}
    (h : Admissible a b s) (_g : Admissible b c t) (d : Admissible a c r),
    (∀ k, r k = s k ∪ t k) → ∀ i (j : time z b = 1) k x,
      send z d i k x = send z h i j x

namespace FamilyOver
variable {U V : SSet.{u+1}}

def probe (m : SimplexCategoryᵒᵖ) : SSet.{u+1} where
  obj l := ULift.{u+1} ((l ⟶ m) → Prop)
  map f := ↾fun x => ⟨fun g => x.down (f ≫ g)⟩
  map_id := by
    intro l
    ext x f
    exact iff_of_eq (congrArg x.down (Category.id_comp f))
  map_comp := by intros; ext x; rfl

lemma separate {m} (x y : U.obj m)
    (h : ∀ (Y : Space.{u}) (f : U ⟶ up Y.val), f.app m x = f.app m y) : x = y := by
  have sm : FunctorToTypes.Small.{u} (probe.{u} m) := by
    intro l
    change Small.{u} (ULift.{u+1} ((l ⟶ m) → Prop))
    infer_instance
  obtain ⟨Y,i,hi⟩ := embedSmall sm
  let q : U ⟶ probe m :=
    { app _ := ↾fun z => ⟨fun f => U.map f z = x⟩
      naturality := by
        intro l k f
        ext z
        apply ULift.ext
        funext g
        change (U.map g (U.map f z) = x) = (U.map (f ≫ g) z = x)
        rw [Functor.map_comp];rfl }
  have e := (mono_iff_injective (i.app m)).mp inferInstance
    (show i.app m (q.app m x) = i.app m (q.app m y) from h Y (q ≫ i))
  have w := congrFun (congrArg ULift.down e) (𝟙 m)
  change (U.map (𝟙 m) x = x) = (U.map (𝟙 m) y = x) at w
  rw [CategoryTheory.Functor.map_id] at w
  exact ((Eq.mp w rfl) : y = x).symm

def test (G : FamilyOver F P U) (p : U ⟶ up Y.val) : Bridge F (fixed K Y) P where
  send z _ _ _ _ h i j x := (p.app _ (G.send z h i j x)).down
  nat z _ _ _ _ h i j _ f x := by rw [G.nat,NatTrans.naturality_apply];rfl
  reindex z _ f _ _ _ _ h i j := by
    have aux {A B : Type u} {m} (u : A → U.obj m) (v : B → U.obj m)
        (e : HEq u v) (w : A = B) :
        HEq (fun x => (p.app _ (u x)).down) (fun y => (p.app _ (v y)).down) := by
      subst B; cases e; rfl
    exact aux _ _ (G.reindex z f h i j)
      (congrArg (fun X : Space.{u} => X.val.obj _) (obj_pull F z f _))
  before z _ _ _ _ _ _ _ h g d u i j k x := by rw [G.before z h g d u i j k]
  after z _ _ _ _ _ _ _ h g d u i j k x := by rw [G.after z h g d u i j k];rfl

variable (G : FamilyOver F P U)

def value (r : Raw F P m) : U.obj (op m) :=
  match r with
  | ⟨_,z,_,_,_,x,h,i,j⟩ => G.send z h i j x

lemma invariant {r t : Raw F P m} (e : interpret r = interpret t) : G.value r = G.value t := by
  apply separate
  intro Y f
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := r
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := t
  exact ULift.ext (congrFun e ⟨Y,G.test f⟩)

def atLevel (v : Level F P m) := G.value v.property.choose

lemma atGen (z : At K P n) (h : Admissible a b s) (i j x) :
    G.atLevel (gen (F := F) z h i j x) = G.send z h i j x :=
  G.invariant (r := (gen (F := F) z h i j x).property.choose)
    (t := ⟨_,z,_,_,_,x,h,i,j⟩) (gen (F := F) z h i j x).property.choose_spec

def descend : weight F P ⟶ U where
  app _ := ↾G.atLevel
  naturality := by
    intro m l f
    ext v
    obtain ⟨n,z,a,b,s,h,i,j,x,rfl⟩ := generated v
    change G.atLevel ((weight F P).map f.unop.op (gen (F := F) z h i j x)) =
      U.map f (G.atLevel (gen (F := F) z h i j x))
    rw [gen_nat,G.atGen,G.atGen]
    exact G.nat z h i j f.unop x

lemma descend_gen (z : At K P n) (h : Admissible a b s) (i j x) :
    G.descend.app _ (gen (F := F) z h i j x) = G.send z h i j x := G.atGen z h i j x

lemma post_comp {A B : Type u} {Z Z' : Type (u+1)} {f : A → Z} {g : B → Z}
    (p : Z → Z') (e : HEq f g) (w : A = B) :
    HEq (fun x => p (f x)) (fun y => p (g y)) := by subst B; cases e; rfl

def pullback (p : weight F P ⟶ U) : FamilyOver F P U where
  send z _ _ _ _ h i j x := p.app _ (gen (F := F) z h i j x)
  nat z _ _ _ _ h i j _ f x := by
    rw [← gen_nat z h i j x f]
    exact NatTrans.naturality_apply p f.op _
  reindex z _ f _ _ _ _ h i j :=
    post_comp (p.app _) (gen_pre (F := F) z f h i j)
      (congrArg (fun X : Space.{u} => X.val.obj _) (obj_pull F z f _))
  before z _ _ _ _ _ _ _ h g d u i j k x := by
    apply congrArg (fun t => p.app _ t)
    apply Subtype.ext
    funext q
    exact q.2.before z h g d u i j k x
  after z _ _ _ _ _ _ _ h g d u i j k x := by
    apply congrArg (fun t => p.app _ t)
    apply Subtype.ext
    funext q
    exact q.2.after z h g d u i j k x

@[ext] lemma ext {G H : FamilyOver F P U}
    (h : ∀ {n} (z : At K P n) {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s)
      i j x, G.send z h i j x = H.send z h i j x) : G = H := by
  cases G; cases H; congr 1; funext n z a b m s g i j x; exact h z g i j x

def equiv (F : K ⟶ Spaces.{u}) (P U : SSet.{u+1}) :
    (weight F P ⟶ U) ≃ FamilyOver F P U where
  toFun := pullback
  invFun := descend
  left_inv p := by
    ext m v
    obtain ⟨n,z,a,b,s,h,i,j,x,rfl⟩ := generated v
    exact (pullback p).descend_gen z h i j x
  right_inv g := ext fun {_} z {_ _ _ _} h i j x => g.descend_gen z h i j x

def change (i : R ⟶ P) : FamilyOver F R U := pullback (changeWeight F i ≫ G.descend)
def post (p : U ⟶ V) : FamilyOver F P V := pullback (G.descend ≫ p)

lemma change_send (r : R ⟶ P) (z : At K R n) (h : Admissible a b s) (i j x) :
    (G.change r).send z h i j x = G.send (baseChange r z) h i j x :=
  G.descend_gen (baseChange r z) h i j x

lemma post_send (p : U ⟶ V) (z : At K P n) (h : Admissible a b s) (i j x) :
    (G.post p).send z h i j x = p.app _ (G.send z h i j x) :=
  congrArg (fun t => p.app _ t) (G.descend_gen z h i j x)

lemma pullback_descend (p : weight F P ⟶ U) : (pullback p).descend = p :=
  (equiv _ _ _).symm_apply_apply p

end FamilyOver

open HomotopicalAlgebra in
def IntervalLift (F : K ⟶ Spaces.{u}) (P : SSet.{u+1}) : Prop :=
  ∀ {U V : SSet.{u+1}} (p : U ⟶ V) [Fibration p]
    (a : FamilyOver F P U) (b : FamilyOver F (P ⊗ Δ[1]) V),
    a.post p = b.change ι₀ →
    ∃ l : FamilyOver F (P ⊗ Δ[1]) U, l.change ι₀ = a ∧ l.post p = b

lemma intervalAnodyne (h : IntervalLift F P) :
    anodyneExtensions (changeWeight F (ι₀ : P ⟶ P ⊗ Δ[1])) := by
  intro U V p hp
  have := (HomotopicalAlgebra.fibration_iff p).mpr hp
  constructor
  intro a b w
  obtain ⟨l,e,r⟩ := h p (FamilyOver.pullback a) (FamilyOver.pullback b) (by
    rw [FamilyOver.post,FamilyOver.change,FamilyOver.pullback_descend,
      FamilyOver.pullback_descend,w.w])
  exact ⟨⟨l.descend,(FamilyOver.equiv _ _ _).injective e,(FamilyOver.equiv _ _ _).injective r⟩⟩

theorem colimitsOfFamilyLift
    (h : ∀ (K : SSet.{u+1}), Small.{u} K.N → ∀ (F : K ⟶ Spaces.{u}) (d : ℕ),
      IntervalLift F Δ[d+1]) : GeoVolumeTwo.Mot.MappingColimits.Expected.colimits.{u} :=
  colimitsOfInterval fun K s F d => intervalAnodyne (h K s F d)

namespace HornBox
open MotMappingCore.LongHom MotKan HomotopicalAlgebra

/-- Contracting into a subcomplex through maps preserving it suffices
for its inclusion to have the left lifting property. -/
lemma deform {M : SSet.{u}} (D : M.Subcomplex) (H : M ⊗ Δ[1] ⟶ M)
    (G : (D : SSet) ⊗ Δ[1] ⟶ (D : SSet)) (r : M ⟶ (D : SSet))
    (i j : Fin 2) (w : G ≫ D.ι = (D.ι ▷ Δ[1]) ≫ H)
    (e : endpoint M i ≫ H = r ≫ D.ι) (f : endpoint M j ≫ H = 𝟙 M) :
    anodyneExtensions D.ι := by
  intro E S p hp
  have := (HomotopicalAlgebra.fibration_iff p).mpr hp
  constructor
  intro a b sq
  have l (k) : endpoint _ k ≫ G ≫ D.ι = D.ι ≫ endpoint _ k ≫ H := by rw [w];rfl
  have h : endpoint _ i ≫ G = D.ι ≫ r := by
    apply (cancel_mono D.ι).mp
    rw [Category.assoc,l,Category.assoc,← e]
  have k : endpoint _ j ≫ G = 𝟙 _ := by
    apply (cancel_mono D.ι).mp
    rw [Category.assoc,l,f,Category.comp_id,Category.id_comp]
  obtain ⟨L,_,s,t⟩ := MotKan.prism D p i (r ≫ a) (G ≫ a) (H ≫ b)
    (by rw [Category.assoc,sq.w,← Category.assoc,← e,Category.assoc])
    (by rw [Category.assoc,sq.w,← Category.assoc,w,Category.assoc])
    (by rw [← Category.assoc,h,Category.assoc])
  refine ⟨⟨endpoint _ j ≫ L,?_,by rw [Category.assoc,t,← Category.assoc,f,Category.id_comp]⟩⟩
  change endpoint _ j ≫ (D.ι ▷ _) ≫ L = _
  rw [s,← Category.assoc,k,Category.id_comp]

variable {i : Index n} (l : a < i) (r : i < b)
include l r

lemma inner : anodyneExtensions (box.{u} a b i).ι := by
  apply deform _ (insertAt l r) (insertBox l r) (insertAll l r) 1 0 rfl rfl
  ext m z
  apply ULift.ext
  apply Subtype.ext
  funext t
  ext j
  change (j ∈ z.down.val t ∨ j = i ∧ (0 : Fin 2) = 1) ↔ j ∈ z.down.val t
  simp

omit l r in
/-- For a missing first face, the face on which the second vertex
is always present must be left free together with the interior. -/
def outer (a b i : Index n) : (cube.{u} a b).Subcomplex where
  obj _ := {x | ∃ j, a < j ∧ j < b ∧
    ((j ≠ i ∧ ∀ t, j ∈ x.down.val t) ∨ ∀ t, j ∉ x.down.val t)}
  map f := by
    rintro z ⟨j,h,k,⟨e,g⟩|g⟩
    · exact ⟨j,h,k,.inl ⟨e,fun _ => g _⟩⟩
    · exact ⟨j,h,k,.inr (fun _ => g _)⟩

def erase : cube.{u} a b ⊗ Δ[1] ⟶ cube.{u} a b where
  app m := ↾fun z => ⟨⟨fun t => {j | j ∈ z.1.down.val t ∧
      (j ≠ i ∨ stdSimplex.asOrderHom z.2 t = 1)},by
    constructor
    · intro t t' h j hj
      refine ⟨z.1.down.property.1 h hj.1,hj.2.imp_right fun e => ?_⟩
      exact le_antisymm (Fin.le_last _) (e ▸ (stdSimplex.asOrderHom z.2).monotone h)
    · intro t
      obtain ⟨x,y,w⟩ := z.1.down.property.2 t
      exact ⟨⟨x,.inl l.ne⟩,⟨y,.inl r.ne'⟩,fun _ h => w h.1⟩⟩⟩
  naturality := by intros; rfl

lemma outer_anodyne : anodyneExtensions (outer.{u} a b i).ι := by
  let D := outer.{u} a b i
  let G : (D : SSet) ⊗ Δ[1] ⟶ (D : SSet) :=
    Subcomplex.lift ((D.ι ▷ _) ≫ erase l r) (by
      rintro _ _ ⟨z,rfl⟩
      obtain ⟨j,h,k,⟨e,g⟩|g⟩ := z.1.property
      · exact ⟨j,h,k,.inl ⟨e,fun _ => ⟨g _,.inl e⟩⟩⟩
      · exact ⟨j,h,k,.inr (fun _ w => g _ w.1)⟩)
  let R : cube a b ⟶ (D : SSet) :=
    Subcomplex.lift (ι₀ ≫ erase l r) (by
      rintro _ _ ⟨z,rfl⟩
      exact ⟨i,l,r,.inr (fun _ w => w.2.elim (fun e => e rfl) zero_ne_one)⟩)
  apply deform D (erase l r) G R 0 1 rfl rfl
  ext m z
  apply ULift.ext
  apply Subtype.ext
  funext t
  ext j
  change (j ∈ z.down.val t ∧ (j ≠ i ∨ (1 : Fin 2) = 1)) ↔ j ∈ z.down.val t
  simp

end HornBox
end GeoVolumeTwo.MotMappingColimits
namespace GeoVolumeTwo.MotMappingColimits.Shuffle
open GeoVolumeTwo.Mot MotMappingCore Pointwise Prism SSet
variable {n : ℕ} {m : SimplexCategoryᵒᵖ}

abbrev low (z : Chain n m) : Fin (m.unop.len+1) →o Fin 2 := stdSimplex.asOrderHom z.1
abbrev col (z : Chain n m) : Fin (m.unop.len+1) →o Fin (n+1) := stdSimplex.asOrderHom z.2
def Stage (k : ℕ) (z : Chain n m) : Prop :=
  z.2 ∈ ∂Δ[n].obj m ∨ ∀ j, low z j = 1 → k ≤ (col z j).val

def idx (z : Chain n m) : (Δ[n+1] : SSet.{u}).obj m := stdSimplex.objEquiv.symm (total z)

abbrev τ (k : Fin (n+1)) (i : Fin (n+2)) : Fin 2 := (time k).toOrderHom i
lemma split (k : Fin (n+1)) (i : Fin (n+2)) :
    ((τ k i : Fin 2) = 0 ∧ (k.predAbove i).val = i.val ∧ i.val ≤ k.val) ∨
    ((τ k i : Fin 2) = 1 ∧ (k.predAbove i).val + 1 = i.val ∧ k.val < i.val) := by
  by_cases h : i ≤ k.castSucc
  · exact Or.inl ⟨ite_eq_left (show i.val ≤ k.val from h),by rw [Fin.predAbove_of_le_castSucc _ _ h];rfl,h⟩
  · rw [Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge h)]
    exact Or.inr ⟨ite_eq_right (show ¬ i.val ≤ k.val from h),by simp;omega,lt_of_not_ge (show ¬ i.val ≤ k.val from h)⟩

lemma idx_piece (k : Fin (n+1)) (x : (Δ[n+1] : SSet.{u}).obj m) :
    idx ((piece k).app _ x) = x := by
  apply stdSimplex.ext
  intro t
  apply Fin.ext
  let i := stdSimplex.asOrderHom x t
  change (τ k i).val + (k.predAbove i).val = i.val
  rcases split k i with ⟨e,h,_⟩|⟨e,h,_⟩ <;> rw [e] <;> omega

lemma piece_idx (k : Fin (n+1)) (z : Chain.{u} n m) (h : Fits z k) :
    (piece k).app _ (idx z) = z := by
  have aux (t) : τ k ((total z).toOrderHom t) = low z t ∧
      k.predAbove ((total z).toOrderHom t) = col z t := by
    let i : Fin (n+2) := (total z).toOrderHom t
    have e : i.val = (low z t).val + (col z t).val := rfl
    change τ k i = _ ∧ k.predAbove i = _
    obtain ⟨a,b⟩ := h t
    change (low z t = 0 → col z t ≤ k) at a
    change (low z t = 1 → k ≤ col z t) at b
    rcases split k i with ⟨l,r,w⟩|⟨l,r,w⟩ <;> omega
  apply Prod.ext <;> apply stdSimplex.ext
  · exact fun t => (aux t).1
  · exact fun t => (aux t).2

lemma newFits (k : Fin (n+1)) (z : Chain.{u} n m)
    (h : Stage k.val z) (e : ¬ Stage (k.val+1) z) : Fits z k := by
  have b := h.resolve_left (fun l => e (.inl l))
  have q : ¬ ∀ j, low z j = 1 → k.val+1 ≤ (col z j).val := fun l => e (.inr l)
  push Not at q
  obtain ⟨j,hj,ej⟩ := q
  intro t
  refine ⟨fun ht => ?_,fun ht => b t ht⟩
  have tj : t ≤ j := by
    by_contra! l
    have := (low z).monotone l.le
    change low z t = 0 at ht
    rw [hj,ht] at this; contradiction
  exact ((col z).monotone tj).trans (show col z j ≤ k by omega)

lemma pieceOld (k : Fin (n+1)) (x : (Δ[n+1] : SSet.{u}).obj m) :
    x ∈ Λ[n+1,k.castSucc].obj m ↔ Stage (k.val+1) ((piece k).app m x) := by
  rw [mem_horn_iff_notMem_range,Stage,mem_boundary_iff_notMem_range]
  let y := (piece k).app m x
  let f : Fin (m.unop.len+1) →o Fin (n+2) := stdSimplex.asOrderHom x
  have hc : k.castSucc.val = k.val := rfl
  have hs : k.succ.val = k.val + 1 := rfl
  have a (t) : low y t = τ k (f t) := rfl
  have b (t) : col y t = k.predAbove (f t) := rfl
  change (∃ j, ∃ _ : j ≠ k.castSucc, j ∉ Set.range f) ↔
    (∃ j, j ∉ Set.range (col y)) ∨ (∀ j, low y j = 1 → k.val+1 ≤ (col y j).val)
  constructor
  · rintro ⟨j,hj,e⟩
    by_cases w : j = k.succ
    · right
      intro t h
      rw [a] at h
      rw [b]
      have ne : f t ≠ j := fun l => e ⟨t,l⟩
      rcases split k (f t) with ⟨l,r,u⟩|⟨l,r,u⟩ <;> omega
    · left
      refine ⟨k.predAbove j,?_⟩
      rintro ⟨t,ht⟩
      rw [b] at ht
      apply e
      refine ⟨t,?_⟩
      rcases split k j with ⟨_,r,u⟩|⟨_,r,u⟩ <;>
        rcases split k (f t) with ⟨_,r',u'⟩|⟨_,r',u'⟩ <;> omega
  · rintro (⟨j,hj⟩|h)
    · by_cases l : j < k
      · have jc : j.castSucc.val = j.val := rfl
        refine ⟨j.castSucc,by omega,?_⟩
        rintro ⟨t,ht⟩
        exact hj ⟨t,by rw [b,ht,Fin.predAbove_castSucc_of_le _ _ l.le]⟩
      · have js : j.succ.val = j.val+1 := rfl
        refine ⟨j.succ,by omega,?_⟩
        rintro ⟨t,ht⟩
        exact hj ⟨t,by rw [b,ht,Fin.predAbove_succ_of_le _ _ (le_of_not_gt l)]⟩
    · refine ⟨k.succ,by omega,?_⟩
      rintro ⟨t,ht⟩
      have w := h t (by rw [a,ht]; exact ite_eq_right (by omega))
      rw [b,ht,Fin.predAbove_succ_self] at w
      omega

abbrev Grid (n : ℕ) := (Δ[1] ⊗ Δ[n] : SSet.{u})

lemma stable {l} (f : m ⟶ l) {k} {z : Chain.{u} n m} (h : Stage k z) :
    Stage k ((Grid n).map f z) := by
  rcases h with h|h
  · exact .inl ((∂Δ[n]).map f h)
  · exact .inr fun j => h (f.unop.toOrderHom j)

variable {A B : SSet.{u}} {p : A ⟶ B} {b : Grid n ⟶ B}
structure Fill (p : A ⟶ B) (b : Grid n ⟶ B) (k : ℕ) where
  val : ∀ {m} (z : Chain n m), Stage k z → A.obj m
  nat : ∀ {m l} (f : m ⟶ l) (z : Chain n m) h, val _ (stable f h) = A.map f (val z h)
  fac : ∀ {m} (z : Chain n m) h, p.app _ (val z h) = b.app _ z

def hornData (k : Fin (n+1)) (d : Fill p b (k.val+1)) : (Λ[n+1,k.castSucc] : SSet) ⟶ A where
  app m := ↾fun x => d.val _ ((pieceOld k x.val).mp x.property)
  naturality := by
    intro m l f
    ext x
    exact d.nat f _ ((pieceOld k x.val).mp x.property)

def CanFill (p : A ⟶ B) (b : Grid n ⟶ B) : Prop :=
  ∀ (k : Fin (n+1)) (a : (Λ[n+1,k.castSucc] : SSet) ⟶ A),
    a ≫ p = Λ[n+1,k.castSucc].ι ≫ piece k ≫ b →
    ∃ g : Δ[n+1] ⟶ A, Λ[n+1,k.castSucc].ι ≫ g = a ∧ g ≫ p = piece k ≫ b

lemma step (k : Fin (n+1)) (d : Fill p b (k.val+1)) (c : CanFill p b) :
    ∃ e : Fill p b k.val, ∀ {m} (z : Chain n m) h h', e.val z h = d.val z h' := by
  classical
  obtain ⟨g,hg,hp⟩ := c k (hornData k d) (by
    ext m x
    exact d.fac _ ((pieceOld k x.val).mp x.property))
  let v {m} (z : Chain n m) := if h : Stage (k.val+1) z then d.val z h else g.app _ (idx z)
  have agree {m} (z : Chain n m) (h : Fits z k) : v z = g.app _ (idx z) := by
    unfold v
    split_ifs with e
    · have hi := (pieceOld k (idx z)).mpr (by rw [piece_idx k z h];exact e)
      have w : g.app m (idx z) = d.val _ ((pieceOld k _).mp hi) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hg m) ⟨idx z,hi⟩
      rw [w]
      exact (show ∀ (x : Chain n m) (u : Stage (k.val+1) x), x = z → d.val z e = d.val x u
        from by rintro _ _ rfl; rfl) _ _ (piece_idx k z h)
    · rfl
  refine ⟨⟨fun z _ => v z,?_,?_⟩,fun z _ h => dite_eq_left h⟩
  · intro m l f z h
    by_cases e : Stage (k.val+1) z
    · unfold v
      rw [dite_eq_left e,dite_eq_left (stable f e)]
      exact d.nat f z e
    · have a := newFits k z h e
      rw [agree z a,agree _ (fun t => a (f.unop.toOrderHom t))]
      exact NatTrans.naturality_apply g f (idx z)
  · intro m z h
    by_cases e : Stage (k.val+1) z
    · unfold v; rw [dite_eq_left e]; exact d.fac _ _
    · have a := newFits k z h e
      rw [agree z a,← NatTrans.comp_app_apply,hp,NatTrans.comp_app_apply,piece_idx k z a]

lemma finish (d : Fill p b (n+1)) (c : CanFill p b) :
    ∃ g : Grid n ⟶ A, g ≫ p = b ∧ ∀ {m} (z : Chain n m) h, g.app _ z = d.val z h := by
  have aux (k : ℕ) (hk : k ≤ n+1) :
      ∃ e : Fill p b k, ∀ {m} (z : Chain n m) h h', e.val z h = d.val z h' := by
    induction hk using Nat.decreasingInduction with
    | self => exact ⟨d,fun _ _ _ => rfl⟩
    | of_succ k hk ih =>
      obtain ⟨e,w⟩ := ih
      obtain ⟨u,v⟩ := step ⟨k,hk⟩ e c
      refine ⟨u,fun z h h' => ?_⟩
      have l : Stage (k+1) z := h'.imp_right fun r t e => Nat.le_trans hk (r t e)
      exact (v z h l).trans (w z l h')
  obtain ⟨e,w⟩ := aux 0 (Nat.zero_le _)
  have h {m} (z : Chain.{u} n m) : Stage 0 z := .inr fun _ _ => Nat.zero_le _
  refine ⟨{app _ := ↾fun z => e.val z (h z)
           naturality := ?_},?_,fun z l => w z _ l⟩
  · intro m l f; ext z; exact e.nat f z _
  · ext m z; exact e.fac z _

open MappingCore
lemma first (z : Chain.{u} n m) (e : ∀ j, low z j = 1 → n+1 ≤ (col z j).val) :
    (atEnd 0 Δ[n]).app m z.2 = z := by
  refine Prod.ext ?_ rfl
  apply stdSimplex.ext
  intro j
  change (0 : Fin 2) = low z j
  have := e j
  omega

lemma prism (a : Δ[n] ⟶ A) (r : Δ[1] ⊗ (∂Δ[n] : SSet) ⟶ A)
    (ha : a ≫ p = atEnd 0 _ ≫ b) (hr : r ≫ p = Δ[1] ◁ ∂Δ[n].ι ≫ b)
    (w : atEnd 0 _ ≫ r = ∂Δ[n].ι ≫ a) (c : CanFill p b) :
    ∃ g : Grid n ⟶ A, g ≫ p = b ∧ atEnd 0 _ ≫ g = a ∧ Δ[1] ◁ ∂Δ[n].ι ≫ g = r := by
  classical
  let v {m} (z : Chain n m) :=
    if h : z.2 ∈ ∂Δ[n].obj m then r.app m (z.1,⟨z.2,h⟩) else a.app m z.2
  have hv {m} (x : (Δ[n] : SSet.{u}).obj m) : v ((atEnd 0 Δ[n]).app m x) = a.app m x := by
    unfold v
    split_ifs with h
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app w m) (⟨x,h⟩ : (∂Δ[n] : SSet).obj m)
    · rfl
  have stage {m} (x : (Δ[n] : SSet.{u}).obj m) : Stage (n+1) ((atEnd 0 Δ[n]).app m x) :=
    .inr fun _ e => False.elim ((by decide : (0 : Fin 2) ≠ 1) e)
  have nat {m l} (f : m ⟶ l) (z : Chain n m) (h : Stage (n+1) z) :
      v ((Grid n).map f z) = A.map f (v z) := by
    rcases h with h|h
    · unfold v
      rw [dite_eq_left h,dite_eq_left (show ((Grid n).map f z).2 ∈ ∂Δ[n].obj l from (∂Δ[n]).map f h)]
      let x : (Δ[1] ⊗ (∂Δ[n] : SSet.{u})).obj m := (z.1,⟨z.2,h⟩)
      exact NatTrans.naturality_apply r f x
    · have l := first z h
      have aux (x : (Δ[n] : SSet.{u}).obj m) :
          v ((Grid n).map f ((atEnd 0 Δ[n]).app m x)) = A.map f (v ((atEnd 0 Δ[n]).app m x)) := by
        rw [← NatTrans.naturality_apply,hv,hv,NatTrans.naturality_apply]
      exact l ▸ aux z.2
  have fac {m} (z : Chain n m) (h : Stage (n+1) z) : p.app m (v z) = b.app m z := by
    rcases h with h|h
    · unfold v
      rw [dite_eq_left h]
      let x : (Δ[1] ⊗ (∂Δ[n] : SSet.{u})).obj m := (z.1,⟨z.2,h⟩)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hr m) x
    · have e := first z h
      have hv' := hv z.2
      rw [e] at hv'
      rw [hv',← NatTrans.comp_app_apply,ha,NatTrans.comp_app_apply,e]
  obtain ⟨g,e,h⟩ := finish ⟨fun z _ => v z,nat,fac⟩ c
  refine ⟨g,e,?_,?_⟩
  · ext m x; exact (h _ (stage x)).trans (hv x)
  · ext m x
    exact (h (x.1,x.2.val) (.inl x.2.property)).trans (dite_eq_left x.2.property)

lemma globalLift {J : SSet.{u}} (p : A ⟶ B) (a : J ⟶ A) (b : Δ[1] ⊗ J ⟶ B)
    (w : a ≫ p = atEnd 0 J ≫ b)
    (h : ∀ (n : ℕ) (f : Δ[n] ⟶ J), CanFill p (Δ[1] ◁ f ≫ b)) :
    ∃ g : Δ[1] ⊗ J ⟶ A, atEnd 0 J ≫ g = a ∧ g ≫ p = b := by
  let q := lift (evalAt A 1 0) ((ihom Δ[1]).map p)
  let y := lift a (curry b)
  have aux {T : SSet.{u}} (d : T ⟶ Mapping Δ[1] A) (f : T ⟶ J) :
      d ≫ q = f ≫ y ↔ atEnd 0 T ≫ uncurry d = f ≫ a ∧
        uncurry d ≫ p = Δ[1] ◁ f ≫ b := by
    have e : uncurry (f ≫ curry b) = Δ[1] ◁ f ≫ b := by
      rw [uncurry_natural_left,uncurry_curry]
    rw [end_uncurry,← uncurry_natural_right,← e,uncurry_injective.eq_iff]
    unfold q y
    constructor
    · intro l
      exact ⟨congrArg (· ≫ fst _ _) l,congrArg (· ≫ snd _ _) l⟩
    · rintro ⟨s,t⟩
      apply CartesianMonoidalCategory.hom_ext
      · exact s
      · exact t
  have cell (n) (x : J.nonDegenerate n) (r : (∂Δ[n] : SSet) ⟶ Mapping Δ[1] A)
      (e : r ≫ q = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x.val ≫ y) :
      ∃ d : Δ[n] ⟶ Mapping Δ[1] A, ∂Δ[n].ι ≫ d = r ∧ d ≫ q = SSet.yonedaEquiv.symm x.val ≫ y := by
    let f := SSet.yonedaEquiv.symm x.val
    rw [← Category.assoc,aux] at e
    obtain ⟨g,rp,ga,gr⟩ := prism (f ≫ a) (uncurry r)
      (by rw [Category.assoc,w];rfl)
      (by rw [e.2];rfl) (by rw [e.1];rfl) (h n f)
    refine ⟨curry g,uncurry_injective ?_,(aux _ _).mpr ?_⟩
    · rw [uncurry_natural_left,uncurry_curry,gr]
    · rw [uncurry_curry];exact ⟨ga,rp⟩
  obtain ⟨d,e⟩ := skeletalLift q y cell
  exact ⟨uncurry d,by simpa using (aux d (𝟙 _)).mp (by rw [Category.id_comp,e])⟩
end GeoVolumeTwo.MotMappingColimits.Shuffle
namespace GeoVolumeTwo.MotMappingColimits.Rows
open GeoVolumeTwo.Mot MotMappingCore MotMappingExistence.Crossing SSet
open LongHom
open Limit.Decoration (Frame Shape tick face frame)
variable {n m l : SimplexCategory} {U V : SSet.{u+1}} {z : Frame.{u} n}
  {a b c : Index n} {s t r : Flag n m}
abbrev Domain (n : SimplexCategory) := ∀ {m : SimplexCategory}, Flag n m → Prop
abbrev Input (z : Frame.{u} n) (a : Index n) (m : SimplexCategory) :=
  (z.1.ob a).val.obj (op m)
abbrev Line (z : Frame.{u} n) (U : SSet.{u+1}) (a : Index n) (m : SimplexCategory) :=
  Input z a m → U.obj (op m)

/-- Rows with source in the varying diagram, over a prescribed collection of flags. -/
structure Data (z : Frame.{u} n) (U : SSet.{u+1}) (P : Domain n) where
  get : ∀ {a b : Index n} {m} {s : Flag n m}, Admissible a b s →
    tick z a = 0 → tick z b = 1 → P s → Line z U a m
  nat : ∀ {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s) i j d
    {l} (f : l ⟶ m) d' x, get (preFlag h f) i j d' ((z.1.ob a).val.map f.op x) =
      U.map f.op (get h i j d x)
  low : ∀ {a b c : Index n} {m} {s t r : Flag n m}
    (h : Admissible a b s) (k : Admissible b c t) (g : Admissible a c r),
    (∀ q, r q = s q ∪ t q) → ∀ i (j : tick z b = 0) l d d' x,
      get g i l d x = get k j l d' (row z.1 h x)
  high : ∀ {a b c : Index n} {m} {s t r : Flag n m}
    (h : Admissible a b s) (_k : Admissible b c t) (g : Admissible a c r),
    (∀ q, r q = s q ∪ t q) → ∀ i (j : tick z b = 1) l d d' x,
      get g i l d x = get h i j d' x

abbrev Full (z : Frame.{u} n) (U : SSet.{u+1}) := Data z U (fun _ => True)
abbrev Decor (U : SSet.{u+1}) (n : SimplexCategory) := Σ z : Frame.{u} n, Full z U

def res (f : l ⟶ n) (R : Full z U) : Full (face z f) U where
  get h i j _ := R.get (admissible_image f h) i j trivial
  nat h i j _ _ g _ := R.nat (admissible_image f h) i j trivial g trivial
  low h k g u i j l _ _ := R.low (admissible_image f h) (admissible_image f k)
    (admissible_image f g) (fun t => by simp [imageFlag,u t,Set.image_union]) i j l trivial trivial
  high h k g u i j l _ _ := R.high (admissible_image f h) (admissible_image f k)
    (admissible_image f g) (fun t => by simp [imageFlag,u t,Set.image_union]) i j l trivial trivial

lemma data_ext {P : Domain n} {R S : Data z U P}
    (h : ∀ {a b : Index n} {m} {s : Flag n m} (g : Admissible a b s) i j d,
      R.get g i j d = S.get g i j d) : R = S := by
  cases R; cases S; congr 1; funext a b m s g i j d; exact h g i j d

lemma decor_ext {x y : Decor U n} (e : x.1 = y.1)
    (h : ∀ {a b : Index n} {m} {s : Flag n m} (g : Admissible a b s) i j i' j',
      HEq (x.2.get g i j trivial) (y.2.get g i' j' trivial)) : x = y := by
  obtain ⟨z,R⟩ := x
  obtain ⟨t,S⟩ := y
  change z = t at e
  subst t
  exact congrArg (Sigma.mk z) (data_ext fun g i j _ => eq_of_heq (h g i j i j))

lemma get_eq {x y : Decor U n} (e : x = y)
    {a' b' : Index n} {s' : Flag n m} (h : Admissible a b s) (g : Admissible a' b' s')
    (ea : a = a') (eb : b = b') (es : s = s') i j i' j' :
    HEq (x.2.get h i j trivial) (y.2.get g i' j' trivial) := by subst_vars; rfl

def total (U : SSet.{u+1}) : SSet.{u+1} where
  obj m := Decor U m.unop
  map f := ↾fun x => ⟨_,res f.unop x.2⟩
  map_id := by
    intro m
    apply ConcreteCategory.hom_ext
    intro x
    apply decor_ext (ConcreteCategory.congr_hom (Shape.map_id m) x.1)
    intro a b l s h i j i' j'
    exact get_eq (x := x) rfl (admissible_image (𝟙 m.unop) h) h rfl rfl
      (funext fun _ => Set.image_id _) i j i' j'
  map_comp := by
    intro m l k f g
    apply ConcreteCategory.hom_ext
    intro x
    apply decor_ext (ConcreteCategory.congr_hom (Shape.map_comp f g) x.1)
    intro a b d s h i j i' j'
    exact get_eq (x := x) rfl (admissible_image (g.unop ≫ f.unop) h)
      (admissible_image f.unop (admissible_image g.unop h)) rfl rfl
      (funext fun _ => (Set.image_image f.unop.toOrderHom g.unop.toOrderHom _).symm) i j i' j'

def push {P : Domain n} (p : U ⟶ V) (R : Data z U P) : Data z V P where
  get h i j d x := p.app _ (R.get h i j d x)
  nat h i j d _ f d' x := by rw [R.nat h i j d f d',NatTrans.naturality_apply]
  low h k g w i j l d d' x := by rw [R.low h k g w i j l d d']
  high h k g w i j l d d' x := by rw [R.high h k g w i j l d d']

def project (p : U ⟶ V) : total U ⟶ total V where
  app _ := ↾fun x => ⟨x.1,push p x.2⟩
  naturality := by intros; rfl

def forget (U : SSet.{u+1}) : total U ⟶ Shape where
  app _ := ↾fun x => x.1
  naturality := by intros; rfl

variable {K P : SSet.{u+1}} {F : K ⟶ Spaces.{u}}

def encode (S : FamilyOver F P U) : Cell K P ⟶ total U where
  app _ := ↾fun x => ⟨frame F x,
    { get := fun h i j _ => S.send x h i j
      nat := fun h i j _ _ f _ => S.nat x h i j f
      low := fun h k g e i j l _ _ => S.before x h k g e i j l
      high := fun h k g e i j l _ _ => S.after x h k g e i j l }⟩
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro x
    apply decor_ext
    · apply Prod.ext
      · exact NatTrans.naturality_apply F f x.1
      · rfl
    intro a b l s h i j i' j'
    exact S.reindex x f.unop h i j

lemma faithful {S T : FamilyOver F P U} (e : encode S = encode T) : S = T := by
  apply FamilyOver.ext
  intro n z a b m s h i j x
  have eq : (encode S).app _ z = (encode T).app _ z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e (op n)) z
  exact congrFun (eq_of_heq (get_eq eq h h rfl rfl rfl i j i j)) x

lemma place (x : Decor U n) (e : x.1 = z) : ∃ R : Full z U, (⟨z,R⟩ : Decor U n) = x := by
  subst z
  exact ⟨x.2,rfl⟩

lemma decode (q : Cell K P ⟶ total U)
    (w : ∀ {n} (x : At K P n), (q.app _ x).1 = frame F x) :
    ∃ S : FamilyOver F P U, encode S = q := by
  let R {n} (x : At K P n) := (place (q.app _ x) (w x)).choose
  have hr {n} (x : At K P n) : (⟨_,R x⟩ : Decor U n) = q.app _ x :=
    (place (q.app _ x) (w x)).choose_spec
  refine ⟨⟨fun {_} x {_ _ _ _} h i j => (R x).get h i j trivial,
    fun {_} x {_ _ _ _} h i j {_} f => (R x).nat h i j trivial f trivial,?_,
    fun {_} x {_ _ _ _ _ _ _} h k g e i j l => (R x).low h k g e i j l trivial trivial,
    fun {_} x {_ _ _ _ _ _ _} h k g e i j l => (R x).high h k g e i j l trivial trivial⟩,?_⟩
  · intro n x l f a b m s h i j
    have e : (⟨_,R (pull x f)⟩ : Decor U l) = (total U).map f.op ⟨_,R x⟩ := by
      rw [hr,hr]; exact NatTrans.naturality_apply q f.op x
    exact get_eq e h h rfl rfl rfl i j i j
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    exact fun x => hr x

lemma encode_post (S : FamilyOver F P U) (p : U ⟶ V) :
    encode (S.post p) = encode S ≫ project p := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply decor_ext
  · rfl
  intro a b l s h i j _ _
  apply heq_of_eq
  funext y
  exact S.post_send p x h i j y

lemma encode_change {D : SSet.{u+1}} (S : FamilyOver F P U) (p : D ⟶ P) :
    encode (S.change p) = (K ◁ (Δ[1] ◁ p)) ≫ encode S := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply decor_ext
  · rfl
  intro a b l s h i j _ _
  apply heq_of_eq
  funext y
  exact S.change_send p x h i j y

def swapIn (K P : SSet.{u+1}) : Δ[1] ⊗ Cell K P ⟶ Cell K (P ⊗ Δ[1]) where
  app _ := ↾fun x => (x.2.1,x.2.2.1,x.2.2.2,x.1)
  naturality := by intros; rfl

def swapOut (K P : SSet.{u+1}) : Cell K (P ⊗ Δ[1]) ⟶ Δ[1] ⊗ Cell K P where
  app _ := ↾fun x => (x.2.2.2,x.1,x.2.1,x.2.2.1)
  naturality := by intros; rfl

def HornLift (p : U ⟶ V) : Prop :=
  ∀ (d : ℕ) (k : Fin (d+1)) (z : Frame.{u} ⦋d⦌)
    (b : Δ[d+1] ⟶ total V) (_ : (SSet.yonedaEquiv b).1 = face z (SimplexCategory.σ k))
    (a : (Λ[d+1,k.castSucc] : SSet) ⟶ total U),
    a ≫ project p = Λ[d+1,k.castSucc].ι ≫ b →
    ∃ g : Δ[d+1] ⟶ total U, Λ[d+1,k.castSucc].ι ≫ g = a ∧ g ≫ project p = b

lemma intervalOfHorn (h : ∀ {U V : SSet.{u+1}} (p : U ⟶ V) [HomotopicalAlgebra.Fibration p],
    HornLift p) : IntervalLift F P := by
  intro U V p _ S B w
  let b := swapIn K P ≫ encode B
  have e : encode S ≫ project p = MappingCore.atEnd 0 _ ≫ b := by
    rw [← encode_post,w,encode_change];rfl
  have c (d : ℕ) (f : Δ[d] ⟶ Cell K P) : Shuffle.CanFill (project p) (Δ[1] ◁ f ≫ b) := by
    intro k
    apply h p d k (frame F (SSet.yonedaEquiv f))
    have r := NatTrans.naturality_apply F (SimplexCategory.σ k).op (SSet.yonedaEquiv f).1
    have v : f.app _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ k)) =
        (Cell K P).map (SimplexCategory.σ k).op (SSet.yonedaEquiv f) :=
      NatTrans.naturality_apply f (SimplexCategory.σ k).op (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    change frame F (P := P ⊗ Δ[1])
      ((swapIn K P).app _ ((stdSimplex.objEquiv.symm (Pointwise.Prism.time k)),f.app _ (stdSimplex.objEquiv.symm (SimplexCategory.σ k)))) = _
    rw [v]
    exact Prod.ext r rfl
  obtain ⟨g,ga,gb⟩ := Shuffle.globalLift (project p) _ b e c
  have t : (swapOut K P ≫ g) ≫ project p = encode B := by rw [Category.assoc,gb];rfl
  obtain ⟨L,hl⟩ := decode (F := F) (swapOut K P ≫ g) (fun {n} x =>
    congrArg (fun z : Decor V n => z.1) (ConcreteCategory.congr_hom (NatTrans.congr_app t _) x))
  refine ⟨L,faithful ?_,faithful ?_⟩
  · rw [encode_change,hl]
    exact ga
  · rw [encode_post,hl,t]

variable {o : Index n}
abbrev Panel (o : Index n) (U : SSet.{u+1}) := (horn n.len o : SSet) ⟶ total U
structure Patch (o : Index n) (z : Frame.{u} n) (U : SSet.{u+1}) where
  map : Panel o U
  rows : ∀ (f : n ⟶ n), Missing o f → Full (face z f) U
  spec : ∀ f h, (⟨_,rows f h⟩ : Decor U n) = map.app _ (inHorn f h)

namespace Patch
variable (D : Patch o z U)
lemma ticks {f : n ⟶ n} (g : Fixes f s) (h : Admissible a b s) :
    tick (face z f) a = tick z a ∧ tick (face z f) b = tick z b := by
  change tick z (f.toOrderHom a) = _ ∧ tick z (f.toOrderHom b) = _
  rw [g 0 _ (h.2 0).1,g 0 _ (h.2 0).2.1];simp

def atFace (h : Admissible a b s) (i : tick z a = 0) (j : tick z b = 1)
    (f : n ⟶ n) (d : Missing o f) (g : Fixes f s) : Line z U (f.toOrderHom a) m :=
  (D.rows f d).get h ((ticks g h).1.trans i) ((ticks g h).2.trans j) trivial

lemma matchFace (h : Admissible a b s) i j {f g : n ⟶ n} (d : Missing o f) (e : Missing o g)
    (u : Fixes f s) (v : Fixes g s) (w : f ≫ g = f) :
    HEq (D.atFace h i j f d u) (D.atFace h i j g e v) := by
  have hx : (horn n.len o : SSet.{u+1}).map f.op (inHorn g e) = inHorn f d :=
    Subtype.ext (congrArg (fun k : n ⟶ n => stdSimplex.objEquiv.symm k) w)
  have q : (⟨_,D.rows f d⟩ : Decor U n) =
      (total U).map f.op ⟨_,D.rows g e⟩ := by
    rw [D.spec,D.spec,← NatTrans.naturality_apply,hx]
  refine HEq.trans (get_eq q h h rfl rfl rfl _ _ ((ticks (z := face z g) u h).1.trans ((ticks v h).1.trans i)) ((ticks (z := face z g) u h).2.trans ((ticks v h).2.trans j))) ?_
  exact get_eq (x := ⟨_,D.rows g e⟩) rfl (admissible_image f h) h
    (u 0 _ (h.2 0).1) (u 0 _ (h.2 0).2.1) (fix_image u) _ _ _ _

lemma readExists (h : Admissible a b s) i j (v : Visible o s) :
    ∃ y : Line z U a m, ∀ f d g, HEq y (D.atFace h i j f d g) := by
  obtain ⟨f,d,g,w⟩ := adapted h v
  have aux {x : Index n} (e : x = a) (y : Line z U x m) :
      ∃ t : Line z U a m, HEq t y := by subst x;exact ⟨y,HEq.rfl⟩
  obtain ⟨t,ht⟩ := aux (g 0 _ (h.2 0).1) (D.atFace h i j f d g)
  exact ⟨t,fun r e k => ht.trans (D.matchFace h i j d e g k (w r k))⟩

def read (h : Admissible a b s) i j v := (D.readExists h i j v).choose
lemma read_eq (h : Admissible a b s) i j v {f : n ⟶ n} d (g : Fixes f s) :
    HEq (D.read h i j v) (D.atFace h i j f d g) :=
  (D.readExists h i j v).choose_spec _ d g

lemma transferNat {x : Index n} (ex : x = a) (α : l ⟶ m)
    {f : Line z U a m} {g : Line z U a l} {p : Line z U x m} {q : Line z U x l}
    (h : HEq f p) (k : HEq g q)
    (e : ∀ y, q ((z.1.ob x).val.map α.op y) = U.map α.op (p y)) :
    ∀ y, g ((z.1.ob a).val.map α.op y) = U.map α.op (f y) := by
  subst x; cases h; cases k;exact e

lemma transferLow {x y : Index n} (ex : x = a) (ey : y = b)
    {f : Line z U a m} {g : Line z U b m} {p : Line z U x m} {q : Line z U y m}
    {v : Input z a m → Input z b m} {w : Input z x m → Input z y m}
    (h : HEq f p) (k : HEq g q) (r : HEq w v)
    (e : ∀ t, p t = q (w t)) : ∀ t, f t = g (v t) := by
  subst x;subst y;cases h;cases k;cases r;exact e

def partialRows : Data z U (Visible o) where
  get := D.read
  nat h i j v _ α w := by
    obtain ⟨f,d,g,_⟩ := adapted h v
    exact transferNat (z := z) (g 0 _ (h.2 0).1) α
      (D.read_eq h i j v d g) (D.read_eq (preFlag h α) i j w d (fun _ => g _))
      ((D.rows f d).nat h _ _ trivial α trivial)
  low {a b c m s t r} h k g w i j l v u := by
    obtain ⟨f,d,q,_⟩ := adapted g v
    have lft : Fixes f s := show Fixes f _ from
      (fun t a ha => q t a (by rw [w t];exact Or.inl ha) : Fixes f _)
    have rgt : Fixes f t := show Fixes f _ from
      (fun t a ha => q t a (by rw [w t];exact Or.inr ha) : Fixes f _)
    have ea := lft 0 _ (h.2 0).1
    have eb := lft 0 _ (h.2 0).2.1
    exact transferLow (z := z) ea eb (D.read_eq g i l v d q) (D.read_eq k j l u d rgt)
      (row_congr (admissible_image f h) h rfl ea eb (fix_image lft))
      ((D.rows f d).low h k g w _ _ _ trivial trivial)
  high {a b c m s t r} h k g w i j l v u := by
    obtain ⟨f,d,q,_⟩ := adapted g v
    have lft : Fixes f s := fun t a ha => q t a (by rw [w t];exact Or.inl ha)
    have eq := (D.read_eq g i l v d q).trans
      ((heq_of_eq (funext ((D.rows f d).high h k g w
        ((ticks q g).1.trans i) ((ticks lft h).2.trans j) ((ticks q g).2.trans l) trivial trivial))).trans
        (D.read_eq h i j u d lft).symm)
    exact congrFun (eq_of_heq eq)

def Agrees {P : Domain n} (R : Full z U) (S : Data z U P) : Prop :=
  ∀ {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s) i j v,
    R.get h i j trivial = S.get h i j v

lemma agrees (p : U ⟶ V) (R : Full z V)
    (w : ∀ f d, push p (D.rows f d) = res f R) :
    Agrees R (push p D.partialRows) := by
  intro a b m s h i j v
  obtain ⟨f,d,g,_⟩ := adapted h v
  have e := D.read_eq h i j v d g
  have eq := FamilyOver.post_comp (p.app _) e
    (congrArg (fun t => Input z t m) (g 0 _ (h.2 0).1).symm)
  have l := (ticks (z := z) g h).1.trans i
  have r := (ticks (z := z) g h).2.trans j
  have k : HEq ((push p (D.rows f d)).get h l r trivial) (R.get h i j trivial) := by
    rw [w]
    exact get_eq (x := ⟨z,R⟩) rfl (admissible_image f h) h
      (g 0 _ (h.2 0).1) (g 0 _ (h.2 0).2.1) (fix_image g) l r i j
  exact (eq_of_heq (eq.trans k)).symm

lemma recover (S : Full z U) (e : Agrees S D.partialRows) :
    (horn n.len o).ι ≫ SSet.yonedaEquiv.symm (show (total U).obj (op n) from ⟨z,S⟩) = D.map := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro t
  let f : m.unop ⟶ n := stdSimplex.objEquiv t.val
  have vis : ∃ j, j ≠ o ∧ ∀ x, f.toOrderHom x ≠ j := by
    obtain ⟨j,l,h⟩ := (mem_horn_iff_notMem_range _ _).mp t.property
    exact ⟨j,l,fun x w => h ⟨x,w⟩⟩
  obtain ⟨p,d,k⟩ := coverRange f vis
  have ze : (horn n.len o : SSet.{u+1}).map f.op (inHorn p d) = t := by
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext x : 3
    exact k x
  have hz : D.map.app _ t = (total U).map f.op ⟨_,D.rows p d⟩ := by
    rw [D.spec,← NatTrans.naturality_apply,ze]
  change (⟨_,res f S⟩ : Decor U m.unop) = D.map.app _ t
  rw [hz]
  apply decor_ext
  · change face z f = Shape.map f.op (Shape.map p.op z)
    rw [← ConcreteCategory.comp_apply,← Shape.map_comp,← op_comp,
      show f ≫ p = f from by ext x : 3;exact k x]
  intro a b l s h i j i' j'
  have v : Visible o (imageFlag f s) := by
    obtain ⟨t,l,a⟩ := vis
    exact ⟨t,l,by rintro _ ⟨x,_,hx⟩;exact a x hx⟩
  have g : Fixes p (imageFlag f s) := by rintro _ _ ⟨x,_,rfl⟩; exact k x
  exact (heq_of_eq (e (admissible_image f h) i j v)).trans
    (D.read_eq (admissible_image f h) i j v d g)
end Patch

open Patch
def Complete (p : U ⟶ V) (o : Index n) (z : Frame.{u} n) : Prop :=
  ∀ (D : Data z U (Visible o)) (R : Full z V), Agrees R (push p D) →
    ∃ S : Full z U, Agrees S D ∧ push p S = R

lemma hornOfComplete (p : U ⟶ V)
    (h : ∀ (d : ℕ) (k : Fin (d+1)) (z : Frame.{u} ⦋d⦌),
      Complete p k.castSucc (face z (SimplexCategory.σ k))) : HornLift p := by
  intro d k z b e a w
  let Z := face z (SimplexCategory.σ k)
  obtain ⟨R,er⟩ := place (SSet.yonedaEquiv b) e
  have br : b = SSet.yonedaEquiv.symm (show (total V).obj (op ⦋d+1⦌) from ⟨Z,R⟩) :=
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply];exact er.symm)
  subst b
  have sq (f : ⦋d+1⦌ ⟶ ⦋d+1⦌) (l : Missing k.castSucc f) :
      (project p).app _ (a.app _ (inHorn f l)) = (⟨_,res f R⟩ : Decor V _) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app w _) (inHorn f l)
  have data (f : ⦋d+1⦌ ⟶ ⦋d+1⦌) (l : Missing k.castSucc f) :
      ∃ r : Full (face Z f) U, (⟨_,r⟩ : Decor U _) = a.app _ (inHorn f l) :=
    place _ (congrArg (fun t : Decor V _ => t.1) (sq f l))
  choose r hr using data
  let D : Patch k.castSucc Z U := ⟨a,r,hr⟩
  have agr : Agrees R (push p D.partialRows) := by
    apply D.agrees
    intro f l
    have u := sq f l
    rw [← hr] at u
    exact eq_of_heq (Sigma.mk.inj u).2
  obtain ⟨S,hs,hp⟩ := h d k z D.partialRows R agr
  refine ⟨_,D.recover S hs,?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact congrArg (Sigma.mk Z) hp
end GeoVolumeTwo.MotMappingColimits.Rows

namespace GeoVolumeTwo.MotMappingColimits.Rows
open HomotopicalAlgebra
open GeoVolumeTwo.Mot MotMappingCore MotMappingExistence.Crossing SSet
open LongHom Patch
open Limit.Decoration (Frame Shape tick face frame)
variable {n m l : SimplexCategory} {U V : SSet.{u+1}} {z : Frame.{u} n}
  {a b c o : Index n} {s t r : Flag n m}

abbrev PartialData (z : Frame.{u} n) (U : SSet.{u+1}) (o : Index n) := Data z U (Visible o)
variable (D : PartialData z U o)

lemma oneOf {x : Fin 2} (e : x ≠ 0) : x = 1 := by omega

def across (h : Admissible a b s) (i : tick z a = 0) (j : tick z b = 1)
    (d : Cut o a b s) (x : Input z a m) : U.obj (op m) :=
  if w : tick z d.j = 0 then D.get (d.rhs h) w j d.right (row z.1 (d.lhs h) x)
  else D.get (d.lhs h) i (oneOf w) d.left x

lemma across_le (h : Admissible a b s) i j (d e : Cut o a b s) (l : d.j ≤ e.j) x :
    across D h i j d x = across D h i j e x := by
  have v : Visible o (part s d.j e.j) := by
    obtain ⟨k,u,w⟩ := e.left
    exact ⟨k,u,fun t h' => w t ⟨h'.1,((h.2 0).2.2 (d.mem 0)).1.trans h'.2.1,h'.2.2⟩⟩
  have mid := part_ok h.1 d.mem e.mem l
  have L := part_join s ((h.2 0).2.2 (d.mem 0)).1 l
  have R := part_join s l ((h.2 0).2.2 (e.mem 0)).2
  unfold across
  split_ifs with hd he he
  · rw [D.low mid (e.rhs h) (d.rhs h) R hd he j d.right e.right]
    exact congrArg (D.get (e.rhs h) he j e.right)
      (z.1.comp _ _ _ _ _ _ _ (d.lhs h) mid (e.lhs h) L x).symm
  · rw [D.high mid (e.rhs h) (d.rhs h) R hd (oneOf he) j d.right v,
        D.low (d.lhs h) mid (e.lhs h) L i hd (oneOf he) e.left v]
  · have w : tick z d.j ≤ tick z e.j := (stdSimplex.objEquiv z.2).toOrderHom.monotone l
    exact False.elim (hd (le_antisymm (w.trans_eq he) (Fin.zero_le _)))
  · exact (D.high (d.lhs h) mid (e.lhs h) L i (oneOf hd) (oneOf he) e.left d.left x).symm

lemma across_eq (h : Admissible a b s) i j (d e : Cut o a b s) x :
    across D h i j d x = across D h i j e x := by
  rcases le_total d.j e.j with w|w
  · exact across_le D h i j d e w x
  · exact (across_le D h i j e d w x).symm

lemma across_nat (h : Admissible a b s) i j (d : Cut o a b s) (f : l ⟶ m)
    (e : Cut o a b (s ∘ f.toOrderHom)) x :
    across D (preFlag h f) i j e ((z.1.ob a).val.map f.op x) =
      U.map f.op (across D h i j d x) := by
  rw [across_eq D _ _ _ e (d.restrict f)]
  unfold across
  by_cases w : tick z d.j = 0
  · rw [dite_eq_left (show tick z (d.restrict f).j = 0 from w),dite_eq_left w]
    have t := row_nat z.1 (d.lhs h) f ((d.restrict f).lhs (preFlag h f)) x
    erw [t]
    exact D.nat (d.rhs h) w j d.right f (d.restrict f).right _
  · rw [dite_eq_right (show tick z (d.restrict f).j ≠ 0 from w),dite_eq_right w]
    exact D.nat (d.lhs h) i (oneOf w) d.left f (d.restrict f).left _

lemma sides_join (h : Admissible a b s) (d : Cut o a b s) :
    ∀ t, s t = part s a d.j t ∪ part s d.j b t := by
  intro t
  rw [← part_join s ((h.2 0).2.2 (d.mem 0)).1 ((h.2 0).2.2 (d.mem 0)).2]
  exact (Set.inter_eq_left.mpr (h.2 t).2.2).symm

lemma across_visible (h : Admissible a b s) i j (d : Cut o a b s) (v : Visible o s) x :
    across D h i j d x = D.get h i j v x := by
  unfold across
  split_ifs with w
  · exact (D.low (d.lhs h) (d.rhs h) h (sides_join h d) i w j v d.right x).symm
  · exact (D.high (d.lhs h) (d.rhs h) h (sides_join h d) i (oneOf w) j v d.left x).symm

lemma across_push (p : U ⟶ V) (R : Full z V) (w : Agrees R (push p D))
    (h : Admissible a b s) i j (d : Cut o a b s) x :
    p.app _ (across D h i j d x) = R.get h i j trivial x := by
  unfold across
  split_ifs with e
  · rw [R.low (d.lhs h) (d.rhs h) h (sides_join h d) i e j trivial trivial,
      w _ _ _ d.right];rfl
  · rw [R.high (d.lhs h) (d.rhs h) h (sides_join h d) i (oneOf e) j trivial trivial,
      w _ _ _ d.left];rfl

/-- The part of the cube determined by a split into two visible flags. -/
def known (o a b : Index n) : (cube.{u} a b).Subcomplex where
  obj _ := {x | Nonempty (Cut o a b x.down.val)}
  map f _ h := h.map fun d => d.restrict f.unop

def source (z : Frame.{u} n) (a : Index n) := up (z.1.ob a).val

def onKnown (a b : Index n) (i : tick z a = 0) (j : tick z b = 1) :
    (known o a b : SSet) ⊗ source z a ⟶ U where
  app _ := ↾fun x => across D x.1.val.down.property i j (Classical.choice x.1.property) x.2.down
  naturality := by
    intro m l f
    ext x
    exact across_nat D x.1.val.down.property i j _ f.unop _ x.2.down

def asMap (R : Full z V) (a b : Index n) (i : tick z a = 0) (j : tick z b = 1) :
    cube a b ⊗ source z a ⟶ V where
  app _ := ↾fun x => R.get x.1.down.property i j trivial x.2.down
  naturality := by
    intro m l f
    ext x
    exact R.nat x.1.down.property i j trivial f.unop trivial _

def Reads (g : cube a b ⊗ source z a ⟶ U) (h : Admissible a b s) (x : Input z a m) :=
  g.app (op m) (⟨⟨s,h⟩⟩,⟨x⟩)

lemma reads_nat (g : cube a b ⊗ source z a ⟶ U) (h : Admissible a b s) (f : l ⟶ m) x :
    Reads g (preFlag h f) ((z.1.ob a).val.map f.op x) = U.map f.op (Reads g h x) := by
  let v : (cube a b ⊗ source z a).obj (op m) := (⟨⟨s,h⟩⟩,⟨x⟩)
  exact NatTrans.naturality_apply g f.op v

structure Sol (p : U ⟶ V) (R : Full z V) (a b : Index n)
    (i : tick z a = 0) (j : tick z b = 1) where
  val : cube a b ⊗ source z a ⟶ U
  fac : val ≫ p = asMap R a b i j
  cut : ∀ {m} {s : Flag n m} (h : Admissible a b s) (d : Cut o a b s) x,
    Reads val h x = across D h i j d x

variable {D} {p : U ⟶ V} {R : Full z V}

lemma solve [Fibration p] (e : Agrees R (push p D)) (a b : Index n)
    (i : tick z a = 0) (j : tick z b = 1)
    (ha : anodyneExtensions (known.{u+1} o a b).ι) : Nonempty (Sol D p R a b i j) := by
  have := ha.whiskerRight (source z a) p ((HomotopicalAlgebra.fibration_iff p).mp inferInstance)
  have sq : CommSq (onKnown D a b i j) ((known o a b).ι ▷ source z a) p (asMap R a b i j) := by
    constructor
    ext m x
    exact across_push D p R e x.1.val.down.property i j (Classical.choice x.1.property) x.2.down
  refine ⟨sq.lift,sq.fac_right,?_⟩
  intro m s h d x
  let y : ((known o a b : SSet) ⊗ source z a).obj (op m) := (⟨⟨⟨s,h⟩⟩,⟨d⟩⟩,⟨x⟩)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left _) y).trans
    (across_eq D h i j _ d x)

lemma Sol.visible {i j} (G : Sol D p R a b i j) (h : Admissible a b s) (v : Visible o s) x :
    Reads G.val h x = D.get h i j v x :=
  (G.cut h (atStart h v) x).trans (across_visible D h i j _ v x)

lemma Sol.over {i j} (G : Sol D p R a b i j) (h : Admissible a b s) x :
    p.app _ (Reads G.val h x) = R.get h i j trivial x := by
  let y : (cube a b ⊗ source z a).obj (op m) := (⟨⟨s,h⟩⟩,⟨x⟩)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app G.fac (op m)) y

abbrev last (n : SimplexCategory) := Fin.last n.len

lemma splitCut (h : Admissible a b s) (k : Admissible b c t)
    (w : ∀ q, r q = s q ∪ t q) (v : Visible o s) (u : Visible o t) :
    ∃ d : Cut o a c r, d.j = b := by
  obtain ⟨hl,hr⟩ := parts_of_union h k w
  exact ⟨⟨b,fun q => by rw [w];exact Or.inl (h.2 q).2.1,
    hl.symm ▸ v,hr.symm ▸ u⟩,rfl⟩

lemma part_has (_h : Admissible a b s) (x : Index n) (v : ∀ q, x ∈ s q)
    (hx : x < b) (ho : o < b) (w : ∃ y, y ≠ o ∧ y < x) : Nonempty (Cut o a b s) := by
  obtain ⟨y,ne,l⟩ := w
  exact ⟨⟨x,v,⟨b,ho.ne',fun _ u => hx.not_ge u.2.2⟩,⟨y,ne,fun _ u => l.not_ge u.2.1⟩⟩⟩

lemma visibleTop (h : Admissible 0 (last n) s) (v : Visible o s) :
    ∃ j, 0 < j ∧ j < last n ∧ j ≠ o ∧ ∀ q, j ∉ s q := by
  obtain ⟨j,e,w⟩ := v
  refine ⟨j,Fin.pos_of_ne_zero ?_,Fin.lt_last_iff_ne_last.mpr ?_,e,w⟩
  · rintro rfl; exact w 0 (h.2 0).1
  · intro eq; exact w 0 (eq.symm ▸ (h.2 0).2.1)

lemma cut_cases (h : Admissible 0 (last n) s) (d : Cut o 0 (last n) s) :
    Visible o s ∨ (0 < d.j ∧ d.j < last n) := by
  by_cases u : d.j = 0
  · left
    obtain ⟨x,l,w⟩ := d.right
    exact ⟨x,l,fun t hx => w t ⟨hx,u.symm ▸ (h.2 t).2.2 hx⟩⟩
  by_cases v : d.j = last n
  · left
    obtain ⟨x,l,w⟩ := d.left
    exact ⟨x,l,fun t hx => w t ⟨hx,v.symm ▸ (h.2 t).2.2 hx⟩⟩
  exact .inr ⟨Fin.pos_of_ne_zero u,Fin.lt_last_iff_ne_last.mpr v⟩

lemma inner_top (l : 0 < o) (r : o < last n) :
    anodyneExtensions (known.{u} o 0 (last n)).ι := by
  have eq : known.{u} o 0 (last n) = box 0 (last n) o := by
    ext m x
    constructor
    · rintro ⟨d⟩
      rcases cut_cases x.down.property d with h|⟨a,b⟩
      · obtain ⟨j,h,k,e,w⟩ := visibleTop x.down.property h
        exact ⟨j,h,k,.inr ⟨e,w⟩⟩
      · exact ⟨_,a,b,.inl d.mem⟩
    · exact fun h => hasCut l r x.down.property (.inr (.inr h))
  rw [eq]
  exact HornBox.inner l r

lemma outer_top {e : Index n} (he : e.val = 1) (l : e < last n) :
    anodyneExtensions (known.{u} (0 : Index n) 0 (last n)).ι := by
  have eq : known.{u} (0 : Index n) 0 (last n) = HornBox.outer 0 (last n) e := by
    ext m x
    constructor
    · rintro ⟨d⟩
      rcases cut_cases x.down.property d with h|⟨a,b⟩
      · obtain ⟨j,h,k,_,w⟩ := visibleTop x.down.property h
        exact ⟨j,h,k,.inr w⟩
      · by_cases w : d.j = e
        · obtain ⟨j,ne,t⟩ := d.right
          have p : d.j ≤ j := w.symm ▸ (show e ≤ j by exact Fin.le_def.mpr (he.trans_le (Nat.succ_le_of_lt (Fin.pos_of_ne_zero ne))))
          exact ⟨j,Fin.pos_of_ne_zero ne,Fin.lt_last_iff_ne_last.mpr (fun eq =>
            t 0 ⟨eq.symm ▸ (x.down.property.2 0).2.1,p,Fin.le_last _⟩),
            .inr (fun q h => t q ⟨h,p,Fin.le_last _⟩)⟩
        · exact ⟨d.j,a,b,.inl ⟨w,d.mem⟩⟩
    · rintro ⟨j,h,k,⟨w,v⟩|v⟩
      · exact part_has x.down.property j v k (h.trans k) ⟨e,by exact (Fin.pos_iff_ne_zero.mp (show 0 < e from Fin.lt_def.mpr he.ge)),by have L := Fin.lt_def.mp h; have W := mt Fin.ext w; exact Fin.lt_def.mpr (by omega)⟩
      · exact ⟨atStart x.down.property ⟨j,h.ne',v⟩⟩
  rw [eq]
  exact HornBox.outer_anodyne (show 0 < e from Fin.lt_def.mpr he.ge) l

lemma short (h : ∀ {m} {s : Flag n m}, Admissible a b s → Visible o s) :
    anodyneExtensions (known.{u} o a b).ι := by
  have e : known.{u} o a b = ⊤ := by
    apply top_unique
    exact fun _ x _ => ⟨atStart x.down.property (h x.down.property)⟩
  rw [e]
  exact anodyneExtensions.of_isIso _

lemma Sol.low {i l} (G : Sol D p R a c i l) (h : Admissible a b s) (k : Admissible b c t)
    (g : Admissible a c r) (w : ∀ q, r q = s q ∪ t q) (j : tick z b = 0)
    (v : Visible o s) (u : Visible o t) x :
    Reads G.val g x = D.get k j l u (row z.1 h x) := by
  obtain ⟨hl,hr⟩ := parts_of_union h k w
  subst s t
  let d : Cut o a c r := ⟨b,fun q => ((h.2 q).2.1).1,v,u⟩
  rw [G.cut g d]
  unfold across
  rw [dite_eq_left (show tick z d.j = 0 from j)]

lemma Sol.high {i l} (G : Sol D p R a c i l) (h : Admissible a b s) (k : Admissible b c t)
    (g : Admissible a c r) (w : ∀ q, r q = s q ∪ t q) (j : tick z b = 1)
    (v : Visible o s) (u : Visible o t) x :
    Reads G.val g x = D.get h i j v x := by
  obtain ⟨hl,hr⟩ := parts_of_union h k w
  subst s t
  let d : Cut o a c r := ⟨b,fun q => ((h.2 q).2.1).1,v,u⟩
  rw [G.cut g d]
  unfold across
  rw [dite_eq_right (show tick z d.j ≠ 0 from j ▸ (by decide : (1 : Fin 2) ≠ 0))]

def edgeFlag (e : Index n) (m : SimplexCategory) : Flag n m := fun _ => {0,e}
lemma edge (e : Index n) (m : SimplexCategory) : Admissible 0 e (edgeFlag e m) := by
  refine ⟨fun _ _ _ => le_rfl,fun q => ⟨by simp [edgeFlag],by simp [edgeFlag],?_⟩⟩
  rintro x (rfl|h)
  · exact ⟨le_rfl,Fin.zero_le _⟩
  · change x = e at h
    exact ⟨Fin.zero_le _,h.le⟩

def prepend (e : Index n) (s : Flag n m) : Flag n m := fun q => edgeFlag e m q ∪ s q
lemma prep {e : Index n} (h : Admissible e b s) : Admissible 0 b (prepend e s) := by
  refine ⟨fun _ _ l => Set.union_subset_union le_rfl (h.1 l),fun q =>
    ⟨Or.inl ((edge e m).2 q).1,Or.inr (h.2 q).2.1,?_⟩⟩
  rintro x (u|v)
  · exact ⟨Fin.zero_le _,(((edge e m).2 q).2.2 u).2.trans ((h.2 q).2.2 (h.2 q).1).2⟩
  · exact ⟨Fin.zero_le _,((h.2 q).2.2 v).2⟩

lemma prep_vis {e : Index n} (h : Admissible e b s) (v : Visible 0 s) : Visible 0 (prepend e s) := by
  obtain ⟨x,l,w⟩ := v
  refine ⟨x,l,fun q => ?_⟩
  rintro ((a|a)|u)
  · exact l a
  · change x = e at a
    exact w q (a.symm ▸ (h.2 q).1)
  · exact w q u

section Extra
variable {e : Index n} {i : tick z 0 = 0} {j : tick z e = 0} {l' : tick z (last n) = 1}
  {A : PartialData z U 0} (G : Sol A p R 0 (last n) i l')
  (inv : ∀ m, Function.Bijective (row z.1 (edge e m)))

def extra (h : Admissible e (last n) s) (y : Input z e m) :=
  Reads G.val (prep h) ((Equiv.ofBijective _ (inv m)).symm y)

lemma extra_row (h : Admissible e (last n) s) x :
    extra G inv h (row z.1 (edge e m) x) = Reads G.val (prep h) x := by
  unfold extra
  exact congrArg _ ((Equiv.ofBijective _ (inv m)).symm_apply_apply x)

def extraMap : cube e (last n) ⊗ source z e ⟶ U where
  app _ := ↾fun x => extra G inv x.1.down.property x.2.down
  naturality := by
    intro m l f
    ext x
    have h := x.1.down.property
    change extra G inv (preFlag h f.unop) ((z.1.ob e).val.map f x.2.down) =
      U.map f (extra G inv h x.2.down)
    obtain ⟨y,hy⟩ := (inv m.unop).surjective x.2.down
    erw [← hy,← row_nat z.1 (edge e m.unop) f.unop (edge e l.unop),extra_row,extra_row]
    exact reads_nat G.val (prep h) f.unop y

def derived (j : tick z e = 0) : Sol A p R e (last n) j l' where
  val := extraMap G inv
  fac := by
    ext m x
    have h := x.1.down.property
    change p.app m (extra G inv h x.2.down) = R.get h j l' trivial x.2.down
    obtain ⟨y,hy⟩ := (inv m.unop).surjective x.2.down
    rw [← hy, extra_row,G.over]
    exact R.low (edge e _) h (prep h) (fun _ => rfl) i j l' trivial trivial y
  cut := by
    intro m s h d y
    obtain ⟨x,rfl⟩ := (inv m).surjective y
    change extra G inv h _ = _
    rw [extra_row]
    have w : ∀ q, prepend e s q = prepend e (part s e d.j) q ∪ part s d.j (last n) q := by
      intro q
      unfold prepend
      rw [Set.union_assoc,← sides_join h d q]
    have v := prep_vis (d.lhs h) d.left
    unfold across
    split_ifs with u
    · rw [G.low (prep (d.lhs h)) (d.rhs h) (prep h) w u v d.right]
      exact congrArg (A.get (d.rhs h) u l' d.right)
        (z.1.comp _ _ _ _ _ _ _ (edge e _) (d.lhs h) (prep (d.lhs h)) (fun _ => rfl) x)
    · rw [G.high (prep (d.lhs h)) (d.rhs h) (prep h) w (oneOf u) v d.right]
      exact A.low (edge e _) (d.lhs h) (prep (d.lhs h)) (fun _ => rfl) i j (oneOf u)
        v d.left x
end Extra

abbrev Table (D : PartialData z U o) (p : U ⟶ V) (R : Full z V) :=
  ∀ a b i j, Sol D p R a b i j

def Linked (T : Table D p R) : Prop :=
  ∀ {a b c : Index n} {m} {s t r : Flag n m}
    (h : Admissible a b s) (k : Admissible b c t) (g : Admissible a c r),
    (∀ q, r q = s q ∪ t q) → a < b → b < c → ¬Visible o t →
    ∀ i l, ∃ j, ∀ x, Reads (T a c i l).val g x = Reads (T b c j l).val k (row z.1 h x)

lemma assemble (ho : o < last n) (T : Table D p R) (w : Linked T) :
    ∃ S : Full z U, Agrees S D ∧ push p S = R := by
  let S : Full z U := {
    get := fun {a b _ _} h i j _ => Reads (T a b i j).val h
    nat := fun h _ _ _ _ f _ x => reads_nat _ h f x
    low := by
      intro a b c m s t r h k g u i j l _ _ x
      by_cases d : a = b
      · subst b
        have eq : r = t := by
          funext q
          rw [u q,singletonFlag h q,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr (k.2 q).1)]
        subst r
        have id : row z.1 h x = x := z.1.unit _ _ _ h (singletonFlag h) x
        rw [id]
      have ab := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 d
      have bc := lt_of_le_of_ne ((k.2 0).2.2 (k.2 0).1).2 (by
        intro e; subst c; exact (by decide : (0 : Fin 2) ≠ 1) (j.symm.trans l))
      have v : Visible o s := ⟨last n,ho.ne',fun q y =>
        (bc.trans_le (Fin.le_last _)).not_ge ((h.2 q).2.2 y).2⟩
      by_cases y : Visible o t
      · exact ((T a c i l).low h k g u j v y x).trans ((T b c j l).visible k y _).symm
      · exact (w h k g u ab bc y i l).choose_spec x
    high := by
      intro a b c m s t r h k g u i j l _ _ x
      by_cases d : b = c
      · subst c
        have eq : r = s := by
          funext q
          rw [u q,singletonFlag k q,Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (h.2 q).2.1)]
        subst r
        rfl
      have ab := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 (by
        intro e; subst b; exact (by decide : (0 : Fin 2) ≠ 1) (i.symm.trans j))
      have bc := lt_of_le_of_ne ((k.2 0).2.2 (k.2 0).1).2 d
      have v : Visible o s := ⟨last n,ho.ne',fun q y =>
        (bc.trans_le (Fin.le_last _)).not_ge ((h.2 q).2.2 y).2⟩
      by_cases y : Visible o t
      · exact ((T a c i l).high h k g u j v y x).trans ((T a b i j).visible h v _).symm
      · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) ((w h k g u ab bc y i l).choose.symm.trans j))
  }
  refine ⟨S,?_,?_⟩
  · intro a b m s h i j v
    exact funext ((T a b i j).visible h v)
  · apply data_ext
    intro a b m s h i j v
    exact funext ((T a b i j).over h)

lemma inner_complete [Fibration p] (lo : 0 < o) (hi : o < last n) : Complete p o z := by
  intro A B agr
  have ex : ∀ a b i j, Nonempty (Sol A p B a b i j) := by
    intro a b i j
    apply solve agr
    by_cases e : a = 0 ∧ b = last n
    · obtain ⟨rfl,rfl⟩ := e
      exact inner_top lo hi
    · exact short fun h => shortVisible lo hi h (not_and_or.mp e)
  apply assemble hi (fun a b i j => Classical.choice (ex a b i j))
  intro a b c m s t r h k g u ab bc y
  exact False.elim (y (shortVisible lo hi k (.inl ((Fin.zero_le _).trans_lt ab).ne')))

lemma first_pos {e : Index n} (he : e.val = 1) : 0 < e := Fin.lt_def.mpr he.ge

lemma after_zero {e : Index n} (he : e.val = 1) (l : 0 < b) : e ≤ b :=
  Fin.le_def.mpr (he.trans_le (Nat.succ_le_of_lt l))

lemma edge_unique {e : Index n} (he : e.val = 1) (h : Admissible 0 e s) :
    s = edgeFlag e m := by
  funext q
  ext x
  constructor
  · intro w
    rcases (Fin.zero_le x).eq_or_lt with rfl|l
    · exact Or.inl rfl
    · exact Or.inr (le_antisymm ((h.2 q).2.2 w).2 (after_zero he l))
  · rintro (hx|hx)
    · exact (show x = 0 from hx).symm ▸ (h.2 q).1
    · exact (show x = e from hx).symm ▸ (h.2 q).2.1

lemma forced {e : Index n} (he : e.val = 1) (h : Admissible b c t)
    (l : 0 < b) (w : ¬Visible 0 t) : b = e ∧ c = last n := by
  constructor
  · exact le_antisymm (le_of_not_gt fun u =>
      w ⟨e,(first_pos he).ne',fun q y => u.not_ge ((h.2 q).2.2 y).1⟩) (after_zero he l)
  · exact le_antisymm (Fin.le_last _) (le_of_not_gt fun u =>
      w ⟨last n,(l.trans_le (Fin.le_last _)).ne',fun q y => u.not_ge ((h.2 q).2.2 y).2⟩)

lemma outer_complete [Fibration p] {e : Index n} (he : e.val = 1)
    (time : tick z 0 = tick z e) (inv : ∀ m, Function.Bijective (row z.1 (edge e m))) :
    Complete p 0 z := by
  intro A B agr
  have hi := (first_pos he).trans_le (Fin.le_last _)
  have ends (a b : Index n) (i : tick z a = 0) (j : tick z b = 1) :
      tick z 0 = 0 ∧ tick z (last n) = 1 := by
    have mo : Monotone (tick z) := (stdSimplex.objEquiv z.2).toOrderHom.monotone
    exact ⟨le_antisymm ((mo (Fin.zero_le a)).trans_eq i) (Fin.zero_le _),
      le_antisymm (Fin.le_last _) (j.symm.trans_le (mo (Fin.le_last _)))⟩
  by_cases endpts : tick z 0 = 0 ∧ tick z (last n) = 1
  case neg =>
    apply assemble hi (fun a b i j => False.elim (endpts (ends a b i j)))
    intro a b c m s t r h k g u ab bc y i l
    exact False.elim (endpts (ends a c i l))
  obtain ⟨i,l⟩ := endpts
  have j := time.symm.trans i
  have el : e < last n := lt_of_le_of_ne (Fin.le_last _) (fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (j.symm.trans ((congrArg (tick z) h).trans l)))
  obtain ⟨G⟩ := solve agr 0 (last n) i l (outer_top he el)
  let H := derived G inv j
  have ex : ∀ a b i' j', ∃ F : Sol A p B a b i' j',
      (a = 0 → b = last n → HEq F G) ∧ (a = e → b = last n → HEq F H) := by
    intro a b i' j'
    by_cases d : a = 0 ∧ b = last n
    · obtain ⟨rfl,rfl⟩ := d
      exact ⟨G,fun _ _ => HEq.rfl,fun h => False.elim ((first_pos he).ne h)⟩
    by_cases f : a = e ∧ b = last n
    · obtain ⟨ha,hb⟩ := f
      subst a b
      exact ⟨H,fun h => False.elim ((first_pos he).ne' h),fun _ _ => HEq.rfl⟩
    have v : ∀ {m} {s : Flag n m}, Admissible a b s → Visible 0 s := by
      intro m s h
      by_cases y : b = last n
      · have lt := Fin.pos_of_ne_zero (show a ≠ 0 from fun u => d ⟨u,y⟩)
        exact by_contra fun w => f (forced he h lt w)
      · exact ⟨last n,hi.ne',fun q u =>
          (Fin.lt_last_iff_ne_last.mpr y).not_ge ((h.2 q).2.2 u).2⟩
    obtain ⟨F⟩ := solve agr a b i' j' (short v)
    exact ⟨F,fun h k => False.elim (d ⟨h,k⟩),fun h k => False.elim (f ⟨h,k⟩)⟩
  choose T ht using ex
  apply assemble hi T
  intro a b c m s t r h k g w ab bc y i' l'
  obtain ⟨hb,hc⟩ := forced he k ((Fin.zero_le _).trans_lt ab) y
  subst b c
  have ha : a = 0 := by
    by_contra u
    exact ab.not_ge (after_zero he (Fin.pos_of_ne_zero u))
  subst a
  have hs := edge_unique he h
  subst s
  have hr : r = prepend e t := funext w
  subst r
  refine ⟨j,fun x => ?_⟩
  rw [eq_of_heq ((ht 0 (last n) i l).1 rfl rfl),eq_of_heq ((ht e (last n) j l).2 rfl rfl)]
  exact (extra_row G inv k x).symm

lemma bij_row (X : CoherentSimplex KanComplex.{u} false n) (h : Admissible a b s)
    (e : a = b) : Function.Bijective (row X h) := by
  subst b
  have eq : row X h = id := funext (X.unit _ _ _ h (singletonFlag h))
  rw [eq]
  exact Function.bijective_id

lemma complete (p : U ⟶ V) [Fibration p] (d : ℕ) (k : Fin (d+1)) (z : Frame.{u} ⦋d⦌) :
    Complete p k.castSucc (face z (SimplexCategory.σ k)) := by
  by_cases h : k = 0
  · subst k
    let e : Index ⦋d+1⦌ := Fin.succ (0 : Fin (d+1))
    have eq : (SimplexCategory.σ (0 : Fin (d+1))).toOrderHom 0 =
        (SimplexCategory.σ (0 : Fin (d+1))).toOrderHom e := by rfl
    apply outer_complete (e := e) rfl
    · exact congrArg (tick z) eq
    · intro m
      exact bij_row z.1 (admissible_image (SimplexCategory.σ (0 : Fin (d+1))) (edge e m)) eq
  · exact inner_complete (show 0 < k.castSucc from Fin.lt_def.mpr (show 0 < k.val from (show 0 < k from Fin.pos_of_ne_zero h))) (Fin.castSucc_lt_last k)
end GeoVolumeTwo.MotMappingColimits.Rows

namespace GeoVolumeTwo.MotMappingColimits

theorem colimits : GeoVolumeTwo.Mot.MappingColimits.Expected.colimits.{u} := by
  apply colimitsOfFamilyLift
  intro K _ F d
  apply Rows.intervalOfHorn
  intro U V p _
  exact Rows.hornOfComplete p (Rows.complete p)

end GeoVolumeTwo.MotMappingColimits
