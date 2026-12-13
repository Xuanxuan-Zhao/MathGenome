import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFilteredStageCocone
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredTails

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotFilteredLimits
open GeoVolumeTwo.Mot SSet MotMappingCore MotMappingCore.LongHom MotMappingExistence
open MotMappingExistence.Crossing
namespace Stage
open Tails (Germ)

/-- A partial family of arrows with common source gives an arrow into the
reduced product. No values are needed outside the chosen tail. -/
def collect {I : Type u} [SemilatticeSup I] {A : Type u} {B : I → Type u}
    (k : I) (p : ∀ i, k ≤ i → A → B i) (x : A) : Germ B :=
  Germ.mk ⟨k,fun i e => p i e x⟩

lemma collectCongr {I : Type u} [SemilatticeSup I] {A A' : Type u} {B B' : I → Type u}
    {k k' : I} {p : ∀ i, k ≤ i → A → B i} {q : ∀ i, k' ≤ i → A' → B' i}
    (a : A = A') (b : ∀ i, B i = B' i)
    (e : ∀ i h g, HEq (p i h) (q i g)) :
    HEq (collect k p) (collect k' q) := by
  have t := funext b
  subst A' B'
  apply heq_of_eq
  funext x
  exact (Germ.eq _ _).mpr ⟨k ⊔ k',le_sup_left,le_sup_right,
    fun i _ h g => congrFun (eq_of_heq (e i h g)) x⟩

variable {κ : Cardinal.{u}} [reg : Fact κ.IsRegular] {J : SSet.{u+1}} [Small.{u} J.N]
  (h : FilteredAt κ J)
abbrev C (J : SSet.{u+1}) := Mapping J Spaces.{u}
abbrev K (J : SSet.{u+1}) := J ⊗ C J
abbrev ev (J : SSet.{u+1}) : K J ⟶ Spaces.{u} := uncurry (𝟙 (C J))
abbrev U (i : Tails.Index κ J) := (Tails.region i).toSSet ⊗ C J
abbrev startMap (i : Tails.Index κ J) : U i ⟶ Spaces.{u} :=
  (Tails.region i).ι ▷ C J ≫ ev J
abbrev finish (i : Tails.Index κ J) : K J ⟶ Spaces.{u} :=
  snd J (C J) ≫ Diagram.evaluate Spaces (Tails.tip h i)
abbrev endMap (i : Tails.Index κ J) : U i ⟶ Spaces.{u} :=
  snd _ (C J) ≫ Diagram.evaluate Spaces (Tails.tip h i)

/-- Evaluate each diagram along the stage cocone over its region. -/
def localPrism (i : Tails.Index κ J) :
    MappingCore.Prism (𝟙_ SSet) (startMap i) (endMap h i) := by
  let W := Δ[1] ⊗ (𝟙_ SSet.{u+1})
  let p := fst (U i) W
  let q := lift (p ≫ fst _ _) (snd (U i) W) ≫ (Tails.stagePrism h i).val
  refine ⟨lift q (p ≫ snd _ _) ≫ ev J,?_,?_⟩
  · ext n z
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (Tails.stagePrism h i).property.1 n)
      (show ((Tails.region i).toSSet ⊗ 𝟙_ SSet).obj n from (z.1.1,z.2))
    exact congrArg (fun j => (ev J).app n (j,z.1.2)) e
  · ext n z
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (Tails.stagePrism h i).property.2 n)
      (show ((Tails.region i).toSSet ⊗ 𝟙_ SSet).obj n from (z.1.1,z.2))
    exact congrArg (fun j => (ev J).app n (j,z.1.2)) e

variable {n m : SimplexCategory} {a b : Mot.Index n} {s : Flag n m}
abbrev firstStage (κ : Cardinal.{u}) [Fact κ.IsRegular] (z : At (K J) (𝟙_ SSet) n) :=
  (Tails.supported (J := J) κ (op n) z.1.1).choose

abbrev restrictAt (z : At (K J) (𝟙_ SSet) n) (i : Tails.Index κ J)
    (e : firstStage κ z ≤ i) : At (U i) (𝟙_ SSet) n :=
  ((⟨z.1.1,(Tails.supported (J := J) κ _ z.1.1).choose_spec i e⟩,z.1.2),z.2)

def send (z : At (K J) (𝟙_ SSet) n) (w : Admissible a b s)
    (l : time z a = 0) (r : time z b = 1) :
    Row (obj (ev J) z a) (obj (Tails.diagram (finish h)) z b) m :=
  collect (B := fun i => (obj (finish h i) z b).val.obj (op m)) (firstStage κ z)
    (fun i e => (decode (localPrism h i)).send (restrictAt z i e) w l r)

/-- The endpoint diagrams are global. Only the crossing rows need support.
Under reindexing, compare the local rows on the intersection of the two tails. -/
def bridge : Bridge (ev J) (Tails.diagram (finish h)) (𝟙_ SSet) where
  send z _ _ _ _ w l r := send h z w l r
  nat := by
    intro n z a b m s w l r t f x
    apply (Germ.eq _ _).mpr
    refine ⟨firstStage κ z,le_rfl,le_rfl,?_⟩
    intro i e _ _
    exact (decode (localPrism h i)).nat (restrictAt z i e) w l r f x
  reindex := by
    intro n z t f a b m s w l r
    unfold send
    apply collectCongr
    · exact congrArg (fun X : Space.{u} => X.val.obj (op m)) (obj_pull (ev J) z f a)
    · intro i
      exact congrArg (fun X : Space.{u} => X.val.obj (op m)) (obj_pull (finish h i) z f b)
    · intro i e g
      exact (decode (localPrism h i)).reindex (restrictAt z i g) f w l r
  before := by
    intro n z a b c m s t v w g d u l j r x
    apply (Germ.eq _ _).mpr
    refine ⟨firstStage κ z,le_rfl,le_rfl,?_⟩
    intro i e _ _
    exact (decode (localPrism h i)).before (restrictAt z i e) w g d u l j r x
  after := by
    intro n z a b c m s t v w g d u l j r x
    apply (Germ.eq _ _).mpr
    refine ⟨firstStage κ z,le_rfl,le_rfl,?_⟩
    intro i e _ _
    exact (decode (localPrism h i)).after (restrictAt z i e) w g d u l j r x

omit [Small.{u} J.N] in
lemma evalConst (j : J.obj (op n)) (x : Spaces.{u}.obj (op n)) :
    (ev J).app _ (j,(diagonal J Spaces).app _ x) = x := by
  have e : (J ◁ diagonal J Spaces.{u}) ≫ ev J = snd J Spaces := by
    rw [ev,← uncurry_natural_left,Category.comp_id,diagonal,uncurry_curry]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op n)) (show (J ⊗ Spaces.{u}).obj (op n) from (j,x))

abbrev liftAt (j : J.obj (op n)) (z : At Spaces.{u} (𝟙_ SSet) n) :
    At (K J) (𝟙_ SSet) n := ((j,(diagonal J Spaces).app _ z.1),z.2)

lemma finishConst (j : J.obj (op n)) (z : At Spaces.{u} (𝟙_ SSet) n)
    (i : Tails.Index κ J) :
    (finish h i).app _ (liftAt j z).1 = z.1 :=
  evalConst (J := J) ((SSet.const (X := C J) (Tails.tip h i)).app _
    ((diagonal J Spaces).app _ z.1)) z.1

lemma sendConst (j : J.obj (op n)) (z : At Spaces.{u} (𝟙_ SSet) n)
    (w : Admissible a b s) (l : time z a = 0) (r : time z b = 1) :
    HEq ((bridge h).send (liftAt j z) w l r)
      ((Tails.diagonalBridge (Tails.Index κ J)).send z w l r) := by
  change HEq (send h (liftAt j z) w l r)
    (collect (B := fun _ : Tails.Index κ J => (z.1.ob b).val.obj (op m))
      (Classical.arbitrary _) (fun _ _ => row z.1 w))
  unfold send
  apply collectCongr
  · exact congrArg (fun X : Spaces.{u}.obj (op n) => (X.ob a).val.obj (op m))
      (evalConst (J := J) j z.1)
  · intro i
    exact congrArg (fun X : Spaces.{u}.obj (op n) => (X.ob b).val.obj (op m))
      (finishConst h j z i)
  · intro i e _
    let y := restrictAt (liftAt j z) i e
    refine (readCross_heq y (localPrism h i) w l r).trans ?_
    have d : (localPrism h i).val.app _ y = z.1 :=
      evalConst (J := J) ((Tails.stagePrism h i).val.app _ (y.1.1,y.2)) z.1
    exact row_congr w w d rfl rfl rfl

/-- Equality on constant diagrams includes all flag actions, in every degree. -/
lemma cellConst (j : J.obj (op n)) (z : At Spaces.{u} (𝟙_ SSet) n) :
    cell (bridge h) (liftAt j z) = cell (Tails.diagonalBridge (Tails.Index κ J)) z := by
  let B := Tails.diagonalBridge (Tails.Index κ J)
  let y := liftAt j z
  have e : (ev J).app _ y.1 = z.1 := evalConst (J := J) j z.1
  have d : (Tails.diagram (finish h)).app _ y.1 = (Tails.power (Tails.Index κ J)).app _ z.1 :=
    congrArg Tails.simplex (funext (finishConst h j z))
  apply row_ext
  · funext i
    change choose (((ev J).app _ y.1).ob i) (((Tails.diagram (finish h)).app _ y.1).ob i)
      (time z i) = _
    rw [e,d]
    rfl
  intro a b m s w
  rcases cuts z w with ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩
  · exact (low (bridge h) y w l r).trans ((row_congr w w e rfl rfl rfl).trans
      (low B z w l r).symm)
  · exact (cross (bridge h) y w l r).trans ((sendConst h j z w l r).trans
      (cross B z w l r).symm)
  · exact (high (bridge h) y w l r).trans ((row_congr w w d rfl rfl rfl).trans
      (high B z w l r).symm)

def transposePath (P : Cell (K J) (𝟙_ SSet) ⟶ Spaces.{u}) : C J ⟶ Mapping Δ[1] (C J) :=
  curry (curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _))
    (lift (snd _ _ ≫ fst _ _) (toUnit _)) ≫ P))

lemma transposeEnds (P : MappingCore.Prism (𝟙_ SSet) (ev J) (Tails.diagram (finish h))) :
    transposePath P.val ≫ evalAt _ 1 0 = 𝟙 _ ∧
    transposePath P.val ≫ evalAt _ 1 1 = Tails.evaluate (Tails.tip h) ≫ diagonal J Spaces := by
  constructor
  · rw [← end_uncurry,transposePath,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry]
    ext n z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app P.property.1 n)
      (show (K J ⊗ 𝟙_ SSet).obj n from (z,PUnit.unit))
  · rw [← end_uncurry,transposePath,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,diagonal,uncurry_curry]
    ext n z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app P.property.2 n)
      (show (K J ⊗ 𝟙_ SSet).obj n from (z,PUnit.unit))

def path := transposePath (J := J) (encode (bridge h)).val

lemma ends :
    path h ≫ evalAt _ 1 0 = 𝟙 _ ∧
    path h ≫ evalAt _ 1 1 = Tails.evaluate (Tails.tip h) ≫ diagonal J Spaces :=
  transposeEnds h (encode (bridge h))

lemma constant :
    diagonal J Spaces ≫ path h =
      Tails.delta (Tails.Index κ J) ≫ (ihom Δ[1]).map (diagonal J Spaces) := by
  apply uncurry_injective
  rw [uncurry_natural_left,path,transposePath,uncurry_curry,uncurry_natural_right,Tails.delta,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,diagonal,uncurry_curry]
  ext n z
  exact cellConst h z.1 (z.2.2,z.2.1,PUnit.unit)
end Stage

/-- The concrete form for use in the filtered limit argument. -/
theorem stageCoconeDelta {κ : Cardinal.{u}} [Fact κ.IsRegular]
    {J : SSet.{u+1}} [Small.{u} J.N] (h : FilteredAt κ J) :
    ∃ L : Mapping J Spaces.{u} ⟶ Mapping Δ[1] (Mapping J Spaces.{u}),
      L ≫ evalAt _ 1 0 = 𝟙 _ ∧
      L ≫ evalAt _ 1 1 = Tails.evaluate (Tails.tip h) ≫ diagonal J Spaces ∧
      diagonal J Spaces ≫ L =
        Tails.delta (Tails.Index κ J) ≫ (ihom Δ[1]).map (diagonal J Spaces) :=
  ⟨Stage.path h,(Stage.ends h).1,(Stage.ends h).2,Stage.constant h⟩

theorem stageCocone : Expected.stageCocone.{u} := by
  intro κ reg J sm h I C D H w
  have e : decode H = Tails.diagonalBridge I := by
    apply Bridge.ext
    intro n z a b m s t i j x
    exact congrFun (eq_of_heq ((readCross_heq z H t i j).trans (w n z a b m s t i j))) x
  have d := encode_decode H
  rw [e] at d
  subst H
  exact stageCoconeDelta h
end GeoVolumeTwo.MotFilteredLimits
