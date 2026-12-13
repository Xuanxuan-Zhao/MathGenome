import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRotationSquares
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotRotation
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.Rotation

variable {A B C D : SSet.{u}} {f g h : A ⟶ B}

lemma sym (e : NaturallyEquivalent f g) : NaturallyEquivalent g f :=
  e.elim fun i => ⟨i.symm⟩

lemma join (e : NaturallyEquivalent f g) (d : NaturallyEquivalent g h) :
    NaturallyEquivalent f h :=
  e.elim fun i => d.elim fun j => ⟨i ≪≫ j⟩

lemma transport (p : Mapping A B ⟶ Mapping C D) {a b : C ⟶ D}
    (ha : p.app _ (Named f) = Named a) (hb : p.app _ (Named g) = Named b)
    (e : NaturallyEquivalent f g) : NaturallyEquivalent a b := by
  obtain ⟨i⟩ := e
  unfold NaturallyEquivalent
  rw [← ha, ← hb]
  exact ⟨(SSet.mapHomotopyCategory p).mapIso i⟩

lemma postName (f : A ⟶ B) (k : B ⟶ C) :
    ((ihom A).map k).app _ (Named f) = Named (f ≫ k) := by
  have e : name f ≫ (ihom A).map k = name (f ≫ k) := by
    unfold name
    rw [← curry_natural_right, Category.assoc]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) PUnit.unit

lemma preName (k : C ⟶ A) (f : A ⟶ B) :
    ((pre k).app B).app _ (Named f) = Named (k ≫ f) := by
  have e : name f ≫ (pre k).app B = name (k ≫ f) := by
    unfold name
    rw [curry_pre_app, ← Category.assoc, rightUnitor_naturality, Category.assoc]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) PUnit.unit

lemma postcompose (e : NaturallyEquivalent f g) (k : B ⟶ C) :
    NaturallyEquivalent (f ≫ k) (g ≫ k) :=
  transport _ (postName _ _) (postName _ _) e

lemma precompose (k : C ⟶ A) (e : NaturallyEquivalent f g) :
    NaturallyEquivalent (k ≫ f) (k ≫ g) :=
  transport _ (preName _ _) (preName _ _) e

lemma unname (x : Vertex (Mapping A B)) : ∃ f : A ⟶ B, Named f = x := by
  let t := SSet.const (X := 𝟙_ SSet) x
  refine ⟨(ρ_ A).inv ≫ uncurry t, ?_⟩
  unfold Named name
  rw [Iso.hom_inv_id_assoc, curry_uncurry]
  change (Mapping A B).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by ext x; simp, op_id,
    CategoryTheory.Functor.map_id]
  rfl

lemma invTransport {a b : Δ[1] ⟶ B} (e : NaturallyEquivalent a b)
    (h : Invertible a) : Invertible b := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x, join (sym e) hx⟩

lemma invPost {a : Δ[1] ⟶ B} (h : Invertible a) (k : B ⟶ C) :
    Invertible (a ≫ k) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨k.app _ x, by rw [← SSet.const_comp]; exact postcompose hx k⟩

lemma invReflect {k : B ⟶ C} (e : CategoricalEquivalence k) (a : Δ[1] ⟶ B) :
    Invertible (a ≫ k) ↔ Invertible a := by
  obtain ⟨l,hl,_⟩ := e
  constructor
  · intro ha
    apply invTransport _ (invPost ha l)
    simpa using precompose a hl
  · exact fun ha => invPost ha k

theorem stableOfCalculation {z : Vertex C} {S : C ⟶ C}
    (e : CategoricalEquivalence S) (h : Calculation z S) : Stable C := by
  obtain ⟨R,F,_,_,_,_,_,d,rows⟩ := h
  intro s
  obtain ⟨q,rfl⟩ := unname s
  rw [(rows q).1, (rows q).2, ← invReflect e (q ≫ F ≫ src C), Category.assoc,
    Category.assoc]
  exact ⟨invTransport (sym (precompose q d)), invTransport (precompose q d)⟩

lemma inverseUnique {r : A ⟶ B} {l k : B ⟶ A}
    (hl : NaturallyEquivalent (l ≫ r) (𝟙 _))
    (hk : NaturallyEquivalent (r ≫ k) (𝟙 _)) : NaturallyEquivalent l k := by
  have a := precompose l hk
  have b := postcompose hl k
  rw [Category.comp_id] at a
  rw [Category.assoc, Category.id_comp] at b
  exact join (sym a) b

theorem cubeRoot {r t : A ⟶ A} (h : NaturallyEquivalent (r ≫ r ≫ r) t)
    (e : CategoricalEquivalence t) : CategoricalEquivalence r := by
  obtain ⟨l,el,er⟩ := e
  have a : NaturallyEquivalent (r ≫ (r ≫ r ≫ l)) (𝟙 _) := by
    simpa only [Category.assoc] using join (postcompose h l) el
  have b : NaturallyEquivalent ((l ≫ r ≫ r) ≫ r) (𝟙 _) := by
    simpa only [Category.assoc] using join (precompose l h) er
  exact ⟨_,a,join (postcompose (sym (inverseUnique b a)) r) b⟩

def action (J A B : SSet.{u}) : Mapping A B ⟶ Mapping (Mapping J A) (Mapping J B) :=
  curry (curry ((α_ J (Mapping J A) (Mapping A B)).inv ≫
    (uncurry (𝟙 (Mapping J A)) ▷ Mapping A B) ≫ uncurry (𝟙 (Mapping A B))))

lemma actionName (J : SSet.{u}) (f : A ⟶ B) :
    (action J A B).app _ (Named f) = Named ((ihom J).map f) := by
  have e : name f ≫ action J A B = name ((ihom J).map f) := by
    unfold action
    rw [← curry_natural_left]
    unfold name
    apply congrArg curry
    rw [← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_left]
    have hh := uncurry_natural_right (𝟙 (Mapping J A)) f
    rw [Category.id_comp] at hh
    rw [hh]
    rw [← Category.assoc, associator_inv_naturality_right, Category.assoc,
      ← Category.assoc (_ ◁ _), whisker_exchange, Category.assoc,
      ← uncurry_natural_left, Category.comp_id, uncurry_curry]
    rw [← Category.assoc (uncurry _ ▷ _), rightUnitor_naturality, Category.assoc]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) PUnit.unit

lemma actionEquiv (J : SSet.{u}) (e : NaturallyEquivalent f g) :
    NaturallyEquivalent ((ihom J).map f) ((ihom J).map g) :=
  transport _ (actionName _ _) (actionName _ _) e

lemma actionInverse (J : SSet.{u}) {l : B ⟶ A}
    (e : NaturallyEquivalent (f ≫ l) (𝟙 _)) :
    NaturallyEquivalent ((ihom J).map f ≫ (ihom J).map l) (𝟙 _) := by
  simpa only [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using actionEquiv J e

lemma actionEquivalence (J : SSet.{u}) (e : CategoricalEquivalence f) :
    CategoricalEquivalence ((ihom J).map f) := by
  obtain ⟨l,h,k⟩ := e
  exact ⟨_,actionInverse J h,actionInverse J k⟩

lemma evaluateMap (f : A ⟶ B) (i : Fin 2) :
    (ihom Δ[1]).map f ≫ evalAt B 1 i = evalAt A 1 i ≫ f := by
  have h := uncurry_natural_right (𝟙 (Arr A)) f
  rw [Category.id_comp] at h
  have k := uncurry_natural_left ((ihom Δ[1]).map f) (𝟙 (Arr B))
  rw [Category.comp_id,h] at k
  unfold evalAt
  rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
    ← Category.assoc (_ ◁ _), whisker_exchange, Category.assoc, ← k]
  simp only [Category.assoc]

lemma cofiberSource {z : Vertex C} {R : Arr C ⟶ Arr C} (r : CofiberRotation z R) :
    R ≫ src C = tgt C := by
  obtain ⟨H,top,_,rfl,_⟩ := r
  unfold rightSide src
  rw [Category.assoc, evaluateMap, ← Category.assoc, top, Category.id_comp]

theorem rotationEquivalence {R : Arr C ⟶ Arr C} {S : C ⟶ C}
    (cube : NaturallyEquivalent (R ≫ R ≫ R) ((ihom Δ[1]).map S))
    (e : CategoricalEquivalence S) : CategoricalEquivalence R :=
  cubeRoot cube (actionEquivalence Δ[1] e)

theorem desuspend {z : Vertex C} {R F : Arr C ⟶ Arr C} {S : C ⟶ C}
    (r : CofiberRotation z R)
    (cube : NaturallyEquivalent (R ≫ R ≫ R) ((ihom Δ[1]).map S))
    (inv : NaturallyEquivalent (F ≫ R) (𝟙 _)) :
    NaturallyEquivalent (F ≫ src C ≫ S) (R ≫ tgt C) := by
  have a := precompose F (postcompose cube (src C))
  unfold src at a
  rw [evaluateMap, Category.assoc, Category.assoc, cofiberSource r] at a
  have b := postcompose inv (R ≫ tgt C)
  rw [Category.id_comp, Category.assoc] at b
  exact join (sym a) b

lemma commutes {R : Arr C ⟶ Arr C} {S : C ⟶ C}
    (cube : NaturallyEquivalent (R ≫ R ≫ R) ((ihom Δ[1]).map S)) :
    NaturallyEquivalent ((ihom Δ[1]).map S ≫ R ≫ tgt C) (R ≫ tgt C ≫ S) := by
  have a := postcompose (sym cube) (R ≫ tgt C)
  have b := precompose R (postcompose cube (tgt C))
  unfold tgt at a b
  simp only [Category.assoc,evaluateMap] at a b
  exact join a b

/-- On the category of squares, taking the fiber in both directions and
suspending twice agrees naturally with taking the cofiber in both directions. -/
theorem iterated {R F : Arr C ⟶ Arr C} {S : C ⟶ C}
    (cube : NaturallyEquivalent (R ≫ R ≫ R) ((ihom Δ[1]).map S))
    (d : NaturallyEquivalent (F ≫ src C ≫ S) (R ≫ tgt C)) :
    NaturallyEquivalent
      ((ihom Δ[1]).map (F ≫ src C) ≫ F ≫ src C ≫ S ≫ S)
      ((ihom Δ[1]).map (R ≫ tgt C) ≫ R ≫ tgt C) := by
  have a := precompose ((ihom Δ[1]).map (F ≫ src C)) (postcompose d S)
  have b := precompose ((ihom Δ[1]).map (F ≫ src C)) (sym (commutes cube))
  have c := postcompose (actionEquiv Δ[1] d) (R ≫ tgt C)
  rw [← Category.assoc, CategoryTheory.Functor.map_comp] at c
  simp only [Category.assoc, CategoryTheory.Functor.map_comp] at a b c ⊢
  exact join a (join b c)

/-- One inverse comparison suffices once the cube has been computed. -/
lemma otherInverse {R F : A ⟶ A} (e : CategoricalEquivalence R)
    (h : NaturallyEquivalent (F ≫ R) (𝟙 _)) : NaturallyEquivalent (R ≫ F) (𝟙 _) := by
  obtain ⟨L,a,_⟩ := e
  exact join (precompose R (inverseUnique h a)) a

/-- Reindexing a family of pullback squares by a quasi-inverse gives the
right side up to natural equivalence. Strictification is still required for FiberRotation. -/
lemma inverseFromSquares {z : Vertex C} {R : Arr C ⟶ Arr C}
    (e : CategoricalEquivalence R)
    (h : ∃ H : Arr C ⟶ Arr (Arr C), H ≫ src (Arr C) = 𝟙 _ ∧
      H ≫ tgt (Arr C) ≫ src C = SSet.const z ∧ H ≫ rightSide C = R ∧
      ∀ x, Pullback (H.app _ x)) :
    ∃ F : Arr C ⟶ Arr C, NaturallyEquivalent (F ≫ R) (𝟙 _) ∧
      ∃ K : Arr C ⟶ Arr (Arr C), NaturallyEquivalent (K ≫ rightSide C) (𝟙 _) ∧
        K ≫ tgt (Arr C) ≫ src C = SSet.const z ∧ K ≫ src (Arr C) = F ∧
        ∀ x, Pullback (K.app _ x) := by
  obtain ⟨F,_,b⟩ := e
  obtain ⟨H,t,zH,rfl,p⟩ := h
  refine ⟨F,b,F ≫ H,?_,?_,?_,fun x => p (F.app _ x)⟩
  · rw [Category.assoc]
    exact b
  · rw [Category.assoc,zH,SSet.comp_const]
  · rw [Category.assoc,t,Category.comp_id]

theorem criterionOfComparisons {z : Vertex C} {R F : Arr C ⟶ Arr C} {S : C ⟶ C}
    (e : CategoricalEquivalence S) (r : CofiberRotation z R) (f : FiberRotation z F)
    (cube : NaturallyEquivalent (R ≫ R ≫ R) ((ihom Δ[1]).map S))
    (unit : NaturallyEquivalent (F ≫ R) (𝟙 _))
    (push : ∀ q : Δ[1] ⟶ Arr C, Pushout (Named q) ↔ Invertible (q ≫ R ≫ tgt C))
    (pull : ∀ q : Δ[1] ⟶ Arr C, Pullback (Named q) ↔ Invertible (q ≫ F ≫ src C)) :
    Calculation z S ∧ Stable C := by
  have calc' : Calculation z S :=
    ⟨R,F,r,f,cube,otherInverse (rotationEquivalence cube e) unit,unit,
      desuspend r cube unit,fun q => ⟨push q,pull q⟩⟩
  exact ⟨calc',stableOfCalculation e calc'⟩


open GeoVolumeTwo.MotMappingPointwise GeoVolumeTwo.MotMappingCore
open MappingUniversal Border CartesianMonoidalCategory SSet

variable {T J : SSet.{u}}

/-- Contractibility gives extension from any subcomplex. -/
lemma extendContractible (h : Contractible C) (L : T.Subcomplex) (a : (L : SSet) ⟶ C) :
    ∃ b : T ⟶ C, L.ι ≫ b = a := by
  have ht : Mot.Kan.Trivial (toUnit C) := by
    apply (MotKan.boundary _).mp
    intro n
    refine ⟨fun {f g} _ => ?_⟩
    obtain ⟨z,hz⟩ := h n f
    exact ⟨⟨z,hz,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  have : HasLiftingProperty L.ι (toUnit C) := ht _ (inferInstance : Mono L.ι)
  have sq : CommSq a L.ι (toUnit C) (toUnit T) :=
    ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨sq.lift,sq.fac_left⟩

lemma contractibleMaps (h : Contractible C) (x y : Vertex C) :
    Contractible (mappingSpace x y) := by
  intro n a
  let K := SSet.boundary.{u} 1
  let L := SSet.boundary.{u} n
  let e := a ≫ forgetEndpoints x y
  let b := pairEnds (SSet.const (X := Δ[n]) x) (SSet.const y)
  have w : (K.ι ▷ (L : SSet)) ≫ uncurry e = ((K : SSet) ◁ L.ι) ≫ uncurry b := by
    rw [← uncurry_pre_app, ← uncurry_natural_left]
    unfold b
    rw [pairPre,comp_const,comp_const]
    exact congrArg uncurry ((pairIff _ _ e).mpr (mem a))
  let q := Subcomplex.unionProd.isPushout K L
  obtain ⟨z,hz⟩ := extendContractible h (K.unionProd L) (q.desc _ _ w)
  have u : L.ι ≫ curry z = e := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,← Subcomplex.unionProd.ι₁_ι,Category.assoc,hz]
    exact q.inl_desc _ _ _
  have v : curry z ≫ (pre K.ι).app C = b := by
    apply uncurry_injective
    rw [uncurry_pre_app,uncurry_curry,← Subcomplex.unionProd.ι₂_ι,Category.assoc,hz]
    exact q.inr_desc _ _ _
  obtain ⟨s,t⟩ := (pairIff _ _ _).mp v
  exact ⟨restrictTo _ s t, mapExt u⟩

lemma universalOfContractible (h : Contractible C) (i : Fin 2) :
    ∃ x : Vertex C, Universal i x := by
  obtain ⟨a,_⟩ := obtainArrow h
  exact ⟨a.app _ PUnit.unit,fun _ => contractibleMaps h _ _⟩

/-- A coherent family of universal arrows, allowing either variance. -/
lemma universalFamily [A.Quasicategory] [C.Quasicategory] (i : Fin 2)
    (g : A ⟶ C) (b : T ⟶ C)
    (h : ∀ x : Vertex T, ∃ c : Vertex (Span i (SSet.const (b.app _ x)) g), Universal i c) :
    ∃ a : T ⟶ Frame i g, a ≫ Frame.proj = b ∧
      ∀ x : Vertex T, Universal i (Frame.pin (a.app _ x)) := by
  have := Frame.inner i g
  choose v hv hu using fun x => Frame.chooseVertex i g _ (h x)
  have localV (x y : Vertex T) : Local Frame.proj (v x) (v y) := by
    apply Frame.localOfUniversal
    fin_cases i
    · exact hu x
    · exact hu y
  obtain ⟨a,s,t⟩ := sectionOfLocal Frame.proj b v hv localV
  exact ⟨a,s,fun x => by rw [t]; exact hu x⟩

lemma zeroFamily [C.Quasicategory] {z : Vertex C} (h : Rotation.Zero z)
    (i : Fin 2) (b : T ⟶ C) :
    ∃ e : T ⟶ Rotation.Arr C, e ≫ atI i C = b ∧ e ≫ atI i.rev C = SSet.const z := by
  let g : pt ⟶ C := SSet.const z
  have : pt.Quasicategory := by
    have := Pointwise.unitKan.{u}
    infer_instance
  have hv (x : Vertex T) : Contractible (Span i (SSet.const (b.app _ x)) g) := by
    fin_cases i
    · exact (h _).2
    · exact (h _).1
  obtain ⟨a,s,_⟩ := universalFamily i g b (fun x => universalOfContractible (hv x) i)
  exact ⟨_,(Frame.sides a).1.trans s,(Frame.sides a).2.trans (comp_const _ z)⟩

lemma finiteFamily [C.Quasicategory] (h : FiniteComplete C) (j : Finite J.N)
    (i : Fin 2) (b : T ⟶ Mapping J C) :
    ∃ a : T ⟶ Frame i (diagonal J C), a ≫ Frame.proj = b ∧
      ∀ x : Vertex T, Universal i (Frame.pin (a.app _ x)) := by
  apply universalFamily
  intro x
  obtain ⟨f,hf⟩ := unname (b.app _ x)
  rw [← hf, constName]
  fin_cases i
  · exact (h J j f).2
  · exact (h J j f).1

open Family

lemma turnTurn (a : T ⟶ Mapping J C) : turn (turn a) = a := by
  unfold turn
  rw [uncurry_curry,← Category.assoc,SymmetricCategory.symmetry,Category.id_comp,curry_uncurry]

lemma turnPre (a : J ⟶ Mapping T C) (k : A ⟶ J) :
    turn (k ≫ a) = turn a ≫ (pre k).app C := by
  unfold turn
  rw [uncurry_natural_left,curry_pre_app]
  rfl

lemma cornerDiagram (a b : T ⟶ Rotation.Arr C) (i : Fin 2)
    (h : a ≫ atI i C = b ≫ atI i C) :
    ∃ (J : SSet.{u}) (_ : _root_.Finite J.N) (j k : Δ[1] ⟶ J) (d : T ⟶ Mapping J C),
      d ≫ (pre j).app C = a ∧ d ≫ (pre k).app C = b ∧
      CategoryTheory.IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k := by
  have w : stdSimplex.δ i.rev ≫ turn a = stdSimplex.δ i.rev ≫ turn b := by
    have r (t : T ⟶ Rotation.Arr C) :
        stdSimplex.δ i.rev ≫ turn t = SSet.const (Named (t ≫ atI i C)) := by
      let x : Vertex (Δ[1] : SSet.{u}) := stdSimplex.const 1 i _
      have e : stdSimplex.δ i.rev = SSet.const (X := Δ[0]) x := by
        fin_cases i
        · exact stdSimplex.δ_one_eq_const
        · exact stdSimplex.δ_zero_eq_const
      rw [e,const_comp,turnAt]
      rfl
    rw [r,r,h]
  have build {J : SSet.{u}} [J.Finite] {j k : Δ[1] ⟶ J}
      (p : CategoryTheory.IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k) :
      ∃ d : T ⟶ Mapping J C, d ≫ (pre j).app C = a ∧ d ≫ (pre k).app C = b := by
    refine ⟨turn (p.desc _ _ w),?_,?_⟩
    · rw [← turnPre,p.inl_desc,turnTurn]
    · rw [← turnPre,p.inr_desc,turnTurn]
  fin_cases i
  · obtain ⟨d,h₁,h₂⟩ := build horn₂₀.isPushout
    exact ⟨_,inferInstance,_,_,d,h₁,h₂,horn₂₀.isPushout⟩
  · obtain ⟨d,h₁,h₂⟩ := build horn₂₂.isPushout
    exact ⟨_,inferInstance,_,_,d,h₁,h₂,horn₂₂.isPushout⟩

open Pointwise.Comparison MappingUniversal.Square
abbrev face (i : Fin 2) (C : SSet.{u}) := edgeRestriction C (sideIndex i)
abbrev side (i : Fin 2) (C : SSet.{u}) := act (atI i C)

lemma degStill (i : Fin 2) (a : T ⟶ Rotation.Arr C) :
    deg i a ≫ face i C = still (a ≫ atI i C) := by
  apply uncurry_injective
  rw [face,degFace,still,uncurry_curry,atI,← end_uncurry,← Category.assoc]
  have h : stdSimplex.δ (sideIndex i) ≫ stdSimplex.σ.{u} i =
      SSet.const (stdSimplex.const 1 i _) := by
    fin_cases i <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.objEquiv.injective <;> decide
  rw [h]
  rfl

lemma triBase (i : Fin 2) (w : T ⟶ Rotation.Arr (Rotation.Arr C)) :
    tri w i ≫ face i C = w ≫ atI i (Rotation.Arr C) := by
  fin_cases i
  · exact bottom _
  · exact top _

lemma triSide (i : Fin 2) (w : T ⟶ Rotation.Arr (Rotation.Arr C)) :
    tri w i.rev ≫ face i C = w ≫ side i C := by
  fin_cases i
  · exact left _
  · exact right _

lemma meet (i : Fin 2) (w : T ⟶ Rotation.Arr (Rotation.Arr C)) :
    (w ≫ side i C) ≫ atI i C = (w ≫ atI i (Rotation.Arr C)) ≫ atI i C :=
  ev w _ _

/-- Rectify the square over one edge of the indexing horn. The constant
edge is removed and the diagonal becomes the leg at the common vertex. -/
lemma rectifyLegRel [C.Quasicategory] {U : SSet.{u}} (j : U ⟶ T) [Mono j] (i : Fin 2) (w : T ⟶ Rotation.Arr (Rotation.Arr C))
    (x : T ⟶ C) (hx : w ≫ atI i.rev (Rotation.Arr C) = still x)
    (v : U ⟶ Mapping Δ[2] C) (l : j ≫ tri w i = v)
    (r : j ≫ tri w i.rev = deg i.rev (v ≫ edgeRestriction C 1)) :
    ∃ a : T ⟶ Mapping Δ[2] C, a ≫ face i C = w ≫ atI i (Rotation.Arr C) ∧
      a ≫ face i.rev C = w ≫ side i.rev C ∧
      a ≫ edgeRestriction C 1 = w ≫ side i C ∧ j ≫ a = v := by
  have e : tri w i ≫ edgeRestriction C 1 = tri w i.rev ≫ edgeRestriction C 1 := by
    fin_cases i
    · exact seam _
    · exact (seam _).symm
  have k : tri w i.rev ≫ face i.rev C =
      deg i.rev (tri w i ≫ face i.rev C) ≫ face i.rev C := by
    rw [triBase,hx,degStill]
    have r := triSide i.rev w
    rw [Fin.rev_rev] at r
    rw [r,meet,hx,atI,stillEnd]
  obtain ⟨a,u,v,d,ha⟩ := rectify j i.rev (tri w i) (tri w i.rev)
    v e k l r
  rw [Fin.rev_rev] at v d
  have r := triSide i.rev w
  rw [Fin.rev_rev] at r
  exact ⟨a,v.trans (triBase _ _),u.trans r,d.trans (triSide _ _),ha⟩

lemma diagPre (x : T ⟶ C) (j : Δ[1] ⟶ J) :
    (x ≫ diagonal J C) ≫ (pre j).app C = still x := by
  apply uncurry_injective
  rw [uncurry_pre_app,uncurry_natural_left,diagonal,uncurry_curry,still,uncurry_curry]
  rfl

lemma commonLeg (j k : Δ[1] ⟶ J) (i : Fin 2)
    (h : stdSimplex.δ i.rev ≫ j = stdSimplex.δ i.rev ≫ k) :
    (pre j).app C ≫ atI i C = (pre k).app C ≫ atI i C := by
  let x : Vertex (Δ[1] : SSet.{u}) := stdSimplex.const 1 i _
  have e : stdSimplex.δ i.rev = SSet.const (X := Δ[0]) x := by
    fin_cases i
    · exact stdSimplex.δ_one_eq_const
    · exact stdSimplex.δ_zero_eq_const
  rw [e,const_comp,const_comp] at h
  have u := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) (stdSimplex.const 0 0 _)
  rw [constVertex,constVertex] at u
  exact (Pointwise.eval_pre j x).trans ((congrArg (MappingCore.evaluate C) u).trans
    (Pointwise.eval_pre k x).symm)

def legOver (a : T ⟶ Rotation.Arr (Mapping J C)) (j : Δ[1] ⟶ J) :=
  a ≫ act ((pre j).app C)

def NormalLeg (i : Fin 2) (w : T ⟶ Rotation.Arr (Rotation.Arr C))
    (v : T ⟶ Mapping Δ[2] C) : Prop :=
  tri w i = v ∧ tri w i.rev = deg i.rev (v ≫ edgeRestriction C 1)

def Normal (i : Fin 2) (a : T ⟶ Rotation.Arr (Mapping J C))
    (j k : Δ[1] ⟶ J) (w : T ⟶ Rotation.Arr (Rotation.Arr C)) : Prop :=
  NormalLeg i (legOver a j) (tri w i) ∧ NormalLeg i (legOver a k) (tri w i.rev)

lemma glueLegsRel [C.Quasicategory] {U : SSet.{u}} (m : U ⟶ T) [Mono m] (i : Fin 2) (a : T ⟶ Rotation.Arr (Mapping J C))
    (x : T ⟶ C) (hx : a ≫ atI i.rev _ = x ≫ diagonal J C)
    (j k : Δ[1] ⟶ J) (h : stdSimplex.δ i.rev ≫ j = stdSimplex.δ i.rev ≫ k)
    (v : U ⟶ Rotation.Arr (Rotation.Arr C)) (hv : Normal i (m ≫ a) j k v) :
    ∃ w : T ⟶ Rotation.Arr (Rotation.Arr C),
      w ≫ atI i _ = (a ≫ atI i _) ≫ (pre j).app C ∧
      w ≫ side i C = (a ≫ atI i _) ≫ (pre k).app C ∧
      w ≫ side i.rev C = legOver a j ≫ side i.rev C ∧
      w ≫ atI i.rev _ = legOver a k ≫ side i.rev C ∧ m ≫ w = v := by
  have fixed (l : Δ[1] ⟶ J) : legOver a l ≫ atI i.rev _ = still x := by
    rw [legOver,atI,ev,hx,diagPre]
  unfold Normal NormalLeg legOver at hv
  have eqm (l : Δ[1] ⟶ J) : (m ≫ a) ≫ act ((pre l).app C) = m ≫ legOver a l :=
    Category.assoc _ _ _
  rw [eqm,eqm,triPre,triPre,triPre,triPre] at hv
  obtain ⟨b,b₁,b₂,b₃,mb⟩ := rectifyLegRel m i _ _ (fixed j) _ hv.1.1 hv.1.2
  obtain ⟨d,d₁,d₂,d₃,md⟩ := rectifyLegRel m i _ _ (fixed k) _ hv.2.1 hv.2.2
  have eq : b ≫ edgeRestriction C 1 = d ≫ edgeRestriction C 1 := by
    rw [b₃,d₃,legOver,legOver,side,actComp,actComp,commonLeg j k i h]
  have gl : ∃ w, tri w i = b ∧ tri w i.rev = d := by
    fin_cases i
    · exact Square.glue b d eq
    · obtain ⟨w,u,v⟩ := Square.glue d b eq.symm
      exact ⟨w,v,u⟩
  obtain ⟨w,u,vv⟩ := gl
  have r := triSide i.rev w
  rw [Fin.rev_rev] at r
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · rw [← triBase,u,b₁,legOver,atI,ev]
  · rw [← triSide,vv,d₁,legOver,atI,ev]
  · rw [← r,u,b₂]
  · rw [← triBase,vv,d₂]
  · have all (l : Fin 2) : tri (m ≫ w) l = tri v l := by
      rw [triPre]
      have hl : l = i ∨ l = i.rev := by fin_cases i <;> fin_cases l <;> decide
      rcases hl with rfl | rfl
      · rw [u,mb]
      · rw [vv,md]
    exact Square.ext (all 0) (all 1)

variable {i : Fin 2} {j k : Δ[1] ⟶ J}

lemma diagEnd (i : Fin 2) (v : T ⟶ Mapping Δ[2] C) :
    (v ≫ edgeRestriction C 1) ≫ atI i C = (v ≫ face i C) ≫ atI i C := by
  fin_cases i
  · exact (faceEnds v).1
  · exact (faceEnds v).2.1

lemma normalLegExists (i : Fin 2) (v : T ⟶ Mapping Δ[2] C) :
    ∃ w : T ⟶ Rotation.Arr (Rotation.Arr C), NormalLeg i w v := by
  fin_cases i
  · exact Square.glue v (deg 1 _) (degId 1 _ 1 (.inl rfl)).symm
  · obtain ⟨w,l,r⟩ := Square.glue (deg 0 (v ≫ edgeRestriction C 1)) v (degId 0 _ 1 (.inr rfl))
    exact ⟨w,r,l⟩

lemma normalSides {w : T ⟶ Rotation.Arr (Rotation.Arr C)} {v : T ⟶ Mapping Δ[2] C}
    (h : NormalLeg i w v) :
    w ≫ atI i _ = v ≫ face i C ∧
    w ≫ side i C = v ≫ edgeRestriction C 1 ∧
    w ≫ atI i.rev _ = still ((v ≫ edgeRestriction C 1) ≫ atI i.rev C) := by
  rw [← triBase i w,← triSide i w,← triBase i.rev w,h.1,h.2,degStill]
  have e : deg i.rev (v ≫ edgeRestriction C 1) ≫ face i C = v ≫ edgeRestriction C 1 := by
    fin_cases i
    · exact degId 1 _ 2 (.inr rfl)
    · exact degId 0 _ 0 (.inl rfl)
  exact ⟨rfl,e,rfl⟩

lemma cornerExt (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    {a b : T ⟶ Mapping J C}
    (l : a ≫ (pre j).app C = b ≫ (pre j).app C)
    (r : a ≫ (pre k).app C = b ≫ (pre k).app C) : a = b := by
  have e : turn a = turn b := by
    apply p.hom_ext
    · apply_fun turn using fun _ _ h => by simpa only [turnTurn] using congrArg turn h
      rw [turnPre,turnPre,turnTurn,turnTurn,l]
    · apply_fun turn using fun _ _ h => by simpa only [turnTurn] using congrArg turn h
      rw [turnPre,turnPre,turnTurn,turnTurn,r]
  rw [← turnTurn a,e,turnTurn]

lemma matchLegs (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    (b d : T ⟶ Rotation.Arr (Rotation.Arr C)) (h : b ≫ side i C = d ≫ side i C) :
    ∃ a : T ⟶ Rotation.Arr (Mapping J C), legOver a j = b ∧ legOver a k = d := by
  let f := uncurry b
  let g := uncurry d
  have eq : f ≫ atI i C = g ≫ atI i C := by
    unfold f g
    unfold side act at h
    rw [← uncurry_natural_right,← uncurry_natural_right,h]
  have e (t : Δ[1] ⊗ T ⟶ Rotation.Arr C) :
      stdSimplex.δ i.rev ≫ turn t = SSet.const (Named (t ≫ atI i C)) := by
    let x : Vertex (Δ[1] : SSet.{u}) := stdSimplex.const 1 i _
    have u : stdSimplex.δ i.rev = SSet.const (X := Δ[0]) x := by
      fin_cases i
      · exact stdSimplex.δ_one_eq_const
      · exact stdSimplex.δ_zero_eq_const
    rw [u,const_comp,turnAt]
    rfl
  have w : stdSimplex.δ i.rev ≫ turn f = stdSimplex.δ i.rev ≫ turn g := by rw [e,e,eq]
  refine ⟨curry (turn (p.desc _ _ w)),?_,?_⟩
  · apply uncurry_injective
    rw [legOver,act,uncurry_natural_right,uncurry_curry,← turnPre,p.inl_desc,turnTurn]
  · apply uncurry_injective
    rw [legOver,act,uncurry_natural_right,uncurry_curry,← turnPre,p.inr_desc,turnTurn]

abbrev SqC (C : SSet.{u}) := Rotation.Arr (Rotation.Arr C)
abbrev tipAt (i : Fin 2) (C : SSet.{u}) := atI i (Rotation.Arr C) ≫ atI i C

lemma normalExists (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    (w : T ⟶ SqC C) :
    ∃ a : T ⟶ Rotation.Arr (Mapping J C), Normal i a j k w ∧
      a ≫ atI i.rev _ = (w ≫ tipAt i.rev C) ≫ diagonal J C ∧
      (a ≫ atI i _) ≫ (pre j).app C = w ≫ atI i _ ∧
      (a ≫ atI i _) ≫ (pre k).app C = w ≫ side i C := by
  obtain ⟨b,hb⟩ := normalLegExists i (tri w i)
  obtain ⟨d,hd⟩ := normalLegExists i (tri w i.rev)
  obtain ⟨u,v,s⟩ := normalSides hb
  obtain ⟨u',v',s'⟩ := normalSides hd
  have m : tri w i ≫ edgeRestriction C 1 = tri w i.rev ≫ edgeRestriction C 1 := by
    fin_cases i
    · exact seam _
    · exact (seam _).symm
  obtain ⟨a,l,r⟩ := matchLegs p b d (by rw [v,v',m])
  have e : (tri w i.rev ≫ edgeRestriction C 1) ≫ atI i.rev C = w ≫ tipAt i.rev C := by
    rw [diagEnd,triBase,Category.assoc]
  refine ⟨a,by rw [Normal,l,r]; exact ⟨hb,hd⟩,?_,?_,?_⟩
  · apply cornerExt p
    · rw [atI,← ev,diagPre]
      exact (congrArg (· ≫ atI i.rev _) l).trans (by rw [s,m,e])
    · rw [atI,← ev,diagPre]
      exact (congrArg (· ≫ atI i.rev _) r).trans (by rw [s',e])
  · rw [atI,← ev,← triBase i w,← u]
    exact congrArg (· ≫ atI i _) l
  · rw [atI,← ev,← triSide,← u']
    exact congrArg (· ≫ atI i _) r

lemma normalPre {a : T ⟶ Rotation.Arr (Mapping J C)} {w : T ⟶ SqC C}
    (h : Normal i a j k w) (m : A ⟶ T) : Normal i (m ≫ a) j k (m ≫ w) := by
  have dg (v : T ⟶ Rotation.Arr C) : deg i.rev (m ≫ v) = m ≫ deg i.rev v := by
    apply uncurry_injective
    rw [deg,deg,uncurry_curry,uncurry_natural_left,uncurry_natural_left,uncurry_curry]
    rfl
  have eqm (l : Δ[1] ⟶ J) : legOver (m ≫ a) l = m ≫ legOver a l := Category.assoc _ _ _
  unfold Normal NormalLeg
  simp only [eqm,triPre,h.1.1,h.1.2,h.2.1,h.2.2,Category.assoc,dg,and_self]

lemma normalInjective {a : T ⟶ Rotation.Arr (Mapping J C)} {w : T ⟶ SqC C}
    (h : Normal i a j k w) [Mono w] : Mono a := by
  constructor
  intro U f g e
  apply (cancel_mono w).mp
  have hf := normalPre h f
  have hg := normalPre h g
  rw [e] at hf
  have l := hf.1.1.symm.trans hg.1.1
  have r := hf.2.1.symm.trans hg.2.1
  fin_cases i
  · exact Square.ext l r
  · exact Square.ext r l

abbrev incSq (s : Vertex (SqC C)) (i : Fin 2) : completions s i ⟶ SqC C :=
  first _ _

instance monoInc (s : Vertex (SqC C)) (i : Fin 2) : Mono (incSq s i) where
  right_cancellation _ _ e := over_ext e (SemiCartesianMonoidalCategory.toUnit_unique _ _)

lemma incFac (s : Vertex (SqC C)) (i : Fin 2) :
    incSq s i ≫ restriction C i = SSet.const ((restriction C i).app _ s) := by
  ext n x
  · exact congrArg Prod.fst x.property
  · exact congrArg Prod.snd x.property

lemma incFirst (s : Vertex (SqC C)) (i : Fin 2) :
    incSq s i ≫ atI i _ = SSet.const ((atI i _).app _ s) := by
  have h := congrArg (· ≫ fst _ _) (incFac s i)
  rw [Category.assoc,const_comp] at h
  exact h

lemma incSecond (s : Vertex (SqC C)) (i : Fin 2) :
    incSq s i ≫ side i C = SSet.const ((side i C).app _ s) := by
  have h := congrArg (· ≫ snd _ _) (incFac s i)
  rw [Category.assoc,const_comp] at h
  exact h

lemma squareLift (s : Vertex (SqC C)) (i : Fin 2) (w : T ⟶ SqC C)
    (l : w ≫ atI i _ = SSet.const ((atI i _).app _ s))
    (r : w ≫ side i C = SSet.const ((side i C).app _ s)) :
    ∃ a : T ⟶ completions s i, a ≫ incSq s i = w := by
  refine ⟨pairOver w (toUnit _) ?_,rfl⟩
  rw [comp_const]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,const_comp]; exact l
  · rw [Category.assoc,const_comp]; exact r

abbrev coneAt (i : Fin 2) (y : Vertex (Mapping J C)) :=
  Span i (SSet.const y) (diagonal J C)

lemma squareSection (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    (s : Vertex (SqC C)) (y : Vertex (Mapping J C))
    (l : ((pre j).app C).app _ y = (atI i _).app _ s)
    (r : ((pre k).app C).app _ y = (side i C).app _ s) :
    ∃ a : completions s i ⟶ coneAt i y,
      Normal i (a ≫ Span.hom) j k (incSq s i) ∧
      a ≫ Span.obj = incSq s i ≫ tipAt i.rev C := by
  obtain ⟨b,h,t,u,v⟩ := normalExists p (incSq s i)
  have z : b ≫ atI i _ = SSet.const y := by
    apply cornerExt p
    · rw [u,incFirst,const_comp,l]
    · rw [v,incSecond,const_comp,r]
  obtain ⟨a,e,f⟩ := Span.make i (SSet.const y) (diagonal J C) _ b
    (by rw [comp_const,z]) t
  exact ⟨a,by rw [f]; exact h,e⟩

lemma squareRetraction [C.Quasicategory]
    (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    (s : Vertex (SqC C)) (y : Vertex (Mapping J C))
    (l : ((pre j).app C).app _ y = (atI i _).app _ s)
    (r : ((pre k).app C).app _ y = (side i C).app _ s)
    (a : completions s i ⟶ coneAt i y)
    (ha : Normal i (a ≫ Span.hom) j k (incSq s i)) :
    ∃ b : coneAt i y ⟶ completions s i, a ≫ b = 𝟙 _ := by
  have := normalInjective ha
  have : Mono a := mono_of_mono a Span.hom
  let d : coneAt i y ⟶ Rotation.Arr (Mapping J C) := Span.hom
  have e := Span.sides (i := i) (b := SSet.const y) (g := diagonal J C) (𝟙 (coneAt i y))
  simp only [Category.id_comp,comp_const] at e
  obtain ⟨w,u,v,_,_,m⟩ := glueLegsRel a i d _ e.2 j k p.w _ ha
  obtain ⟨b,hb⟩ := squareLift s i w (by rw [u,show d ≫ atI i _ = _ from e.1,const_comp,l])
    (by rw [v,show d ≫ atI i _ = _ from e.1,const_comp,r])
  exact ⟨b,by rw [← cancel_mono (incSq s i),Category.assoc,hb,m,Category.id_comp]⟩

lemma universalRetract (a : A ⟶ B) (b : B ⟶ A) (e : a ≫ b = 𝟙 _)
    (x : Vertex A) (h : Universal i (a.app _ x)) : Universal i x := by
  intro y n f
  have m (u v : Vertex A) (g : (∂Δ[n] : SSet) ⟶ mappingSpace u v)
      (k : Contractible (mappingSpace (a.app _ u) (a.app _ v))) :
      ∃ d : Δ[n] ⟶ mappingSpace u v, ∂Δ[n].ι ≫ d = g := by
    obtain ⟨z,s,t,l⟩ := extendFixed k ((g ≫ forgetEndpoints _ _) ≫ act a)
      (by rw [Pointwise.Comparison.src,ev,(mem g).1,const_comp])
      (by rw [Pointwise.Comparison.tgt,ev,(mem g).2,const_comp])
    refine ⟨restrictTo (z ≫ act b) ?_ ?_,mapExt ?_⟩
    · rw [Pointwise.Comparison.src,ev,s,const_comp,← ConcreteCategory.comp_apply,← NatTrans.comp_app,e]; rfl
    · rw [Pointwise.Comparison.tgt,ev,t,const_comp,← ConcreteCategory.comp_apply,← NatTrans.comp_app,e]; rfl
    · change ∂Δ[n].ι ≫ z ≫ act b = _
      rw [← Category.assoc,l,actComp,e,act,CategoryTheory.Functor.map_id,Category.comp_id]
  fin_cases i
  · exact m x y f (h (a.app _ y))
  · exact m y x f (h (a.app _ y))

lemma normalLegUnique {w w' : T ⟶ SqC C} {v : T ⟶ Mapping Δ[2] C}
    (h : NormalLeg i w v) (g : NormalLeg i w' v) : w = w' := by
  have a := h.1.trans g.1.symm
  have b := h.2.trans g.2.symm
  fin_cases i
  · exact Square.ext a b
  · exact Square.ext b a

lemma normalUnique (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    {a b : T ⟶ Rotation.Arr (Mapping J C)} {w : T ⟶ SqC C}
    (h : Normal i a j k w) (g : Normal i b j k w) : a = b := by
  apply uncurry_injective
  apply cornerExt p
  · rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry (normalLegUnique h.1 g.1)
  · rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry (normalLegUnique h.2 g.2)

lemma normalPoint [C.Quasicategory]
    (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    (s : Vertex (SqC C)) (y : Vertex (Mapping J C))
    (l : ((pre j).app C).app _ y = (atI i _).app _ s)
    (r : ((pre k).app C).app _ y = (side i C).app _ s)
    (c : Vertex (coneAt i y)) (hc : Universal i c)
    (hn : Normal i (SSet.const (X := pt) (Span.hom.app _ c)) j k (SSet.const s))
    (ht : Span.obj.app _ c = (tipAt i.rev C).app _ s) :
    Universal i (chosen s i) := by
  obtain ⟨a,ha,ta⟩ := squareSection p s y l r
  obtain ⟨b,hb⟩ := squareRetraction p s y l r a ha
  have u := normalPre ha (SSet.const (X := pt) (chosen s i))
  rw [const_comp,const_comp] at u
  have g := normalUnique p u hn
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app g (Opposite.op ⦋0⦌)) PUnit.unit
  rw [constVertex,constVertex] at e
  have t := ConcreteCategory.congr_hom (NatTrans.congr_app ta _) (chosen s i)
  have f : a.app _ (chosen s i) = c := Subtype.ext (Prod.ext (t.trans ht.symm) e)
  exact universalRetract a b hb _ (by rw [f]; exact hc)

lemma normalFramePoint [C.Quasicategory]
    (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    (s : Vertex (SqC C)) (c : Vertex (Frame i (diagonal J C)))
    (l : ((pre j).app C).app _ (Frame.proj.app _ c) = (atI i _).app _ s)
    (r : ((pre k).app C).app _ (Frame.proj.app _ c) = (side i C).app _ s)
    (hc : Universal i (Frame.pin c))
    (hn : Normal i (SSet.const (X := pt) (Frame.line.app _ c)) j k (SSet.const s))
    (ht : Frame.tip.app _ c = (tipAt i.rev C).app _ s) :
    Universal i (chosen s i) :=
  normalPoint p s _ l r (Frame.pin c) hc hn ht

lemma normalBounds [C.Quasicategory]
    (a : T ⟶ Frame i (diagonal J C)) (w : T ⟶ SqC C)
    (h : Normal i (a ≫ Frame.line) j k w)
    :
    w ≫ atI i _ = (a ≫ Frame.proj) ≫ (pre j).app C ∧
    w ≫ side i C = (a ≫ Frame.proj) ≫ (pre k).app C ∧
    a ≫ Frame.tip = w ≫ tipAt i.rev C := by
  obtain ⟨u,v,t⟩ := normalSides h.1
  obtain ⟨u',_,_⟩ := normalSides h.2
  rw [triBase,legOver,atI,ev,(Frame.sides a).1] at u
  rw [triSide,legOver,atI,ev,(Frame.sides a).1] at u'
  have q : a ≫ Frame.tip = w ≫ tipAt i.rev C := by
    rw [legOver,atI,ev,(Frame.sides a).2,diagPre] at t
    have m : tri w i ≫ edgeRestriction C 1 = tri w i.rev ≫ edgeRestriction C 1 := by
      fin_cases i
      · exact seam _
      · exact (seam _).symm
    rw [m,diagEnd,triBase,Category.assoc] at t
    have g := congrArg (· ≫ evalAt C 1 0) t
    rw [stillEnd,stillEnd] at g
    exact g
  exact ⟨u.symm,u'.symm,q⟩

lemma normalFamily [C.Quasicategory]
    (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    (a : T ⟶ Frame i (diagonal J C)) (w : T ⟶ SqC C)
    (h : Normal i (a ≫ Frame.line) j k w)
    (hu : ∀ x : Vertex T, Universal i (Frame.pin (a.app _ x))) :
    w ≫ atI i _ = (a ≫ Frame.proj) ≫ (pre j).app C ∧
    w ≫ side i C = (a ≫ Frame.proj) ≫ (pre k).app C ∧
    ∀ x : Vertex T, Universal i (chosen (w.app _ x) i) := by
  obtain ⟨u,u',q⟩ := normalBounds a w h
  refine ⟨u,u',fun x => ?_⟩
  have n := normalPre h (SSet.const (X := pt) x)
  rw [const_comp,const_comp] at n
  have l := ConcreteCategory.congr_hom (NatTrans.congr_app u.symm _) x
  have r := ConcreteCategory.congr_hom (NatTrans.congr_app u'.symm _) x
  have t := ConcreteCategory.congr_hom (NatTrans.congr_app q _) x
  rw [NatTrans.comp_app,ConcreteCategory.comp_apply] at n
  rw [NatTrans.comp_app,ConcreteCategory.comp_apply,NatTrans.comp_app,ConcreteCategory.comp_apply,
      NatTrans.comp_app,ConcreteCategory.comp_apply] at l r
  rw [NatTrans.comp_app,ConcreteCategory.comp_apply,NatTrans.comp_app,ConcreteCategory.comp_apply] at t
  exact normalFramePoint p (w.app _ x) (a.app _ x) l r (hu x) n t

open Pointwise

/-- Compare two triangles on the same spine. The third face relates their
diagonals and degenerates wherever the two triangles already agree. -/
lemma compareRaw [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) [InnerFibration p]
    (i : Fin 2) (a b : A _⦋2⦌) (v : B _⦋2⦌)
    (h : A.δ 0 a = A.δ 0 b) (k : A.δ 2 a = A.δ 2 b)
    (l : p.app _ a = v) (r : p.app _ b = v)
    (d : A.δ (sideIndex i) (A.σ i (A.δ (sideIndex i) a)) = A.δ (sideIndex i) b) :
    ∃ c : A _⦋2⦌, A.δ (sideIndex i) c = A.δ (sideIndex i) b ∧
      A.δ (sideIndex i.rev) c = A.δ 1 a ∧ A.δ 1 c = A.δ 1 b ∧
      p.app _ c = B.σ i (B.δ 1 v) := by
  fin_cases i
  · obtain ⟨z,h₀,h₁,h₃,w⟩ := lift32 p (B.σ 0 v) a b (A.σ 0 (A.δ 2 a))
      h (δ_comp_σ_self_apply 0 _).symm (k.symm.trans (δ_comp_σ_succ_apply 0 _).symm)
      (l.trans (δ_comp_σ_self_apply 0 _).symm) (r.trans (δ_comp_σ_succ_apply 0 _).symm)
      (by rw [σ_naturality_apply,δ_naturality_apply,l]
          exact (δ_comp_σ_of_gt_apply (i := 2) (j := 0) (by decide) _).symm)
    refine ⟨A.δ 2 z,?_,?_,?_,?_⟩
    · exact (δ_comp_δ_apply (i := 2) (j := 2) (by decide) z).symm.trans
        ((congrArg (A.δ 2) h₃).trans d)
    · exact (δ_comp_δ_apply (i := 0) (j := 1) (by decide) z).trans (congrArg (A.δ 1) h₀)
    · exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) z).trans (congrArg (A.δ 1) h₁)
    · rw [δ_naturality_apply,w]
      exact δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _
  · obtain ⟨z,h₀,h₂,h₃,w⟩ := lift31 p (B.σ 2 v) (A.σ 1 (A.δ 0 a)) b a
      ((δ_comp_σ_self_apply 1 _).trans h) (δ_comp_σ_succ_apply 1 _) k.symm
      (by rw [σ_naturality_apply,δ_naturality_apply,l]
          exact (δ_comp_σ_of_le_apply (i := 0) (j := 1) (by decide) _).symm)
      (r.trans (δ_comp_σ_self_apply 2 _).symm) (l.trans (δ_comp_σ_succ_apply 2 _).symm)
    refine ⟨A.δ 1 z,?_,?_,?_,?_⟩
    · exact (δ_comp_δ_apply (i := 0) (j := 0) (by decide) z).trans
        ((congrArg (A.δ 0) h₀).trans d)
    · exact (δ_comp_δ_apply (i := 1) (j := 2) (by decide) z).symm.trans (congrArg (A.δ 1) h₃)
    · exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) z).symm.trans (congrArg (A.δ 1) h₂)
    · rw [δ_naturality_apply,w]
      exact δ_comp_σ_of_le_apply (i := 1) (j := 1) (by decide) _

lemma compareTri [C.Quasicategory] {U : SSet.{u}} (m : U ⟶ T) [Mono m] (i : Fin 2)
    (a b : T ⟶ Mapping Δ[2] C) (v : U ⟶ Mapping Δ[2] C)
    (h : a ≫ face i C = b ≫ face i C) (k : a ≫ face i.rev C = b ≫ face i.rev C)
    (l : m ≫ a = v) (r : m ≫ b = v) (x : T ⟶ C) (d : a ≫ face i C = still x) :
    ∃ c : T ⟶ Mapping Δ[2] C, c ≫ face i C = b ≫ face i C ∧
      c ≫ face i.rev C = a ≫ edgeRestriction C 1 ∧
      c ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 1 ∧
      m ≫ c = deg i (v ≫ edgeRestriction C 1) := by
  let A := Mapping T C
  let a' := (Pointwise.flip T C 2).symm a
  let b' := (Pointwise.flip T C 2).symm b
  have e (j : Fin 3) (hj : a ≫ edgeRestriction C j = b ≫ edgeRestriction C j) :
      A.δ j a' = A.δ j b' := by unfold A a' b'; rw [face_flip,face_flip,hj]
  have dd : A.δ (sideIndex i) (A.σ i (A.δ (sideIndex i) a')) = A.δ (sideIndex i) b' := by
    unfold A a' b'
    rw [face_flip,← flipDeg,face_flip,face_flip]
    unfold face at d h
    rw [degStill i,d,atI,stillEnd,← h,d]
  obtain ⟨c,u,w,t,f⟩ := compareRaw ((pre m).app C) i a' b' ((Pointwise.flip U C 2).symm v)
    (e 0 (by fin_cases i; exact k; exact h)) (e 2 (by fin_cases i; exact h; exact k))
    (by unfold a'; rw [pre_flip,l]) (by unfold b'; rw [pre_flip,r]) dd
  refine ⟨Pointwise.flip T C 2 c,?_,?_,?_,?_⟩
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [face,← face_flip,Equiv.symm_apply_apply,← face_flip]; exact u
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [face,← face_flip,Equiv.symm_apply_apply,← face_flip]; exact w
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply,← face_flip]; exact t
  · rw [← flip_pre,f,face_flip,← flipDeg,Equiv.apply_symm_apply]

abbrev cyl (T : SSet.{u}) := T ⊗ Δ[1]
abbrev projT (T : SSet.{u}) := fst T (Δ[1] : SSet.{u})

lemma spinePath [C.Quasicategory] (a b : T ⟶ Mapping Δ[2] C)
    (h : a ≫ edgeRestriction C 0 = b ≫ edgeRestriction C 0)
    (k : a ≫ edgeRestriction C 2 = b ≫ edgeRestriction C 2) :
    ∃ d : cyl T ⟶ Mapping Δ[2] C, ι₀ ≫ d = a ∧ ι₁ ≫ d = b ∧
      d ≫ edgeRestriction C 0 = projT T ≫ a ≫ edgeRestriction C 0 ∧
      d ≫ edgeRestriction C 2 = projT T ≫ a ≫ edgeRestriction C 2 := by
  let m := T ◁ ∂Δ[1].ι
  have w (r : Fin 3) (e : a ≫ edgeRestriction C r = b ≫ edgeRestriction C r) :
      MotKan.both a b ≫ edgeRestriction C r = m ≫ projT T ≫ a ≫ edgeRestriction C r := by
    apply MotKan.both_ext
    · rfl
    · exact e.symm
  have : Mono m := by
    rw [NatTrans.mono_iff_mono_app]; intro n
    rw [mono_iff_injective]; intro x y h
    have l := congrArg Prod.fst h
    have r := congrArg Prod.snd h
    exact Prod.ext l (Subtype.ext r)
  obtain ⟨d,l,r,t⟩ := liftSpine m _ _ (MotKan.both a b)
    (by rw [Category.assoc (projT T),Category.assoc (projT T),(faceEnds a).2.2]) (w 2 k) (w 0 h)
  exact ⟨d,congrArg (MotKan.ins T 0 ≫ ·) t,congrArg (MotKan.ins T 1 ≫ ·) t,r,l⟩

lemma collapse [C.Quasicategory] (i : Fin 2) (b : T ⟶ Mapping Δ[2] C)
    (x : T ⟶ C) (h : b ≫ face i C = still x) :
    ∃ d : cyl T ⟶ Mapping Δ[2] C, ι₀ ≫ d = b ∧ ι₁ ≫ d = deg i (b ≫ face i.rev C) ∧
      d ≫ face i C = projT T ≫ b ≫ face i C ∧
      d ≫ face i.rev C = projT T ≫ b ≫ face i.rev C := by
  have e : (b ≫ face i.rev C) ≫ atI i C = x := by
    fin_cases i
    · exact (faceEnds b).2.2.symm.trans ((congrArg (· ≫ atI 1 C) h).trans (stillEnd _ _))
    · exact (faceEnds b).2.2.trans ((congrArg (· ≫ atI 0 C) h).trans (stillEnd _ _))
  have u : b ≫ face i C = deg i (b ≫ face i.rev C) ≫ face i C := by rw [degStill,h,e]
  have v : b ≫ face i.rev C = deg i (b ≫ face i.rev C) ≫ face i.rev C := by
    fin_cases i
    · exact (degId 0 _ 0 (.inl rfl)).symm
    · exact (degId 1 _ 2 (.inr rfl)).symm
  fin_cases i
  · obtain ⟨d,l,r,s,t⟩ := spinePath _ _ v u
    exact ⟨d,l,r,t,s⟩
  · exact spinePath _ _ u v

lemma changeDiagonal [C.Quasicategory] (i : Fin 2) (a b : T ⟶ Mapping Δ[2] C)
    (x : T ⟶ C) (h : b ≫ face i C = still x)
    (s : a ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 1) :
    ∃ (d f : cyl T ⟶ Mapping Δ[2] C),
      ι₀ ≫ d = a ∧ ι₀ ≫ f = b ∧ ι₁ ≫ f = deg i (b ≫ face i.rev C) ∧
      d ≫ face i C = projT T ≫ a ≫ face i C ∧
      d ≫ face i.rev C = projT T ≫ a ≫ face i.rev C ∧
      f ≫ face i C = projT T ≫ b ≫ face i C ∧
      f ≫ face i.rev C = projT T ≫ b ≫ face i.rev C ∧
      d ≫ edgeRestriction C 1 = f ≫ edgeRestriction C 1 := by
  obtain ⟨f,l,r,u,v⟩ := collapse i b x h
  have e : f ≫ face i C = still (projT T ≫ x) := by rw [u,h,stillPre]
  have : Mono (ι₀ : T ⟶ cyl T) := mono_of_mono_fac (ι₀_fst T)
  obtain ⟨c,c₀,c₁,c₂,c₃⟩ := compareTri ι₀ i f (projT T ≫ b) b
    (by rw [u,Category.assoc]) (by rw [v,Category.assoc]) l (by rw [← Category.assoc,ι₀_fst,Category.id_comp]) _ e
  have q : (a ≫ face i C) ≫ atI i C = x := by
    rw [← diagEnd,s,diagEnd,h,atI,stillEnd]
  have k : c ≫ face i C = deg i ((projT T ≫ a) ≫ face i C) ≫ face i C := by
    rw [c₀,degStill,Category.assoc,h,stillPre,Category.assoc (projT T),Category.assoc (projT T),q]
  obtain ⟨d,d₀,d₁,d₂,d₃⟩ := rectify ι₀ i (projT T ≫ a) c a
    (by rw [c₂,Category.assoc,Category.assoc,s]) k
    (by rw [← Category.assoc,ι₀_fst,Category.id_comp]) (by rw [c₃,s])
  exact ⟨d,f,d₃,l,r,d₀.trans (Category.assoc _ _ _),d₁.trans (Category.assoc _ _ _),
    u,v,d₂.trans c₁⟩

lemma seamI (i : Fin 2) (w : T ⟶ SqC C) :
    tri w i ≫ edgeRestriction C 1 = tri w i.rev ≫ edgeRestriction C 1 := by
  fin_cases i
  · exact seam _
  · exact (seam _).symm

lemma normalizeLeg [C.Quasicategory] (i : Fin 2) (w : T ⟶ SqC C)
    (x : T ⟶ C) (hx : w ≫ atI i.rev _ = still x) :
    ∃ d : cyl T ⟶ SqC C, ι₀ ≫ d = w ∧
      d ≫ atI i _ = projT T ≫ w ≫ atI i _ ∧
      d ≫ atI i.rev _ = projT T ≫ w ≫ atI i.rev _ ∧
      d ≫ side i C = projT T ≫ w ≫ side i C ∧
      NormalLeg i (ι₁ ≫ d) (tri (ι₁ ≫ d) i) := by
  obtain ⟨a,b,l,r,t,_,m,n,q,s⟩ := changeDiagonal i.rev (tri w i) (tri w i.rev) x
    ((triBase _ _).trans hx) (seamI i w)
  rw [Fin.rev_rev] at t m q
  have gl : ∃ d, tri d i = a ∧ tri d i.rev = b := by
    fin_cases i
    · exact Square.glue a b s
    · obtain ⟨d,u,v⟩ := Square.glue b a s.symm
      exact ⟨d,v,u⟩
  obtain ⟨d,u,v⟩ := gl
  refine ⟨d,?_,?_,?_,?_,rfl,?_⟩
  · have z : tri (ι₀ ≫ d) i = tri w i := by rw [triPre,u,l]
    have y : tri (ι₀ ≫ d) i.rev = tri w i.rev := by rw [triPre,v,r]
    fin_cases i
    · exact Square.ext z y
    · exact Square.ext y z
  · rw [← triBase i d,u,m,triBase]
  · rw [← triBase i.rev d,v,n,triBase]
  · rw [← triSide i d,v,q,triSide]
  · rw [seamI i (ι₁ ≫ d),triPre,v,t,degId i.rev _ 1]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

lemma legExt (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    {a b : T ⟶ Rotation.Arr (Mapping J C)}
    (l : legOver a j = legOver b j) (r : legOver a k = legOver b k) : a = b := by
  apply uncurry_injective
  apply cornerExt p
  · rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry l
  · rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry r

lemma normalizeLine [C.Quasicategory]
    (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    (a : T ⟶ Rotation.Arr (Mapping J C)) (x : T ⟶ C)
    (hx : a ≫ atI i.rev _ = x ≫ diagonal J C) :
    ∃ (z : cyl T ⟶ Rotation.Arr (Mapping J C)) (w : T ⟶ SqC C),
      ι₀ ≫ z = a ∧ z ≫ atI i _ = projT T ≫ a ≫ atI i _ ∧
      z ≫ atI i.rev _ = projT T ≫ a ≫ atI i.rev _ ∧ Normal i (ι₁ ≫ z) j k w := by
  have fixed (l : Δ[1] ⟶ J) : legOver a l ≫ atI i.rev _ = still x := by
    rw [legOver,atI,ev,hx,diagPre]
  obtain ⟨b,l,u,v,s,n⟩ := normalizeLeg i _ _ (fixed j)
  obtain ⟨d,r,u',v',s',n'⟩ := normalizeLeg i _ _ (fixed k)
  have eq : b ≫ side i C = d ≫ side i C := by
    rw [s,s',legOver,legOver,side,actComp,actComp,commonLeg j k i p.w]
  obtain ⟨z,h,g⟩ := matchLegs p b d eq
  have le (m : T ⟶ cyl T) (f : Δ[1] ⟶ J) : legOver (m ≫ z) f = m ≫ legOver z f :=
    Category.assoc _ _ _
  have ee : tri (ι₁ ≫ b) i ≫ edgeRestriction C 1 = tri (ι₁ ≫ d) i ≫ edgeRestriction C 1 := by
    rw [← (normalSides n).2.1,← (normalSides n').2.1,Category.assoc,Category.assoc,eq]
  have gl : ∃ w, tri w i = tri (ι₁ ≫ b) i ∧ tri w i.rev = tri (ι₁ ≫ d) i := by
    fin_cases i
    · exact Square.glue _ _ ee
    · obtain ⟨w,o,q⟩ := Square.glue _ _ ee.symm
      exact ⟨w,q,o⟩
  obtain ⟨w,o,q⟩ := gl
  have ends (t : Fin 2) (f : Δ[1] ⟶ J) (c : cyl T ⟶ SqC C) (hc : legOver z f = c)
      (e : c ≫ atI t _ = projT T ≫ legOver a f ≫ atI t _) :
      (z ≫ atI t _) ≫ (pre f).app C = (projT T ≫ a ≫ atI t _) ≫ (pre f).app C := by
    rw [atI,← ev,Category.assoc (projT T),← ev]
    exact (congrArg (· ≫ atI t _) hc).trans e
  refine ⟨z,w,legExt p (by rw [le,h,l]) (by rw [le,g,r]),cornerExt p (ends _ _ _ h u)
    (ends _ _ _ g u'),cornerExt p (ends _ _ _ h v) (ends _ _ _ g v'),?_⟩
  rw [Normal,le,le,h,g,o,q]
  exact ⟨n,n'⟩

open SSet.HomotopyCategory

lemma readConst {X : SSet.{u}} (e : pt ⟶ X) :
    e = SSet.const (e.app _ PUnit.unit) := by
  rw [← SSet.const_comp,show SSet.const (X := pt) PUnit.unit = 𝟙 pt from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]

lemma realizeEdge {x y : Vertex A} (e : Edge x y) :
    ∃ a : pt ⟶ Rotation.Arr A, readSimplex a = e.edge ∧
      a ≫ atI 0 _ = SSet.const x ∧ a ≫ atI 1 _ = SSet.const y := by
  let a := name (SSet.yonedaEquiv.symm e.edge)
  have h : readSimplex a = e.edge := by
    unfold a; rw [readSimplex,name,uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  have q (i : Fin 2) : a ≫ atI i _ = SSet.const (A.δ i.rev e.edge) := by
    rw [← h,readEnd a _ i (readConst _)]
    exact readConst _
  exact ⟨a,h,(q 0).trans (congrArg SSet.const e.src_eq),(q 1).trans (congrArg SSet.const e.tgt_eq)⟩

lemma moveAlong [A.Quasicategory] {x y : Vertex A} (a : pt ⟶ Rotation.Arr A)
    (l : a ≫ atI 0 _ = SSet.const x) (r : a ≫ atI 1 _ = SSet.const y)
    (h : Good (readSimplex a)) (hx : Universal i x) : Universal i y := by
  fin_cases i
  · exact moveInitial a l r h hx
  · let e := edgeOf a l r
    have : IsIso (homMk e) := (good_iff e).mp h
    have hi : IsIso (inv (homMk e)) := by infer_instance
    obtain ⟨d,hd⟩ := representative (inv (homMk e))
    obtain ⟨b,q,u,v⟩ := realizeEdge d
    apply moveTerminal b u v _ hx
    rw [q,good_iff,hd]
    exact hi

lemma moveSpan [C.Quasicategory] {y : Vertex (Mapping J C)} {a b : Vertex (coneAt i y)}
    (e : pt ⟶ Rotation.Arr (coneAt i y)) (l : e ≫ atI 0 _ = SSet.const a)
    (r : e ≫ atI 1 _ = SSet.const b) (x : Vertex C)
    (k : e ≫ act Span.obj = ident x) (h : Universal i a) : Universal i b := by
  have : (coneAt i y).Quasicategory := pathsQuasi _ _
  apply moveAlong e l r _ h
  apply pathsGood
  change Good (Span.obj.app _ (readSimplex e))
  rw [← readAct,k,readIdent]
  exact goodConstant _ _

lemma pinUniversal {g : A ⟶ C} (a : Vertex (Frame i g)) (y : Vertex C)
    (c : Vertex (Span i (SSet.const y) g)) (h : Frame.proj.app _ a = y)
    (l : Frame.tip.app _ a = Span.obj.app _ c) (r : Frame.line.app _ a = Span.hom.app _ c) :
    Universal i (Frame.pin a) ↔ Universal i c := by
  subst y
  rw [show Frame.pin a = c from Subtype.ext (Prod.ext l r)]

lemma frameMove [C.Quasicategory] (a : Δ[1] ⊗ pt ⟶ Frame i (diagonal J C))
    (y : Vertex (Mapping J C)) (x : Vertex C)
    (h : a ≫ Frame.proj = SSet.const y) (t : a ≫ Frame.tip = SSet.const x)
    (u v : Vertex (Frame i (diagonal J C)))
    (l : MappingCore.atEnd 0 pt ≫ a = SSet.const u)
    (r : MappingCore.atEnd 1 pt ≫ a = SSet.const v) (hu : Universal i (Frame.pin u)) :
    Universal i (Frame.pin v) := by
  obtain ⟨b,b₀,b₁⟩ := Span.make i (SSet.const y) (diagonal J C) (a ≫ Frame.tip) (a ≫ Frame.line)
    (by rw [(Frame.sides a).1,h,comp_const]) (Frame.sides a).2
  let f (n : Fin 2) := MappingCore.atEnd n pt
  let c (n : Fin 2) := (f n ≫ b).app (Opposite.op ⦋0⦌) PUnit.unit
  have eq (n : Fin 2) (w : Vertex (Frame i (diagonal J C))) (e : f n ≫ a = SSet.const w) :
      Universal i (Frame.pin w) ↔ Universal i (c n) := by
    apply pinUniversal
    · have m : SSet.const (X := pt) (Frame.proj.app _ w) = SSet.const y := by
        rw [← const_comp,← e,Category.assoc,h,comp_const]
      have z := ConcreteCategory.congr_hom (NatTrans.congr_app m (Opposite.op ⦋0⦌)) PUnit.unit
      rwa [constVertex,constVertex] at z
    · have m : SSet.const (X := pt) (Frame.tip.app _ w) = (f n ≫ b) ≫ Span.obj := by
        rw [← const_comp,← e,Category.assoc,Category.assoc,b₀]
      have z := ConcreteCategory.congr_hom (NatTrans.congr_app m (Opposite.op ⦋0⦌)) PUnit.unit
      rw [constVertex] at z
      exact z
    · have m : SSet.const (X := pt) (Frame.line.app _ w) = (f n ≫ b) ≫ Span.hom := by
        rw [← const_comp,← e,Category.assoc,Category.assoc,b₁]
      have z := ConcreteCategory.congr_hom (NatTrans.congr_app m (Opposite.op ⦋0⦌)) PUnit.unit
      rw [constVertex] at z
      exact z
  apply (eq 1 v r).mpr
  refine moveSpan (curry b) ?_ ?_ x ?_ ((eq 0 u l).mp hu)
  · rw [atI,← end_uncurry,uncurry_curry]; exact readConst _
  · rw [atI,← end_uncurry,uncurry_curry]; exact readConst _
  · rw [act,← curry_natural_right,b₀,t]; rfl

lemma frameHomotopy [C.Quasicategory] (b : cyl T ⟶ Frame i (diagonal J C))
    (a : T ⟶ Frame i (diagonal J C))
    (h : b ≫ Frame.proj = projT T ≫ a ≫ Frame.proj)
    (t : b ≫ Frame.tip = projT T ≫ a ≫ Frame.tip)
    (l : ι₀ ≫ b = a)
    (hu : ∀ x : Vertex T, Universal i (Frame.pin (a.app _ x))) :
    ∀ x : Vertex T, Universal i (Frame.pin ((ι₁ ≫ b).app _ x)) := by
  intro x
  let m : Δ[1] ⊗ pt ⟶ cyl T := (β_ _ _).hom ≫ (SSet.const x ▷ Δ[1])
  have e : m ≫ projT T = SSet.const x := rfl
  have p : MappingCore.atEnd 0 pt ≫ m = SSet.const x ≫ ι₀ := rfl
  have q : MappingCore.atEnd 1 pt ≫ m = SSet.const x ≫ ι₁ := rfl
  refine frameMove (m ≫ b) ((a ≫ Frame.proj).app _ x) ((a ≫ Frame.tip).app _ x)
    ?_ ?_ (a.app _ x) _ ?_ ?_ (hu x)
  · rw [Category.assoc,h,← Category.assoc,e,const_comp]
  · rw [Category.assoc,t,← Category.assoc,e,const_comp]
  · rw [← Category.assoc,p,Category.assoc,l,const_comp]
  · rw [← Category.assoc,q,Category.assoc,const_comp]

theorem normalizeFamily [C.Quasicategory]
    (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    (a : T ⟶ Frame i (diagonal J C))
    (hu : ∀ x : Vertex T, Universal i (Frame.pin (a.app _ x))) :
    ∃ w : T ⟶ SqC C, w ≫ atI i _ = (a ≫ Frame.proj) ≫ (pre j).app C ∧
      w ≫ side i C = (a ≫ Frame.proj) ≫ (pre k).app C ∧
      ∀ x : Vertex T, Universal i (chosen (w.app _ x) i) := by
  obtain ⟨z,w,l,s,t,n⟩ := normalizeLine p (a ≫ Frame.line) _ (Frame.sides a).2
  rw [(Frame.sides a).1] at s
  rw [(Frame.sides a).2,← Category.assoc (projT T)] at t
  obtain ⟨b,e,f,g⟩ := Frame.make i (diagonal J C) _ _ z s t
  have b₀ : ι₀ ≫ b = a := by
    apply Frame.ext
    · rw [Category.assoc,e,← Category.assoc,ι₀_fst,Category.id_comp]
    · rw [Category.assoc,f,← Category.assoc,ι₀_fst,Category.id_comp]
    · rw [Category.assoc,g,l]
  have q := frameHomotopy b a e f b₀ hu
  have hn : Normal i ((ι₁ ≫ b) ≫ Frame.line) j k w := by rw [Category.assoc,g]; exact n
  have v := normalFamily p (ι₁ ≫ b) w hn q
  rw [Category.assoc ι₁ b,e,← Category.assoc,ι₁_fst,Category.id_comp] at v
  exact ⟨w,v⟩

theorem completeCorner [C.Quasicategory] (hc : FiniteComplete C)
    (a b : T ⟶ Rotation.Arr C) (i : Fin 2) (e : a ≫ atI i C = b ≫ atI i C) :
    ∃ w : T ⟶ SqC C, w ≫ atI i _ = a ∧ w ≫ side i C = b ∧
      ∀ x : Vertex T, Universal i (chosen (w.app _ x) i) := by
  obtain ⟨J,hJ,j,k,d,l,r,p⟩ := cornerDiagram a b i e
  obtain ⟨f,h,u⟩ := finiteFamily hc hJ i d
  obtain ⟨w,v,s,t⟩ := normalizeFamily p f u
  rw [h,l] at v
  rw [h,r] at s
  exact ⟨w,v,s,t⟩

theorem rotations [C.Quasicategory] (hc : FiniteComplete C) {z : Vertex C}
    (h : Rotation.Zero z) :
    (∃ R, CofiberRotation z R) ∧ (∃ F, FiberRotation z F) := by
  constructor
  · obtain ⟨l,u,v⟩ := zeroFamily h 0 (Rotation.src C)
    obtain ⟨w,r,s,t⟩ := completeCorner hc (𝟙 _) l 0 ((Category.id_comp _).trans u.symm)
    refine ⟨_,w,r,?_,rfl,t⟩
    have e := ev w (atI 0 C) 1
    rw [← Category.assoc,e.symm,s]
    exact v
  · obtain ⟨l,u,v⟩ := zeroFamily h 1 (Rotation.tgt C)
    obtain ⟨w,r,s,t⟩ := completeCorner hc l (𝟙 _) 1 (u.trans (Category.id_comp _).symm)
    refine ⟨_,w,s,?_,rfl,t⟩
    rw [← Category.assoc,r]
    exact v

lemma quasiRetract [B.Quasicategory] (a : A ⟶ B) (b : B ⟶ A) (e : a ≫ b = 𝟙 _) :
    A.Quasicategory where
  hornFilling' _ _ f l r := by
    obtain ⟨g,h⟩ := Quasicategory.hornFilling l r (f ≫ a)
    exact ⟨g ≫ b,by rw [← Category.assoc,← h,Category.assoc,e,Category.comp_id]⟩

lemma universalSection [B.Quasicategory] (a : A ⟶ B) (b : B ⟶ A) (e : a ≫ b = 𝟙 _)
    (x : Vertex A) (hx : Universal i (a.app _ x)) (y : Vertex A) :
    Universal i y ↔ Universal i (a.app _ y) := by
  have := quasiRetract a b e
  refine ⟨fun hy => ?_,universalRetract a b e y⟩
  have u := universalRetract a b e x hx
  obtain ⟨d,_⟩ := obtainArrow (u y)
  obtain ⟨l,r⟩ := endPair i x y d
  let t := d ≫ incl i x y
  refine moveUniversal i (t ≫ act a) ?_ ?_ ?_ hx
  · unfold t; rw [atI,ev,l,const_comp]
  · unfold t; rw [atI,ev,r,const_comp]
  · rw [readAct]
    exact good_map _ (goodBetween i u hy _ l r)

lemma normalCone [C.Quasicategory]
    (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    {y : Vertex (Mapping J C)} (c : Vertex (coneAt i y)) (hc : Universal i c) :
    ∃ (d : pt ⟶ coneAt i y) (w : pt ⟶ SqC C), Normal i (d ≫ Span.hom) j k w ∧
      Universal i (d.app _ PUnit.unit) := by
  let f := SSet.const (X := pt) c
  have v := Span.sides f
  rw [comp_const] at v
  obtain ⟨z,w,l,s,t,n⟩ := normalizeLine p (f ≫ Span.hom) _ v.2
  rw [v.1,comp_const] at s
  rw [v.2,← Category.assoc (projT pt)] at t
  obtain ⟨b,e,g⟩ := Span.make i (SSet.const y) (diagonal J C) _ z
    (by rw [comp_const,s]) t
  have u : ι₀ ≫ b = f := by
    apply Span.ext
    · rw [Category.assoc,e,← Category.assoc,ι₀_fst,Category.id_comp]
    · rw [Category.assoc,g,l]
  refine ⟨ι₁ ≫ b,w,by rw [Category.assoc,g]; exact n,?_⟩
  let m := (β_ (Δ[1] : SSet.{u}) pt).hom
  refine moveSpan (curry (m ≫ b)) ?_ ?_ (Span.obj.app _ c) ?_ hc
  · rw [atI,← end_uncurry,uncurry_curry]; exact u
  · rw [atI,← end_uncurry,uncurry_curry]; exact readConst (ι₁ ≫ b)
  · rw [act,← curry_natural_right,Category.assoc,e]; unfold f; rw [const_comp,comp_const,comp_const]; rfl

lemma squareSectionIff [C.Quasicategory] (hc : FiniteComplete C) (hj : Finite J.N)
    (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    (s : Vertex (SqC C)) (y : Vertex (Mapping J C))
    (l : ((pre j).app C).app _ y = (atI i _).app _ s)
    (r : ((pre k).app C).app _ y = (side i C).app _ s)
    (a : completions s i ⟶ coneAt i y)
    (ha : Normal i (a ≫ Span.hom) j k (incSq s i))
    (ta : a ≫ Span.obj = incSq s i ≫ tipAt i.rev C) :
    ∀ x : Vertex (completions s i), Universal i x ↔ Universal i (a.app _ x) := by
  have : (coneAt i y).Quasicategory := pathsQuasi _ _
  obtain ⟨b,hb⟩ := squareRetraction p s y l r a ha
  obtain ⟨c,u⟩ : ∃ c : Vertex (coneAt i y), Universal i c := by
    obtain ⟨f,rfl⟩ := unname y
    unfold coneAt
    rw [constName]
    fin_cases i
    · exact (hc J hj f).2
    · exact (hc J hj f).1
  obtain ⟨d,w,n,v⟩ := normalCone p c u
  obtain ⟨o,ho⟩ := normalExists p w
  have eq := normalUnique p n ho.1
  rw [← eq,(Span.sides d).1,comp_const] at ho
  obtain ⟨m,hm⟩ := squareLift s i w
    (by rw [← ho.2.2.1,const_comp,l]) (by rw [← ho.2.2.2,const_comp,r])
  have z : m ≫ a = d := by
    apply Span.ext
    · rw [Category.assoc,ta,← Category.assoc,hm]
      have e := ho.2.1
      rw [(Span.sides d).2] at e
      have k' := congrArg (· ≫ (pre j).app C) e
      rw [diagPre,diagPre] at k'
      have f := congrArg (· ≫ atI 0 C) k'
      rw [atI,stillEnd,stillEnd] at f
      exact f.symm
    · have f := normalPre ha m
      rw [hm] at f
      rw [Category.assoc]
      exact normalUnique p f n
  have zz : Universal i (a.app _ (m.app _ PUnit.unit)) := by
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,z]
    exact v
  exact universalSection a b hb _ zz

lemma normalFramePointIff [C.Quasicategory] (hc : FiniteComplete C) (hj : Finite J.N)
    (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    (s : Vertex (SqC C)) (c : Vertex (Frame i (diagonal J C)))
    (l : ((pre j).app C).app _ (Frame.proj.app _ c) = (atI i _).app _ s)
    (r : ((pre k).app C).app _ (Frame.proj.app _ c) = (side i C).app _ s)
    (hn : Normal i (SSet.const (X := pt) (Frame.line.app _ c)) j k (SSet.const s))
    (ht : Frame.tip.app _ c = (tipAt i.rev C).app _ s) :
    Universal i (chosen s i) ↔ Universal i (Frame.pin c) := by
  obtain ⟨a,ha,ta⟩ := squareSection p s _ l r
  have u := normalPre ha (SSet.const (X := pt) (chosen s i))
  rw [const_comp,const_comp] at u
  have g := normalUnique p u hn
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app g (Opposite.op ⦋0⦌)) PUnit.unit
  rw [constVertex,constVertex] at e
  have t := ConcreteCategory.congr_hom (NatTrans.congr_app ta _) (chosen s i)
  have f : a.app _ (chosen s i) = Frame.pin c := Subtype.ext (Prod.ext (t.trans ht.symm) e)
  exact (squareSectionIff hc hj p s _ l r a ha ta _).trans (by rw [f])

/-- Encode a family of squares as cones on the corner. Universality is
equivalent in both models, including for a nonconstant family of diagrams. -/
theorem squareAsCones [C.Quasicategory] (hc : FiniteComplete C) (hj : Finite J.N)
    (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    (w : T ⟶ SqC C) (d : T ⟶ Mapping J C)
    (l : d ≫ (pre j).app C = w ≫ atI i _)
    (r : d ≫ (pre k).app C = w ≫ side i C) :
    ∃ a : T ⟶ Frame i (diagonal J C), a ≫ Frame.proj = d ∧
      a ≫ Frame.tip = w ≫ tipAt i.rev C ∧ Normal i (a ≫ Frame.line) j k w ∧
      ∀ x : Vertex T, Universal i (chosen (w.app _ x) i) ↔ Universal i (Frame.pin (a.app _ x)) := by
  obtain ⟨z,n,t,u,v⟩ := normalExists p w
  have e := cornerExt p (u.trans l.symm) (v.trans r.symm)
  obtain ⟨a,h,q,g⟩ := Frame.make i (diagonal J C) d _ z e t
  have hn : Normal i (a ≫ Frame.line) j k w := by rw [g]; exact n
  refine ⟨a,h,q,hn,fun x => ?_⟩
  have m := normalPre hn (SSet.const (X := pt) x)
  rw [const_comp,const_comp,NatTrans.comp_app,ConcreteCategory.comp_apply] at m
  rw [← h] at l r
  have l' := ConcreteCategory.congr_hom (NatTrans.congr_app l _) x
  have r' := ConcreteCategory.congr_hom (NatTrans.congr_app r _) x
  have t' := ConcreteCategory.congr_hom (NatTrans.congr_app q _) x
  simp only [NatTrans.comp_app,ConcreteCategory.comp_apply] at l' r' t'
  exact normalFramePointIff hc hj p (w.app _ x) (a.app _ x) l' r' m t'

/-- Comparing two families with the same fixed corner, relative to any
subfamily of the parameter. -/
theorem compareFrames [A.Quasicategory] [C.Quasicategory]
    {g : A ⟶ C} (a b : T ⟶ Frame i g) (e : a ≫ Frame.proj = b ≫ Frame.proj)
    (h : ∀ x : Vertex T, Universal i (Frame.pin ((chooseEnd i a b).app _ x)))
    (m : B ⟶ T) [Mono m] (d : B ⟶ Rotation.Arr (Frame i g))
    (l : d ≫ atI 0 _ = m ≫ a) (r : d ≫ atI 1 _ = m ≫ b)
    (t : d ≫ act Frame.proj = m ≫ still (a ≫ Frame.proj)) :
    ∃ f : T ⟶ Rotation.Arr (Frame i g), f ≫ atI 0 _ = a ∧ f ≫ atI 1 _ = b ∧
      f ≫ act Frame.proj = still (a ≫ Frame.proj) ∧ m ≫ f = d := by
  have := Frame.inner i g
  refine relArrow Frame.proj a b e ?_ m d l r t
  intro x y
  apply Frame.localOfUniversal
  fin_cases i
  · exact h x
  · exact h y

/-- The third rotation, one inverse comparison, and the two row tests
are the geometric calculations still needed after completing corners. -/
theorem criterionOfRotationLaws [C.Quasicategory] (hc : FiniteComplete C) {z : Vertex C}
    (h : Rotation.Zero z) {S : C ⟶ C} (e : CategoricalEquivalence S)
    (cube : ∀ R, CofiberRotation z R →
      NaturallyEquivalent (R ≫ R ≫ R) ((ihom Δ[1]).map S))
    (unit : ∀ R F, CofiberRotation z R → FiberRotation z F → CategoricalEquivalence R →
      NaturallyEquivalent (F ≫ R) (𝟙 _))
    (push : ∀ R, CofiberRotation z R → CategoricalEquivalence R →
      ∀ q : Δ[1] ⟶ Rotation.Arr C, Pushout (Named q) ↔ Invertible (q ≫ R ≫ Rotation.tgt C))
    (pull : ∀ F, FiberRotation z F → CategoricalEquivalence F →
      ∀ q : Δ[1] ⟶ Rotation.Arr C, Pullback (Named q) ↔ Invertible (q ≫ F ≫ Rotation.src C)) :
    Calculation z S ∧ Stable C := by
  obtain ⟨⟨R,r⟩,⟨F,f⟩⟩ := rotations hc h
  have c := cube R r
  have er := rotationEquivalence c e
  have u := unit R F r f er
  have ef : CategoricalEquivalence F := ⟨R,u,otherInverse er u⟩
  exact criterionOfComparisons e r f c u (push R r er) (pull F f ef)

open Family SSet.HomotopyCategory

lemma repTip {f : J ⟶ Mapping T C} {a : T ⟶ Total i J C} {c : Vertex (Cones i f)}
    (h : Represents c a) : Named (a ≫ Frame.tip) = Span.obj.app _ c := by
  have e := h.witness.obj
  rw [Category.assoc,const_comp] at e
  have w : name (a ≫ Frame.tip) = SSet.const (Span.obj.app _ c) := by
    unfold name
    change curry (fst T pt ≫ a ≫ Frame.tip) = _
    rw [e,curry_uncurry]
  rw [Named,w,constVertex]

lemma repUniversal [C.Quasicategory] {f : J ⟶ Mapping T C} {a : T ⟶ Total i J C}
    {c : Vertex (Cones i f)} (h : Represents c a)
    (u : ∀ x : Vertex T, Universal i (Frame.pin (a.app _ x))) : Universal i c := by
  intro d
  obtain ⟨b,hb⟩ := rep d
  fin_cases i
  · apply transfer h hb
    intro x y
    exact Frame.localOfUniversal _ _ (u x)
  · apply transfer hb h
    intro x y
    exact Frame.localOfUniversal _ _ (u y)

lemma universalIso [A.Quasicategory] (x y : Vertex A) (h : Universal i x) (k : Universal i y) :
    Nonempty (mk x ≅ mk y) := by
  obtain ⟨d,_⟩ := obtainArrow (h y)
  obtain ⟨l,r⟩ := endPair i x y d
  have g := goodBetween i h k _ l r
  fin_cases i
  · let e := edgeOf _ l r
    have : IsIso (homMk e) := (good_iff e).mp g
    exact ⟨asIso (homMk e)⟩
  · let e := edgeOf _ r l
    have : IsIso (homMk e) := (good_iff e).mp g
    exact ⟨(asIso (homMk e)).symm⟩

lemma frameTipUnique [C.Quasicategory] (a b : T ⟶ Total i J C)
    (e : a ≫ Frame.proj = b ≫ Frame.proj)
    (u : ∀ x : Vertex T, Universal i (Frame.pin (a.app _ x)))
    (v : ∀ x : Vertex T, Universal i (Frame.pin (b.app _ x))) :
    NaturallyEquivalent (a ≫ Frame.tip) (b ≫ Frame.tip) := by
  let f := turn (b ≫ Frame.proj)
  have hf : b ≫ Frame.proj = turn f := (turnTurn _).symm
  obtain ⟨c,h⟩ := ofRep a (e.trans hf)
  obtain ⟨d,k⟩ := ofRep b hf
  have : (Cones i f).Quasicategory := pathsQuasi _ _
  obtain ⟨z⟩ := universalIso c d (repUniversal h u) (repUniversal k v)
  unfold NaturallyEquivalent
  rw [repTip h,repTip k]
  exact ⟨(mapHomotopyCategory Span.obj).mapIso z⟩

theorem cornerUnique [C.Quasicategory] (hc : FiniteComplete C)
    (i : Fin 2) (w v : T ⟶ SqC C)
    (l : w ≫ atI i _ = v ≫ atI i _) (r : w ≫ side i C = v ≫ side i C)
    (u : ∀ x : Vertex T, Universal i (chosen (w.app _ x) i))
    (t : ∀ x : Vertex T, Universal i (chosen (v.app _ x) i)) :
    NaturallyEquivalent (w ≫ tipAt i.rev C) (v ≫ tipAt i.rev C) := by
  obtain ⟨J,hJ,j,k,d,m,n,p⟩ := cornerDiagram (w ≫ atI i _) (w ≫ side i C) i (meet i w).symm
  obtain ⟨a,ea,ta,_,ha⟩ := squareAsCones hc hJ p w d m n
  obtain ⟨b,eb,tb,_,hb⟩ := squareAsCones hc hJ p v d (m.trans l) (n.trans r)
  rw [← ta,← tb]
  exact frameTipUnique a b (ea.trans eb.symm) (fun x => (ha x).mp (u x))
    (fun x => (hb x).mp (t x))
variable {U : SSet.{u}}

/-- The first vertex for pushouts, last for pullbacks. -/
def startAt (i : Fin 2) {n : ℕ} (x : T _⦋n+1⦌) : Vertex T :=
  (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm (chooseEnd i 0 (Fin.last _)))

abbrev ExactAt (i : Fin 2) (s : Vertex (SqC C)) := Universal i (chosen s i)

/-- Extend a family of squares over specified corners. Only the initial
(resp. terminal) vertex of each missing simplex must be universal. -/
theorem cornerExtension [C.Quasicategory] (hc : FiniteComplete C)
    (i : Fin 2) (S : T.Subcomplex) (all : ∀ v : Vertex T, v ∈ S.obj _)
    (a b : T ⟶ Rotation.Arr C) (e : a ≫ atI i C = b ≫ atI i C)
    (w : (S : SSet) ⟶ SqC C) (l : w ≫ atI i _ = S.ι ≫ a) (r : w ≫ side i _ = S.ι ≫ b)
    (u : ∀ n (x : T _⦋n+1⦌), x ∉ S.obj _ →
      ExactAt i (w.app _ ⟨startAt i x,all _⟩)) :
    ∃ z : T ⟶ SqC C, z ≫ atI i _ = a ∧ z ≫ side i _ = b ∧ S.ι ≫ z = w := by
  obtain ⟨J,hJ,j,k,d,m,n,p⟩ := cornerDiagram a b i e
  obtain ⟨f,h,_,hn,hu⟩ := squareAsCones hc hJ p w (S.ι ≫ d)
    (by rw [Category.assoc,m,l]) (by rw [Category.assoc,n,r])
  have := Frame.inner i (diagonal J C)
  let v (x : Vertex T) := f.app _ ⟨x,all x⟩
  obtain ⟨g,hg,q,_⟩ := relativeLift Frame.proj d S f h v
    (fun x => ConcreteCategory.congr_hom (NatTrans.congr_app h _) ⟨x,all x⟩)
    (fun _ => rfl) (by
      intro t x hx
      apply Frame.localOfUniversal
      have hv := (hu _).mp (u t x hx)
      fin_cases i <;> exact hv)
  obtain ⟨z,s,t,_,_,bnd⟩ := glueLegsRel S.ι i (g ≫ Frame.line) _ (Frame.sides g).2 j k p.w w
    (by rw [← Category.assoc,q]; exact hn)
  rw [(Frame.sides g).1,hg,m] at s
  rw [(Frame.sides g).1,hg,n] at t
  exact ⟨z,s,t,bnd⟩

abbrev tube (S : T.Subcomplex) := (∂Δ[1]).unionProd S

lemma tubeAll (S : T.Subcomplex) (v : Vertex (Δ[1] ⊗ T)) : v ∈ (tube S).obj _ :=
  Or.inr ⟨by rw [boundary_obj_eq_univ 0 1]; trivial,Set.mem_univ _⟩

lemma tubeStart (i : Fin 2) (S : T.Subcomplex) {n : ℕ} (x : (Δ[1] ⊗ T) _⦋n+1⦌)
    (h : x ∉ (tube S).obj _) :
    (startAt i x).1 = stdSimplex.obj₀Equiv.symm i := by
  have sur : Function.Surjective (stdSimplex.asOrderHom x.1) :=
    Classical.byContradiction fun hh => h (.inr ⟨hh,Set.mem_univ _⟩)
  have e : stdSimplex.asOrderHom x.1 (chooseEnd i 0 (Fin.last _)) = i := by
    obtain ⟨j,hj⟩ := sur i
    fin_cases i
    · exact le_antisymm (((stdSimplex.asOrderHom x.1).monotone (Fin.zero_le j)).trans_eq hj) (Fin.zero_le _)
    · exact le_antisymm (Fin.le_last _) (hj.ge.trans ((stdSimplex.asOrderHom x.1).monotone (Fin.le_last j)))
  apply stdSimplex.ext
  intro k
  have hk : k = 0 := by omega
  subst k
  exact e

structure TubeData (S : T.Subcomplex) (f g : T ⟶ A) (w : (S : SSet) ⟶ Rotation.Arr A)
    (d : (tube S : SSet) ⟶ A) : Prop where
  partialMap : Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ d = uncurry w
  fixed : Subcomplex.unionProd.ι₂ ∂Δ[1] S ≫ d = uncurry (pairEnds f g)

lemma makeTube (S : T.Subcomplex) (f g : T ⟶ A) (w : (S : SSet) ⟶ Rotation.Arr A)
    (l : w ≫ atI 0 _ = S.ι ≫ f) (r : w ≫ atI 1 _ = S.ι ≫ g) :
    ∃ d, TubeData S f g w d := by
  let p := Subcomplex.unionProd.isPushout ∂Δ[1] S
  have e : (∂Δ[1].ι ▷ (S : SSet)) ≫ uncurry w = bd ◁ S.ι ≫ uncurry (pairEnds f g) := by
    rw [← uncurry_pre_app,← uncurry_natural_left,pairPre,(pairIff _ _ w).mpr ⟨l,r⟩]
  exact ⟨p.desc _ _ e,p.inl_desc _ _ _,p.inr_desc _ _ _⟩

namespace TubeData
variable {S : T.Subcomplex} {f g : T ⟶ A} {w : (S : SSet) ⟶ Rotation.Arr A}
  {d : (tube S : SSet) ⟶ A}

lemma project (h : TubeData S f g w d) (p : A ⟶ B) (b : T ⟶ Rotation.Arr B)
    (u : w ≫ act p = S.ι ≫ b)
    (l : b ≫ atI 0 _ = f ≫ p) (r : b ≫ atI 1 _ = g ≫ p) :
    d ≫ p = (tube S).ι ≫ uncurry b := by
  apply (Subcomplex.unionProd.isPushout ∂Δ[1] S).hom_ext
  · rw [← Category.assoc,h.partialMap,Subcomplex.unionProd.ι₁_ι_assoc,← uncurry_natural_right]
    exact (congrArg uncurry u).trans (uncurry_natural_left _ _)
  · rw [← Category.assoc,h.fixed,Subcomplex.unionProd.ι₂_ι_assoc,← uncurry_natural_right,
      pairPost,← uncurry_pre_app,(pairIff _ _ b).mpr ⟨l,r⟩]

lemma extract (h : TubeData S f g w d) (z : Δ[1] ⊗ T ⟶ A) (e : (tube S).ι ≫ z = d) :
    curry z ≫ atI 0 _ = f ∧ curry z ≫ atI 1 _ = g ∧ S.ι ≫ curry z = w := by
  have l : (∂Δ[1].ι ▷ T) ≫ z = uncurry (pairEnds f g) := by
    rw [← Subcomplex.unionProd.ι₂_ι,Category.assoc,e,h.fixed]
  have r : (Δ[1] ◁ S.ι) ≫ z = uncurry w := by
    rw [← Subcomplex.unionProd.ι₁_ι,Category.assoc,e,h.partialMap]
  have b := (pairIff f g (curry z)).mp (uncurry_injective (by rw [uncurry_pre_app,uncurry_curry,l]))
  exact ⟨b.1,b.2,uncurry_injective (by rw [uncurry_natural_left,uncurry_curry,r])⟩

lemma vertex (h : TubeData S f g w d) (i : Fin 2) (x : Vertex (Δ[1] ⊗ T))
    (e : x.1 = stdSimplex.obj₀Equiv.symm i) :
    d.app _ ⟨x,tubeAll S x⟩ = (chooseEnd i f g).app _ x.2 := by
  obtain ⟨y,t⟩ := x
  change y = _ at e
  subst y
  have r := h.fixed
  rw [pairEnds,uncurry_curry] at r
  have u := ConcreteCategory.congr_hom (NatTrans.congr_app r (Opposite.op ⦋0⦌))
      ((((MotKan.ins T i).app _ t).2,t) : Vertex (bd ⊗ T))
  fin_cases i <;> exact u
end TubeData

lemma cubeLift [C.Quasicategory] (hc : FiniteComplete C) (i : Fin 2)
    (S : T.Subcomplex) (f g : T ⟶ SqC C)
    (h : ∀ x : Vertex T, ExactAt i ((chooseEnd i f g).app _ x))
    (a b : T ⟶ SqC C) (e : a ≫ side i C = b ≫ side i C)
    (a₀ : a ≫ atI 0 _ = f ≫ atI i _) (a₁ : a ≫ atI 1 _ = g ≫ atI i _)
    (b₀ : b ≫ atI 0 _ = f ≫ side i C) (b₁ : b ≫ atI 1 _ = g ≫ side i C)
    (w : (S : SSet) ⟶ Rotation.Arr (SqC C))
    (l : w ≫ atI 0 _ = S.ι ≫ f) (r : w ≫ atI 1 _ = S.ι ≫ g)
    (wa : w ≫ act (atI i _) = S.ι ≫ a) (wb : w ≫ act (side i C) = S.ι ≫ b) :
    ∃ z : T ⟶ Rotation.Arr (SqC C), z ≫ atI 0 _ = f ∧ z ≫ atI 1 _ = g ∧
      S.ι ≫ z = w ∧ z ≫ act (atI i _) = a ∧ z ≫ act (side i C) = b := by
  obtain ⟨d,hd⟩ := makeTube S f g w l r
  have m : uncurry a ≫ atI i C = uncurry b ≫ atI i C := by
    rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry e
  obtain ⟨z,u,v,t⟩ := cornerExtension hc i (tube S) (tubeAll S) _ _ m d
    (hd.project _ a wa a₀ a₁) (hd.project _ b wb b₀ b₁)
    (by intro n x hx; rw [hd.vertex i _ (tubeStart i S x hx)]; exact h _)
  obtain ⟨s,k,q⟩ := hd.extract z t
  exact ⟨_,s,k,q,uncurry_injective (by rw [act,uncurry_natural_right,uncurry_curry,u]),
    uncurry_injective (by rw [act,uncurry_natural_right,uncurry_curry,v])⟩

abbrev simpOf {n : ℕ} (a : T ⟶ Mapping Δ[n] C) := (Pointwise.flip T C n).symm a

def Outer (i : Fin 2) (p : A ⟶ B) (e : A _⦋1⦌) : Prop :=
  ∀ (g : A _⦋1⦌) (v : B _⦋2⦌), A.δ i.rev e = A.δ i.rev g →
    p.app _ e = B.δ (sideIndex i) v → p.app _ g = B.δ 1 v →
    ∃ a : A _⦋2⦌, A.δ (sideIndex i) a = e ∧ A.δ 1 a = g ∧ p.app _ a = v

lemma degSideRaw (i : Fin 2) (e : A _⦋1⦌) :
    A.δ (sideIndex i) (A.σ i e) = A.σ 0 (A.δ i.rev e) := by
  fin_cases i
  · exact δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _
  · exact δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) _

lemma triSourceRaw (i : Fin 2) (b : A _⦋2⦌) :
    A.δ i (A.δ (sideIndex i) b) = A.δ i.rev (A.δ (sideIndex i.rev) b) := by
  fin_cases i
  · exact δ_comp_δ_apply (i := 0) (j := 1) (by decide) _
  · exact (δ_comp_δ_apply (i := 0) (j := 1) (by decide) _).symm

lemma rectifyOver [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) [InnerFibration p]
    (i : Fin 2) (a b : A _⦋2⦌) (v : B _⦋2⦌)
    (s : A.δ 1 a = A.δ 1 b)
    (k : A.δ (sideIndex i) b = A.δ (sideIndex i) (A.σ i (A.δ (sideIndex i) a)))
    (l : p.app _ a = v) (r : p.app _ b = B.σ i (B.δ 1 v)) :
    ∃ d : A _⦋2⦌, A.δ (sideIndex i) d = A.δ (sideIndex i) a ∧
      A.δ 1 d = A.δ (sideIndex i.rev) b ∧ p.app _ d = v := by
  have h : A.δ (sideIndex i) b = A.σ 0 (A.δ i.rev (A.δ (sideIndex i.rev) b)) := by
    rw [← triSourceRaw,k,degSideRaw]
    have hi (x : Vertex A) : A.δ i (A.σ 0 x) = x := by
      fin_cases i
      · exact δ_comp_σ_self_apply 0 _
      · exact δ_comp_σ_succ_apply 0 _
    rw [hi]
  obtain ⟨c,u,w,z,t⟩ := reverseRaw p i b _ h r
  obtain ⟨d,e,_,f,g⟩ := rectifyRaw p i a c v (s.trans w.symm) (u.trans k) l t
  exact ⟨d,e,f.trans z,g⟩


abbrev relMap {m : U ⟶ T} {p : A ⟶ B} (q : Rel m p) : Mapping T A ⟶ q.pt := q.π
abbrev proj₁ {m : U ⟶ T} {p : A ⟶ B} (q : Rel m p) : q.pt ⟶ Mapping U A := q.fst
abbrev proj₂ {m : U ⟶ T} {p : A ⟶ B} (q : Rel m p) : q.pt ⟶ Mapping T B := q.snd
abbrev part₁ {m : U ⟶ T} {p : A ⟶ B} (q : Rel m p) {n : ℕ} (z : q.pt _⦋n⦌) :=
  Pointwise.flip U A n ((proj₁ q).app _ z)
abbrev part₂ {m : U ⟶ T} {p : A ⟶ B} (q : Rel m p) {n : ℕ} (z : q.pt _⦋n⦌) :=
  Pointwise.flip T B n ((proj₂ q).app _ z)

section
variable {m : U ⟶ T} {p : A ⟶ B} (q : Rel m p)

lemma relEq {n : ℕ} (a : T ⟶ Mapping Δ[n] A) (z : q.pt _⦋n⦌) :
    (relMap q).app _ (simpOf a) = z ↔ m ≫ a = part₁ q z ∧
      a ≫ (ihom Δ[n]).map p = part₂ q z := by
  have e : relMap q ≫ proj₁ q = (pre m).app A := q.π_fst
  have d : relMap q ≫ proj₂ q = (ihom T).map p := q.π_snd
  have ha : part₁ q ((relMap q).app _ (simpOf a)) = m ≫ a := by
    unfold part₁ simpOf
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,e,pre_flip,Equiv.apply_symm_apply]
  have hb : part₂ q ((relMap q).app _ (simpOf a)) = a ≫ (ihom Δ[n]).map p := by
    unfold part₂ simpOf
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,d,← flip_map,Equiv.apply_symm_apply]
  constructor
  · rintro rfl; exact ⟨ha.symm,hb.symm⟩
  · rintro ⟨l,r⟩
    apply SSet.yonedaEquiv.symm.injective
    apply q.hom_ext
    · rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm ((Pointwise.flip U A n).injective (ha.trans l))
    · rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm ((Pointwise.flip T B n).injective (hb.trans r))

lemma relFace (z : q.pt _⦋2⦌) (r : Fin 3) :
    part₁ q (q.pt.δ r z) = part₁ q z ≫ edgeRestriction A r ∧
    part₂ q (q.pt.δ r z) = part₂ q z ≫ edgeRestriction B r := by
  unfold part₁ part₂
  rw [δ_naturality_apply,δ_naturality_apply,flip_face,flip_face]
  exact ⟨rfl,rfl⟩

lemma relDeg (z : q.pt _⦋1⦌) (i : Fin 2) :
    part₁ q (q.pt.σ i z) = deg i (part₁ q z) ∧ part₂ q (q.pt.σ i z) = deg i (part₂ q z) := by
  unfold part₁ part₂
  rw [σ_naturality_apply,σ_naturality_apply]
  constructor <;> apply (Pointwise.flip _ _ 2).symm.injective <;>
    rw [Equiv.symm_apply_apply,flipDeg,Equiv.symm_apply_apply]

lemma relComm {n : ℕ} (z : q.pt _⦋n⦌) :
    part₁ q z ≫ (ihom Δ[n]).map p = m ≫ part₂ q z := by
  have e : proj₁ q ≫ (ihom U).map p = proj₂ q ≫ (pre m).app B := q.isPullback.w
  apply (Pointwise.flip U B n).symm.injective
  unfold part₁ part₂
  rw [flip_map,← pre_flip,Equiv.symm_apply_apply,Equiv.symm_apply_apply,
    ← ConcreteCategory.comp_apply,← NatTrans.comp_app,e]
  rfl

lemma relEdge (a : T ⟶ Rotation.Arr A) (z : q.pt _⦋2⦌) (r : Fin 3)
    (h : (relMap q).app _ (simpOf a) = q.pt.δ r z) :
    m ≫ a = part₁ q z ≫ edgeRestriction A r ∧ a ≫ act p = part₂ q z ≫ edgeRestriction B r := by
  rw [relEq,(relFace q z r).1,(relFace q z r).2] at h
  exact h
end

lemma endpointInner (C : SSet.{u}) [C.Quasicategory] (i : Fin 2) : InnerFibration (atI i C) := by
  have := endsInner C
  let p := ends (atI 0 C) (atI 1 C)
  constructor
  rintro _ _ _ ⟨j,l,r⟩
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨c,hc⟩ := Quasicategory.hornFilling l r (a ≫ atI i.rev C)
  have : HasLiftingProperty Λ[_,j].ι p := mem_innerFibrations p _ ⟨j,l,r⟩
  fin_cases i
  · have s : CommSq a Λ[_,j].ι p (ends b c) :=
      ⟨CartesianMonoidalCategory.hom_ext _ _ sq.w hc⟩
    exact ⟨⟨s.lift,s.fac_left,congrArg (· ≫ fst C C) s.fac_right⟩⟩
  · have s : CommSq a Λ[_,j].ι p (ends c b) :=
      ⟨CartesianMonoidalCategory.hom_ext _ _ hc sq.w⟩
    exact ⟨⟨s.lift,s.fac_left,congrArg (· ≫ snd C C) s.fac_right⟩⟩

abbrev mapTri (p : A ⟶ B) := (ihom Δ[2]).map p

lemma triMap (a : T ⟶ SqC A) (p : A ⟶ B) (i : Fin 2) :
    tri (a ≫ act (act p)) i = tri a i ≫ mapTri p := by
  apply uncurry_injective
  rw [tri,tri,raw,raw,mapTri,act,act,uncurry_curry,uncurry_natural_right,
    uncurry_natural_right,uncurry_natural_right,uncurry_curry,Category.assoc,Category.assoc]

lemma degMap (a : T ⟶ Rotation.Arr A) (p : A ⟶ B) (i : Fin 2) :
    deg i a ≫ mapTri p = deg i (a ≫ act p) := by
  apply uncurry_injective
  rw [mapTri,uncurry_natural_right,deg,deg,uncurry_curry,uncurry_curry,act,
    uncurry_natural_right,Category.assoc]

lemma edgeMap (a : T ⟶ Mapping Δ[2] A) (p : A ⟶ B) (j : Fin 3) :
    (a ≫ mapTri p) ≫ edgeRestriction B j = (a ≫ edgeRestriction A j) ≫ act p := by
  apply uncurry_injective
  rw [edgeRestriction,edgeRestriction,mapTri,act,uncurry_pre_app,uncurry_natural_right,
    uncurry_natural_right,uncurry_pre_app,Category.assoc]

def Flat (i : Fin 2) (v : T ⟶ Mapping Δ[2] A) (w : T ⟶ SqC A) : Prop :=
  tri w i = v ∧ tri w i.rev = deg i (v ≫ edgeRestriction A 1)

lemma flatExists (i : Fin 2) (v : T ⟶ Mapping Δ[2] A) : ∃ w, Flat i v w := by
  fin_cases i
  · exact Square.glue v (deg 0 _) (degId 0 _ 1 (.inr rfl)).symm
  · obtain ⟨w,l,r⟩ := Square.glue (deg 1 (v ≫ edgeRestriction A 1)) v (degId 1 _ 1 (.inl rfl))
    exact ⟨w,r,l⟩

namespace Flat
variable {v : T ⟶ Mapping Δ[2] A} {w : T ⟶ SqC A}

lemma sides (h : Flat i v w) :
    w ≫ atI i _ = v ≫ face i A ∧ w ≫ atI i.rev _ = v ≫ edgeRestriction A 1 ∧
    w ≫ side i A = still ((v ≫ face i A) ≫ atI i A) := by
  rw [← triBase i w,← triSide i w,← triBase i.rev w,h.1,h.2,degStill,diagEnd]
  refine ⟨rfl,?_,rfl⟩
  fin_cases i
  · exact degId 0 _ 0 (.inl rfl)
  · exact degId 1 _ 2 (.inr rfl)

lemma unique {w' : T ⟶ SqC A} (h : Flat i v w) (k : Flat i v w') : w = w' := by
  have a := h.1.trans k.1.symm
  have b := h.2.trans k.2.symm
  fin_cases i
  · exact Square.ext a b
  · exact Square.ext b a

lemma pre (h : Flat i v w) (m : U ⟶ T) : Flat i (m ≫ v) (m ≫ w) := by
  rw [Flat,triPre,triPre,h.1,h.2,Category.assoc]
  refine ⟨rfl,?_⟩
  apply uncurry_injective
  rw [uncurry_natural_left,deg,deg,uncurry_curry,uncurry_curry,uncurry_natural_left]; rfl

lemma post (h : Flat i v w) (p : A ⟶ B) : Flat i (v ≫ mapTri p) (w ≫ act (act p)) := by
  rw [Flat,triMap,triMap,h.1,h.2,degMap,edgeMap]
  exact ⟨rfl,rfl⟩
end Flat

lemma cubeLiftI [C.Quasicategory] (hc : FiniteComplete C) (i : Fin 2)
    (S : T.Subcomplex) (f g : T ⟶ SqC C)
    (h : ∀ x : Vertex T, ExactAt i (f.app _ x))
    (a b : T ⟶ SqC C) (e : a ≫ side i C = b ≫ side i C)
    (a₀ : a ≫ atI i _ = f ≫ atI i _) (a₁ : a ≫ atI i.rev _ = g ≫ atI i _)
    (b₀ : b ≫ atI i _ = f ≫ side i C) (b₁ : b ≫ atI i.rev _ = g ≫ side i C)
    (w : (S : SSet) ⟶ Rotation.Arr (SqC C))
    (l : w ≫ atI i _ = S.ι ≫ f) (r : w ≫ atI i.rev _ = S.ι ≫ g)
    (wa : w ≫ act (atI i _) = S.ι ≫ a) (wb : w ≫ act (side i C) = S.ι ≫ b) :
    ∃ z : T ⟶ Rotation.Arr (SqC C), z ≫ atI i _ = f ∧ z ≫ atI i.rev _ = g ∧
      S.ι ≫ z = w ∧ z ≫ act (atI i _) = a ∧ z ≫ act (side i C) = b := by
  fin_cases i
  · exact cubeLift hc 0 S f g h a b e a₀ a₁ b₀ b₁ w l r wa wb
  · obtain ⟨z,u,v,k⟩ := cubeLift hc 1 S g f h a b e a₁ a₀ b₁ b₀ w r l wa wb
    exact ⟨z,v,u,k⟩

lemma liftFlat [C.Quasicategory] (hc : FiniteComplete C) (i : Fin 2)
    (S : T.Subcomplex) (f g : T ⟶ SqC C)
    (h : ∀ x : Vertex T, ExactAt i (f.app _ x)) (e : f ≫ atI i _ = g ≫ atI i _)
    (a : (S : SSet) ⟶ Mapping Δ[2] (Rotation.Arr C)) (b : T ⟶ Mapping Δ[2] C)
    (l : S.ι ≫ f = a ≫ face i _) (r : S.ι ≫ g = a ≫ edgeRestriction _ 1)
    (u : f ≫ side i C = b ≫ face i _) (v : g ≫ side i C = b ≫ edgeRestriction _ 1)
    (t : a ≫ mapTri (atI i C) = S.ι ≫ b) :
    ∃ z : T ⟶ SqC (Rotation.Arr C), z ≫ atI i _ = f ∧ z ≫ atI i.rev _ = g ∧
      z ≫ side i _ = still (f ≫ atI i _) ∧ Flat i a (S.ι ≫ z) ∧ Flat i b (z ≫ act (side i C)) := by
  obtain ⟨w,hw⟩ := flatExists i a
  obtain ⟨d,hd⟩ := flatExists i b
  have m : still (f ≫ atI i _) ≫ side i C = d ≫ side i C := by
    rw [hd.sides.2.2,← u,meet,side,stillPost]
  have j : w ≫ act (atI i _) = S.ι ≫ still (f ≫ atI i _) := by
    rw [hw.sides.2.2,← l,Category.assoc,stillPre]
  have k : w ≫ act (side i C) = S.ι ≫ d := by
    have o := hw.post (atI i C)
    rw [t] at o
    exact o.unique (hd.pre _)
  obtain ⟨z,y,y',s,x,x'⟩ := cubeLiftI hc i S f g h _ d m (stillEnd _ _)
    ((stillEnd _ _).trans e) (hd.sides.1.trans u.symm) (hd.sides.2.1.trans v.symm)
    w (hw.sides.1.trans l.symm) (hw.sides.2.1.trans r.symm) j k
  exact ⟨z,y,y',x,by rw [s]; exact hw,by rw [x']; exact hd⟩

lemma flatImage {m : U ⟶ T} {p : A ⟶ B} (q : Rel m p)
    (z : T ⟶ SqC A) (v : q.pt _⦋2⦌)
    (l : Flat i (part₁ q v) (m ≫ z)) (r : Flat i (part₂ q v) (z ≫ act (act p))) :
    (relMap q).app _ (simpOf (tri z i)) = v ∧
    (relMap q).app _ (simpOf (tri z i.rev)) = q.pt.σ i (q.pt.δ 1 v) := by
  rw [relEq,relEq,← triPre,← triPre,← triMap,← triMap,
    (relDeg q _ _).1,(relDeg q _ _).2,(relFace q _ _).1,(relFace q _ _).2]
  exact ⟨⟨l.1,r.1⟩,l.2,r.2⟩

lemma extractOuter [A.Quasicategory] [B.Quasicategory]
    {m : U ⟶ T} [Mono m] {p : A ⟶ B} [InnerFibration p] (q : Rel m p)
    (z : T ⟶ SqC A) (v : q.pt _⦋2⦌)
    (s : z ≫ side i A = still ((z ≫ atI i _) ≫ atI i _))
    (l : Flat i (part₁ q v) (m ≫ z)) (r : Flat i (part₂ q v) (z ≫ act (act p))) :
    ∃ a : (Mapping T A) _⦋2⦌, (Mapping T A).δ (sideIndex i) a = simpOf (z ≫ atI i _) ∧
      (Mapping T A).δ 1 a = simpOf (z ≫ atI i.rev _) ∧ (relMap q).app _ a = v := by
  have : InnerFibration (relMap q) := innerFibration_pullbackObjObjπ q
  have : q.pt.Quasicategory := relInner m p q
  have k : (Mapping T A).δ (sideIndex i) (simpOf (tri z i.rev)) =
      (Mapping T A).δ (sideIndex i) ((Mapping T A).σ i
        ((Mapping T A).δ (sideIndex i) (simpOf (tri z i)))) := by
    unfold simpOf
    rw [face_flip,face_flip,← flipDeg,face_flip]
    exact congrArg (Pointwise.flip T A 1).symm (by
      change tri z i.rev ≫ face i A = deg i (tri z i ≫ face i A) ≫ face i A
      rw [triSide,triBase,degStill,s])
  have e : (Mapping T A).δ 1 (simpOf (tri z i)) =
      (Mapping T A).δ 1 (simpOf (tri z i.rev)) := by
    unfold simpOf; rw [face_flip,face_flip,seamI i z]
  obtain ⟨u,w⟩ := flatImage q z v l r
  obtain ⟨a,d,f,g⟩ := rectifyOver (relMap q) i _ _ v e k u w
  unfold simpOf at d f
  rw [face_flip] at d f
  exact ⟨a,d.trans (congrArg (Pointwise.flip T A 1).symm (triBase _ _)),
    f.trans (congrArg (Pointwise.flip T A 1).symm (triBase _ _)),g⟩

theorem outerOfExact [C.Quasicategory] (hc : FiniteComplete C) (i : Fin 2)
    (S : T.Subcomplex) (q : Rel S.ι (atI i C)) (f : T ⟶ SqC C)
    (h : ∀ x : Vertex T, ExactAt i (f.app _ x)) :
    Outer i (relMap q) (simpOf f) := by
  have := endpointInner C i
  intro g v e u w
  obtain ⟨b,rfl⟩ := (Pointwise.flip _ _ 1).symm.surjective g
  have eq := (endpoint_iff f b i.rev i.rev).mp e
  rw [Fin.rev_rev] at eq
  obtain ⟨l,r⟩ := relEdge q f v _ u
  obtain ⟨l',r'⟩ := relEdge q b v _ w
  obtain ⟨z,d,t,s,k,j⟩ := liftFlat hc i S f b h eq _ _ l l' r r' (relComm q v)
  rw [← d] at s
  obtain ⟨a,x,y,c⟩ := extractOuter q z v s k j
  rw [d] at x
  rw [t] at y
  exact ⟨a,x,y,c⟩

open private dd201 dd202 dd212 dd301 dd302 dd312 dd303 dd313 dd323 from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore

lemma outerCompose [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) [InnerFibration p]
    (i : Fin 2) (z : A _⦋2⦌) (f : Outer i p (A.δ 2 z)) (g : Outer i p (A.δ 0 z)) :
    Outer i p (A.δ 1 z) := by
  have : InnerFibration (toUnit B) :=
    (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  fin_cases i
  · intro d v e u w
    change A.δ 1 (A.δ 1 z) = A.δ 1 d at e
    change p.app _ (A.δ 1 z) = B.δ 2 v at u
    let b := p.app _ z
    have k : B.δ 2 v = B.δ 1 b := by rw [← u,δ_naturality_apply]
    obtain ⟨a,a₀,a₂,_⟩ := lift21 (toUnit B) PUnit.unit (B.δ 0 v) (B.δ 0 b)
      (by rw [← dd202,k,dd201]) rfl rfl
    obtain ⟨y,y₀,y₁,y₃,_⟩ := lift32 (toUnit B) PUnit.unit a v b a₀ a₂ k rfl rfl rfl
    obtain ⟨c,c₂,c₁,hc⟩ := f d (B.δ 2 y) (by exact (dd212 z).trans e)
      (by change _ = B.δ 2 _; rw [← dd323,y₃,δ_naturality_apply])
      (by rw [dd312,y₁,w])
    change A.δ 2 c = A.δ 2 z at c₂
    obtain ⟨j,j₂,j₁,hj⟩ := g (A.δ 0 c) (B.δ 0 y) (by
      change A.δ 1 _ = A.δ 1 _; rw [← dd202 c,c₂,dd202])
      (by change _ = B.δ 2 _; rw [← dd303,y₃,δ_naturality_apply])
      (by rw [← dd302,δ_naturality_apply,hc])
    obtain ⟨q,_,q₂,q₃,hq⟩ := lift31 p y j c z j₁ j₂ c₂ hj hc y₃.symm
    exact ⟨A.δ 1 q,by change A.δ 2 _ = _; rw [← dd313,q₃],
      by rw [← dd312,q₂,c₁],by rw [δ_naturality_apply,hq,y₁]⟩
  · intro d v e u w
    change A.δ 0 (A.δ 1 z) = A.δ 0 d at e
    change p.app _ (A.δ 1 z) = B.δ 0 v at u
    let b := p.app _ z
    have k : B.δ 0 v = B.δ 1 b := by rw [← u,δ_naturality_apply]
    obtain ⟨a,a₀,a₂,_⟩ := lift21 (toUnit B) PUnit.unit (B.δ 2 b) (B.δ 2 v)
      (by rw [dd212,dd202,k]) rfl rfl
    obtain ⟨y,y₀,y₂,y₃,_⟩ := lift31 (toUnit B) PUnit.unit b v a k.symm a₀.symm a₂.symm rfl rfl rfl
    obtain ⟨c,c₀,c₁,hc⟩ := g d (B.δ 1 y) (by exact (dd201 z).symm.trans e)
      (by change _ = B.δ 0 _; rw [dd301,y₀,δ_naturality_apply])
      (by rw [← dd312,y₂,w])
    change A.δ 0 c = A.δ 0 z at c₀
    obtain ⟨j,j₀,j₁,hj⟩ := f (A.δ 2 c) (B.δ 3 y) (by
      change A.δ 0 _ = A.δ 0 _; rw [dd202,dd202,c₀])
      (by change _ = B.δ 0 _; rw [dd303,y₀,δ_naturality_apply])
      (by rw [dd313,δ_naturality_apply,hc])
    obtain ⟨q,q₀,q₁,_,hq⟩ := lift32 p y z c j c₀.symm j₀.symm j₁.symm y₀.symm hc hj
    exact ⟨A.δ 2 q,by change A.δ 0 _ = _; rw [dd302,q₀],
      by rw [dd312,q₁,c₁],by rw [δ_naturality_apply,hq,y₂]⟩

section
variable {m : U ⟶ T} {p : A ⟶ B} (q : Rel m p)

lemma relJoin {n : ℕ} (a : U ⟶ Mapping Δ[n] A) (b : T ⟶ Mapping Δ[n] B)
    (h : a ≫ (ihom Δ[n]).map p = m ≫ b) :
    ∃ v : q.pt _⦋n⦌, part₁ q v = a ∧ part₂ q v = b := by
  have e : SSet.yonedaEquiv.symm (simpOf a) ≫ (ihom U).map p =
      SSet.yonedaEquiv.symm (simpOf b) ≫ (pre m).app B := by
    unfold simpOf
    rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,← flip_map,pre_flip,h]
  let f : Δ[n] ⟶ q.pt := q.isPullback.lift _ _ e
  have l : f ≫ proj₁ q = _ := q.isPullback.lift_fst _ _ e
  have r : f ≫ proj₂ q = _ := q.isPullback.lift_snd _ _ e
  refine ⟨SSet.yonedaEquiv f,?_,?_⟩
  · unfold part₁; rw [← SSet.yonedaEquiv_comp,l,Equiv.apply_symm_apply]; exact Equiv.apply_symm_apply _ _
  · unfold part₂; rw [← SSet.yonedaEquiv_comp,r,Equiv.apply_symm_apply]; exact Equiv.apply_symm_apply _ _

lemma relMatch (a : T ⟶ Rotation.Arr A) (z : q.pt _⦋2⦌) (r : Fin 3)
    (l : m ≫ a = part₁ q z ≫ edgeRestriction A r)
    (k : a ≫ act p = part₂ q z ≫ edgeRestriction B r) :
    (relMap q).app _ (simpOf a) = q.pt.δ r z := by
  rw [relEq,(relFace q z r).1,(relFace q z r).2]
  exact ⟨l,k⟩

lemma relSpine [A.Quasicategory] [B.Quasicategory] [Mono m] [InnerFibration p]
    (a b : T ⟶ Rotation.Arr A) (h : a ≫ atI i.rev A = b ≫ atI i A)
    (u : U ⟶ Mapping Δ[2] A) (v : T ⟶ Mapping Δ[2] B)
    (s : u ≫ mapTri p = m ≫ v)
    (l : m ≫ a = u ≫ face i A) (r : m ≫ b = u ≫ face i.rev A)
    (l' : a ≫ act p = v ≫ face i B) (r' : b ≫ act p = v ≫ face i.rev B) :
    ∃ d : T ⟶ Mapping Δ[2] A, d ≫ face i A = a ∧ d ≫ face i.rev A = b ∧
      m ≫ d = u ∧ d ≫ mapTri p = v := by
  let Q := CategoryTheory.Functor.PullbackObjObj.ofHasPullback internalHom m p
  have : InnerFibration (relMap Q) := innerFibration_pullbackObjObjπ Q
  obtain ⟨z,h₁,h₂⟩ := relJoin Q u v s
  have e := relMatch Q a z (sideIndex i) (by rw [h₁]; exact l) (by rw [h₂]; exact l')
  have g := relMatch Q b z (sideIndex i.rev) (by rw [h₁]; exact r) (by rw [h₂]; exact r')
  have eq : (Mapping T A).δ i (simpOf a) = (Mapping T A).δ i.rev (simpOf b) :=
    (endpoint_iff a b i i.rev).mpr (by rw [Fin.rev_rev]; exact h)
  have ex : ∃ d : (Mapping T A) _⦋2⦌, (Mapping T A).δ (sideIndex i) d = simpOf a ∧
      (Mapping T A).δ (sideIndex i.rev) d = simpOf b ∧ (relMap Q).app _ d = z := by
    fin_cases i
    · obtain ⟨d,s₁,s₂,w⟩ := lift21 (relMap Q) z _ _ eq.symm g e
      exact ⟨d,s₂,s₁,w⟩
    · exact lift21 (relMap Q) z _ _ eq e g
  obtain ⟨d,x,y,t⟩ := ex
  obtain ⟨f,rfl⟩ := (Pointwise.flip _ _ 2).symm.surjective d
  rw [relEq,h₁,h₂] at t
  rw [face_flip] at x y
  exact ⟨f,(Pointwise.flip _ _ 1).symm.injective x,(Pointwise.flip _ _ 1).symm.injective y,t⟩

lemma relOuter (i : Fin 2)
    (a b : T ⟶ Rotation.Arr A) (h : a ≫ atI i A = b ≫ atI i A)
    (o : Outer i (relMap q) (simpOf a))
    (u : U ⟶ Mapping Δ[2] A) (v : T ⟶ Mapping Δ[2] B)
    (s : u ≫ mapTri p = m ≫ v)
    (l : m ≫ a = u ≫ face i A) (r : m ≫ b = u ≫ edgeRestriction A 1)
    (l' : a ≫ act p = v ≫ face i B) (r' : b ≫ act p = v ≫ edgeRestriction B 1) :
    ∃ d : T ⟶ Mapping Δ[2] A, d ≫ face i A = a ∧ d ≫ edgeRestriction A 1 = b ∧
      m ≫ d = u ∧ d ≫ mapTri p = v := by
  obtain ⟨z,h₁,h₂⟩ := relJoin q u v s
  have e := relMatch q a z (sideIndex i) (by rw [h₁]; exact l) (by rw [h₂]; exact l')
  have g := relMatch q b z 1 (by rw [h₁,r]) (by rw [h₂]; exact r')
  obtain ⟨d,x,y,t⟩ := o _ _ ((endpoint_iff _ _ _ _).mpr (by rw [Fin.rev_rev]; exact h)) e g
  obtain ⟨f,rfl⟩ := (Pointwise.flip _ _ 2).symm.surjective d
  rw [relEq,h₁,h₂] at t
  rw [face_flip] at x y
  exact ⟨f,(Pointwise.flip _ _ 1).symm.injective x,(Pointwise.flip _ _ 1).symm.injective y,t⟩
end

lemma sqExtI (i : Fin 2) {a b : T ⟶ SqC C}
    (l : tri a i = tri b i) (r : tri a i.rev = tri b i.rev) : a = b := by
  fin_cases i
  · exact Square.ext l r
  · exact Square.ext r l

lemma glueI (i : Fin 2) (a b : T ⟶ Mapping Δ[2] C)
    (h : a ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 1) :
    ∃ w : T ⟶ SqC C, tri w i = a ∧ tri w i.rev = b := by
  fin_cases i
  · exact Square.glue a b h
  · obtain ⟨w,l,r⟩ := Square.glue b a h.symm
    exact ⟨w,r,l⟩

lemma fillSq [A.Quasicategory] [B.Quasicategory] {m : U ⟶ T} [Mono m]
    {p : A ⟶ B} [InnerFibration p] (q : Rel m p)
    (a b c : T ⟶ Rotation.Arr A)
    (h : a ≫ atI i A = c ≫ atI i A) (k : c ≫ atI i.rev A = b ≫ atI i A)
    (o : Outer i (relMap q) (simpOf a))
    (w : U ⟶ SqC A) (v : T ⟶ SqC B)
    (s : w ≫ act (act p) = m ≫ v)
    (l : m ≫ a = w ≫ atI i _) (r : m ≫ b = w ≫ atI i.rev _)
    (d : m ≫ c = w ≫ side i A)
    (l' : a ≫ act p = v ≫ atI i _) (r' : b ≫ act p = v ≫ atI i.rev _)
    (d' : c ≫ act p = v ≫ side i B) :
    ∃ z : T ⟶ SqC A, z ≫ atI i _ = a ∧ z ≫ atI i.rev _ = b ∧ z ≫ side i A = c ∧
      m ≫ z = w ∧ z ≫ act (act p) = v := by
  have e (j : Fin 2) : tri w j ≫ mapTri p = m ≫ tri v j := by rw [← triMap,s,triPre]
  obtain ⟨f,fc,fb,fw,fv⟩ := relSpine c b k _ _ (e i.rev)
    (d.trans (triSide i w).symm) (r.trans (triBase _ _).symm)
    (d'.trans (triSide i v).symm) (r'.trans (triBase _ _).symm)
  obtain ⟨g,ga,gf,gw,gv⟩ := relOuter q i a (f ≫ edgeRestriction A 1)
    (by rw [diagEnd,fc,h]) o _ _ (e i) (l.trans (triBase _ _).symm)
    (by rw [← Category.assoc,fw,seamI i w]) (l'.trans (triBase _ _).symm)
    (by rw [act,← edgeMap,fv,seamI i v])
  obtain ⟨z,ze,zf⟩ := glueI i g f gf
  refine ⟨z,by rw [← triBase,ze,ga],by rw [← triBase,zf,fb],by rw [← triSide,zf,fc],?_,?_⟩
  · apply sqExtI i <;> rw [triPre]
    · rw [ze,gw]
    · rw [zf,fw]
  · apply sqExtI i <;> rw [triMap]
    · rw [ze,gv]
    · rw [zf,fv]

lemma exactOfOuter [C.Quasicategory] (i : Fin 2) (s : Vertex (SqC C))
    (h : ∀ n (q : Rel ∂Δ[n].ι (atI i C)),
      Outer i (relMap q) (simpOf (SSet.const (X := Δ[n]) s))) : ExactAt i s := by
  intro d n e
  have := endpointInner C i
  let m := ∂Δ[n].ι
  let q := CategoryTheory.Functor.PullbackObjObj.ofHasPullback internalHom m (atI i C)
  let a := SSet.const (X := Δ[n]) s
  let b := SSet.const (X := Δ[n]) ((incSq s i).app _ d)
  let c := still (a ≫ atI i _)
  let v := still (a ≫ side i C)
  let f := e ≫ incl i (chosen s i) d
  let w := f ≫ act (incSq s i)
  have h₀ : b ≫ atI i _ = a ≫ atI i _ := by
    unfold b a
    rw [← const_comp,Category.assoc,incFirst,comp_const,const_comp]
  have h₁ : b ≫ side i C = a ≫ side i C := by
    unfold b a
    rw [← const_comp,Category.assoc,incSecond,comp_const,const_comp]
  have l : m ≫ a = w ≫ atI i _ := by
    unfold w
    rw [atI,ev,show f ≫ _ = _ from (endPair _ _ _ e).1,const_comp]
    rfl
  have r : m ≫ b = w ≫ atI i.rev _ := by
    unfold w
    rw [atI,ev,show f ≫ _ = _ from (endPair _ _ _ e).2,const_comp]
    rfl
  have fixed {D : SSet.{u}} (p : SqC C ⟶ D) (hp : incSq s i ≫ p = SSet.const (p.app _ s)) :
      w ≫ act p = m ≫ still (a ≫ p) := by
    unfold w a
    rw [actComp,hp,const_comp,stillPre,comp_const]
    apply uncurry_injective
    rw [act,uncurry_natural_right,still,uncurry_curry,comp_const,comp_const]
  obtain ⟨z,z₁,z₂,z₃,k,o⟩ := fillSq (i := i) q a b c
    (stillEnd _ _).symm ((stillEnd _ _).trans h₀.symm) (h n q) w v
    (fixed _ (incSecond s i)) l r (fixed _ (incFirst s i)).symm
    (stillEnd _ _).symm (h₁.trans (stillEnd _ _).symm)
    (by unfold c v; rw [side,stillPost,stillPost,meet])
  have ul : uncurry z ≫ atI i _ = SSet.const ((atI i _).app _ s) := by
    rw [← uncurry_natural_right,show z ≫ _ = _ from z₃]; unfold c a; rw [still,uncurry_curry,const_comp,comp_const]
  have ur : uncurry z ≫ side i C = SSet.const ((side i C).app _ s) := by
    rw [← uncurry_natural_right,show z ≫ _ = _ from o]; unfold v a; rw [still,uncurry_curry,const_comp,comp_const]
  obtain ⟨u,hu⟩ := squareLift s i _ ul ur
  have y : curry u ≫ act (incSq s i) = z := by rw [act,← curry_natural_right,hu,curry_uncurry]
  obtain ⟨d',hd⟩ := intoPair i (chosen s i) d (curry u)
    (by rw [← cancel_mono (incSq s i),atI,← ev,y,z₁,const_comp]; rfl)
    (by rw [← cancel_mono (incSq s i),atI,← ev,y,z₂,const_comp])
  refine ⟨d',mapExt ?_⟩
  change (m ≫ d') ≫ incl i _ _ = f
  rw [Category.assoc,hd]
  apply uncurry_injective
  rw [← cancel_mono (incSq s i),← uncurry_natural_right,← uncurry_natural_right,
    Category.assoc,y,k]

lemma paste [C.Quasicategory] (hc : FiniteComplete C) (i : Fin 2)
    (t : pt ⟶ Mapping Δ[2] (Rotation.Arr C))
    (h : ExactAt i ((t ≫ edgeRestriction _ 2).app _ PUnit.unit))
    (k : ExactAt i ((t ≫ edgeRestriction _ 0).app _ PUnit.unit)) :
    ExactAt i ((t ≫ edgeRestriction _ 1).app _ PUnit.unit) := by
  apply exactOfOuter
  intro n q
  have := endpointInner C i
  have : q.pt.Quasicategory := relInner _ _ q
  have : InnerFibration (relMap q) := innerFibration_pullbackObjObjπ q
  let v := toUnit (Δ[n] : SSet.{u}) ≫ t
  have e (j : Fin 3) : (Mapping Δ[n] (Rotation.Arr C)).δ j (simpOf v) =
      simpOf (SSet.const (X := Δ[n]) ((t ≫ edgeRestriction _ j).app _ PUnit.unit)) := by
    unfold simpOf v
    rw [face_flip,Category.assoc,readConst (t ≫ edgeRestriction _ j),comp_const,constVertex]
  rw [← e 1]
  apply outerCompose _ i
  · rw [e 2]; apply outerOfExact hc; intro x; rw [constVertex]; exact h
  · rw [e 0]; apply outerOfExact hc; intro x; rw [constVertex]; exact k

lemma pasteFamily [C.Quasicategory] (hc : FiniteComplete C) (i : Fin 2)
    (t : T ⟶ Mapping Δ[2] (Rotation.Arr C))
    (h : ∀ x : Vertex T, ExactAt i ((t ≫ edgeRestriction _ 2).app _ x))
    (k : ∀ x : Vertex T, ExactAt i ((t ≫ edgeRestriction _ 0).app _ x)) :
    ∀ x : Vertex T, ExactAt i ((t ≫ edgeRestriction _ 1).app _ x) := by
  intro x
  have e (j : Fin 3) : ((SSet.const (X := pt) x ≫ t) ≫ edgeRestriction _ j).app _ PUnit.unit =
      (t ≫ edgeRestriction _ j).app _ x := by rw [Category.assoc,const_comp,constVertex]
  rw [← e]
  exact paste hc i _ (by rw [e]; exact h x) (by rw [e]; exact k x)

def squareTranspose (C : SSet.{u}) : SqC C ⟶ SqC C := curry (Border.swap (𝟙 _))

lemma turnApply (w : T ⟶ SqC C) : w ≫ squareTranspose C = curry (Border.swap w) := by
  rw [squareTranspose,← curry_natural_left,← swapLeft,Category.comp_id]

lemma turnTwice (C : SSet.{u}) : squareTranspose C ≫ squareTranspose C = 𝟙 _ := by
  rw [turnApply,squareTranspose,Border.swap,Border.swap,uncurry_curry,uncurry_curry]
  change curry (curry (𝟙 _ ≫ uncurry (uncurry (𝟙 (SqC C))))) = _
  rw [Category.id_comp,curry_uncurry,curry_uncurry]

lemma turnSide (C : SSet.{u}) (i : Fin 2) : squareTranspose C ≫ side i C = atI i _ := by
  apply uncurry_injective
  rw [squareTranspose,side,act,uncurry_natural_right,uncurry_curry,atI,swapEnd,Category.id_comp]

lemma turnRow (C : SSet.{u}) (i : Fin 2) : squareTranspose C ≫ atI i _ = side i C := by
  rw [← turnSide,← Category.assoc,turnTwice,Category.id_comp]

lemma turnLift (s : Vertex (SqC C)) (i : Fin 2) :
    ∃ a : completions s i ⟶ completions ((squareTranspose C).app _ s) i,
      a ≫ incSq _ i = incSq s i ≫ squareTranspose C := by
  apply squareLift
  · rw [Category.assoc,turnRow,incSecond,← ConcreteCategory.comp_apply,← NatTrans.comp_app,turnRow]
  · rw [Category.assoc,turnSide,incFirst,← ConcreteCategory.comp_apply,← NatTrans.comp_app,turnSide]

lemma turnExact (s : Vertex (SqC C)) (h : ExactAt i s) :
    ExactAt i ((squareTranspose C).app _ s) := by
  obtain ⟨a,ha⟩ := turnLift s i
  have H := turnLift ((squareTranspose C).app _ s) i
  rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,turnTwice] at H
  obtain ⟨b,hb⟩ := H
  change completions _ i ⟶ completions s i at b
  change b ≫ incSq s i = incSq ((squareTranspose C).app _ s) i ≫ squareTranspose C at hb
  refine universalRetract b a ?_ _ ?_
  · rw [← cancel_mono (incSq _ i),Category.assoc,ha,← Category.assoc,hb,
      Category.assoc,turnTwice,Category.comp_id,Category.id_comp]
  · have e : b.app _ (chosen ((squareTranspose C).app _ s) i) = chosen s i := by
      apply Subtype.ext; refine Prod.ext ?_ rfl
      change (incSq s i).app _ (b.app _ _) = s
      rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,hb]
      change (squareTranspose C).app _ ((squareTranspose C).app _ s) = s
      rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,turnTwice]; rfl
    rw [e]; exact h

lemma triangleCube [C.Quasicategory] (hc : FiniteComplete C)
    (a b : T ⟶ SqC C) (e : a ≫ atI 1 _ = b ≫ atI 0 _)
    (h : ∀ x : Vertex T, ExactAt 0 (a.app _ x))
    (k : ∀ x : Vertex T, ExactAt 0 (b.app _ x)) :
    ∃ w : T ⟶ Rotation.Arr (SqC C), w ≫ atI 1 _ = b ∧
      w ≫ side 0 _ = a ∧ w ≫ side 1 _ = still (b ≫ atI 1 _) ∧
      (∀ x : Vertex T, ExactAt 0 ((w ≫ atI 0 _).app _ x)) ∧
      ∃ v : T ⟶ Rotation.Arr (SqC C), v ≫ atI 0 _ = a ∧
        v ≫ side 0 _ = still (a ≫ atI 0 _) ∧ v ≫ side 1 _ = b ∧
        ∀ x : Vertex T, ExactAt 0 ((v ≫ atI 1 _).app _ x) := by
  obtain ⟨t,l,r⟩ := Pointwise.Comparison.compose a b e
  let d := t ≫ edgeRestriction _ 1
  have hd : ∀ x : Vertex T, ExactAt 0 (d.app _ x) :=
    pasteFamily hc 0 t (by rw [l]; exact h) (by rw [r]; exact k)
  obtain ⟨w,u,z⟩ := Square.glue (deg 1 d) t (degId 1 d 1 (by decide))
  obtain ⟨v,m,n⟩ := Square.glue t (deg 0 d) (degId 0 d 1 (by decide)).symm
  have f : w ≫ atI 0 _ = d := (bottom w).symm.trans (by rw [u,degId _ _ _ (by decide)])
  have g : w ≫ atI 1 _ = b := (top w).symm.trans (by rw [z,r])
  have p : v ≫ atI 0 _ = a := (bottom v).symm.trans (by rw [m,l])
  have q : v ≫ atI 1 _ = d := (top v).symm.trans (by rw [n,degId _ _ _ (by decide)])
  refine ⟨w,g,(left w).symm.trans (by rw [z,l]),?_,by rw [f]; exact hd,v,p,?_,
    (right v).symm.trans (by rw [m,r]),by rw [q]; exact hd⟩
  · have y : w ≫ side 1 _ = still (d ≫ atI 1 _) :=
      (right w).symm.trans (by rw [u]; exact degStill 1 d)
    have s := meet 1 w
    rw [g,y,stillEnd] at s
    rw [y,s]
  · have y : v ≫ side 0 _ = still (d ≫ atI 0 _) :=
      (left v).symm.trans (by rw [n]; exact degStill 0 d)
    have s := meet 0 v
    rw [p,y,stillEnd] at s
    rw [y,s]

theorem pasting [C.Quasicategory] (hc : FiniteComplete C)
    (t : Vertex (Mapping Δ[2] (Rotation.Arr C))) :
    let s := fun j => (edgeRestriction (Rotation.Arr C) j).app _ t
    (Pushout (s 2) → Pushout (s 0) → Pushout (s 1)) ∧
    (Pullback (s 2) → Pullback (s 0) → Pullback (s 1)) := by
  have p (i : Fin 2) := paste hc i (SSet.const (X := pt) t)
  have e (j : Fin 3) :
      (SSet.const (X := pt) t ≫ edgeRestriction _ j).app _ PUnit.unit =
        (edgeRestriction _ j).app _ t := by rw [const_comp,constVertex]
  simp only [e] at p
  exact ⟨p 0, p 1⟩

theorem transposition (s : Vertex (SqC C)) :
    (Pushout s ↔ Pushout ((squareTranspose C).app _ s)) ∧
    (Pullback s ↔ Pullback ((squareTranspose C).app _ s)) := by
  have p (i : Fin 2) : ExactAt i s ↔ ExactAt i ((squareTranspose C).app _ s) := by
    refine ⟨turnExact s, fun h => ?_⟩
    have k := turnExact _ h
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, turnTwice] at k
    exact k
  exact ⟨p 0, p 1⟩

end GeoVolumeTwo.MotRotation
