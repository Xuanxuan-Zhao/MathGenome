import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFilteredTails
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMapping

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u w
namespace GeoVolumeTwo.MotFilteredLimits
open GeoVolumeTwo.Mot Mot.Kan MotMappingCore MotMappingEnriched MotMappingExistence
open MotMappingExistence.Crossing MotMappingLimits Mot.MappingUniversal SSet
open Pointwise Comparison

lemma composeTest {A B C : SSet.{u}} [C.KanComplex] {p : A ⟶ B} {q : B ⟶ C}
    (hp : WeakTest p) (hq : WeakTest q) : WeakTest (p ≫ q) := by
  intro n a b e
  obtain ⟨g,G,hg,G₀,G₁,Gb⟩ := hq n (a ≫ p) b (by rw [Category.assoc,e])
  obtain ⟨d,H,hd,H₀,H₁,Hb⟩ := hp n a g hg.symm
  have r : Mixed.Rel (SSet.boundary n) (a ≫ p ≫ q) (d ≫ p ≫ q) (g ≫ q) :=
    ⟨H ≫ q, by rw [← Category.assoc,H₀,Category.assoc],by rw [← Category.assoc,H₁],
      by rw [← Category.assoc,Hb,Category.assoc,Category.assoc]⟩
  obtain ⟨L,l,t,w⟩ := r.trans (k := b) ⟨G,G₀,G₁,by rw [Gb,Category.assoc a]⟩
  exact ⟨d,L,hd,l,t,w⟩

variable {K J : SSet.{u+1}} {F : K ⟶ Spaces.{u}} {X Z : Space.{u}}

def post (Y : Space.{u}) (p : X.val ⟶ Z.val) : lifted Y X ⟶ lifted Y Z :=
  SSet.uliftFunctor.map ((ihom Y.val).map p)

lemma postFamily (Y : Space.{u}) (p : X.val ⟶ Z.val) {n : SimplexCategory}
    (z : (lifted Y X).obj (op n)) :
    family Y Z (((post (X := X) (Z := Z) Y p).app _ z).down) =
      family Y X z.down ≫ p := by
  change family Y Z (((ihom Y.val).map p).app _ z.down) = _
  have w : SSet.yonedaEquiv.symm (((ihom Y.val).map p).app _ z.down) =
      SSet.yonedaEquiv.symm z.down ≫ (ihom Y.val).map p := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [family,family,w,uncurry_natural_right,Category.assoc]

abbrev model (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) : Space.{u} :=
  ⟨_,Limit.rawLimit_kan F h⟩

lemma naturalComparison (h : Small.{u} K.N) (p : X.val ⟶ Limit.rawLimit F h)
    (Y : Space.{u}) :
    Limit.compare (Limit.coneEquiv F h X p) Y =
      post (X := X) (Z := model F h) Y p ≫
        Limit.compare (Limit.Sections.bridge (X := model F h) (Limit.limitLeg F h)) Y := by
  let D := Limit.Sections.bridge (X := model F h) (Limit.limitLeg F h)
  let q := post (X := X) (Z := model F h) Y p
  change maps _ _ _ _ = q ≫ maps _ _ _ (Limit.precompose D Y)
  rw [← maps_change]
  apply congrArg
  apply Bridge.ext
  intro n z a b m s w i j x
  change (Limit.precompose (Limit.coneEquiv F h X p) Y).send z w i j x =
    (Limit.precompose D Y).send (baseChange q z) w i j x
  rw [Limit.pre_run,Limit.pre_run]
  have k := postFamily (X := X) (Z := model F h) Y p z.2.2
  exact congrArg (fun f => D.send (baseChange (toUnit _) z) w i j
    (run ((stdSimplex.map (lastLower (label z) w i) ▷ Y.val) ≫ f) x)) k.symm

lemma comparisonExists (h : Small.{u} K.N) (c : Vertex (cones F))
    (e : c.val.1 = vertex X) :
    ∃ p : X.val ⟶ Limit.rawLimit F h, c.val.2 =
      (Limit.leg (Limit.coneEquiv F h X p)).app _ PUnit.unit := by
  obtain ⟨s,t⟩ := barEnds c Coend.pt
  change SSet.const (X := Coend.pt) c.val.2 ≫ src _ = SSet.const c.val.1 ≫ diagonal K Spaces at s
  rw [e,const_comp (g := diagonal K Spaces),diagonalNamed] at s
  change SSet.const (X := Coend.pt) c.val.2 ≫ tgt _ = SSet.const c.val.1 ≫ fixedDiagram F at t
  replace t := t.trans ((congrArg (SSet.const (X := Coend.pt) c.val.1 ≫ ·)
    (show fixedDiagram F = SSet.const (Named F) from (constName _ _).symm)).trans (comp_const _ _))
  let a : Coend.pt ⟶ mappingSpace (Named (fixed K X)) (Named F) := restrictTo _ s t
  obtain ⟨D,rfl'⟩ := (maps _ _ _).surjective a
  obtain ⟨p,rfl⟩ := (Limit.coneEquiv F h X).surjective D
  refine ⟨p,?_⟩
  have k := congrArg (fun d => d ≫ forgetEndpoints _ _) rfl'
  change Limit.leg _ = SSet.const (X := Coend.pt) c.val.2 at k
  rw [k,constVertex]

lemma isLimitOfPost (h : Small.{u} K.N) (c : Vertex (cones F))
    (e : c.val.1 = vertex X) (p : X.val ⟶ Limit.rawLimit F h)
    (l : c.val.2 = (Limit.leg (Limit.coneEquiv F h X p)).app _ PUnit.unit)
    (hp : ∀ Y : Space.{u}, WeakTest (post (X := X) (Z := model F h) Y p)) :
    IsLimit F c := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (Mapping K Spaces.{u}).Quasicategory := MotMappingCore.exponentials.2 _ _
  apply Limit.isLimitOfComparison (Limit.coneEquiv F h X p) _ c e l
  intro Y
  have := Pointwise.mappingKan (Named (fixed K Y)) (Named F)
  rw [naturalComparison]
  exact composeTest (hp Y) (weakOfPositive _
    (Limit.compare_surjective F h (Limit.rawLimit_kan F h) Y) (Mixed.positive F h Y))

open HomotopicalAlgebra MotKan in
lemma relativeLift {A B E S : SSet.{u}} [E.KanComplex] [S.KanComplex]
    (p : E ⟶ S) (hp : Mot.WeakEquivalence p) (i : A ⟶ B) [Mono i]
    (a : A ⟶ E) (b : B ⟶ S) (w : a ≫ p = i ≫ b) :
    ∃ (d : B ⟶ E) (H : B ⊗ Δ[1] ⟶ S), i ≫ d = a ∧ ι₀ ≫ H = b ∧
      ι₁ ≫ H = d ≫ p ∧ (i ▷ _) ≫ H = fst _ _ ≫ a ≫ p := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := factorization
  let q := (MorphismProperty.functorialFactorizationData anodyneExtensions
    (fibrations SSet.{u})).factorizationData p
  have : Fibration q.p := (HomotopicalAlgebra.fibration_iff _).mpr q.hp
  have : q.Z.KanComplex := isFibrant_of_fibration q.p
  have ht : Trivial q.p := (MotKan.boundary _).mp ((fibers _).2.mpr
    ((homotopyFibers q.i q.p q.hi).2.mpr (by rw [q.fac]; exact hp)))
  have : HasLiftingProperty i q.p := ht _ (by exact inferInstanceAs (Mono i))
  let sq : CommSq (a ≫ q.i) i q.p b := ⟨by rw [Category.assoc,q.fac,w]⟩
  obtain ⟨r,H,hr,l,t,k⟩ := deform q.i q.hi
  refine ⟨sq.lift ≫ r,(sq.lift ▷ _) ≫ H ≫ q.p,?_,?_,?_,?_⟩
  · rw [← Category.assoc,sq.fac_left,Category.assoc,hr,Category.comp_id]
  · rw [ι₀_comp_assoc,← Category.assoc ι₀,l,Category.id_comp,sq.fac_right]
  · rw [ι₁_comp_assoc,← Category.assoc ι₁,t,Category.assoc,Category.assoc,q.fac]
  · rw [← Category.assoc,← comp_whiskerRight,sq.fac_left,comp_whiskerRight,
      Category.assoc,← Category.assoc (q.i ▷ _) H,k,Category.assoc,q.fac]
    rfl

lemma testMapping {A B Y : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (p : A ⟶ B) (hp : Mot.WeakEquivalence p) :
    WeakTest ((ihom Y).map p) := by
  intro n a b w
  have : (Mapping Y B).KanComplex := MotMappingCore.exponentials.1 _ _
  have : Mono (Y ◁ ∂Δ[n].ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y e
    have t := congrArg Prod.fst e
    have u := congrArg Prod.snd e
    exact Prod.ext t (Subtype.ext u)
  obtain ⟨d,H,l,s,t,k⟩ := relativeLift p hp (Y ◁ ∂Δ[n].ι) (uncurry a) (uncurry b)
    (by rw [← uncurry_natural_right,w,uncurry_natural_left])
  let G := curry ((α_ Y Δ[n] Δ[1]).inv ≫ H)
  have r : Mixed.Rel (SSet.boundary n) (a ≫ (ihom Y).map p) b (curry d ≫ (ihom Y).map p) := by
    refine ⟨G,?_,?_,?_⟩
    · apply uncurry_injective
      unfold G
      rw [uncurry_natural_left,uncurry_curry,← s]; rfl
    · apply uncurry_injective
      unfold G
      rw [uncurry_natural_left,uncurry_curry,uncurry_natural_right,uncurry_curry,← t]; rfl
    · apply uncurry_injective
      unfold G
      rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_natural_right]
      exact congrArg ((α_ _ _ _).inv ≫ ·) k
  obtain ⟨L,u,v,e⟩ := r.symm
  exact ⟨curry d,L,uncurry_injective (by rw [uncurry_natural_left,uncurry_curry,l]),u,v,e⟩

open Mixed in
lemma testLift {A B : SSet.{u}} (p : A ⟶ B) (hp : WeakTest p) :
    WeakTest (SSet.uliftFunctor.{u+1,u}.map p) := by
  intro n a b e
  let u := Coend.lowerMap (bigBd n ≫ a)
  let v := Coend.lowerMap (bigD n ≫ b)
  have w : u ≫ p = ∂Δ[n].ι ≫ v :=
    congrArg (fun f => Coend.lowerMap (bigBd n ≫ f)) e
  obtain ⟨d,H,l,s,t,k⟩ := hp n u v w
  let j : (Δ[n] : SSet.{u+1}) ⊗ Δ[1] ⟶ up ((Δ[n] : SSet.{u}) ⊗ Δ[1]) :=
    { app := fun _ => ↾fun x => ⟨⟨x.1.down⟩,⟨x.2.down⟩⟩
      naturality := by intros; rfl }
  let i : (∂Δ[n] : SSet.{u+1}) ⊗ Δ[1] ⟶ up ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]) :=
    { app := fun _ => ↾fun x => ⟨⟨⟨x.1.val.down⟩,x.1.property⟩,⟨x.2.down⟩⟩
      naturality := by intros; rfl }
  exact ⟨smallD n ≫ uliftFunctor.map d,j ≫ uliftFunctor.map H,
    congrArg (fun f => smallBd n ≫ uliftFunctor.map f) l,
    congrArg (fun f => smallD n ≫ uliftFunctor.map f) s,
    congrArg (fun f => smallD n ≫ uliftFunctor.map f) t,
    congrArg (fun f => i ≫ uliftFunctor.map f) k⟩

theorem limitOfWeakComparison (h : Small.{u} K.N) (c : Vertex (cones F))
    (e : c.val.1 = vertex X) (p : X.val ⟶ Limit.rawLimit F h)
    (l : c.val.2 = (Limit.leg (Limit.coneEquiv F h X p)).app _ PUnit.unit)
    (hp : Mot.WeakEquivalence p) : IsLimit F c := by
  have := X.property
  have := Limit.rawLimit_kan F h
  exact isLimitOfPost h c e p l fun Y => testLift _ (testMapping p hp)

open MotMappingPointwise MotMappingPointwise.Border

def standard (h : Small.{u} K.N) (c : Vertex (cones F)) : Prop :=
  c.val.1 = vertex (model F h) ∧
  c.val.2 = (Limit.leg (Limit.Sections.bridge (X := model F h)
    (Limit.limitLeg F h))).app _ PUnit.unit

lemma standardExists (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) :
    ∃ c : Vertex (cones F), standard h c ∧ IsLimit F c := by
  let D := Limit.Sections.bridge (X := model F h) (Limit.limitLeg F h)
  obtain ⟨c,a,b⟩ := Limit.coneWith D
  exact ⟨c,⟨a,b⟩,Limit.isLimitOfComparison D (fun Y => weakOfPositive _
    (Limit.compare_surjective F h (Limit.rawLimit_kan F h) Y) (Mixed.positive F h Y)) c a b⟩

lemma frameOfCone (c : Vertex (cones F)) (hc : IsLimit F c) :
    ∃ v : Vertex (Family.Total 1 K Spaces.{u}), Frame.proj.app _ v = Named F ∧
      Universal 1 (Frame.pin v) ∧ Frame.tip.app _ v = c.val.1 ∧
      Frame.line.app _ v = c.val.2 := by
  have w : fixedDiagram F = SSet.const (X := Spaces) (Named F) := (constName _ _).symm
  change ∃ v : Vertex (Family.Total 1 K Spaces.{u}), Frame.proj.app _ v = Named F ∧
    Universal 1 (Frame.pin v) ∧ Frame.tip.app _ v = c.val.1 ∧ Frame.line.app _ v = c.val.2
  have aux (f : Spaces.{u} ⟶ Mapping K Spaces.{u}) (hf : f = SSet.const (Named F))
      (d : Vertex (paths (diagonal K Spaces) f)) (hd : Universal 1 d) :
      ∃ v : Vertex (Family.Total 1 K Spaces.{u}), Frame.proj.app _ v = Named F ∧
        Universal 1 (Frame.pin v) ∧ Frame.tip.app _ v = d.val.1 ∧ Frame.line.app _ v = d.val.2 := by
    subst f
    let v : Vertex (Family.Total 1 K Spaces.{u}) :=
      ⟨((Named F,d.val.1),d.val.2),by
        have u := d.property
        change ((diagonal K Spaces).app _ d.val.1,
          (SSet.const (X := Spaces) (Named F)).app _ d.val.1) = _ at u
        rw [constVertex] at u
        exact u⟩
    exact ⟨v,rfl,hd,rfl,rfl⟩
  exact aux _ w c hc

def standardAt (h : Small.{u} K.N) {D : K ⟶ Mapping J Spaces.{u}}
    (d : Vertex (cones D)) : Prop :=
  ∀ j : Vertex J, standard h ((mapCone D (Diagram.evaluate _ j)).app _ d)

theorem standardDiagram (h : Small.{u} K.N) (s : Small.{u} J.N)
    (D : K ⟶ Mapping J Spaces.{u}) :
    ∃ d : Vertex (cones D), standardAt h d ∧ IsLimit D d := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (Mapping K Spaces.{u}).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : InnerFibration (Frame.proj (i := 1) (g := diagonal K Spaces.{u})) := Frame.inner _ _
  choose c hc using fun j : Vertex J => standardExists (D ≫ Diagram.evaluate _ j) h
  choose v hv using fun j => frameOfCone (c j) (hc j).2
  have baseEq (j : Vertex J) : Frame.proj.app _ (v j) = (Family.turn D).app _ j :=
    (hv j).1.trans (Family.turnAt D j).symm
  have localV (j k : Vertex J) : Local Frame.proj (v j) (v k) :=
    Frame.localOfUniversal _ _ (hv k).2.1
  obtain ⟨b,sb,t⟩ := sectionOfLocal Frame.proj (Family.turn D) v baseEq localV
  obtain ⟨d,hd⟩ := Family.ofRep b sb
  have eq (j : Vertex J) : (mapCone D (Diagram.evaluate _ j)).app _ d = c j := by
    have p := hd.point j
    rw [t] at p
    exact Subtype.ext (Prod.ext (p.1.symm.trans (hv j).2.2.1) (p.2.symm.trans (hv j).2.2.2))
  refine ⟨d,fun j => ?_,((MotMapping.pointwise J s).2.2 K h D).1 d |>.mpr ?_⟩
  · rw [eq]; exact (hc j).1
  · intro j
    apply (imageCone_iff _ _ _).mpr
    rw [eq]; exact (hc j).2

lemma transferLimit {A B T : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (D : T ⟶ A) (P : A ⟶ B) (x y : Vertex (cones D)) (hx : IsLimit D x)
    (hy : IsLimit D y) (h : IsLimit (D ≫ P) ((mapCone D P).app _ x)) :
    IsLimit (D ≫ P) ((mapCone D P).app _ y) := by
  have : (cones D).Quasicategory := pathsQuasi _ _
  have : (cones (D ≫ P)).Quasicategory := pathsQuasi _ _
  obtain ⟨d,_⟩ := obtainArrow (hx y)
  obtain ⟨s,t⟩ := endPair 1 x y d
  let a := d ≫ incl 1 x y
  let p := mapCone D P
  apply moveUniversal 1 (a ≫ act p) _ _ _ h
  · rw [atI,ev]; exact (congrArg (· ≫ p) s).trans (const_comp _ _)
  · rw [atI,ev]; exact (congrArg (· ≫ p) t).trans (const_comp _ _)
  · rw [readAct]
    exact good_map _ (goodBetween 1 hx hy a s t)

end GeoVolumeTwo.MotFilteredLimits

namespace GeoVolumeTwo.MotFilteredLimits.Support
open GeoVolumeTwo.Mot MotMappingCore.LongHom SSet
open MotMappingExistence.Crossing

variable {n : SimplexCategory} {a b : Index n}

open scoped Classical
def coordinate (a b k : Index n) : cube.{u} a b ⟶ Δ[1] where
  app _ := ↾fun s => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun t => if k ∈ s.down.val t then 1 else 0,by
      intro i j h
      dsimp only
      split_ifs with e f
      · exact le_rfl
      · exact (f (s.down.property.1 h e)).elim
      · decide
      · exact le_rfl⟩)
  naturality := by intros; rfl

lemma finiteDetector {A : SSet.{u}} {ι : Type} (f : ι → (A ⟶ Δ[1])) (s : Finset ι) :
    ∃ (B : SSet.{u}) (_ : B.Finite) (g : A ⟶ B), ∀ m (x y : A.obj m),
      g.app m x = g.app m y → ∀ i ∈ s, (f i).app m x = (f i).app m y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Δ[0],inferInstance,SSet.const (stdSimplex.const 0 0 _),by simp⟩
  | @insert i s _ ih =>
    obtain ⟨B,hB,g,hg⟩ := ih
    refine ⟨Δ[1] ⊗ B,inferInstance,CartesianMonoidalCategory.lift (f i) g,?_⟩
    intro m x y e j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact congrArg Prod.fst e
    · exact hg m x y (congrArg Prod.snd e) j h

theorem finiteCube (a b : Index n) : (cube.{u} a b).Finite := by
  obtain ⟨B,hB,g,hg⟩ := finiteDetector (coordinate.{u} a b) Finset.univ
  have : Mono g := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y e
    apply ULift.ext
    apply Subtype.ext
    funext t
    ext k
    have w := congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom t)
      (hg _ _ _ e k (Finset.mem_univ _))
    change (if k ∈ x.down.val t then (1 : Fin 2) else 0) =
      (if k ∈ y.down.val t then 1 else 0) at w
    split_ifs at w <;> first | contradiction | tauto
  exact SSet.finite_of_mono g

variable {I : Type w} [SmallCategory I] {κ : Cardinal.{u}} [reg : Fact κ.IsRegular]
  [IsCardinalFiltered I κ]

def Later (P : I → Prop) : Prop := ∃ i : I, ∀ j : I, (i ⟶ j) → P j

lemma Later.imp {P Q : I → Prop} (p : Later P) (w : ∀ i, P i → Q i) : Later Q := by
  obtain ⟨i,h⟩ := p
  exact ⟨i,fun j a => w j (h j a)⟩

lemma together {T : Type*} (small : HasCardinalLT T κ) {P : I → T → Prop}
    (p : ∀ t, Later fun i => P i t) : Later fun i => ∀ t, P i t := by
  unfold Later at p
  choose f h using p
  obtain ⟨j,⟨g⟩⟩ := IsCardinalFiltered.exists_max f small
  exact ⟨j,fun k a t => h t k (g t ≫ a)⟩

universe v
lemma finiteTogether (κ : Cardinal.{u}) [r : Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {T : Type*} [Finite T] {P : I → T → Prop}
    (p : ∀ t, Later fun i => P i t) : Later fun i => ∀ t, P i t :=
  together (hasCardinalLT_of_finite _ κ r.out.aleph0_le) p

lemma onSimplices {A : SSet.{v}} (h : HasCardinalLT A.N κ)
    (P : I → ∀ n : SimplexCategory, A.obj (op n) → Prop)
    (pullback : ∀ i n x, P i n x → ∀ m (f : m ⟶ n), P i m (A.map f.op x))
    (each : ∀ n x, Later fun i => P i n x) :
    Later fun i => ∀ n x, P i n x := by
  have l := together h (P := fun i s => P i ⦋s.dim⦌ s.simplex)
    (fun s => each _ s.simplex)
  apply l.imp
  intro i hi n x
  obtain ⟨m,f,_,y,rfl⟩ := A.exists_nonDegenerate x
  exact pullback i _ _ (hi (N.mk y.val y.property)) _ f

variable {K : SSet.{u+1}} {A : SSet.{u}}

lemma onCells (h : HasCardinalLT K.N κ)
    (P : I → ∀ n, At K Coend.pt n → Prop)
    (pb : ∀ i n z, P i n z → ∀ m (f : m ⟶ n), P i m (pull z f))
    (each : ∀ n z, Later fun i => P i n z) :
    Later fun i => ∀ n z, P i n z := by
  let R (s : K.N) := Cell Δ[s.dim] Coend.pt.{u}
  let g (s : K.N) : R s ⟶ Cell K Coend.pt := SSet.yonedaEquiv.symm s.simplex ▷ _
  have finite (s : K.N) : (R s).Finite := by
    apply SSet.finite_of_mono (Y := (Δ[s.dim] : SSet.{u+1}) ⊗ Δ[1])
      ((Δ[s.dim] : SSet.{u+1}) ◁ (ρ_ (Δ[1] : SSet.{u+1})).hom)
  have localP (s : K.N) : Later fun i => ∀ n x, P i n ((g s).app (op n) x) := by
    apply onSimplices (A := R s) (hasCardinalLT_of_finite _ κ reg.out.aleph0_le)
    · intro i n x hx m f
      rw [NatTrans.naturality_apply]
      exact pb i n _ hx m f
    · exact fun n x => each _ _
  have allP := together h (P := fun i s => ∀ n x, P i n ((g s).app (op n) x)) localP
  apply allP.imp
  intro i hi n z
  obtain ⟨x,t⟩ := z
  obtain ⟨m,f,_,y,rfl⟩ := K.exists_nonDegenerate x
  exact hi (N.mk y.val y.property) n (stdSimplex.objEquiv.symm f,t)

/-- A row of a coherent cone takes as input a flag and a simplex of the test
object. The flag and the simplex must be restricted together. -/
abbrev Input (A : SSet.{u}) {n : SimplexCategory} (a b : Index n) :=
  cube.{u} a b ⊗ A

abbrev Rows (K : SSet.{u+1}) (A : SSet.{u}) (I : Type w) :=
  I → ∀ (n : SimplexCategory) (z : At K Coend.pt n) (a b : Index n),
    time z a = 0 → time z b = 1 → ∀ m : SimplexCategory, (Input A a b).obj (op m) → Prop

def All (P : Rows K A I) (i : I) (n : SimplexCategory) (z : At K Coend.pt n) : Prop :=
  ∀ a b l r m x, P i n z a b l r m x

lemma proofTogether (κ : Cardinal.{u}) [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {T : Prop} {P : I → T → Prop} (p : ∀ t, Later fun i => P i t) :
    Later fun i => ∀ t, P i t := by
  have w := finiteTogether (I := I) κ (T := PLift T) (P := fun i t => P i t.down)
    (fun t => p t.down)
  exact w.imp (fun _ h t => h ⟨t⟩)

theorem uniform [A.Finite] (h : HasCardinalLT K.N κ)
    (P : Rows K A I)
    (pb : ∀ i n z, All P i n z → ∀ m (f : m ⟶ n), All P i m (pull z f))
    (nat : ∀ i n z a b l r m x, P i n z a b l r m x → ∀ t (f : t ⟶ m),
      P i n z a b l r t ((Input A a b).map f.op x))
    (each : ∀ n z a b l r m x, Later fun i => P i n z a b l r m x) :
    Later fun i => ∀ n z, All P i n z := by
  apply onCells h (All P) pb
  intro n z
  unfold All
  apply finiteTogether κ
  intro a
  apply finiteTogether κ
  intro b
  apply proofTogether κ
  intro l
  apply proofTogether κ
  intro r
  have := finiteCube.{u} a b
  exact onSimplices (A := Input A a b) (hasCardinalLT_of_finite _ κ reg.out.aleph0_le)
    (fun i => P i n z a b l r) (fun i => nat i n z a b l r) (each n z a b l r)

variable {F : K ⟶ Spaces.{u}}

def agree (F : I → (K ⟶ Spaces.{u})) (S T : ∀ i, Limit.Sections (F i) Coend.pt A) :
    Rows K A I :=
  fun i _ z _ _ l r _ x =>
    (S i).send z x.1.down.property l r x.2 = (T i).send z x.1.down.property l r x.2

lemma transportEq {X Y Z : Type u} {f g : X → Y} {p q : X → Z}
    (eq : Y = Z) (e : HEq f p) (w : HEq g q) (x : X) (h : p x = q x) : f x = g x := by
  subst Z
  rwa [eq_of_heq e,eq_of_heq w]

/-- Entrywise eventual equality on a finite test object implies simultaneous
equality of the entire family of coherent sections. -/
theorem uniformEquality [A.Finite] (h : HasCardinalLT K.N κ) (F : I → (K ⟶ Spaces.{u}))
    (S T : ∀ i, Limit.Sections (F i) Coend.pt A)
    (each : ∀ n z a b l r m x, Later fun i => agree F S T i n z a b l r m x) :
    Later fun i => S i = T i := by
  apply (uniform h (agree F S T) ?_ ?_ each).imp
  · intro i hi
    apply Limit.Sections.ext
    intro n z a b m s w l r x
    exact hi n z a b l r m (⟨⟨s,w⟩⟩,x)
  · intro i n z hi t f a b l r m x
    exact transportEq (congrArg (fun W : Space.{u} => W.val.obj (op m)) (obj_pull (F i) z f b)) ((S i).reindex z f x.1.down.property l r)
      ((T i).reindex z f x.1.down.property l r) x.2
      (hi (f.toOrderHom a) (f.toOrderHom b) l r m (⟨⟨_,admissible_image f x.1.down.property⟩⟩,x.2))
  · intro i n z a b l r m x e t f
    exact ((S i).nat z x.1.down.property l r f x.2).trans
      ((congrArg ((obj (F i) z b).val.map f.op) e).trans
        ((T i).nat z x.1.down.property l r f x.2).symm)

/-- A strict inclusion commutes with the actions of all flags. -/
structure Inclusion (G F : K ⟶ Spaces.{u}) where
  app : ∀ {n} (z : At K Coend.pt n) (b : Index n) (m : SimplexCategory),
    (obj G z b).val.obj (op m) → (obj F z b).val.obj (op m)
  inj : ∀ {n} (z : At K Coend.pt n) b m, Function.Injective (app z b m)
  nat : ∀ {n} (z : At K Coend.pt n) b {m t} (f : t ⟶ m) x,
    app z b t ((obj G z b).val.map f.op x) = (obj F z b).val.map f.op (app z b m x)
  reindex : ∀ {n} (z : At K Coend.pt n) {t} (f : t ⟶ n) (b : Index t) m,
    HEq (app (pull z f) b m) (app z (f.toOrderHom b) m)
  action : ∀ {n} (z : At K Coend.pt n) {a b : Index n} {m} {s : Flag n m}
    (h : Admissible a b s) x, app z b m (along G z h x) = along F z h (app z a m x)

namespace Inclusion
variable {G : K ⟶ Spaces.{u}} (j : Inclusion G F)

lemma transportRange {X B B' C C' : Type u} (eb : B = B') (ec : C = C')
    {f : B → C} {g : B' → C'} {p : X → C} {q : X → C'} (e : HEq f g) (w : HEq p q)
    (x : X) (h : q x ∈ Set.range g) : p x ∈ Set.range f := by
  subst B' C'
  rwa [eq_of_heq e,eq_of_heq w]

lemma cancelRows {X B B' C C' : Type u} (eb : B = B') (ec : C = C')
    {f : B → C} {g : B' → C'} {p : X → C} {q : X → C'} (e : HEq f g) (w : HEq p q)
    (hf : Function.Injective f) {a : X → B} {b : X → B'}
    (ha : ∀ x, f (a x) = p x) (hb : ∀ x, g (b x) = q x) : HEq a b := by
  subst B' C'
  cases e
  cases w
  exact heq_of_eq (funext fun x => hf ((ha x).trans (hb x).symm))

def Contains (S : Limit.Sections F Coend.pt A) :=
  ∀ {n} (z : At K Coend.pt n) {a b : Index n} {m} {s : Flag n m}
    (w : Admissible a b s) l r x, S.send z w l r x ∈ Set.range (j.app z b m)

def Lifts (S : Limit.Sections F Coend.pt A) (T : Limit.Sections G Coend.pt A) :=
  ∀ {n} (z : At K Coend.pt n) {a b : Index n} {m} {s : Flag n m}
    (w : Admissible a b s) l r x, j.app z b m (T.send z w l r x) = S.send z w l r x

lemma liftSection (S : Limit.Sections F Coend.pt A) (h : j.Contains S) :
    ∃! T, j.Lifts S T := by
  let d {n} (z : At K Coend.pt n) {a b : Index n} {m} {s : Flag n m}
      (w : Admissible a b s) l r x := (h z w l r x).choose
  have e {n} (z : At K Coend.pt n) {a b : Index n} {m} {s : Flag n m}
      (w : Admissible a b s) l r x : j.app z b m (d z w l r x) = S.send z w l r x :=
    (h z w l r x).choose_spec
  let T : Limit.Sections G Coend.pt A :=
    { send := @d
      nat := by
        intro n z a b m s w l r t f x
        apply j.inj z b t
        rw [e,j.nat,e,S.nat]
      reindex := by
        intro n z t f a b m s w l r
        exact cancelRows (congrArg (fun W : Space.{u} => W.val.obj (op m)) (obj_pull G z f b))
          (congrArg (fun W : Space.{u} => W.val.obj (op m)) (obj_pull F z f b))
          (j.reindex z f b m) (S.reindex z f w l r) (j.inj _ _ _) (e _ _ _ _) (e _ _ _ _)
      before := by
        intro n z a b c m s t u w g k v l r y x
        apply j.inj z c m
        rw [e,e]
        exact S.before z w g k v l r y x
      after := by
        intro n z a b c m s t u w g k v l r y x
        apply j.inj z c m
        rw [e,j.action,e]
        exact S.after z w g k v l r y x }
  refine ⟨T,@e,?_⟩
  intro U hu
  apply Limit.Sections.ext
  intro n z a b m s w l r x
  exact j.inj z b m ((hu z w l r x).trans (e z w l r x).symm)

lemma composeRows {X B B' C C' : Type u} (eb : B = B') (ec : C = C')
    {f : B → C} {g : B' → C'} {a : X → B} {b : X → B'} (e : HEq f g) (w : HEq a b) :
    HEq (fun x => f (a x)) (fun x => g (b x)) := by
  subst B' C'
  cases e
  cases w
  rfl

def push (T : Limit.Sections G Coend.pt A) : Limit.Sections F Coend.pt A where
  send z _ b m _ w l r x := j.app z b m (T.send z w l r x)
  nat z _ _ _ _ w l r _ f x := by rw [T.nat,j.nat]
  reindex z _ f _ b m _ w l r :=
    composeRows (congrArg (fun W : Space.{u} => W.val.obj (op m)) (obj_pull G z f b))
      (congrArg (fun W : Space.{u} => W.val.obj (op m)) (obj_pull F z f b))
      (j.reindex z f b m) (T.reindex z f w l r)
  before z _ _ _ _ _ _ _ w g k v l r y x := congrArg _ (T.before z w g k v l r y x)
  after z _ _ _ _ _ _ _ w g k v l r y x := by rw [T.after z w g k v l r y x,j.action]

def mapLimit (s : Small.{u} K.N) : Limit.rawLimit G s ⟶ Limit.rawLimit F s :=
  (Limit.sectionEquiv F s _).symm (j.push (Limit.limitLeg G s))

lemma mapLimit_spec (s : Small.{u} K.N) (t : A ⟶ Limit.rawLimit G s) :
    Limit.sectionEquiv F s _ (t ≫ j.mapLimit s) = j.push (Limit.sectionEquiv G s _ t) := by
  rw [Limit.sectionEquiv_pre,mapLimit,Equiv.apply_symm_apply]
  rfl

lemma mapLimit_inj (s : Small.{u} K.N) {t u : A ⟶ Limit.rawLimit G s}
    (e : t ≫ j.mapLimit s = u ≫ j.mapLimit s) : t = u := by
  have w := congrArg (Limit.sectionEquiv F s _) e
  rw [mapLimit_spec,mapLimit_spec] at w
  apply (Limit.sectionEquiv G s _).injective
  apply Limit.Sections.ext
  intro n z a b m v h l r x
  exact j.inj z b m (congrArg (fun S => S.send z h l r x) w)

variable {D : I → (K ⟶ Spaces.{u})} (inc : ∀ i, Inclusion (D i) F)

def member (S : Limit.Sections F Coend.pt A) : Rows K A I :=
  fun i _ z _ b l r m x =>
    S.send z x.1.down.property l r x.2 ∈ Set.range ((inc i).app z b m)

def Covers : Prop :=
  ∀ {n} (z : At K Coend.pt n) b m (x : (obj F z b).val.obj (op m)),
    Later fun i => x ∈ Set.range ((inc i).app z b m)

theorem descend [A.Finite] (h : HasCardinalLT K.N κ) (cover : Covers inc)
    (S : Limit.Sections F Coend.pt A) : Later fun i => (inc i).Contains S := by
  apply (uniform h (member inc S) ?_ ?_ ?_).imp
  · intro i hi n z a b m s w l r x
    exact hi n z a b l r m (⟨⟨s,w⟩⟩,x)
  · intro i n z hi t f a b l r m x
    exact transportRange
      (congrArg (fun W : Space.{u} => W.val.obj (op m)) (obj_pull (D i) z f b))
      (congrArg (fun W : Space.{u} => W.val.obj (op m)) (obj_pull F z f b))
      ((inc i).reindex z f b m) (S.reindex z f x.1.down.property l r) x.2
      (hi (f.toOrderHom a) (f.toOrderHom b) l r m (⟨⟨_,admissible_image f x.1.down.property⟩⟩,x.2))
  · rintro i n z a b l r m x ⟨y,e⟩ t f
    refine ⟨(obj (D i) z b).val.map f.op y,?_⟩
    exact ((inc i).nat z b f y).trans ((congrArg ((obj F z b).val.map f.op) e).trans
      (S.nat z x.1.down.property l r f x.2).symm)
  · intro n z a b l r m x
    exact cover z b m _

/-- For a filtered cover by strict subdiagrams, every finite family encoded
by a finite simplicial test lifts uniquely at all sufficiently late stages. -/
theorem realize [A.Finite] (h : HasCardinalLT K.N κ) (cover : Covers inc)
    (s : Small.{u} K.N) (p : A ⟶ Limit.rawLimit F s) :
    Later fun i => ∃! t : A ⟶ Limit.rawLimit (D i) s, t ≫ (inc i).mapLimit s = p := by
  apply (descend inc h cover (Limit.sectionEquiv F s A p)).imp
  intro i H
  obtain ⟨T,hT,_⟩ := (inc i).liftSection _ H
  obtain ⟨t,rfl⟩ := (Limit.sectionEquiv (D i) s A).surjective T
  have e : t ≫ (inc i).mapLimit s = p := by
    apply (Limit.sectionEquiv F s _).injective
    rw [mapLimit_spec]
    apply Limit.Sections.ext
    intro n z a b m v w l r x
    exact hT z w l r x
  exact ⟨t,e,fun u hu => (inc i).mapLimit_inj s (hu.trans e.symm)⟩

end Inclusion
end GeoVolumeTwo.MotFilteredLimits.Support

namespace GeoVolumeTwo.MotFilteredLimits
open GeoVolumeTwo.Mot Mot.Kan MotMappingExistence.Crossing SSet
open HomotopicalAlgebra

variable {A X Y W : SSet.{u}}

/-- A lift of a boundary map through a test subspace, with a comparison
homotopy whose restriction has a specified lift to the source. -/
def Sweep (p : X ⟶ Y) (v : W ⟶ Y) (a : A ⟶ X) (g : A ⟶ W) : Prop :=
  ∃ (d : W ⟶ X) (H : W ⊗ Δ[1] ⟶ Y) (L : A ⊗ Δ[1] ⟶ X),
    ι₀ ≫ H = d ≫ p ∧ ι₁ ≫ H = v ∧ ι₀ ≫ L = g ≫ d ∧ ι₁ ≫ L = a ∧
    L ≫ p = (g ▷ Δ[1]) ≫ H

lemma sweepTest [X.KanComplex] [Y.KanComplex] (p : X ⟶ Y)
    (test : ∀ n (a : (∂Δ[n] : SSet) ⟶ X) (b : Δ[n] ⟶ Y), a ≫ p = ∂Δ[n].ι ≫ b →
      ∃ (W : SSet.{u}) (v : W ⟶ Y) (t : Δ[n] ⟶ W),
        t ≫ v = b ∧ Sweep p v a (∂Δ[n].ι ≫ t)) : Mot.WeakEquivalence p := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := MotKan.factorization
  let q := (MorphismProperty.functorialFactorizationData anodyneExtensions
    (fibrations SSet.{u})).factorizationData p
  have : Fibration q.p := (HomotopicalAlgebra.fibration_iff _).mpr q.hp
  have : q.Z.KanComplex := isFibrant_of_fibration q.p
  obtain ⟨r,F,hr,h₀,h₁,hF⟩ := MotKan.deform q.i q.hi
  apply MotMappingEnriched.weak_of_boundary
  intro n a b w
  obtain ⟨W,v,t,ht,d,H,L,l,k,s,e,z⟩ := test n a b w
  obtain ⟨R,_,rB,rp⟩ := MotKan.prism (SSet.boundary n) q.p 0 (t ≫ d ≫ q.i)
    (L ≫ q.i) ((t ▷ Δ[1]) ≫ H)
    (by rw [Category.assoc,Category.assoc d,q.fac]; change _ = ι₀ ≫ _; rw [ι₀_comp_assoc,l])
    (by rw [Category.assoc,q.fac,z,comp_whiskerRight,Category.assoc])
    (by change ι₀ ≫ _ = _; rw [← Category.assoc,s,Category.assoc,Category.assoc])
  let u := ι₁ ≫ R
  have ub : ∂Δ[n].ι ≫ u = a ≫ q.i := by
    unfold u
    rw [← ι₁_comp_assoc,rB,← Category.assoc,e]
  have up : u ≫ q.p = b := by
    unfold u
    rw [Category.assoc,rp,ι₁_comp_assoc,k,ht]
  have rel : MotMappingLimits.Mixed.Rel (SSet.boundary n) (a ≫ p) b ((u ≫ r) ≫ p) := by
    refine ⟨(u ▷ Δ[1]) ≫ F ≫ q.p,?_,?_,?_⟩
    · rw [ι₀_comp_assoc,← Category.assoc ι₀,h₀,Category.id_comp,up]
    · rw [ι₁_comp_assoc,← Category.assoc ι₁,h₁,Category.assoc,Category.assoc,q.fac,Category.assoc,← Category.assoc ι₁]
    · rw [← Category.assoc,← comp_whiskerRight,ub,comp_whiskerRight,Category.assoc,
        ← Category.assoc (q.i ▷ _) F,hF,Category.assoc,q.fac]
      rfl
  obtain ⟨M,ml,mr,mb⟩ := rel.symm
  exact ⟨_,M,by rw [← Category.assoc,ub,Category.assoc,hr,Category.comp_id],ml,mr,mb⟩

open Support
variable {K : SSet.{u+1}} {F : K ⟶ Spaces.{u}} {I : Type w} [SmallCategory I]
  {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]

theorem weakOfCover [X.KanComplex] (h : HasCardinalLT K.N κ)
    (s : Small.{u} K.N) (p : X ⟶ Limit.rawLimit F s)
    (D : I → (K ⟶ Spaces.{u})) (inc : ∀ i, Inclusion (D i) F) (cover : Inclusion.Covers inc)
    (localTest : ∀ i n (a : (∂Δ[n] : SSet) ⟶ X) (g : (∂Δ[n] : SSet) ⟶ Limit.rawLimit (D i) s),
      a ≫ p = g ≫ (inc i).mapLimit s → Sweep p ((inc i).mapLimit s) a g) :
    Mot.WeakEquivalence p := by
  have := Limit.rawLimit_kan F s
  apply sweepTest
  intro n a b e
  obtain ⟨i,H⟩ := Inclusion.realize inc h cover s b
  obtain ⟨t,w,_⟩ := H i (𝟙 i)
  exact ⟨_,_,t,w,localTest i n a _ (by rw [Category.assoc,w,e])⟩
end GeoVolumeTwo.MotFilteredLimits

namespace GeoVolumeTwo.MotFilteredLimits
open GeoVolumeTwo.Mot MotMappingExistence.Crossing SSet Support
variable {κ : Cardinal.{u}} [Fact κ.IsRegular] {J K : SSet.{u+1}}

/-- Subdiagrams used to collect the index simplices needed by a test. -/
def Piece (κ : Cardinal.{u}) (J : SSet.{u+1}) :=
  {U : J.Subcomplex // HasCardinalLT U.toSSet.N κ}
deriving PartialOrder

instance pieceFiltered : IsCardinalFiltered (Piece κ J) κ where
  nonempty_cocone {B _ D hB} := by
    let U (i : B) := (D.obj i).val
    let V := ⨆ i, U i
    have hv : HasCardinalLT V.toSSet.N κ := by
      have size := hasCardinalLT_of_hasCardinalLT_arrow hB
      let f : (Σ i, (U i).toSSet.N) → V.toSSet.N := fun z =>
        N.mk ((Subcomplex.homOfLE (le_iSup U z.1)).app _ z.2.simplex)
          (by simpa only [nonDegenerate_iff_of_mono] using z.2.nonDegenerate)
      apply (hasCardinalLT_sigma (fun i => (U i).toSSet.N) κ size
        (fun i => (D.obj i).property)).of_surjective f
      intro s
      obtain ⟨m,⟨⟨x,hx⟩,hn⟩,rfl⟩ := s.mk_surjective
      simp only [V,Subfunctor.iSup_obj,Set.mem_iUnion] at hx
      obtain ⟨i,hi⟩ := hx
      rw [Subcomplex.mem_nonDegenerate_iff] at hn
      exact ⟨⟨i,N.mk ⟨x,hi⟩ (by rwa [Subcomplex.mem_nonDegenerate_iff])⟩,rfl⟩
    exact ⟨Limits.Cocone.mk (⟨V,hv⟩ : Piece κ J)
      { app := fun i => homOfLE (show D.obj i ≤ _ from le_iSup U i)
        naturality := by intros; subsingleton }⟩

theorem stageForTest {F : K ⟶ Spaces.{u}} (h : HasCardinalLT K.N κ)
    (hf : FilteredAt κ J) (D : Piece κ J → (K ⟶ Spaces.{u}))
    (inc : ∀ i, Inclusion (D i) F) (cover : Inclusion.Covers inc)
    (s : Small.{u} K.N) {A : SSet.{u}} [A.Finite] (p : A ⟶ Limit.rawLimit F s) :
    ∃ i : Piece κ J, ∀ j : Piece κ J, i ≤ j →
      Nonempty (Vertex (cocones j.val.ι)) ∧
      ∃! t : A ⟶ Limit.rawLimit (D j) s, t ≫ (inc j).mapLimit s = p := by
  obtain ⟨i,l⟩ := Inclusion.realize inc h cover s p
  exact ⟨i,fun j u => ⟨hf.2 _ j.property j.val.ι,l j (homOfLE u)⟩⟩
end GeoVolumeTwo.MotFilteredLimits

namespace GeoVolumeTwo.MotFilteredLimits
open GeoVolumeTwo.Mot MotMappingExistence.Crossing Support SSet

/-- After enlarging the piece to account for the chosen boundary lift, one
may use a cocone in J to compare the piece with a single stage. -/
theorem weakOfStageComparison {κ : Cardinal.{u}} [Fact κ.IsRegular]
    {K J : SSet.{u+1}} {F : K ⟶ Spaces.{u}} {X : SSet.{u}} [X.KanComplex]
    (h : HasCardinalLT K.N κ) (hf : FilteredAt κ J) (s : Small.{u} K.N)
    (p : X ⟶ Limit.rawLimit F s) (D : Piece κ J → (K ⟶ Spaces.{u}))
    (inc : ∀ i, Inclusion (D i) F) (cover : Inclusion.Covers inc)
    (compare : ∀ n (a : (∂Δ[n] : SSet) ⟶ X) (i : Piece κ J),
      ∃ j : Piece κ J, i ≤ j ∧
        ∀ (_ : Vertex (cocones j.val.ι)) (g : (∂Δ[n] : SSet) ⟶ Limit.rawLimit (D j) s),
          a ≫ p = g ≫ (inc j).mapLimit s → Sweep p ((inc j).mapLimit s) a g) :
    Mot.WeakEquivalence p := by
  have := Limit.rawLimit_kan F s
  apply sweepTest
  intro n a b e
  obtain ⟨i,H⟩ := stageForTest h hf D inc cover s b
  obtain ⟨j,u,c⟩ := compare n a i
  obtain ⟨⟨d⟩,t,w,_⟩ := H j u
  exact ⟨_,_,t,w,c d _ (by rw [Category.assoc,w,e])⟩

end GeoVolumeTwo.MotFilteredLimits
namespace GeoVolumeTwo.MotFilteredLimits.Tails
open GeoVolumeTwo.Mot SSet MotMappingCore.LongHom MotMappingExistence.Crossing

def diagonalBridge (I : Type u) [SemilatticeSup I] [Nonempty I] :
    Bridge (𝟙 Spaces.{u}) (power I) Coend.pt where
  send z _ _ _ _ w _ _ x := Germ.const (row z.1 w x)
  nat z _ _ _ _ w _ _ _ f x := congrArg (Germ.const (I := I)) (row_nat z.1 w f _ x)
  reindex := by intros; rfl
  before z _ _ _ _ _ _ _ w g d e _ _ _ x :=
    congrArg (Germ.const (I := I)) (z.1.comp _ _ _ _ _ _ _ w g d e x)
  after z _ _ _ _ _ _ _ w g d e _ _ _ x :=
    congrArg (Germ.const (I := I)) (z.1.comp _ _ _ _ _ _ _ w g d e x)

end GeoVolumeTwo.MotFilteredLimits.Tails

namespace GeoVolumeTwo.MotFilteredLimits.Tails
open GeoVolumeTwo.Mot SSet Support
variable {I : Type u} [SemilatticeSup I] {κ : Cardinal.{u}} [reg : Fact κ.IsRegular]
    [IsCardinalFiltered I κ]

lemma Rep.get_eq {A : I → Type w} {x y : Rep A} (e : Germ.mk x = Germ.mk y) :
    Later fun i => ∀ a b, x.get i a = y.get i b := by
  obtain ⟨k,_,_,w⟩ := (Germ.eq x y).mp e
  exact ⟨k,fun i f => w i (leOfHom f)⟩

lemma Rep.shrink {A : I → Type w} (x : Rep A) (k : I) (hk : x.start ≤ k) :
    Germ.mk (A := A) ⟨k,fun i h => x.get i (hk.trans h)⟩ = Germ.mk x :=
  (Germ.eq _ _).mpr ⟨k,le_rfl,hk,fun _ _ _ _ => rfl⟩

variable {X : SSet.{w}} {Y : I → SSet.{w}}

def represented (r : Rep (fun i => X ⟶ Y i)) (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
    Germ (fun i => (Y i).obj n) :=
  Germ.mk ⟨r.start,fun i h => (r.get i h).app n x⟩

lemma simultaneousEquality (h : HasCardinalLT X.N κ)
    (a b : Rep (fun i => X ⟶ Y i)) (e : ∀ n x, represented a n x = represented b n x) :
    Germ.mk a = Germ.mk b := by
  have c := together h (P := fun i s => ∀ u v,
    (a.get i u).app _ s.simplex = (b.get i v).app _ s.simplex)
    (fun s => Rep.get_eq (e _ s.simplex))
  obtain ⟨k,hk⟩ := c
  apply (Germ.eq _ _).mpr
  refine ⟨k ⊔ (a.start ⊔ b.start),le_sup_left.trans le_sup_right,
    le_sup_right.trans le_sup_right,?_⟩
  intro i hi u v
  ext n x
  obtain ⟨m,f,_,y,rfl⟩ := X.exists_nonDegenerate x
  have w := hk i (homOfLE (le_sup_left.trans hi)) (N.mk y.val y.property) u v
  exact (NatTrans.naturality_apply (a.get i u) f.op y.val).trans
    ((congrArg ((Y i).map f.op) w).trans (NatTrans.naturality_apply (b.get i v) f.op y.val).symm)

def overlap (s t : X.N) : ((Δ[s.dim] : SSet.{w}) ⊗ Δ[t.dim]).Subcomplex where
  obj n := {z | (SSet.yonedaEquiv.symm s.simplex).app n z.1 =
    (SSet.yonedaEquiv.symm t.simplex).app n z.2}
  map f := by
    intro z hz
    exact (NatTrans.naturality_apply (SSet.yonedaEquiv.symm s.simplex) f z.1).trans
      ((congrArg (X.map f) hz).trans (NatTrans.naturality_apply (SSet.yonedaEquiv.symm t.simplex) f z.2).symm)

lemma fromCharts {Z : SSet.{w}} (a : ∀ s : X.N, (Δ[s.dim] : SSet) ⟶ Z)
    (e : ∀ s t : X.N, (overlap s t).ι ≫ fst _ _ ≫ a s = (overlap s t).ι ≫ snd _ _ ≫ a t) :
    ∃ p : X ⟶ Z, ∀ s : X.N, SSet.yonedaEquiv.symm s.simplex ≫ p = a s := by
  have cover (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
      ∃ s : X.N, ∃ z : (Δ[s.dim] : SSet.{w}).obj n,
        (SSet.yonedaEquiv.symm s.simplex).app n z = x := by
    obtain ⟨m,f,_,y,rfl⟩ := X.exists_nonDegenerate x
    exact ⟨N.mk y.val y.property,stdSimplex.objEquiv.symm f,rfl⟩
  choose s z hz using cover
  let b (n : SimplexCategoryᵒᵖ) (x : X.obj n) := (a (s n x)).app n (z n x)
  have w (n : SimplexCategoryᵒᵖ) (x : X.obj n) (t : X.N) (u : (Δ[t.dim] : SSet.{w}).obj n)
      (hu : (SSet.yonedaEquiv.symm t.simplex).app n u = x) : b n x = (a t).app n u :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e (s n x) t) n)
      ⟨(z n x,u),(hz n x).trans hu.symm⟩
  refine ⟨{ app := fun n => ↾(b n), naturality := ?_ },?_⟩
  · intro n m f
    ext x
    exact (w m _ (s n x) ((Δ[(s n x).dim] : SSet.{w}).map f (z n x))
      ((NatTrans.naturality_apply _ f _).trans (congrArg _ (hz n x)))).trans
        (NatTrans.naturality_apply (a (s n x)) f _)
  · intro t
    ext n x
    exact w n _ t x rfl


def restrictRep {U : SSet.{w}} (p : U ⟶ X) (r : Rep (fun i => X ⟶ Y i)) :
    Rep (fun i => U ⟶ Y i) :=
  ⟨r.start,fun i h => p ≫ r.get i h⟩

/-- Compatible germs on a small simplicial set can be realized by an actual
simplicial map on every sufficiently late stage. Only nondegenerate charts
and nondegenerate simplices of their pairwise overlaps are used. -/
theorem glueGerms (h : HasCardinalLT X.N κ)
    (p : ∀ n, X.obj n → Germ (fun i => (Y i).obj n))
    (nat : ∀ {n m} (f : n ⟶ m) (x : X.obj n),
      p m (X.map f x) = Germ.map (fun i => (Y i).map f) (p n x)) :
    ∃ r : Rep (fun i => X ⟶ Y i), ∀ n x, represented r n x = p n x := by
  choose y hy using fun s : X.N => Germ.surj (p _ s.simplex)
  let a (s : X.N) : Rep (fun i => (Δ[s.dim] : SSet.{w}) ⟶ Y i) :=
    ⟨(y s).start, fun i l => SSet.yonedaEquiv.symm ((y s).get i l)⟩
  have chart (s : X.N) (n : SimplexCategoryᵒᵖ) (x : (Δ[s.dim] : SSet.{w}).obj n) :
      represented (a s) n x = p n ((SSet.yonedaEquiv.symm s.simplex).app n x) := by
    rw [SSet.yonedaEquiv_symm_app,nat,← hy s]
    rfl
  have agree (s t : X.N) : Later fun i => ∀ u v,
      (overlap s t).ι ≫ fst _ _ ≫ (a s).get i u = (overlap s t).ι ≫ snd _ _ ≫ (a t).get i v := by
    let b := restrictRep ((overlap s t).ι ≫ fst _ _) (a s)
    let c := restrictRep ((overlap s t).ι ≫ snd _ _) (a t)
    have e : Germ.mk b = Germ.mk c := by
      apply simultaneousEquality (hasCardinalLT_of_finite _ κ reg.out.aleph0_le)
      intro n x
      exact (chart s n x.val.1).trans ((congrArg (p n) x.property).trans (chart t n x.val.2).symm)
    exact Rep.get_eq e
  obtain ⟨k,hk⟩ := together (hasCardinalLT_prod reg.out.aleph0_le h h)
    (P := fun i z => ∀ u v, (overlap z.1 z.2).ι ≫ fst _ _ ≫ (a z.1).get i u =
      (overlap z.1 z.2).ι ≫ snd _ _ ≫ (a z.2).get i v) (fun z => agree z.1 z.2)
  obtain ⟨l,⟨hl⟩⟩ := IsCardinalFiltered.exists_max (fun s => (a s).start) h
  have late (i : I) (e : k ⊔ l ≤ i) (s : X.N) : (a s).start ≤ i :=
    (leOfHom (hl s)).trans (le_sup_right.trans e)
  choose b hb using fun (i : I) (e : k ⊔ l ≤ i) =>
    fromCharts (X := X) (fun s => (a s).get i (late i e s))
      (fun s t => hk i (homOfLE (le_sup_left.trans e)) (s,t) _ _)
  refine ⟨⟨k ⊔ l,b⟩,?_⟩
  intro n x
  obtain ⟨m,f,_,z,rfl⟩ := X.exists_nonDegenerate x
  let s := N.mk z.val z.property
  let v : (Δ[s.dim] : SSet.{w}).obj n := stdSimplex.objEquiv.symm f
  refine Eq.trans ?_ (chart s n v)
  apply (Germ.eq _ _).mpr
  refine ⟨k ⊔ l,le_rfl,late _ le_rfl s,?_⟩
  intro i e u t
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hb i e s) n) v

end GeoVolumeTwo.MotFilteredLimits.Tails

namespace GeoVolumeTwo.MotFilteredLimits.Tails
open GeoVolumeTwo.Mot SSet Support MotMappingCore.LongHom
open MotMappingExistence.Crossing Limit.Decoration
variable {I : Type u} [SemilatticeSup I] [Nonempty I]
  {K : SSet.{u+1}} {A : SSet.{u}} {n m : SimplexCategory}
  {F : I → (K ⟶ Spaces.{u})} {z : At K Coend.pt n}

/-- A choice of the action on each crossing, before imposing composition. -/
abbrev Data (A : SSet.{u}) (F : K ⟶ Spaces.{u}) (z : At K Coend.pt n) :=
  ∀ a b : Mot.Index n, time z a = 0 → time z b = 1 → (Input A a b ⟶ (obj F z b).val)

def Reads (S : Limit.Sections (diagram F) Coend.pt A)
    (r : Rep (fun i => Data A (F i) z)) : Prop :=
  ∀ {a b : Mot.Index n} {m} {s : Flag n m} (h : Admissible a b s) l u x,
    Germ.mk (A := fun i => (obj (F i) z b).val.obj (op m))
      ⟨r.start,fun i e => (r.get i e a b l u).app _ (⟨⟨s,h⟩⟩,x)⟩ = S.send z h l u x

lemma chooseRows [A.Finite] (S : Limit.Sections (diagram F) Coend.pt A)
    (z : At K Coend.pt n) : ∃ r : Rep (fun i => Data A (F i) z), Reads S r := by
  let T := {p : Mot.Index n × Mot.Index n // time z p.1 = 0 ∧ time z p.2 = 1}
  let B (t : T) (i : I) := (obj (F i) z t.val.2).val
  let V (t : T) := Input A t.val.1 t.val.2
  have hv (t : T) : (V t).Finite := by
    have := finiteCube.{u} t.val.1 t.val.2
    unfold V Input
    infer_instance
  let p (t : T) : V t ⟶ reduced (B t) :=
    fullMap (encodeAt S z) t.property.1 t.property.2
  choose k a ha using fun t => realization (B t) (p t)
  have := Cardinal.fact_isRegular_aleph0.{u}
  have : IsCardinalFiltered I Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff I).mpr inferInstance
  obtain ⟨j,⟨w⟩⟩ := IsCardinalFiltered.exists_max k
    (hasCardinalLT_of_finite _ Cardinal.aleph0.{u} le_rfl)
  let r : Rep (fun i => Data A (F i) z) :=
    ⟨j,fun i e a' b l u =>
      let t : T := ⟨(a',b),l,u⟩
      a t ≫ projection (B t) (k t) i ((leOfHom (w t)).trans e)⟩
  refine ⟨r,?_⟩
  intro a' b m s h l u x
  let t : T := ⟨(a',b),l,u⟩
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (ha t) (op m))
    (show (V t).obj (op m) from (⟨⟨s,h⟩⟩,x))
  refine Eq.trans ?_ e
  exact (Germ.eq _ _).mpr ⟨j,le_rfl,leOfHom (w t),fun _ _ _ _ => rfl⟩

variable {a b c : Mot.Index n} {s t : Flag n m}

lemma joined (h : Admissible a b s) (g : Admissible b c t) :
    Admissible a c (fun k => s k ∪ t k) := by
  refine ⟨fun i j e => Set.union_subset_union (h.1 e) (g.1 e),fun i =>
    ⟨Or.inl (h.2 i).1, Or.inr (g.2 i).2.1,?_⟩⟩
  have ab : a ≤ b := ((h.2 i).2.2 (h.2 i).2.1).1
  have bc : b ≤ c := ((g.2 i).2.2 (g.2 i).2.1).1
  rintro x (v|v)
  · exact ⟨((h.2 i).2.2 v).1,((h.2 i).2.2 v).2.trans bc⟩
  · exact ⟨ab.trans ((g.2 i).2.2 v).1,((g.2 i).2.2 v).2⟩

abbrev Double (A : SSet.{u}) (a b c : Mot.Index n) :=
  cube.{u} a b ⊗ Input A b c

lemma finiteDouble [A.Finite] (a b c : Mot.Index n) : (Double A a b c).Finite := by
  have := finiteCube.{u} a b
  have := finiteCube.{u} b c
  unfold Double Input
  infer_instance

variable {G : K ⟶ Spaces.{u}}

def composite (R : Data A G z) (b : Mot.Index n) (l : time z a = 0) (u : time z c = 1) :
    Double A a b c ⟶ (obj G z c).val where
  app _ := ↾fun x => (R a c l u).app _ (⟨⟨_,joined x.1.down.property x.2.1.down.property⟩⟩,x.2.2)
  naturality := by
    intro i j f
    ext x
    exact NatTrans.naturality_apply (R a c l u) f
      (show (Input A a c).obj i from (⟨⟨_,joined x.1.down.property x.2.1.down.property⟩⟩,x.2.2))

def rightComposite (R : Data A G z) (l : time z a = 0) (q : time z b = 1)
    (c : Mot.Index n) : Double A a b c ⟶ (obj G z c).val where
  app _ := ↾fun x => along G z x.2.1.down.property ((R a b l q).app _ (x.1,x.2.2))
  naturality := by
    intro i j f
    ext x
    have e := NatTrans.naturality_apply (R a b l q) f
      (show (Input A a b).obj i from (x.1,x.2.2))
    exact (congrArg (along G z (preFlag x.2.1.down.property f.unop)) e).trans
      (row_nat _ x.2.1.down.property f.unop _ _)


def splitMap (R : Data A G z) (b : Mot.Index n) (l : time z a = 0) (u : time z c = 1) :
    Double A a b c ⟶ (obj G z c).val :=
  if h : time z b = 0 then snd _ _ ≫ R b c h u
  else rightComposite R l ((show ∀ t : Fin 2, t ≠ 0 → t = 1 by decide) _ h) c

def Compatible (R : Data A G z) : Prop :=
  ∀ (a b c : Mot.Index n) (l : time z a = 0) (u : time z c = 1),
    composite R b l u = splitMap R b l u

def decorate (R : Data A G z) (h : Compatible R) : Full A (frame G z) where
  get w l u _ x := (R _ _ l u).app _ (⟨⟨_,w⟩⟩,x)
  nat := by
    intro a b m s w l u _ _ f _ x
    exact NatTrans.naturality_apply (R a b l u) f.op
        (show (Input A a b).obj (op m) from (⟨⟨s,w⟩⟩,x))
  before := by
    intro a b c m s t r w g d e l q u _ _ x
    have v := h a b c l u
    rw [splitMap,dite_eq_left (show time z b = 0 from q)] at v
    have er := funext e
    subst r
    exact ConcreteCategory.congr_hom (NatTrans.congr_app v (op m))
      (show (Double A a b c).obj (op m) from (⟨⟨s,w⟩⟩,⟨⟨t,g⟩⟩,x))
  after := by
    intro a b c m s t r w g d e l q u _ _ x
    have v := h a b c l u
    rw [splitMap,dite_eq_right (show time z b ≠ 0 by rw [show time z b = 1 from q]; decide)] at v
    have er := funext e
    subst r
    exact ConcreteCategory.congr_hom (NatTrans.congr_app v (op m))
      (show (Double A a b c).obj (op m) from (⟨⟨s,w⟩⟩,⟨⟨t,g⟩⟩,x))

attribute [local instance] Cardinal.fact_isRegular_aleph0

local instance : IsCardinalFiltered I Cardinal.aleph0.{u} :=
  (isCardinalFiltered_aleph0_iff I).mpr inferInstance

lemma compatibleLater [A.Finite] (S : Limit.Sections (diagram F) Coend.pt A)
    (r : Rep (fun i => Data A (F i) z)) (hr : Reads S r) :
    Later fun i => ∀ e, Compatible (r.get i e) := by
  have test (a b c : Mot.Index n) (l : time z a = 0) (u : time z c = 1) :
      Later fun i => ∀ e, composite (r.get i e) b l u = splitMap (r.get i e) b l u := by
    let D (i : I) := (obj (F i) z c).val
    let p : Rep (fun i => Double A a b c ⟶ D i) :=
      ⟨r.start, fun i e => composite (r.get i e) b l u⟩
    let q : Rep (fun i => Double A a b c ⟶ D i) :=
      ⟨r.start, fun i e => splitMap (r.get i e) b l u⟩
    have eq : Germ.mk p = Germ.mk q := by
      have := finiteDouble (A := A) a b c
      apply simultaneousEquality (hasCardinalLT_of_finite _ Cardinal.aleph0.{u} le_rfl)
      intro m x
      let w := x.1.down.property
      let g := x.2.1.down.property
      refine (hr (joined w g) l u x.2.2).trans ?_
      by_cases t : time z b = 0
      · refine (S.before z w g _ (fun _ => rfl) l t u _).trans ((hr g t u x.2.2).symm.trans ?_)
        apply (Germ.eq _ _).mpr
        refine ⟨r.start,le_rfl,le_rfl,?_⟩
        intro i _ e _
        change _ = (splitMap (r.get i e) b l u).app m x
        rw [splitMap,dite_eq_left t]; rfl
      · have t' := (show ∀ t : Fin 2, t ≠ 0 → t = 1 by decide) _ t
        refine (S.after z w g _ (fun _ => rfl) l t' u _).trans ?_
        rw [← hr w l t' x.2.2]
        have act : along (diagram F) z g = Germ.map (fun i => along (F i) z g) := rfl
        rw [act,Germ.map_mk]
        apply (Germ.eq _ _).mpr
        refine ⟨r.start,le_rfl,le_rfl,?_⟩
        intro i _ e _
        change _ = (splitMap (r.get i e) b l u).app m x
        rw [splitMap,dite_eq_right t]; rfl
    exact (Rep.get_eq eq).imp (fun _ H e => H e e)
  have w : Later fun i => ∀ a b c l u e,
      composite (r.get i e) (a := a) (c := c) b l u = splitMap (r.get i e) b l u := by
    apply finiteTogether Cardinal.aleph0.{u}
    intro a
    apply finiteTogether Cardinal.aleph0.{u}
    intro b
    apply finiteTogether Cardinal.aleph0.{u}
    intro c
    apply proofTogether Cardinal.aleph0.{u}
    intro l
    apply proofTogether Cardinal.aleph0.{u}
    exact test a b c l
  exact w.imp (fun i hi e a b c l u => hi a b c l u e)


abbrev Decor (A : SSet.{u}) (F : I → (K ⟶ Spaces.{u})) (z : At K Coend.pt n) :=
  Rep (fun i => Full A (frame (F i) z))

def rowValue (R : Decor A F z) {s : Flag n m} (h : Admissible a b s)
    (l : time z a = 0) (u : time z b = 1) (x : A.obj (op m)) :
    Germ (fun i => (obj (F i) z b).val.obj (op m)) :=
  Germ.mk ⟨R.start,fun i e => (R.get i e).get h l u trivial x⟩

def Matches (S : Limit.Sections (diagram F) Coend.pt A) (R : Decor A F z) : Prop :=
  ∀ {a b : Mot.Index n} {m} {s : Flag n m} (h : Admissible a b s) l u x,
    rowValue R h l u x = S.send z h l u x

theorem decoration [A.Finite] (S : Limit.Sections (diagram F) Coend.pt A)
    (z : At K Coend.pt n) : ∃ R : Decor A F z, Matches S R := by
  obtain ⟨r,hr⟩ := chooseRows S z
  obtain ⟨k,hk⟩ := compatibleLater S r hr
  let R : Decor A F z := ⟨k ⊔ r.start,fun i e =>
    decorate (r.get i (le_sup_right.trans e)) (hk i (homOfLE (le_sup_left.trans e)) _)⟩
  refine ⟨R,?_⟩
  intro a b m s w l u x
  refine Eq.trans ?_ (hr w l u x)
  exact (Germ.eq _ _).mpr ⟨k ⊔ r.start,le_rfl,le_sup_right,fun _ _ _ _ => rfl⟩

lemma uniqueDecor [A.Finite] (S : Limit.Sections (diagram F) Coend.pt A)
    {R T : Decor A F z} (h : Matches S R) (g : Matches S T) : Germ.mk R = Germ.mk T := by
  have pair (a b : Mot.Index n) (l : time z a = 0) (u : time z b = 1) :
      Later fun i => ∀ e d, fullMap (R.get i e) l u = fullMap (T.get i d) l u := by
    let B (i : I) := (obj (F i) z b).val
    let p (V : Decor A F z) : Rep (fun i => Input A a b ⟶ B i) :=
      ⟨V.start,fun i e => fullMap (V.get i e) l u⟩
    have eq : Germ.mk (p R) = Germ.mk (p T) := by
      have := finiteCube.{u} a b
      apply simultaneousEquality (hasCardinalLT_of_finite _ Cardinal.aleph0.{u} le_rfl)
      intro m x
      exact (h x.1.down.property l u x.2).trans (g x.1.down.property l u x.2).symm
    exact Rep.get_eq eq
  have allP : Later fun i => ∀ (a b : Mot.Index n) (l : time z a = 0) (u : time z b = 1) e d, fullMap (R.get i e) (a := a) (b := b) l u =
      fullMap (T.get i d) l u := by
    apply finiteTogether Cardinal.aleph0.{u}
    intro a
    apply finiteTogether Cardinal.aleph0.{u}
    intro b
    apply proofTogether Cardinal.aleph0.{u}
    intro l
    apply proofTogether Cardinal.aleph0.{u}
    exact pair a b l
  obtain ⟨k,hk⟩ := allP
  refine (Germ.eq _ _).mpr ⟨k ⊔ (R.start ⊔ T.start),le_sup_left.trans le_sup_right,
    le_sup_right.trans le_sup_right,?_⟩
  intro i e l u
  apply Limit.Decoration.Rows.ext
  intro a b m s w q v _
  funext x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (hk i (homOfLE (le_sup_left.trans e)) a b q v l u) (op m))
      (show (Input A a b).obj (op m) from (⟨⟨s,w⟩⟩,x))

omit [Nonempty I] in
lemma germHeq {X Y : I → Type u} (e : ∀ i, X i = Y i) {k : I}
    (p : ∀ i, k ≤ i → X i) (q : ∀ i, k ≤ i → Y i) (h : ∀ i l, HEq (p i l) (q i l)) :
    HEq (Germ.mk (A := X) ⟨k,p⟩) (Germ.mk (A := Y) ⟨k,q⟩) := by
  have := funext e
  subst Y
  exact heq_of_eq ((Germ.eq _ _).mpr ⟨k,le_rfl,le_rfl,fun i l _ _ => eq_of_heq (h i l)⟩)

lemma appHeq {B D E : Type u} (e : D = E) {f : B → D} {g : B → E}
    (h : HEq f g) (x : B) : HEq (f x) (g x) := by
  subst E
  cases h
  rfl

def packed (R : Decor A F z) : Germ (fun _ : I => Limit.Decoration.Piece A n) :=
  Germ.mk ⟨R.start,fun i e => ⟨_,R.get i e⟩⟩

omit [Nonempty I] in
lemma packed_eq {R T : Decor A F z} (h : Germ.mk R = Germ.mk T) : packed R = packed T := by
  obtain ⟨k,l,u,e⟩ := (Germ.eq _ _).mp h
  exact (Germ.eq _ _).mpr ⟨k,l,u,fun i w p q => congrArg (Sigma.mk (frame (F i) z)) (e i w p q)⟩

lemma restriction {t : SimplexCategory} (f : t ⟶ n) (R : Decor A F z)
    (S : Limit.Sections (diagram F) Coend.pt A) (h : Matches S R) :
    ∃ T : Decor A F (pull z f), Matches S T ∧
      packed T = Germ.map (fun _ => (total A).map f.op) (packed R) := by
  have eq (i : I) : face (frame (F i) z) f = frame (F i) (pull z f) :=
    by
      have v := NatTrans.naturality_apply (F i) f.op z.1
      exact Prod.ext v.symm rfl
  choose d hd using fun i e =>
    place (res ⟨_,R.get i e⟩ f) (eq i)
  let T : Decor A F (pull z f) := ⟨R.start,d⟩
  refine ⟨T,?_,(Germ.eq _ _).mpr ⟨R.start,le_rfl,le_rfl,fun i _ u _ => hd i u⟩⟩
  intro a b m s w l u x
  have E (i : I) := congrArg (fun V : Space.{u} => V.val.obj (op m)) (obj_pull (F i) z f b)
  have v := appHeq (congrArg (fun V : Space.{u} => V.val.obj (op m))
    (obj_pull (diagram F) z f b)) (S.reindex z f w l u) x
  apply eq_of_heq
  refine HEq.trans ?_ v.symm
  refine HEq.trans ?_ (heq_of_eq (h (admissible_image f w) l u x))
  exact germHeq E (k := R.start)
    (fun i e => (T.get i e).get w l u trivial x)
    (fun i e => (R.get i e).get (admissible_image f w) l u trivial x)
    (fun i e => appHeq (E i) (piece_get (hd i e) w w rfl rfl rfl l u l u) x)


variable {κ : Cardinal.{u}} [reg : Fact κ.IsRegular] [IsCardinalFiltered I κ]

lemma cellSmall (h : HasCardinalLT K.N κ) :
    HasCardinalLT (Cell K Coend.pt).N κ := by
  let V (s : K.N) := Cell Δ[s.dim] Coend.pt.{u}
  let g (s : K.N) : V s ⟶ Cell K Coend.pt := SSet.yonedaEquiv.symm s.simplex ▷ _
  let U (s : K.N) := Subcomplex.range (g s)
  have finite (s : K.N) : (V s).Finite := SSet.finite_of_mono
    ((Δ[s.dim] : SSet.{u+1}) ◁ (ρ_ (Δ[1] : SSet.{u+1})).hom)
  have small (s : K.N) : HasCardinalLT (U s).toSSet.N κ :=
    hasCardinalLT_of_finite _ _ reg.out.aleph0_le
  refine (hasCardinalLT_sigma _ κ h small).of_surjective
    (fun x => N.mk ((U x.1).ι.app _ x.2.simplex)
      (by simpa only [nonDegenerate_iff_of_mono] using x.2.nonDegenerate)) ?_
  intro x
  obtain ⟨n,⟨⟨y,t⟩,hy⟩,rfl⟩ := x.mk_surjective
  obtain ⟨m,f,_,w,rfl⟩ := K.exists_nonDegenerate y
  let s := N.mk w.val w.property
  have mem : (K.map f.op w.val,t) ∈ (U s).obj (op ⦋n⦌) :=
    ⟨(stdSimplex.objEquiv.symm f,t),rfl⟩
  exact ⟨⟨s,N.mk ⟨_,mem⟩ (by rw [Subcomplex.mem_nonDegenerate_iff]; exact hy)⟩,rfl⟩

def forget (A : SSet.{u}) : total A ⟶ Shape where
  app _ := ↾fun x => x.1
  naturality := by intros; rfl

def shapeMap (G : K ⟶ Spaces.{u}) : Cell K Coend.pt ⟶ Shape where
  app _ := ↾(frame G)
  naturality := by
    intro m l f
    ext x
    have e := NatTrans.naturality_apply G f x.1
    exact Prod.ext e rfl

lemma sectionOfTotal (G : K ⟶ Spaces.{u}) (q : Cell K Coend.pt ⟶ total A)
    (w : q ≫ forget A = shapeMap G) :
    ∃ T : Limit.Sections G Coend.pt A, Limit.Decoration.encode T = q := by
  let E : SSet.{u} := (Functor.const _).obj PEmpty
  let j : E ⟶ A := { app := fun _ => ↾fun x => nomatch x
                     naturality := by intros; ext x; exact nomatch x }
  let S : Limit.Sections G Coend.pt E :=
    { send := by intro n z a b m s h l r x; exact nomatch x
      nat := by intro n z a b m s h l r t f x; exact nomatch x
      reindex := by
        intro n z l f a b m s h i k
        have aux {U V : Type u} (e : U = V) (p : PEmpty → U) (q : PEmpty → V) : HEq p q := by
          subst V
          exact heq_of_eq (funext fun x => nomatch x)
        exact aux (congrArg (fun D : Space.{u} => D.val.obj (op m)) (obj_pull G z f b)) _ _
      before := by intro n z a b c m s t v h g d e l j r x; exact nomatch x
      after := by intro n z a b c m s t v h g d e l j r x; exact nomatch x }
  have eq : q ≫ project j = Limit.Decoration.encode S := by
    have extE {n} (a b : Limit.Decoration.Piece E n) (e : a.1 = b.1) : a = b := by
      obtain ⟨x,a⟩ := a
      obtain ⟨y,b⟩ := b
      change x = y at e
      subst y
      apply congrArg
      apply Limit.Decoration.Rows.ext
      intros
      exact funext fun x => nomatch x
    ext m x
    have v := ConcreteCategory.congr_hom (NatTrans.congr_app w m) x
    exact extE _ _ v
  obtain ⟨T,_,e⟩ := Limit.Decoration.decode S j q eq
  exact ⟨T,e⟩


abbrev FamilyOfSections (F : I → (K ⟶ Spaces.{u})) (A : SSet.{u}) :=
  Rep (fun i => Limit.Sections (F i) Coend.pt A)

def atCell (R : FamilyOfSections F A) (z : At K Coend.pt n) : Decor A F z :=
  ⟨R.start,fun i e => encodeAt (R.get i e) z⟩

lemma matchesOfPacked (S : Limit.Sections (diagram F) Coend.pt A)
    {R T : Decor A F z} (e : packed R = packed T) (h : Matches S T) : Matches S R := by
  obtain ⟨k,v,w,g⟩ := (Germ.eq _ _).mp e
  intro a b m s d l u x
  refine Eq.trans ?_ (h d l u x)
  apply (Germ.eq _ _).mpr
  refine ⟨k,v,w,?_⟩
  intro i hi p q
  have eq : R.get i p = T.get i q := (Sigma.mk.inj (g i hi p q)).2 |> eq_of_heq
  exact congrArg (fun V : Full A (frame (F i) z) => V.get d l u trivial x) eq

theorem realizeSections [A.Finite] (h : HasCardinalLT K.N κ)
    (S : Limit.Sections (diagram F) Coend.pt A) :
    ∃ R : FamilyOfSections F A, ∀ {n} (z : At K Coend.pt n), Matches S (atCell R z) := by
  choose r hr using fun n (z : At K Coend.pt n) => decoration S z
  let p (m : SimplexCategoryᵒᵖ) (x : (Cell K Coend.pt).obj m) := packed (r m.unop x)
  have nat {m l : SimplexCategoryᵒᵖ} (f : m ⟶ l) (x : (Cell K Coend.pt).obj m) :
      p l ((Cell K Coend.pt).map f x) = Germ.map (fun _ : I => (total A).map f) (p m x) := by
    obtain ⟨d,hd,w⟩ := restriction f.unop (r m.unop x) S (hr _ x)
    exact (packed_eq (uniqueDecor S (hr _ (pull x f.unop)) hd)).trans w
  obtain ⟨b,hb⟩ := glueGerms (Y := fun _ : I => total A) (cellSmall h) p nat
  let u : Rep (fun _ : I => Cell K Coend.pt ⟶ Shape) :=
    ⟨b.start,fun i e => b.get i e ≫ forget A⟩
  let v : Rep (fun _ : I => Cell K Coend.pt ⟶ Shape) :=
    ⟨b.start,fun i _ => shapeMap (F i)⟩
  have eq : Germ.mk u = Germ.mk v := by
    apply simultaneousEquality (cellSmall h)
    intro m x
    have g := congrArg (Germ.map (fun _ : I => (forget A).app m)) (hb m x)
    refine g.trans ?_
    let t := (r m.unop x).start
    exact (Germ.eq _ _).mpr ⟨t ⊔ b.start,le_sup_left,le_sup_right,fun _ _ _ _ => rfl⟩
  obtain ⟨k,l,_,e⟩ := (Germ.eq _ _).mp eq
  have w : b.start ≤ k := l
  choose T hT using fun i (a : k ≤ i) =>
    sectionOfTotal (F i) (b.get i (w.trans a)) (e i a (w.trans a) (w.trans a))
  let R : FamilyOfSections F A := ⟨k,T⟩
  refine ⟨R,?_⟩
  intro n z
  suffices eqP : packed (atCell R z) = packed (r n z) from
    fun {_ _ _ _} w l u x => matchesOfPacked S eqP (hr n z) w l u x
  refine Eq.trans ?_ (hb (op n) z)
  apply (Germ.eq _ _).mpr
  refine ⟨k,le_rfl,w,?_⟩
  intro i a c d
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hT i a) (op n)) z

theorem sectionsEqual [A.Finite] (h : HasCardinalLT K.N κ)
    (S : Limit.Sections (diagram F) Coend.pt A) (R T : FamilyOfSections F A)
    (r : ∀ {n} (z : At K Coend.pt n), Matches S (atCell R z))
    (t : ∀ {n} (z : At K Coend.pt n), Matches S (atCell T z)) : Germ.mk R = Germ.mk T := by
  let p (V : FamilyOfSections F A) : Rep (fun _ : I => Cell K Coend.pt ⟶ total A) :=
    ⟨V.start,fun i e => Limit.Decoration.encode (V.get i e)⟩
  have e : Germ.mk (p R) = Germ.mk (p T) :=
    simultaneousEquality (cellSmall h) _ _ (fun m z =>
      packed_eq (uniqueDecor S (r (n := m.unop) z) (t z)))
  obtain ⟨k,a,b,d⟩ := (Germ.eq _ _).mp e
  exact (Germ.eq _ _).mpr ⟨k,a,b,fun i l x y => faithful (d i l x y)⟩
end GeoVolumeTwo.MotFilteredLimits.Tails

namespace GeoVolumeTwo.MotFilteredLimits.Tails
open GeoVolumeTwo.Mot SSet MotMappingCore.LongHom MotMappingExistence.Crossing
variable {I : Type u} [SemilatticeSup I] [Nonempty I]
  {K : SSet.{u+1}} {A : SSet.{u}} {F : I → (K ⟶ Spaces.{u})}

def collect {Y : I → SSet.{u}} (r : Rep (fun i => A ⟶ Y i)) : A ⟶ reduced Y where
  app n := ↾(represented r n)
  naturality := by
    intro n m f
    ext x
    exact (Germ.eq _ _).mpr ⟨r.start,le_rfl,le_rfl,
      fun i _ e _ => NatTrans.naturality_apply (r.get i e) f x⟩

lemma collectSurjective {Y : I → SSet.{u}} [A.Finite] (p : A ⟶ reduced Y) :
    ∃ r : Rep (fun i => A ⟶ Y i), collect r = p := by
  obtain ⟨k,a,e⟩ := realization _ p
  exact ⟨⟨k,fun i h => a ≫ projection Y k i h⟩,e⟩

abbrev limits (F : I → (K ⟶ Spaces.{u})) (s : Small.{u} K.N) (i : I) :=
  Limit.rawLimit (F i) s

variable (s : Small.{u} K.N)

def RowComparison (F : I → (K ⟶ Spaces.{u}))
    (p : reduced (limits F s) ⟶ Limit.rawLimit (diagram F) s) : Prop :=
  ∀ {n} (z : At K Coend.pt n) {a b : Mot.Index n} {m} {t : Flag n m}
    (w : Admissible a b t) l v,
    (Limit.sectionEquiv (diagram F) s _ p).send z w l v =
      Germ.map (fun i => (Limit.limitLeg (F i) s).send z w l v)

def toSections (r : Rep (fun i => A ⟶ limits F s i)) : FamilyOfSections F A :=
  ⟨r.start,fun i e => Limit.sectionEquiv (F i) s _ (r.get i e)⟩

variable {s} {p : reduced (limits F s) ⟶ Limit.rawLimit (diagram F) s}

lemma rowComparison_matches (e : RowComparison s F p)
    (r : Rep (fun i => A ⟶ limits F s i)) {n} (z : At K Coend.pt n) :
    Matches (Limit.sectionEquiv (diagram F) s _ (collect r ≫ p)) (atCell (toSections s r) z) := by
  intro a b m t w l v x
  rw [Limit.sectionEquiv_pre]
  change _ = (Limit.sectionEquiv _ _ _ p).send z w l v ((collect r).app _ x)
  rw [e z w l v]
  rfl

variable {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]

theorem rowComparison_bijective [A.Finite] (h : HasCardinalLT K.N κ)
    (e : RowComparison s F p) :
    Function.Bijective (fun t : A ⟶ reduced (limits F s) => t ≫ p) := by
  constructor
  · intro x y eq
    obtain ⟨r,rfl⟩ := collectSurjective x
    obtain ⟨t,rfl⟩ := collectSurjective y
    change collect r ≫ p = collect t ≫ p at eq
    have u := sectionsEqual h (Limit.sectionEquiv (diagram F) s _ (collect t ≫ p))
      (toSections s r) (toSections s t)
      (by intro n z; rw [← eq]; exact rowComparison_matches e r z)
      (by intro n z; exact rowComparison_matches e t z)
    obtain ⟨k,a,b,g⟩ := (Germ.eq _ _).mp u
    ext n x
    refine (Germ.eq _ _).mpr ⟨k,a,b,?_⟩
    intro i hi l v
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Limit.sectionEquiv (F i) s A).injective (g i hi l v)) n) x
  · intro b
    obtain ⟨R,hR⟩ := realizeSections h (Limit.sectionEquiv (diagram F) s _ b)
    let r : Rep (fun i => A ⟶ limits F s i) :=
      ⟨R.start,fun i l => (Limit.sectionEquiv (F i) s _).symm (R.get i l)⟩
    have w : toSections s r = R := by
      unfold toSections r
      simp only [Equiv.apply_symm_apply]
    refine ⟨collect r,(Limit.sectionEquiv (diagram F) s A).injective ?_⟩
    apply Limit.Sections.ext
    intro n z a b' m t g l v x
    have y := rowComparison_matches e r z g l v x
    rw [w] at y
    exact y.symm.trans (hR z g l v x)

theorem rowComparison_iso (h : HasCardinalLT K.N κ) (e : RowComparison s F p) : IsIso p := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  have v := rowComparison_bijective (A := stdSimplex.obj n.unop) h e
  constructor
  · intro x y eq
    apply SSet.yonedaEquiv.symm.injective
    apply v.1
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    exact eq
  · intro y
    obtain ⟨t,ht⟩ := v.2 (SSet.yonedaEquiv.symm y)
    refine ⟨SSet.yonedaEquiv t,?_⟩
    change t ≫ p = _ at ht
    rw [← SSet.yonedaEquiv_comp,ht,Equiv.apply_symm_apply]

end GeoVolumeTwo.MotFilteredLimits.Tails

namespace GeoVolumeTwo.MotFilteredLimits.Tails
open GeoVolumeTwo.Mot SSet MotMappingCore.LongHom MotMappingExistence.Crossing
open MotMappingPointwise
variable {I : Type u} [SemilatticeSup I] [Nonempty I] {K C J : SSet.{u+1}}

omit [Nonempty I] in
lemma mapCongr {A B A' B' : I → Type u} (a : ∀ i, A i = A' i) (b : ∀ i, B i = B' i)
    (f : ∀ i, A i → B i) (g : ∀ i, A' i → B' i) (h : ∀ i, HEq (f i) (g i)) :
    HEq (Germ.map f) (Germ.map g) := by
  have ha := funext a
  have hb := funext b
  subst A' B'
  rw [show f = g from funext fun i => eq_of_heq (h i)]

def conePrism {D : K ⟶ C} (c : Vertex (cones D)) : Cell K Coend.pt ⟶ C :=
  uncurry (uncurry (SSet.const (X := Coend.pt) c.val.2))

lemma conePrism_map (D : K ⟶ C) (c : Vertex (cones D)) (P : C ⟶ Spaces.{u}) :
    conePrism ((mapCone D P).app _ c) = conePrism c ≫ P := by
  change uncurry (uncurry (SSet.const (X := Coend.pt)
    (((ihom Δ[1]).map ((ihom K).map P)).app _ c.val.2))) = _
  rw [← const_comp,uncurry_natural_right,uncurry_natural_right]
  rfl

lemma conePrism_leg {F : K ⟶ Spaces.{u}} {X : Space.{u}} (c : Vertex (cones F))
    (D : Bridge (fixed K X) F Coend.pt) (l : c.val.2 = (Limit.leg D).app _ PUnit.unit) :
    conePrism c = (encode D).val := by
  unfold conePrism
  rw [l,← const_comp,show SSet.const (X := Coend.pt) (Y := Coend.pt) PUnit.unit = 𝟙 _
    from SemiCartesianMonoidalCategory.toUnit_unique _ _, Category.id_comp,
    Limit.leg,uncurry_curry,uncurry_curry]

lemma reducedRows (F : I → (K ⟶ Spaces.{u})) (s : Small.{u} K.N)
    (p : reduced (limits F s) ⟶ Limit.rawLimit (diagram F) s)
    (h : (encode (Limit.coneEquiv (diagram F) s (space (fun i => model (F i) s)) p)).val =
      diagram (fun i => (encode (Limit.Sections.bridge (X := model (F i) s)
        (Limit.limitLeg (F i) s))).val)) : RowComparison s F p := by
  let L := Limit.coneEquiv (diagram F) s (space (fun i => model (F i) s)) p
  let R (i : I) := Limit.Sections.bridge (X := model (F i) s) (Limit.limitLeg (F i) s)
  intro n z a b m t w l v
  have H : cell L z = simplex (fun i => cell (R i) z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op n)) z
  have d : HEq (MotMappingExistence.Crossing.action L z w)
      (Germ.map fun i => MotMappingExistence.Crossing.action (R i) z w) :=
    row_congr w w H rfl rfl rfl
  apply eq_of_heq
  exact (cross L z w l v).symm.trans (d.trans
    (mapCongr
      (fun i => congrArg (fun X : Space.{u} => X.val.obj (op m))
        (lowObj (F := fixed K (model (F i) s)) (G := F i) z l))
      (fun i => congrArg (fun X : Space.{u} => X.val.obj (op m))
        (highObj (F := fixed K (model (F i) s)) (G := F i) z v))
      _ _ (fun i => cross (R i) z w l v)))

variable {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]

theorem reducedCone (h : HasCardinalLT K.N κ) (s : Small.{u} K.N)
    (D : K ⟶ C) (d : Vertex (cones D)) (P : I → (C ⟶ Spaces.{u}))
    (hs : ∀ i, standard s ((mapCone D (P i)).app _ d)) :
    IsLimit (D ≫ diagram P) ((mapCone D (diagram P)).app _ d) := by
  let F (i : I) := D ≫ P i
  let X := space (fun i => model (F i) s)
  let c := (mapCone D (diagram P)).app _ d
  have a : c.val.1 = vertex X := by
    let y (i : I) := (P i).app _ d.val.1
    have e : y = fun i => vertex (model (F i) s) := funext fun i => (hs i).1
    change simplex y = _
    rw [e]
    exact MotMappingEnriched.vertex_eq _
  obtain ⟨p,l⟩ := comparisonExists s c a
  have cmp : RowComparison s F p := by
    apply reducedRows
    change (encode (Limit.coneEquiv _ _ X p)).val = _
    rw [← conePrism_leg c _ l]
    change conePrism ((mapCone D (diagram P)).app _ d) = _
    rw [conePrism_map]
    have w (i : I) : (encode (Limit.Sections.bridge (X := model (F i) s)
        (Limit.limitLeg (F i) s))).val = conePrism d ≫ P i :=
      (conePrism_leg _ _ (hs i).2).symm.trans (conePrism_map D d (P i))
    simp_rw [w]
    rfl
  have : IsIso p := rowComparison_iso h cmp
  apply limitOfWeakComparison s c a p l
  have := X.property
  have := Limit.rawLimit_kan (D ≫ diagram P) s
  exact (MotKan.weakIso _).mpr (MotKan.anodyneIso _ (anodyneExtensions.of_isIso _))

theorem evaluationPreserves (h : HasCardinalLT K.N κ) (s : Small.{u} J.N)
    (j : I → Vertex J) (D : K ⟶ Mapping J Spaces.{u}) (d : Vertex (cones D))
    (hd : IsLimit D d) :
    IsLimit (D ≫ evaluate j) ((mapCone D (evaluate j)).app _ d) := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (Mapping J Spaces.{u}).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨c,hc,l⟩ := standardDiagram h.small s D
  apply transferLimit D (evaluate j) c d l hd
  exact reducedCone h h.small D c (fun i => Diagram.evaluate _ (j i)) (fun i => hc (j i))

theorem powerPreserves (I : Type u) [SemilatticeSup I] [Nonempty I] [IsCardinalFiltered I κ]
    (h : HasCardinalLT K.N κ) (D : K ⟶ Spaces.{u}) (d : Vertex (cones D))
    (hd : IsLimit D d) :
    IsLimit (D ≫ power I) ((mapCone D (power I)).app _ d) := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  obtain ⟨c,hc,l⟩ := standardExists D h.small
  apply transferLimit D (power I) c d l hd
  apply reducedCone h h.small D c (fun _ : I => 𝟙 Spaces)
  intro i
  refine ⟨hc.1,?_⟩
  change ((ihom Δ[1]).map ((ihom K).map (𝟙 Spaces.{u}))).app _ c.val.2 = _
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  exact hc.2.trans (congrArg (fun E : K ⟶ Spaces.{u} =>
    (Limit.leg (Limit.Sections.bridge (X := model E h.small)
      (Limit.limitLeg E h.small))).app _ PUnit.unit) (Category.comp_id D).symm)

end GeoVolumeTwo.MotFilteredLimits.Tails
namespace GeoVolumeTwo.MotFilteredLimits.Tails
open GeoVolumeTwo.Mot SSet
variable {κ : Cardinal.{u}} [reg : Fact κ.IsRegular] {J : SSet.{u+1}} [Small.{u} J.N]
open Mot.MappingCore MotMappingCore
def stagePrism (h : FilteredAt κ J) (i : Index κ J) :
    Prism (𝟙_ SSet) (region i).ι (SSet.const (tip h i)) := by
  let p := SSet.const (X := 𝟙_ SSet) (stage h i)
  refine ⟨uncurry (uncurry (p ≫ second _ _)),?_⟩
  rw [prismEnd,prismEnd]
  have t := condition p
  refine ⟨t.1.trans ?_,t.2.trans ?_⟩
  · change SSet.const (X := 𝟙_ SSet) (tip h i) ≫ fixedDiagram (region i).ι = _
    rw [const_comp]; rfl
  · change SSet.const (X := 𝟙_ SSet) (tip h i) ≫ diagonal (region i).toSSet J = _
    rw [const_comp,diagonalNamed]

def assemble {B C : SSet.{u+1}} (F : ∀ i : Index κ J, (region i).toSSet ⊗ B ⟶ C) :
    J ⊗ B ⟶ reduced (fun _ : Index κ J => C) where
  app n := ↾fun x => Germ.mk ⟨(supported κ n x.1).choose,fun i hi =>
    (F i).app n (⟨x.1,(supported κ n x.1).choose_spec i hi⟩,x.2)⟩
  naturality := by
    intro n m f
    ext x
    apply (Germ.eq _ _).mpr
    refine ⟨_ ⊔ _,le_sup_left,le_sup_right,?_⟩
    intro i hi a b
    let y : ((region i).toSSet ⊗ B).obj n := (⟨x.1,(supported κ n x.1).choose_spec i b⟩,x.2)
    exact NatTrans.naturality_apply (F i) f y

def filteredPrism (h : FilteredAt κ J) :
    Prism (𝟙_ SSet) (family (fun _ : Index κ J => 𝟙 J))
      (family (fun i : Index κ J => SSet.const (X := J) (tip h i))) := by
  refine ⟨assemble (fun i => (stagePrism h i).val),?_,?_⟩
  · ext n x
    apply (Germ.eq _ _).mpr
    refine ⟨_ ⊔ _,le_sup_left,le_sup_right,?_⟩
    intro i hi a b
    let y : ((region i).toSSet ⊗ 𝟙_ SSet).obj n := (⟨x.1,(supported κ n x.1).choose_spec i a⟩,x.2)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (stagePrism h i).property.1 n)
      y
  · ext n x
    apply (Germ.eq _ _).mpr
    refine ⟨_ ⊔ _,le_sup_left,le_sup_right,?_⟩
    intro i hi a b
    let y : ((region i).toSSet ⊗ 𝟙_ SSet).obj n := (⟨x.1,(supported κ n x.1).choose_spec i a⟩,x.2)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (stagePrism h i).property.2 n)
      y

end GeoVolumeTwo.MotFilteredLimits.Tails

namespace GeoVolumeTwo.MotFilteredLimits.Tails
open GeoVolumeTwo.Mot SSet MotMappingCore MotMappingExistence.Crossing
open MotMappingPointwise

theorem prismExists : Expected.prism.{u} := by
  intro κ reg J s h
  exact ⟨filteredPrism h⟩

def delta (I : Type u) [SemilatticeSup I] [Nonempty I] :
    Spaces.{u} ⟶ Mapping Δ[1] Spaces.{u} :=
  curry ((β_ Δ[1] Spaces).hom ≫ (Spaces ◁ (ρ_ Δ[1]).inv) ≫ (encode (diagonalBridge I)).val)

theorem deltaEndpoints (I : Type u) [SemilatticeSup I] [Nonempty I] :
    delta I ≫ evalAt _ 1 0 = 𝟙 _ ∧ delta I ≫ evalAt _ 1 1 = power I := by
  constructor
  · rw [← end_uncurry,delta,uncurry_curry]
    have e := congrArg (fun f => (ρ_ Spaces.{u}).inv ≫ f) (encode (diagonalBridge I)).property.1
    exact e
  · rw [← end_uncurry,delta,uncurry_curry]
    have e := congrArg (fun f => (ρ_ Spaces.{u}).inv ≫ f) (encode (diagonalBridge I)).property.2
    exact e

theorem deltaWitness : Expected.diagonalPath.{u} := by
  intro I sup ne
  refine ⟨encode (diagonalBridge I),?_,deltaEndpoints I⟩
  intro n z a b m s w i j
  exact cross (diagonalBridge I) z w i j

def BoundaryAfter {K : SSet.{u+1}} (T : Spaces.{u} ⟶ Spaces.{u}) (F : K ⟶ Spaces.{u})
    (c : Vertex (cones F)) : Prop :=
  let q := mapCone F T
  ∀ (a : Vertex (cones F)) (X : Space.{u}), a.val.1 = vertex X → X.val = 𝟙_ SSet →
    ∀ (n : ℕ) (b : (SSet.boundary n : SSet) ⟶ Mapping Δ[1] (cones F)),
    b ≫ evalAt _ 1 0 = SSet.const a → b ≫ evalAt _ 1 1 = SSet.const c →
    ∃ B : Δ[n] ⟶ Mapping Δ[1] (cones (F ≫ T)),
      B ≫ evalAt _ 1 0 = SSet.const (q.app _ a) ∧
      B ≫ evalAt _ 1 1 = SSet.const (q.app _ c) ∧
      (SSet.boundary n).ι ≫ B = b ≫ (ihom Δ[1]).map q

end GeoVolumeTwo.MotFilteredLimits.Tails
