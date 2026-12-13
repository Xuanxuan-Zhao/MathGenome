import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayMixedTransport
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayOperations
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Mixed
open Mot Mot.SmallCategories MotMappingCore.Pointwise MotYonedaFree Operations
open SSet SSet.HomotopyCategory

private lemma liftGood {A B : SSet.{v}} [B.Quasicategory] (p : A ⟶ B)
    (hp : Mot.Kan.Trivial p) (e : A _⦋1⦌) (he : Good (p.app _ e)) : Good e := by
  obtain ⟨t,w,k⟩ := trivialDetects p hp e he
  let a := Edge.mk' e
  obtain ⟨d,hd⟩ := splitTriangle a t w k
  have h : Good (p.app _ d.edge) := by
    let F := mapHomotopyCategory p
    have : IsIso (F.map (homMk a)) := (good_iff (a.map p)).mp he
    have eq : F.map (homMk d) = inv (F.map (homMk a)) := by
      rw [← cancel_epi (F.map (homMk a)),← F.map_comp,hd,F.map_id,IsIso.hom_inv_id]
    apply (good_iff (d.map p)).mpr
    change IsIso (F.map (homMk d))
    rw [eq]
    infer_instance
  obtain ⟨s,u,r⟩ := trivialDetects p hp d.edge h
  rw [d.src_eq] at r
  obtain ⟨b,hb⟩ := splitTriangle d s u r
  have eq : homMk a = homMk b := by
    rw [← Category.comp_id (homMk a),← hb,← Category.assoc,hd,Category.id_comp]
  exact ⟨homMk d,hd,by rw [eq,hb]⟩

/-- Extend a family that is already specified on a subcomplex, retaining
invertibility of parameter edges. The target need not itself be a presheaf category. -/
lemma liftFamily {A B T U : SSet.{v}} [B.Quasicategory] (p : A ⟶ B)
    (hp : Mot.Kan.Trivial p) (i : U ⟶ T) [Mono i]
    (a : U ⟶ (core A).toSSet) (b : T ⟶ (core B).toSSet)
    (h : a ≫ Core.induced p = i ≫ b) :
    ∃ d : T ⟶ (core A).toSSet, i ≫ d = a ∧ d ≫ Core.induced p = b := by
  have : HasLiftingProperty i p := hp i (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (a ≫ (core A).ι) i p (b ≫ (core B).ι) :=
    ⟨by rw [← Category.assoc i,← h]; rfl⟩
  have hv (m : SimplexCategoryᵒᵖ) (x : T.obj m) :
      sq.lift.app m x ∈ (core A).obj m := by
    intro j
    apply liftGood p hp
    rw [NatTrans.naturality_apply]
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right m) x
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply] at e
    rw [e]
    exact (b.app _ x).property j
  let d : T ⟶ (core A).toSSet := {
    app m := ↾fun x => ⟨sq.lift.app m x,hv m x⟩
    naturality := by
      intro m n j
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      exact NatTrans.naturality_apply sq.lift j x }
  exact ⟨d,(cancel_mono (core A).ι).mp sq.fac_left,(cancel_mono (core B).ι).mp sq.fac_right⟩

theorem extendOutputs
    (hp : Expected.presheafHypotheses.{u,v})
    (ht : Expected.trivial.{u,max (u+1) v})
    {X : SSet.{u+1}} [X.Quasicategory] (hs : Small.{u} X.N)
    (y : X ⟶ Yoneda.presheaves X) (hr : Yoneda.represents y)
    (hf : Yoneda.fullyFaithful y) (hd : Yoneda.dense.{u,u+1} y)
    (E : SymmetricMonoidal.{max (u+1) v}) (he : Presentable.{_,u} (value E.val 1))
    {T U : SSet.{max (u+1) v}} (i : U ⟶ T) [Mono i]
    {r k : ℕ} (φ : Fin r → Option (Fin k))
    (a : ∀ o, U ⟶ Core.slots.{u,_} (raised.{u,v} (Yoneda.presheaves X)) (value E.val 1) φ o)
    (b : ∀ o, T ⟶ (core (Mapping (power (raised.{u,v} (fullImage y).toSSet)
      (Core.arity φ o)) (value E.val 1))).toSSet)
    (w : ∀ o, a o ≫ onSlot.{u,_} (inclusion.{u,v} y) (value E.val 1) φ o = i ≫ b o) :
    ∃ d : ∀ o, T ⟶ Core.slots.{u,_} (raised.{u,v} (Yoneda.presheaves X)) (value E.val 1) φ o,
      (∀ o, i ≫ d o = a o) ∧
      ∀ o, d o ≫ onSlot.{u,_} (inclusion.{u,v} y) (value E.val 1) φ o = b o := by
  obtain ⟨_,_,dense,free⟩ := hp hs y hr hf hd
  obtain ⟨κ,hκ⟩ := he.1
  have : (value E.val 1).Quasicategory := hκ.1
  choose d l r using fun o => liftFamily _ (ht he.2 _ dense free (Core.arity φ o))
    i (a o) (b o) (w o)
  exact ⟨d,l,r⟩

end GeoVolumeTwo.MotDay.Mixed

namespace GeoVolumeTwo.MotDay.Invariance
open Mot Mot.SmallCategories MotMappingCore MotMappingCore.Pointwise SSet SSet.HomotopyCategory
variable {A B C : SSet.{v}}

lemma triangleGood (t : A _⦋2⦌) (h : Good (A.δ 2 t)) :
    Good (A.δ 0 t) ↔ Good (A.δ 1 t) := by
  let e := Edge.mk' (A.δ 2 t)
  let f := Edge.mk (A.δ 0 t) (δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).symm rfl
  let g := Edge.mk (A.δ 1 t) (δ_comp_δ_apply (i := 1) (j := 1) (by decide) t).symm
    (δ_comp_δ_apply (i := 0) (j := 0) (by decide) t)
  have w : homMk e ≫ homMk f = homMk g :=
    homMk_comp_homMk (Edge.CompStruct.mk t rfl rfl rfl)
  have : IsIso (homMk e) := h
  change Good f.edge ↔ Good g.edge
  rw [good_iff,good_iff,← w]
  exact (isIso_comp_left_iff _ _).symm

lemma goodEdges (t : A _⦋2⦌) (h : ∀ i : Fin 3, Good (A.δ i t)) :
    t ∈ (core A).obj _ := by
  intro a
  have w : (∃ i : Fin 3, a = SimplexCategory.δ i) ∨
      ∃ b : ⦋0⦌ ⟶ ⦋2⦌, a = SimplexCategory.σ 0 ≫ b := by
    have u := a.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    by_cases e : a.toOrderHom 0 = a.toOrderHom 1
    · refine Or.inr ⟨SimplexCategory.δ 1 ≫ a,?_⟩
      ext : 2
      funext i
      fin_cases i
      · rfl
      · exact e.symm
    left
    have k : (a.toOrderHom 0 = 0 ∧ a.toOrderHom 1 = 1) ∨
        (a.toOrderHom 0 = 0 ∧ a.toOrderHom 1 = 2) ∨
        (a.toOrderHom 0 = 1 ∧ a.toOrderHom 1 = 2) := by
      exact (show ∀ i j : Fin 3, i ≤ j → i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) by decide) _ _ u e
    rcases k with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
    · use 2; ext : 2; funext i; fin_cases i; exact l; exact r
    · use 1; ext : 2; funext i; fin_cases i; exact l; exact r
    · use 0; ext : 2; funext i; fin_cases i; exact l; exact r
  rcases w with ⟨i,rfl⟩|⟨b,rfl⟩
  · exact h i
  · rw [CategoryTheory.op_comp,A.map_comp,ConcreteCategory.comp_apply]
    exact goodConstant _ _

lemma coreGood (x : (core A).toSSet _⦋1⦌) : Good x.val := by
  have h := x.property (𝟙 _)
  rw [show (𝟙 ⦋1⦌).op = 𝟙 _ from rfl,A.map_id] at h
  exact h

lemma coreAll [A.Quasicategory] : AllGood (core A).toSSet := by
  apply all_of_split
  intro x
  obtain ⟨t,l,r⟩ := outerTwo (g := A.σ 0 (A.δ 1 x.val)) (coreGood x)
    (δ_comp_σ_succ_apply 0 _)
  have h : Good (A.δ 2 t) := l.symm ▸ coreGood x
  have k : Good (A.δ 1 t) := by rw [r]; exact goodConstant _ _
  refine ⟨⟨t,goodEdges t ?_⟩,Subtype.ext l,Subtype.ext r⟩
  intro i
  fin_cases i
  · exact (triangleGood t h).mpr k
  · exact k
  · exact h

def factor (f : A ⟶ B) (h : ∀ e : A _⦋1⦌, Good (f.app _ e)) :
    A ⟶ (core B).toSSet where
  app m := ↾fun x => ⟨f.app m x,by
    intro i
    rw [← NatTrans.naturality_apply]
    exact h _⟩
  naturality := by
    intro m n i
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact NatTrans.naturality_apply f i x

lemma coreQuasi [A.Quasicategory] : (core A).toSSet.Quasicategory := by
  constructor
  intro n i a l r
  obtain ⟨b,h⟩ := Quasicategory.hornFilling l r (a ≫ (core A).ι)
  have onHorn (e : (Δ[n+2] : SSet.{v}) _⦋1⦌) (he : e ∈ (Λ[n+2,i]).obj _) :
      Good (b.app _ e) := by
    have w := ConcreteCategory.congr_hom (NatTrans.congr_app h _) ⟨e,he⟩
    exact (show b.app _ e = (a.app _ ⟨e,he⟩).val from w.symm).symm ▸ coreGood _
  have hb (e : (Δ[n+2] : SSet.{v}) _⦋1⦌) : Good (b.app _ e) := by
    cases n with
    | succ n =>
      apply onHorn
      rw [horn_obj_eq_univ _ 1 (by omega)]
      trivial
    | zero =>
      have ei : i = 1 := by fin_cases i <;> first | rfl | contradiction
      subst i
      let t := SSet.yonedaEquiv b
      have hg (j : Fin 3) (hj : j ≠ 1) : Good (A.δ j t) := by
        rw [show A.δ j t = b.app _ (stdSimplex.objEquiv.symm (SimplexCategory.δ j)) by
          exact (SSet.yonedaEquiv_symm_app t _).symm.trans (by rw [Equiv.symm_apply_apply]; rfl)]
        exact onHorn _ ((objEquiv_symm_δ_mem_horn_iff _ _).mpr hj)
      have ht : t ∈ (core A).obj _ := goodEdges t (fun j => by
        by_cases k : j = 1
        · subst j; exact (triangleGood t (hg 2 (by decide))).mp (hg 0 (by decide))
        exact hg j k)
      have he := ht (stdSimplex.objEquiv e)
      rw [← SSet.yonedaEquiv_symm_app,Equiv.symm_apply_apply] at he
      exact he
  refine ⟨factor b hb,?_⟩
  apply (cancel_mono (core A).ι).mp
  exact h

lemma coreKan [A.Quasicategory] : (core A).toSSet.KanComplex := by
  have := coreQuasi (A := A)
  exact kanOfGood coreAll

open MonoidalClosed MotMappingCopowers

lemma edgeInCore {e : A _⦋1⦌} (h : Good e) : e ∈ (core A).obj _ := by
  have w : A.σ 0 e ∈ (core A).obj _ := by
    apply goodEdges
    intro i
    fin_cases i
    · exact (δ_comp_σ_self_apply 0 e).symm ▸ h
    · exact (δ_comp_σ_succ_apply 0 e).symm ▸ h
    · have u : A.δ 2 (A.σ 0 e) = A.σ 0 (A.δ 1 e) :=
        δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e
      change Good (A.δ 2 _)
      rw [u]; exact goodConstant _ _
  have k := (core A).map (SimplexCategory.δ 0).op w
  change A.δ 0 (A.σ 0 e) ∈ (core A).obj _ at k
  exact (show A.δ 0 (A.σ 0 e) = e from δ_comp_σ_self_apply 0 e) ▸ k

def applyMap (A B : SSet.{v}) :=
  ((core A).ι ⊗ₘ (core (Mapping A B)).ι) ≫ uncurry (𝟙 (Mapping A B))

lemma atName (f : A ⟶ B) (x : Vertex (core (Mapping A B)).toSSet) (h : x.val = Named f) :
    lift (𝟙 _) (SSet.const x) ≫ applyMap A B = (core A).ι ≫ f := by
  have t : SSet.const (X := (core A).toSSet) x ≫ (core (Mapping A B)).ι =
      toUnit _ ≫ name f := by
    rw [const_comp]
    change SSet.const x.val = _
    rw [h,constName]
  have k := uncurry_natural_left (name f) (𝟙 (Mapping A B))
  rw [Category.comp_id,name,uncurry_curry] at k
  have l : lift (𝟙 _) (SSet.const x) ≫ ((core A).ι ⊗ₘ (core (Mapping A B)).ι) =
      (core A).ι ≫ (ρ_ _).inv ≫ (A ◁ name f) := by
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · exact t
  rw [applyMap,← Category.assoc,l,Category.assoc,Category.assoc,name,← k]
  rfl

lemma coreStep [A.Quasicategory] [B.Quasicategory] {f g : A ⟶ B}
    (h : NaturallyEquivalent f g) : Step (Core.induced f) (Core.induced g) := by
  have : (Mapping A B).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨e,he⟩ := representative h.some.hom
  have good : Good e.edge := by
    rw [good_iff,he]; exact ⟨h.some.inv,h.some.hom_inv_id,h.some.inv_hom_id⟩
  let M := (core (Mapping A B)).toSSet
  let a : M _⦋1⦌ := ⟨e.edge,edgeInCore good⟩
  obtain ⟨H,l,r⟩ := MotKan.edgePath (Edge.mk' a)
  have : (core A).toSSet.KanComplex := coreKan
  have : M.KanComplex := coreKan
  have : ((core A).toSSet ⊗ M).KanComplex := productKan
  let u := factor (applyMap A B) (fun x => good_map _ (Comparison.kanGood _ x))
  let b : (core A).toSSet ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  refine ⟨lift (fst _ _) ((b ▷ _) ≫ H) ≫ u,?_,?_⟩
  · apply (cancel_mono (core B).ι).mp
    rw [← Category.assoc,comp_lift,ι₀_fst,ι₀_comp_assoc,l,comp_const]
    exact atName f (M.δ 1 a) e.src_eq
  · apply (cancel_mono (core B).ι).mp
    rw [← Category.assoc,comp_lift,ι₁_fst,ι₁_comp_assoc,r,comp_const]
    exact atName g (M.δ 0 a) e.tgt_eq

theorem coreWeak [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    (h : CategoricalEquivalence f) : WeakEquivalence (Core.induced f) := by
  obtain ⟨g,l,r⟩ := h
  have : (core A).toSSet.KanComplex := coreKan
  have : (core B).toSSet.KanComplex := coreKan
  exact isoOfInverse _ (Core.induced g) (.rel _ _ (coreStep l)) (.rel _ _ (coreStep r))

open Pointwise.Comparison
abbrev endpoint (f : A ⟶ B) := second f (src B) ≫ tgt B

lemma pathTrivial (f : A ⟶ B) (h : Mot.Kan.HomotopyTest f) :
    Mot.Kan.Trivial (endpoint f) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b w
  have l : (a ≫ second f (src B)) ≫ src B = (a ≫ first f (src B)) ≫ f := by
    rw [Category.assoc,Category.assoc,(fiberProductSquare f (src B)).w]
  obtain ⟨d,K,hd,h₀,h₁,hK⟩ := h n (a ≫ first _ _) b
    ((β_ _ _).hom ≫ uncurry (a ≫ second _ _)) ((end_uncurry _ 0).trans l)
    ((end_uncurry _ 1).trans w.w)
  let k := curry ((β_ _ _).hom ≫ K)
  have hk : ∂Δ[n].ι ≫ k = a ≫ second _ _ := by
    apply uncurry_injective
    rw [uncurry_natural_left]
    unfold k
    rw [uncurry_curry,← Category.assoc,BraidedCategory.braiding_naturality_right,
      Category.assoc,hK,← Category.assoc,SymmetricCategory.symmetry,Category.id_comp]
  have lk : k ≫ src B = d ≫ f := by
    rw [src,← end_uncurry]
    unfold k
    rw [uncurry_curry]; exact h₀
  refine ⟨⟨pairOver d k lk.symm,over_ext hd hk,?_⟩⟩
  change k ≫ tgt B = b
  rw [tgt,← end_uncurry]
  unfold k
  rw [uncurry_curry]; exact h₁

/-- Relative lift of an equivalence of quasicategories on cores, with a
chosen comparison path on the entire parameter subcomplex. -/
theorem liftComparison [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    (h : CategoricalEquivalence f) {U T : SSet.{v}} (i : U ⟶ T) [Mono i]
    (a : U ⟶ (core A).toSSet) (b : T ⟶ (core B).toSSet)
    (H : U ⟶ Arr (core B).toSSet)
    (s : H ≫ src _ = a ≫ Core.induced f) (t : H ≫ tgt _ = i ≫ b) :
    ∃ (d : T ⟶ (core A).toSSet) (K : T ⟶ Arr (core B).toSSet),
      i ≫ d = a ∧ i ≫ K = H ∧ K ≫ src _ = d ≫ Core.induced f ∧ K ≫ tgt _ = b := by
  have : (core A).toSSet.KanComplex := coreKan
  have : (core B).toSSet.KanComplex := coreKan
  let p := Core.induced f
  have hp := pathTrivial p ((MotKan.homotopyTest p).mpr (coreWeak h))
  have : HasLiftingProperty i (endpoint p) :=
    hp _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (pairOver a H s.symm) i (endpoint p) b := ⟨t⟩
  refine ⟨sq.lift ≫ first _ _,sq.lift ≫ second _ _,?_,?_,?_,sq.fac_right⟩
  · rw [← Category.assoc,sq.fac_left]; rfl
  · rw [← Category.assoc,sq.fac_left]; rfl
  · rw [Category.assoc,Category.assoc,(fiberProductSquare p _).w]

open MotYonedaFree Operations

lemma changeMap {f g : A ⟶ B} (h : NaturallyEquivalent f g)
    (hf : CategoricalEquivalence f) : CategoricalEquivalence g := by
  obtain ⟨i,l,r⟩ := hf
  have a := whisker h (𝟙 _) i
  have b := whisker h i (𝟙 _)
  simp only [Category.id_comp,Category.comp_id] at a b
  exact ⟨i,⟨a.some.symm ≪≫ l.some⟩,⟨b.some.symm ≪≫ r.some⟩⟩

lemma cancelRight {f : A ⟶ B} {g : B ⟶ C} (hg : CategoricalEquivalence g)
    (h : CategoricalEquivalence (f ≫ g)) : CategoricalEquivalence f := by
  obtain ⟨i,l,r⟩ := hg
  have t := whisker l f (𝟙 _)
  simp only [Category.comp_id] at t
  exact changeMap t (by rw [← Category.assoc]; exact catComp h ⟨g,r,l⟩)

lemma tupleCongr (n : ℕ) {f g : A ⟶ B} (h : NaturallyEquivalent f g) :
    NaturallyEquivalent (tuple f n) (tuple g n) := by
  let m : Mapping A B ⟶ Mapping (power A n) (power B n) :=
    curry (collect fun i : Fin n => (entry A n i ▷ _) ≫ uncurry (𝟙 (Mapping A B)))
  have atMap (p : A ⟶ B) : m.app _ (Named p) = Named (tuple p n) := by
    have v : name p ≫ m = name (tuple p n) := by
      apply uncurry_injective
      unfold m
      rw [uncurry_natural_left,uncurry_curry]
      conv_rhs => rw [name,uncurry_curry]
      have k := uncurry_natural_left (name p) (𝟙 (Mapping A B))
      rw [Category.comp_id,name,uncurry_curry] at k
      apply NatTrans.ext
      funext l
      apply ConcreteCategory.hom_ext
      intro x
      funext i
      exact ConcreteCategory.congr_hom (NatTrans.congr_app k.symm l)
        (((entry A n i ▷ 𝟙_ SSet).app l) x)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app v _) PUnit.unit
  unfold NaturallyEquivalent
  rw [← atMap,← atMap]
  exact transportIso m h

lemma tupleCat (n : ℕ) {f : A ⟶ B} (h : CategoricalEquivalence f) :
    CategoricalEquivalence (tuple f n) := by
  obtain ⟨g,l,r⟩ := h
  have comp {P Q : SSet.{v}} (i : P ⟶ Q) (j : Q ⟶ P) : tuple (i ≫ j) n = tuple i n ≫ tuple j n := rfl
  have ident (P : SSet.{v}) : tuple (𝟙 P) n = 𝟙 _ := rfl
  refine ⟨tuple g n,?_,?_⟩
  · simpa only [comp,ident] using tupleCongr n l
  · simpa only [comp,ident] using tupleCongr n r

lemma restrictComp (n : ℕ) (e : A ⟶ B) (y : B ⟶ C) (D : SSet.{v}) :
    restriction.{u,v} (e ≫ y) D n =
      restriction.{u,v} y D n ≫ (MonoidalClosed.pre (tuple e n)).app D := by
  unfold Operations.restriction
  rw [show tuple (e ≫ y) n = tuple e n ≫ tuple y n from rfl,pre_map,NatTrans.comp_app,
    Category.assoc]

lemma restrictCongr (n : ℕ) {f g : A ⟶ B} (h : NaturallyEquivalent f g) (D : SSet.{v}) :
    NaturallyEquivalent (restriction.{u,v} f D n) (restriction.{u,v} g D n) := by
  have k := whisker (preEquiv (tupleCongr n h) D) (operations.{u,v} B D n).ι (𝟙 _)
  simp only [Category.comp_id] at k
  exact k


open Mot.Yoneda

theorem raisedRestriction
    (hp : Expected.presheafHypotheses.{u,v})
    (ht : Expected.trivial.{u,max (u+1) v})
    {X : SSet.{u+1}} [X.Quasicategory] (hs : Small.{u} X.N)
    (y : X ⟶ presheaves X) (hr : represents y) (hf : fullyFaithful y) (hd : dense.{u,u+1} y)
    {D : SSet.{max (u+1) v}} [D.Quasicategory] (hc : HasSmallColimits.{_,u} D) (n : ℕ) :
    CategoricalEquivalence (restriction.{u,_} (raise.{u+1,v}.map y) D n) := by
  obtain ⟨_,_,hi,hi'⟩ := hp hs y hr hf hd
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  have : (presheaves X).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (fullImage y).toSSet.Quasicategory := fullQuasi _
  have q := raiseCategorical.{u+1,v} (factorEquivalence y hf)
  have p := categoricalOfTrivial _ (ht hc (inclusion.{u,v} y) hi hi' n)
  rw [← factorImage_comp y,CategoryTheory.Functor.map_comp,restrictComp]
  exact catComp p (catPre (tupleCat n q) D)

/-- Relative comparisons for each output, including nullary operations,
over a general monomorphism of parameter objects. -/
theorem compareOutputs_conditional {P D U T : SSet.{v}} [D.Quasicategory] (y : A ⟶ P)
    (h : ∀ n, CategoricalEquivalence (restriction.{u,v} y D n))
    (i : U ⟶ T) [Mono i] {m k : ℕ} (φ : Fin m → Option (Fin k))
    (a : ∀ o, U ⟶ source.{u,v} P D (Core.arity φ o))
    (b : ∀ o, T ⟶ target A D (Core.arity φ o))
    (H : ∀ o, U ⟶ Arr (target A D (Core.arity φ o)))
    (s : ∀ o, H o ≫ src _ = a o ≫ Mixed.onSlot.{u,v} y D φ o)
    (t : ∀ o, H o ≫ tgt _ = i ≫ b o) :
    ∃ (d : ∀ o, T ⟶ source.{u,v} P D (Core.arity φ o))
      (K : ∀ o, T ⟶ Arr (target A D (Core.arity φ o))),
      (∀ o, i ≫ d o = a o) ∧ (∀ o, i ≫ K o = H o) ∧
      (∀ o, K o ≫ src _ = d o ≫ Mixed.onSlot.{u,v} y D φ o) ∧
      (∀ o, K o ≫ tgt _ = b o) := by
  have q (n : ℕ) : (operations.{u,v} P D n).toSSet.Quasicategory := fullQuasi _
  choose d K l r v w using fun o => liftComparison (h (Core.arity φ o)) i (a o) (b o)
    (H o) (s o) (t o)
  exact ⟨d,K,l,r,v,w⟩

end GeoVolumeTwo.MotDay.Invariance

namespace GeoVolumeTwo.MotDay.Invariance
open Mot MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open Mot.MappingUniversal MotMappingPointwise MotMappingPointwise.Border
open MotYonedaFree MotYonedaFree.Transport MotMappingCopowers MotKan
open SSet MonoidalClosed

variable {A B C J T : SSet.{v}}

lemma constantInvertible (x : Vertex C) : Invertible x x (frozen Δ[1] x) := by
  constructor
  · intro T
    rw [src,← end_uncurry,frozenEq,comp_const]
  · intro T
    rw [tgt,← end_uncurry,frozenEq,comp_const]
  · intro T
    have h := fixedGood (SSet.const (X := T) (frozen Δ[1] x)) x
    rw [Contraction.constantArrow] at h
    exact h

lemma mapInvertible {x y : Vertex C} {a : Vertex (Arr C)} (h : Invertible x y a) (p : C ⟶ B) :
    Invertible (p.app _ x) (p.app _ y) ((act p).app _ a) := by
  constructor
  · intro T
    rw [← const_comp,src,ev,show evalAt C 1 0 = src C from rfl,h.src_eq,const_comp]
  · intro T
    rw [← const_comp,tgt,ev,show evalAt C 1 1 = tgt C from rfl,h.tgt_eq,const_comp]
  · intro T
    rw [← const_comp,act,flip_map]
    exact good_map _ (h.good _)

lemma postWeak [C.Quasicategory] (x : Vertex C) {y z : Vertex C} {v : Vertex (Arr C)}
    (hv : Invertible y z v) :
    ∃ (p : mappingSpace x y ⟶ mappingSpace x z) (s : mappingSpace x y ⟶ Tri C),
      WeakEquivalence p ∧ s ≫ edgeRestriction _ 2 = forgetEndpoints x y ∧
      s ≫ edgeRestriction _ 0 = SSet.const v ∧
      s ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints x z := by
  let a := forgetEndpoints x y
  have ht : a ≫ tgt C = SSet.const y := (MappingUniversal.mem (𝟙 (mappingSpace x y))).2
  obtain ⟨s,l,r⟩ := Comparison.compose a (SSet.const v) (ht.trans (hv.src_eq _).symm)
  let p := restrictTo (x := x) (y := z) (s ≫ edgeRestriction C 1)
    (by rw [(faceEnds s).1,l]; exact (MappingUniversal.mem (𝟙 (mappingSpace x y))).1)
    (by rw [(faceEnds s).2.1,r,hv.tgt_eq])
  refine ⟨p,s,?_,l,r,rfl⟩
  let d := p ≫ forgetEndpoints _ _
  let u := frozen Δ[1] x
  have hu := constantInvertible x
  let w : Bridge u v (𝟙 (mappingSpace x y)) p :=
    ⟨deg 0 d,s,Contraction.deg0 d x (MappingUniversal.mem p).1,
      degId _ _ _ (.inl rfl),l,r,degId _ _ _ (.inr rfl)⟩
  have := mappingKan x y
  have := mappingKan x z
  let e := forgetEndpoints x z
  have ee : e ≫ tgt C = SSet.const z := (MappingUniversal.mem (𝟙 (mappingSpace x z))).2
  obtain ⟨b,b₀,b₁,_⟩ := liftRight (Limits.initial.to (mappingSpace x z)) (SSet.const v) e
    (Limits.initial.to _) ((hv.tgt_eq _).trans ee.symm) (hv.good _) (by subsingleton) (by subsingleton)
  have es : e ≫ src C = SSet.const x := (MappingUniversal.mem (𝟙 (mappingSpace x z))).1
  let q := restrictTo (x := x) (y := y) (b ≫ edgeRestriction C 2)
    (by rw [← (faceEnds b).1,b₁,es]) (by rw [(faceEnds b).2.2,b₀,hv.src_eq])
  let t : Bridge u v q (𝟙 (mappingSpace x z)) :=
    ⟨deg 0 e,b,Contraction.deg0 e x es,degId _ _ _ (.inl rfl),rfl,b₀,
      (degId _ _ _ (.inr rfl)).trans b₁.symm⟩
  apply isoOfInverse p q
  · have b := t.pull p
    rw [Category.comp_id] at b
    exact b.compareLeft w hu hv
  · have b := w.pull q
    rw [Category.comp_id] at b
    exact b.compareRight t hu hv

lemma associate [C.Quasicategory] (a b c : T ⟶ Tri C)
    (h : a ≫ edgeRestriction C 0 = b ≫ edgeRestriction C 0)
    (k : a ≫ edgeRestriction C 2 = c ≫ edgeRestriction C 0)
    (l : b ≫ edgeRestriction C 2 = c ≫ edgeRestriction C 1) :
    ∃ d : T ⟶ Tri C, d ≫ edgeRestriction C 2 = c ≫ edgeRestriction C 2 ∧
      d ≫ edgeRestriction C 0 = a ≫ edgeRestriction C 1 ∧
      d ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 1 := by
  let M := Mapping T C
  have : InnerFibration (toUnit M) := (quasicategory_iff_of_isTerminal _
    CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  obtain ⟨z,z₀,z₁,z₃,_⟩ := lift32 (toUnit M) PUnit.unit
    ((Pointwise.flip T C 2).symm a) ((Pointwise.flip T C 2).symm b) ((Pointwise.flip T C 2).symm c)
    (by rw [face_flip,face_flip,h]) (by rw [face_flip,face_flip,k])
    (by rw [face_flip,face_flip,l]) rfl rfl rfl
  refine ⟨Pointwise.flip T C 2 (M.δ 2 z),?_,?_,?_⟩ <;>
    apply (Pointwise.flip _ _ 1).symm.injective <;>
    rw [← face_flip,Equiv.symm_apply_apply,← face_flip]
  · rw [← z₃]; exact (δ_comp_δ_apply (i := 2) (j := 2) (by decide) z).symm
  · rw [← z₀]; exact δ_comp_δ_apply (i := 0) (j := 1) (by decide) z
  · rw [← z₁]; exact δ_comp_δ_apply (i := 1) (j := 1) (by decide) z

def TestAt (f : J ⟶ C) (c : Vertex (Mot.cocones f)) (x : Vertex C) :=
  ∃ (e : mappingSpace (apex f c) x ⟶ mappingSpace (Named f) ((diagonal J C).app _ x))
    (h : mappingSpace (apex f c) x ⟶ Tri (Mapping J C)),
    WeakEquivalence e ∧ h ≫ edgeRestriction _ 2 = SSet.const c.val.2 ∧
    h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act (diagonal J C) ∧
    h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _

lemma cancelFirst [A.KanComplex] [B.KanComplex] [C.KanComplex]
    {p : A ⟶ B} {q : B ⟶ C} (h : WeakEquivalence p)
    (k : WeakEquivalence (p ≫ q)) : WeakEquivalence q := by
  obtain ⟨r,l,t⟩ := inverse _ h
  have w := isoOfInverse r p (.symm _ _ (.rel _ _ l)) (.symm _ _ (.rel _ _ t))
  apply (weakIso _).mpr
  have e := ((weakIso _).mp w).comp ((weakIso _).mp k)
  apply (moveIso (b := q) (a := r ≫ p ≫ q) ?_).mp e
  simpa only [Category.assoc,Category.id_comp] using
    MotMappingCopowers.post (.symm _ _ (.rel _ _ l)) q

lemma moveTest [C.Quasicategory] {f : J ⟶ C} {c : Vertex (Mot.cocones f)}
    {x y : Vertex C} {v : Vertex (Arr C)}
    (hv : Invertible x y v) (h : TestAt f c x) : TestAt f c y := by
  obtain ⟨a,t,ha,l,m,r⟩ := h
  obtain ⟨p,s,hp,sp,sq,sr⟩ := postWeak (apex f c) hv
  obtain ⟨q,u,hq,up,uq,ur⟩ := postWeak (Named f) (mapInvertible hv (diagonal J C))
  obtain ⟨b,z,zl,zm,zr⟩ := compositeCocone f c y
  refine ⟨b,z,?_,zl,zm,zr⟩
  obtain ⟨d,dl,dm,dr⟩ := associate (s ≫ (ihom Δ[2]).map (diagonal J C)) (a ≫ u) t
    (by rw [postFace,sq,const_comp,Category.assoc,uq,comp_const])
    (by rw [postFace,sp,m]) (by rw [Category.assoc,up,r])
  have := mappingKan (apex f c) x
  have := mappingKan (apex f c) y
  have := mappingKan (Named f) ((diagonal J C).app _ x)
  have := mappingKan (Named f) ((diagonal J C).app _ y)
  have w : WeakEquivalence (a ≫ q) :=
    (weakIso _).mpr (((weakIso _).mp ha).comp ((weakIso _).mp hq))
  apply cancelFirst hp
  apply comparisonWeak w d (p ≫ z)
  · rw [dr,Category.assoc,ur,Category.assoc]
  · rw [Category.assoc,zr,Category.assoc]
  · rw [dl,l,Category.assoc,zl,comp_const]
  · rw [dm,postFace,sr,Category.assoc,Category.assoc,zm]

def postFamily (A B J : SSet.{v}) :
    Mapping A B ⟶ Mapping (Mapping J A) (Mapping J B) :=
  curry (curry ((α_ J (Mapping J A) (Mapping A B)).inv ≫
    (uncurry (𝟙 (Mapping J A)) ▷ _) ≫ uncurry (𝟙 (Mapping A B))))

lemma postName (f : A ⟶ B) (J : SSet.{v}) :
    (postFamily A B J).app _ (Named f) = Named ((ihom J).map f) := by
  have e : name f ≫ postFamily A B J = name ((ihom J).map f) := by
    apply uncurry_injective
    rw [postFamily,uncurry_natural_left,uncurry_curry]
    conv_rhs => rw [name,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left]
    have k := uncurry_natural_left (name f) (𝟙 (Mapping A B))
    rw [Category.comp_id,name,uncurry_curry] at k
    have u := uncurry_natural_right (𝟙 (Mapping J A)) f
    rw [Category.id_comp] at u
    rw [u]
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    let z : (A ⊗ 𝟙_ SSet).obj m := ((uncurry (𝟙 (Mapping J A))).app m (x.1,x.2.1),x.2.2)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app k.symm m) z
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) PUnit.unit

lemma postCat {p : A ⟶ B} (hp : CategoricalEquivalence p) (J : SSet.{v}) :
    CategoricalEquivalence ((ihom J).map p) := by
  have aux {Y : SSet.{v}} {a b : Y ⟶ Y} (h : NaturallyEquivalent a b) :
      NaturallyEquivalent ((ihom J).map a) ((ihom J).map b) := by
    unfold NaturallyEquivalent
    rw [← postName,← postName]
    exact transportIso (postFamily Y Y J) h
  obtain ⟨q,l,r⟩ := hp
  refine ⟨(ihom J).map q,?_,?_⟩
  · simpa only [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using aux l
  · simpa only [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using aux r

open MotMappingExistence

lemma imageTest [A.Quasicategory] [B.Quasicategory] {p : A ⟶ B}
    (hp : CategoricalEquivalence p) (f : J ⟶ A) (c : Vertex (Mot.cocones f))
    (hc : IsColimit f c) (x : Vertex A) :
    TestAt (f ≫ p) ((mapCocone f p).app _ c) (p.app _ x) := by
  let d := (mapCocone f p).app _ c
  let q := (ihom J).map p
  have e : (diagonal J B).app _ (p.app _ x) = q.app _ ((diagonal J A).app _ x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (diagNat J p) _) x
  have cb := compositeCocone (f ≫ p) d (p.app _ x)
  rw [show apex (f ≫ p) d = p.app _ (apex f c) from rfl] at cb
  obtain ⟨b,s,l,m,r⟩ := cb
  refine ⟨b,s,?_,l,m,r⟩
  obtain ⟨a,t,ha,tl,tm,tr⟩ := (isColimit_iff _ _).mp hc x
  have := mappingKan (apex f c) x
  have := mappingKan (apex (f ≫ p) d) (p.app _ x)
  have := mappingKan (Named f) ((diagonal J A).app _ x)
  have := mappingKan (Named (f ≫ p)) ((diagonal J B).app _ (p.app _ x))
  have := mappingKan (q.app _ (Named f)) (q.app _ ((diagonal J A).app _ x))
  have w : WeakEquivalence (a ≫ onMaps q (Named f) ((diagonal J A).app _ x)) :=
    (weakIso _).mpr (((weakIso _).mp ha).comp ((weakIso _).mp (faithful (postCat hp J) _ _)))
  let i := onMaps p (apex f c) x
  have hi : WeakEquivalence i := faithful hp _ _
  have := mappingKan (p.app _ (apex f c)) (p.app _ x)
  apply cancelFirst hi
  have w' : ∃ a' : mappingSpace (apex f c) x ⟶
      mappingSpace (Named (f ≫ p)) ((diagonal J B).app _ (p.app _ x)),
      WeakEquivalence a' ∧
      (t ≫ (ihom Δ[2]).map q) ≫ edgeRestriction _ 1 = a' ≫ forgetEndpoints _ _ := by
    rw [e,← namedPost]
    refine ⟨_,w,?_⟩
    rw [postFace,tr,Category.assoc,Category.assoc,onMaps_eq]
  obtain ⟨a',wa,ta⟩ := w'
  apply comparisonWeak wa _ (i ≫ s) ta
  · rw [Category.assoc,r,Category.assoc]
  · rw [postFace,tl,const_comp,Category.assoc,l,comp_const]; rfl
  · rw [postFace,tm,Category.assoc i s,m,← Category.assoc i]
    unfold i q
    rw [onMaps_eq,Category.assoc,Category.assoc,act,act,act,act,
      ← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,diagNat]

theorem preservesEquivalence [A.Quasicategory] [B.Quasicategory] {p : A ⟶ B}
    (hp : CategoricalEquivalence p) : Relations.Preserves.{v,u} p := by
  intro J _ f c hc
  apply (imageCocone_iff _ _ _).mpr
  apply (isColimit_iff _ _).mpr
  intro y
  obtain ⟨r,l,k⟩ := hp
  obtain ⟨H,_,_,h⟩ := homotopy k
  exact moveTest (h y) (imageTest ⟨r,l,k⟩ f c hc (r.app _ y))

end GeoVolumeTwo.MotDay.Invariance

namespace GeoVolumeTwo.MotDay.Invariance
open Mot MotYonedaFree MotYonedaFree.Contraction MotYonedaFree.Transport
open MotMappingCore MotMappingCore.Pointwise SSet SSet.HomotopyCategory MonoidalClosed
open Opposite
variable {A B J D : SSet.{v}}

lemma fullPower {i : A ⟶ B} (h : FullOnVertices i) (J : SSet.{v}) :
    FullOnVertices ((ihom J).map i) := by
  intro T p hp
  have hv (x : Vertex (J ⊗ T)) : (uncurry p).app _ x ∈ Set.range (i.app _) := by
    obtain ⟨a,ha⟩ := hp x.2
    have e : (J ◁ SSet.const (X := 𝟙_ SSet) x.2) ≫ uncurry p =
        uncurry (SSet.const a) ≫ i := by
      rw [← uncurry_natural_left,← uncurry_natural_right,const_comp,const_comp,ha]
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌))
      (show Vertex (J ⊗ 𝟙_ SSet) from (x.1,PUnit.unit))
    have u : (J ◁ SSet.const (X := 𝟙_ SSet) x.2).app _ (x.1,PUnit.unit) = x :=
      Prod.ext rfl (MappingUniversal.constVertex (A := 𝟙_ SSet) x.2 PUnit.unit)
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,u] at k
    exact ⟨_,k.symm⟩
  obtain ⟨q,hq⟩ := h _ _ hv
  exact ⟨curry q,by rw [← curry_natural_right,hq,curry_uncurry]⟩

lemma liftSimplex {i : A ⟶ B} (h : FullOnVertices i) {n : ℕ} (a : B _⦋n⦌)
    (ha : ∀ t : ⦋0⦌ ⟶ ⦋n⦌, B.map t.op a ∈ Set.range (i.app _)) :
    ∃ x : A _⦋n⦌, i.app _ x = a := by
  obtain ⟨q,hq⟩ := h _ (SSet.yonedaEquiv.symm a) (fun x => by
    rw [SSet.yonedaEquiv_symm_app]; exact ha _)
  exact ⟨SSet.yonedaEquiv q,by rw [← SSet.yonedaEquiv_comp,hq,Equiv.apply_symm_apply]⟩

lemma monoInj (i : A ⟶ B) [Mono i] (m : SimplexCategoryᵒᵖ) :
    Function.Injective (i.app m) :=
  (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp inferInstance _)

lemma liftEdge {i : A ⟶ B} [Mono i] (h : FullOnVertices i) {x y : Vertex A}
    (e : Edge (i.app _ x) (i.app _ y)) : ∃ d : Edge x y, d.map i = e := by
  obtain ⟨a,ha⟩ := liftSimplex h e.edge (by
    intro t
    have w : t = SimplexCategory.δ 1 ∨ t = SimplexCategory.δ 0 := by
      rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) (t.toOrderHom 0) with l|l
      · left; ext : 2; funext j; fin_cases j; exact l
      · right; ext : 2; funext j; fin_cases j; exact l
    rcases w with rfl|rfl
    · exact ⟨x,e.src_eq.symm⟩
    · exact ⟨y,e.tgt_eq.symm⟩)
  have s : A.δ 1 a = x := monoInj i _ (by rw [δ_naturality_apply,ha,e.src_eq])
  have t : A.δ 0 a = y := monoInj i _ (by rw [δ_naturality_apply,ha,e.tgt_eq])
  exact ⟨Edge.mk a s t,Edge.ext ha⟩

lemma liftRelation {i : A ⟶ B} [Mono i] [B.Quasicategory] (h : FullOnVertices i)
    {x y : Vertex A} (e : Edge x y) (d : Edge y x)
    (hcomp : homMk (e.map i) ≫ homMk (d.map i) = 𝟙 _) : homMk e ≫ homMk d = 𝟙 _ := by
  obtain ⟨b⟩ := Pointwise.triangle (e.map i) (d.map i) (.id _) (by rw [homMk_id,hcomp])
  obtain ⟨a,ha⟩ := liftSimplex h b.simplex (by
    intro t
    have w : ∃ (k : Fin 2) (j : Fin 3), j ≠ 1 ∧ t = SimplexCategory.δ k ≫ SimplexCategory.δ j := by
      rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) (t.toOrderHom 0) with l|l|l
      · refine ⟨1,2,by decide,?_⟩; ext : 2; funext j; fin_cases j; exact l
      · refine ⟨0,2,by decide,?_⟩; ext : 2; funext j; fin_cases j; exact l
      · refine ⟨0,0,by decide,?_⟩; ext : 2; funext j; fin_cases j; exact l
    obtain ⟨k,j,hj,rfl⟩ := w
    rw [op_comp,B.map_comp,ConcreteCategory.comp_apply]
    change B.δ k (B.δ j b.simplex) ∈ _
    rcases (show ∀ j : Fin 3, j ≠ 1 → j = 0 ∨ j = 2 by decide) _ hj with rfl|rfl
    · rw [b.d₀]; exact ⟨A.δ k d.edge,δ_naturality_apply _ _ _⟩
    · rw [b.d₂]; exact ⟨A.δ k e.edge,δ_naturality_apply _ _ _⟩)
  rw [← homMk_id]
  apply homMk_comp_homMk
  refine Edge.CompStruct.mk a ?_ ?_ ?_ <;> apply monoInj i _ <;> rw [δ_naturality_apply,ha]
  · exact b.d₂
  · exact b.d₀
  · rw [b.d₁]; exact (σ_naturality_apply _ _ _).symm

lemma reflectIso {i : A ⟶ B} [Mono i] [B.Quasicategory] (h : FullOnVertices i)
    {x y : Vertex A} (e : Nonempty (SSet.HomotopyCategory.mk (i.app _ x) ≅
      SSet.HomotopyCategory.mk (i.app _ y))) :
    Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) := by
  obtain ⟨z⟩ := e
  obtain ⟨a,ha⟩ := representative z.hom
  obtain ⟨b,hb⟩ := representative z.inv
  obtain ⟨f,hf⟩ := liftEdge h (x := x) (y := y) a
  obtain ⟨g,hg⟩ := liftEdge h (x := y) (y := x) b
  exact ⟨⟨homMk f,homMk g,liftRelation h f g (by erw [hf,hg,ha,hb,z.hom_inv_id]),
    liftRelation h g f (by erw [hg,hf,hb,ha,z.inv_hom_id])⟩⟩

lemma reflectNatural {i : A ⟶ B} [Mono i] [B.Quasicategory] (h : FullOnVertices i)
    {f g : J ⟶ A} (he : NaturallyEquivalent (f ≫ i) (g ≫ i)) : NaturallyEquivalent f g := by
  have : Mono ((ihom J).map i) := by
    constructor
    intro T a b h
    apply uncurry_injective
    apply (cancel_mono i).mp
    rw [← uncurry_natural_right,← uncurry_natural_right,h]
  apply reflectIso (fullPower h J)
  rw [namedPost,namedPost]; exact he

lemma fullSub (P : Vertex B → Prop) : FullOnVertices (fullPart B P).ι := by
  intro T a h
  have k (x : Vertex T) : P (a.app _ x) := by
    obtain ⟨z,e⟩ := h x
    rw [← e]; exact onPart z
  exact ⟨intoPart a k,rfl⟩

open Mot.Yoneda

lemma preserveComposite {p : A ⟶ B} {q : B ⟶ D}
    (hp : Relations.Preserves.{v,u} p) (hq : Relations.Preserves.{v,u} q) :
    Relations.Preserves.{v,u} (p ≫ q) := by
  intro J h f c hc
  obtain ⟨d,⟨l,r⟩,hd⟩ := hp J h f c hc
  obtain ⟨z,⟨s,t⟩,hz⟩ := hq J h (f ≫ p) d hd
  refine ⟨z,⟨?_,?_⟩,hz⟩
  · rw [s,l]; rfl
  · rw [t,r,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]; rfl

def pullLeft (D : SSet.{v}) (p : A ⟶ B) (hp : Relations.Preserves.{v,u} p) :
    left.{u,v} B D ⟶ left.{u,v} A D :=
  intoPart (P := preserves.{u,v}) (restrict.{u,v} p D) (by
    intro x
    have h : Relations.Preserves.{v,u} (unname x.val) := onPart (P := preserves.{u,v}) x
    change Relations.Preserves.{v,u} (unname (((MonoidalClosed.pre p).app D).app _ x.val))
    rw [← namedUnname x.val,namedPre,unnameNamed]
    exact preserveComposite hp h)

lemma leftUnit [D.Quasicategory] {p : A ⟶ B} {q : B ⟶ A}
    (hp : Relations.Preserves.{v,u} p) (hq : Relations.Preserves.{v,u} q)
    (h : NaturallyEquivalent (q ≫ p) (𝟙 B)) :
    NaturallyEquivalent (pullLeft D p hp ≫ pullLeft D q hq) (𝟙 _) := by
  let i := (colimitFunctors.{u,v} B D).ι
  have k := whisker (preEquiv h D) i (𝟙 _)
  simp only [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app,Category.comp_id] at k
  apply reflectNatural (fullSub (preserves.{u,v} (A := B) (C := D)))
  exact k

theorem leftCat [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
    {p : A ⟶ B} (hp : CategoricalEquivalence p) :
    CategoricalEquivalence (pullLeft D p (preservesEquivalence.{u,v} hp)) := by
  obtain ⟨q,l,r⟩ := hp
  have hq := preservesEquivalence.{u,v} (p := q) ⟨p,r,l⟩
  exact ⟨pullLeft D q hq,leftUnit _ _ r,leftUnit _ _ l⟩

lemma restrictAlong (e : A ⟶ B) (p : B ⟶ D) (C : SSet.{v}) :
    restrict.{u,v} (e ≫ p) C = restrict.{u,v} p C ≫ (MonoidalClosed.pre e).app C := by
  rw [restrict,restrict,pre_map,NatTrans.comp_app,Category.assoc]

lemma actualRestriction [B.Quasicategory] [D.Quasicategory] {X C : SSet.{v}}
    [C.Quasicategory] {y : X ⟶ B} {q : B ⟶ D} {e : X ⟶ A} {f : A ⟶ D}
    (he : CategoricalEquivalence e) (hq : CategoricalEquivalence q)
    (hw : NaturallyEquivalent (e ≫ f) (y ≫ q))
    (hy : CategoricalEquivalence (restrict.{u,v} y C)) :
    CategoricalEquivalence (restrict.{u,v} f C) := by
  have h := catComp (leftCat.{u,v} (D := C) hq) hy
  have h' : CategoricalEquivalence (restrict.{u,v} (y ≫ q) C) := by
    rw [restrictAlong]
    exact h
  have w := whisker (preEquiv hw C) (colimitFunctors.{u,v} D C).ι (𝟙 _)
  simp only [Category.comp_id] at w
  have k := changeMap (f := restrict.{u,v} (y ≫ q) C) (g := restrict.{u,v} (e ≫ f) C)
    ⟨w.some.symm⟩ h'
  rw [restrictAlong] at k
  exact cancelRight (catPre he C) k

theorem freeComponent_conditional
    (hp : Expected.presheafHypotheses.{u,v})
    {X : SSet.{u+1}} [X.Quasicategory] (hs : Small.{u} X.N)
    (F G : SymmetricMonoidal.{max (u+1) v})
    (e : raised.{u,v} X ⟶ value F.val 1) (he : CategoricalEquivalence e)
    (y : X ⟶ presheaves X) (hr : represents y) (hf : fullyFaithful y) (hd : dense.{u,u+1} y)
    (q : raised.{u,v} (presheaves X) ⟶ value G.val 1) (hq : CategoricalEquivalence q)
    (f : value F.val 1 ⟶ value G.val 1)
    (hw : NaturallyEquivalent (e ≫ f) (raise.{u+1,v}.map y ≫ q)) :
    free.{u,_} f := by
  intro C _ hc
  obtain ⟨hP,_,_,ht⟩ := hp hs y hr hf hd
  have : (value G.val 1).Quasicategory :=
    ((G.val.app _ (nerveEquiv.symm ⟨1⟩) : CoherentSimplex SSet.Quasicategory true ⦋0⦌).ob 0).property
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  have : (presheaves X).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (fullImage y).toSSet.Quasicategory := fullQuasi _
  have k := raiseCategorical.{u+1,v} (factorEquivalence y hf)
  apply actualRestriction he hq hw
  rw [← factorImage_comp y,CategoryTheory.Functor.map_comp,restrictAlong]
  exact catComp (categoricalOfTrivial _ (ht C hc)) (catPre k C)

end GeoVolumeTwo.MotDay.Invariance

namespace GeoVolumeTwo.MotDay.Invariance
open Mot MotYonedaFree Operations MonoidalClosed
variable {A B D T : SSet.{v}}

def applyInputs (p : A ⟶ B) (T : SSet.{v}) :
    ∀ n, inputs A T n ⟶ inputs B T n
  | 0 => 𝟙 T
  | n+1 => p ⊗ₘ applyInputs p T n

lemma separateInputs {p : A ⟶ B} (hp : Relations.Preserves.{v,u} p)
    {n : ℕ} {f : inputs B T n ⟶ D} (hf : Separate.{u,v} B T D n f) :
    Separate.{u,v} A T D n (applyInputs p T n ≫ f) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Separate] at hf ⊢
    let g := applyInputs p T n
    constructor
    · intro t
      have w : lift (𝟙 A) (SSet.const t) ≫ applyInputs p T (n+1) =
          p ≫ lift (𝟙 B) (SSet.const (g.app _ t)) := by
        rw [comp_lift,Category.comp_id,SSet.comp_const,← SSet.const_comp]
        rfl
      erw [← Category.assoc,w,Category.assoc]
      exact preserveComposite hp (hf.1 _)
    · intro a
      have w : lift (SSet.const a) (𝟙 _) ≫ applyInputs p T (n+1) =
          g ≫ lift (SSet.const (p.app _ a)) (𝟙 _) := by
        rw [comp_lift,Category.comp_id,SSet.comp_const,← SSet.const_comp]
        rfl
      erw [← Category.assoc,w,Category.assoc]
      exact ih (hf.2 _)

lemma inputCoordinates (p : A ⟶ B) (T : SSet.{v}) (n : ℕ) :
    (tuple p n ▷ T) ≫ (coordinates B T n).hom =
      (coordinates A T n).hom ≫ applyInputs p T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change unpack A T n ≫ (p ⊗ₘ ((tuple p n ▷ T) ≫ (coordinates B T n).hom)) =
      unpack A T n ≫ (p ⊗ₘ ((coordinates A T n).hom ≫ applyInputs p T n))
    rw [ih]

lemma pullAdmissible {p : A ⟶ B} (hp : Relations.Preserves.{v,u} p) (n : ℕ)
    {x : Vertex (Mapping (power B n) D)} (h : admissible.{u,v} B D n x) :
    admissible.{u,v} A D n (((MonoidalClosed.pre (tuple p n)).app D).app _ x) := by
  unfold admissible
  rw [← SSet.const_comp]
  have e : readOp n (SSet.const (X := 𝟙_ SSet) x ≫ (MonoidalClosed.pre (tuple p n)).app D) =
      applyInputs p (𝟙_ SSet) n ≫ readOp n (SSet.const x) := by
    apply (cancel_epi (coordinates A _ n).hom).mp
    rw [readOp,readOp,Iso.hom_inv_id_assoc,uncurry_pre_app,
      ← Category.assoc (coordinates A _ n).hom,← inputCoordinates,Category.assoc,Iso.hom_inv_id_assoc]
  rw [e]
  exact separateInputs hp h

def pullOperations (D : SSet.{v}) (n : ℕ) {p : A ⟶ B} (hp : Relations.Preserves.{v,u} p) :
    (operations.{u,v} B D n).toSSet ⟶ (operations.{u,v} A D n).toSSet :=
  intoPart (restriction.{u,v} p D n) (fun x => pullAdmissible hp n (onPart x))

lemma operationUnit [D.Quasicategory] (n : ℕ) {p : A ⟶ B} {q : B ⟶ A}
    (hp : Relations.Preserves.{v,u} p) (hq : Relations.Preserves.{v,u} q)
    (h : NaturallyEquivalent (q ≫ p) (𝟙 B)) :
    NaturallyEquivalent (pullOperations D n hp ≫ pullOperations D n hq) (𝟙 _) := by
  have k := restrictCongr.{u,v} n h D
  rw [restrictComp,show restriction.{u,v} (𝟙 B) D n = (operations.{u,v} B D n).ι by
    rw [Operations.restriction,show tuple (𝟙 B) n = 𝟙 _ from rfl,pre_id,NatTrans.id_app,Category.comp_id]] at k
  apply reflectNatural (fullSub (admissible.{u,v} B D n))
  exact k

theorem operationCat [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
    {p : A ⟶ B} (hp : CategoricalEquivalence p) (n : ℕ) :
    CategoricalEquivalence (pullOperations D n (preservesEquivalence.{u,v} hp)) := by
  obtain ⟨q,l,r⟩ := hp
  have hq := preservesEquivalence.{u,v} (p := q) ⟨p,r,l⟩
  exact ⟨pullOperations D n hq,operationUnit n _ _ r,operationUnit n _ _ l⟩

lemma actualOperations [B.Quasicategory] [D.Quasicategory] {X C : SSet.{v}}
    [C.Quasicategory] {y : X ⟶ B} {q : B ⟶ D} {e : X ⟶ A} {f : A ⟶ D}
    (he : CategoricalEquivalence e) (hq : CategoricalEquivalence q)
    (hw : NaturallyEquivalent (e ≫ f) (y ≫ q)) (n : ℕ)
    (hy : CategoricalEquivalence (restriction.{u,v} y C n)) :
    CategoricalEquivalence (restriction.{u,v} f C n) := by
  have h := catComp (operationCat.{u,v} (D := C) hq n) hy
  have h' : CategoricalEquivalence (restriction.{u,v} (y ≫ q) C n) := by
    rw [restrictComp]
    exact h
  have k := changeMap (f := restriction.{u,v} (y ≫ q) C n) (g := restriction.{u,v} (e ≫ f) C n)
    ⟨(restrictCongr.{u,v} n hw C).some.symm⟩ h'
  rw [restrictComp] at k
  exact cancelRight (catPre (tupleCat n he) C) k

open Mot.Yoneda

theorem multilinearComponent_conditional
    (hp : Expected.presheafHypotheses.{u,v})
    (ht : Expected.trivial.{u,max (u+1) v})
    {X : SSet.{u+1}} [X.Quasicategory] (hs : Small.{u} X.N)
    (F G : SymmetricMonoidal.{max (u+1) v})
    (e : raised.{u,v} X ⟶ value F.val 1) (he : CategoricalEquivalence e)
    (y : X ⟶ presheaves X) (hr : represents y) (hf : fullyFaithful y) (hd : dense.{u,u+1} y)
    (q : raised.{u,v} (presheaves X) ⟶ value G.val 1) (hq : CategoricalEquivalence q)
    (f : value F.val 1 ⟶ value G.val 1)
    (hw : NaturallyEquivalent (e ≫ f) (raise.{u+1,v}.map y ≫ q))
    (C : SSet.{max (u+1) v}) [C.Quasicategory] (hc : HasSmallColimits.{_,u} C) (n : ℕ) :
    CategoricalEquivalence (restriction.{u,_} f C n) := by
  obtain ⟨hP,_,_,_⟩ := hp hs y hr hf hd
  have : (value G.val 1).Quasicategory :=
    ((G.val.app _ (nerveEquiv.symm ⟨1⟩) : CoherentSimplex SSet.Quasicategory true ⦋0⦌).ob 0).property
  exact actualOperations he hq hw n (raisedRestriction hp ht hs y hr hf hd hc n)

end GeoVolumeTwo.MotDay.Invariance

namespace GeoVolumeTwo.MotDay.Substitution
open Mot Operations Core
variable {r k l : ℕ} {P B D : SSet.{v}}
  (φ : Fin r → Option (Fin k)) (ψ : Fin k → Option (Fin l))

abbrev composite (i : Fin r) := (φ i).bind ψ

abbrev index (o : Fin k) := (Fintype.equivFin (block φ o)).symm

def inner (o : Fin l) (j : Fin (arity ψ o)) := (index ψ o j).val

def position (o : Fin l) (j : Fin (arity ψ o)) (a : Fin (arity φ (inner ψ o j))) :
    Fin (arity (composite φ ψ) o) :=
  Fintype.equivFin (block (composite φ ψ) o)
    ⟨(index φ (inner ψ o j) a).val,by
      rw [composite,(index φ _ a).property]
      exact (index ψ o j).property⟩

lemma position_val (o : Fin l) (j : Fin (arity ψ o)) (a : Fin (arity φ (inner ψ o j))) :
    (index (composite φ ψ) o (position φ ψ o j a)).val = (index φ (inner ψ o j) a).val := by
  simp only [position,index,Equiv.symm_apply_apply]

lemma position_inj (o : Fin l) (j : Fin (arity ψ o)) : Function.Injective (position φ ψ o j) := by
  intro a b e
  apply (index φ _).injective
  apply Subtype.ext
  rw [← position_val,← position_val,e]

lemma position_disjoint (o : Fin l) (j m : Fin (arity ψ o)) (h : j ≠ m)
    (a : Fin (arity φ (inner ψ o j))) (b : Fin (arity φ (inner ψ o m))) :
    position φ ψ o j a ≠ position φ ψ o m b := by
  intro e
  have w := (index φ (inner ψ o j) a).property
  rw [← position_val φ ψ o j a,e,position_val,(index φ _ b).property] at w
  exact h ((index ψ o).injective (Subtype.ext (Option.some.inj w.symm)))

lemma position_cover (o : Fin l) (i : Fin (arity (composite φ ψ) o)) :
    ∃ j a, position φ ψ o j a = i := by
  let x := index (composite φ ψ) o i
  have e := x.property
  unfold composite at e
  cases w : φ x.val with
  | none => rw [w] at e; contradiction
  | some b =>
    rw [w] at e
    let j := Fintype.equivFin (block ψ o) ⟨b,e⟩
    have hj : inner ψ o j = b := by simp [inner,index,j]
    let a := Fintype.equivFin (block φ (inner ψ o j)) ⟨x.val,by rw [hj]; exact w⟩
    refine ⟨j,a,(index (composite φ ψ) o).injective (Subtype.ext ?_)⟩
    rw [position_val]
    simp only [a,index,Equiv.symm_apply_apply]
    rfl

def assemble (f : ∀ j, power P (arity φ j) ⟶ B) : power P r ⟶ power B k :=
  collect fun j => select P φ j ≫ f j

def insert (f : ∀ j, power P (arity φ j) ⟶ B) (g : ∀ o, power B (arity ψ o) ⟶ D)
    (o : Fin l) : power P (arity (composite φ ψ) o) ⟶ D :=
  collect (fun j => reindex P (position φ ψ o j) ≫ f (inner ψ o j)) ≫ g o

theorem linear (hs : Expected.linear_substitution.{u,v})
    {f : ∀ j, power P (arity φ j) ⟶ B} {g : ∀ o, power B (arity ψ o) ⟶ D}
    (hf : ∀ j, Linear.{u,v} (f j)) (hg : ∀ o, Linear.{u,v} (g o)) (o : Fin l) :
    Linear.{u,v} (insert φ ψ f g o) :=
  hs _ (position φ ψ o) (position_inj φ ψ o) (position_disjoint φ ψ o)
    (position_cover φ ψ o) (fun j => hf (inner ψ o j)) (hg o)

lemma selectPosition (o : Fin l) (j : Fin (arity ψ o)) :
    select P (composite φ ψ) o ≫ reindex P (position φ ψ o j) = select P φ (inner ψ o j) := by
  ext m x
  funext i
  exact congrArg x (position_val φ ψ o j i)

lemma compose (f : ∀ j, power P (arity φ j) ⟶ B) (g : ∀ o, power B (arity ψ o) ⟶ D) :
    assemble φ f ≫ assemble ψ g = assemble (composite φ ψ) (insert φ ψ f g) := by
  have w (o : Fin l) : assemble φ f ≫ select B ψ o =
      select P (composite φ ψ) o ≫ collect
        (fun j => reindex P (position φ ψ o j) ≫ f (inner ψ o j)) := by
    change collect (fun j => select P φ (inner ψ o j) ≫ f (inner ψ o j)) =
      collect (fun j => select P (composite φ ψ) o ≫ reindex P (position φ ψ o j) ≫ f (inner ψ o j))
    apply congrArg collect
    funext j
    rw [← Category.assoc,selectPosition]
  change collect (fun o => assemble φ f ≫ select B ψ o ≫ g o) = _
  unfold assemble insert
  apply congrArg collect
  funext o
  erw [← Category.assoc,w,Category.assoc]

end GeoVolumeTwo.MotDay.Substitution

namespace GeoVolumeTwo.MotDay.Substitution
open Mot Operations MotYonedaFree.Transport
variable {P D T : SSet.{v}} {n : ℕ}

def prepend (p : Vertex P) (n : ℕ) : power P n ⟶ power P (n+1) :=
  collect (Fin.cons (α := fun _ => power P n ⟶ P) (SSet.const p) (entry P n))

lemma prepend_first (p : Vertex P) : prepend p n ≫ entry P _ 0 = SSet.const p := rfl
lemma prepend_rest (p : Vertex P) (i : Fin n) :
    prepend p n ≫ entry P _ i.succ = entry P n i := rfl

def vary (p : Fin n → Vertex P) : P ⟶ power P (n+1) :=
  collect (Fin.cons (α := fun _ => P ⟶ P) (𝟙 P) (fun j => SSet.const (p j)))

lemma vary_first (p : Fin n → Vertex P) : vary p ≫ entry P _ 0 = 𝟙 P := rfl
lemma vary_rest (p : Fin n → Vertex P) (i : Fin n) :
    vary p ≫ entry P _ i.succ = SSet.const (p i) := rfl

lemma byEntry {a b : T ⟶ power P n} (h : ∀ i, a ≫ entry P n i = b ≫ entry P n i) : a = b := by
  ext m x
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) m) x

lemma linearStep (f : power P (n+1) ⟶ D) :
    Linear.{u,v} f ↔
      (∀ p, Relations.Preserves.{v,u} (vary p ≫ f)) ∧
      (∀ p, Linear.{u,v} (prepend p n ≫ f)) := by
  constructor
  · intro h
    constructor
    · intro p
      apply h 0 _ (vary_first p)
      intro j hj
      obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
      exact ⟨_,vary_rest p i⟩
    · intro p i a ha hb
      rw [← Category.assoc]
      apply h i.succ
      · rw [Category.assoc,prepend_rest,ha]
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact fun _ => ⟨p,by rw [Category.assoc,prepend_first,SSet.comp_const]⟩
      · intro hj
        rw [Category.assoc,prepend_rest]
        exact hb _ (fun e => hj (congrArg Fin.succ e))
  · rintro ⟨h,k⟩ i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro a ha hb
      choose p hp using fun j : Fin n => hb j.succ (Fin.succ_ne_zero _)
      have w : a = vary p := by
        apply byEntry
        intro j
        refine Fin.cases ha (fun j => hp j) j
      rw [w]; exact h p
    · intro a ha hb
      obtain ⟨p,hp⟩ := hb 0 (Fin.succ_ne_zero i).symm
      let b := collect fun j : Fin n => a ≫ entry P (n+1) j.succ
      have w : a = b ≫ prepend p n := by
        apply byEntry
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [Category.assoc,prepend_first,SSet.comp_const,hp]
        · rw [Category.assoc,prepend_rest]; rfl
      rw [w,Category.assoc]
      exact k p i b ha (fun j hj => hb j.succ (by simpa))

def flatten (P : SSet.{v}) (n : ℕ) : inputs P (𝟙_ SSet) n ≅ power P n :=
  (coordinates P _ n).symm ≪≫ ρ_ _

lemma firstSlice (t : Vertex (inputs P (𝟙_ SSet) n)) :
    lift (𝟙 P) (SSet.const t) ≫ (flatten P (n+1)).hom =
      vary (n := n) ((flatten P n).hom.app _ t) := by
  apply byEntry
  intro j
  refine Fin.cases rfl (fun j => ?_) j
  exact SSet.const_comp t ((flatten P n).hom ≫ entry P n j)

lemma lastSlice (p : Vertex P) :
    lift (SSet.const p) (𝟙 (inputs P (𝟙_ SSet) n)) ≫ (flatten P (n+1)).hom =
      (flatten P n).hom ≫ prepend p n := by
  apply byEntry
  intro j
  refine Fin.cases ?_ (fun _ => rfl) j
  rw [Category.assoc (flatten P n).hom,prepend_first,SSet.comp_const]
  rfl

lemma separateLinear (n : ℕ) (f : power P n ⟶ D) :
    Separate.{u,v} P (𝟙_ SSet) D n ((flatten P n).hom ≫ f) ↔ Linear.{u,v} f := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩
  | succ n ih =>
    rw [Separate,linearStep]
    apply and_congr
    · constructor
      · intro h p
        let t := (flatten P n).inv.app _ (p : Vertex (power P n))
        have w := h t
        have e : (flatten P n).hom.app _ t = (p : Vertex (power P n)) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (flatten P n).inv_hom_id _) p
        erw [← Category.assoc,firstSlice,e] at w
        exact w
      · intro h t
        erw [← Category.assoc,firstSlice]
        exact h _
    · apply forall_congr'
      intro p
      erw [← Category.assoc,lastSlice,Category.assoc,ih]

lemma admissibleLinear (x : Vertex (Mapping (power P n) D)) :
    admissible.{u,v} P D n x ↔ Linear.{u,v} (unname x) := by
  rw [← separateLinear,admissible,readOp,flatten,unname,Iso.trans_hom,Iso.symm_hom,
    Category.assoc,Iso.hom_inv_id_assoc]

open Mot.SmallCategories MotYonedaFree Invariance MotMappingCore MonoidalClosed
variable {r k l : ℕ} {B U : SSet.{v}}
  (φ : Fin r → Option (Fin k)) (ψ : Fin k → Option (Fin l))

/-- Simplicial parameter space for simultaneous choices of all output operations. -/
def choices (P B : SSet.{v}) : SSet.{v} where
  obj m := ∀ j : Fin k, (Core.slots.{u,v} P B φ j).obj m
  map a := ↾fun x j => (Core.slots.{u,v} P B φ j).map a (x j)
  map_id := by
    intro m
    ext x j
    exact ConcreteCategory.congr_hom ((Core.slots.{u,v} P B φ j).map_id m) (x j)
  map_comp := by
    intro m n l a b
    ext x j
    exact ConcreteCategory.congr_hom ((Core.slots.{u,v} P B φ j).map_comp a b) (x j)

def output (P B : SSet.{v}) (j : Fin k) :
    choices.{u,v} φ P B ⟶ Core.slots.{u,v} P B φ j where
  app _ := ↾fun x => x j
  naturality _ _ _ := rfl

def chooseAll (a : ∀ j, T ⟶ Core.slots.{u,v} P B φ j) :
    T ⟶ choices.{u,v} φ P B where
  app _ := ↾fun x j => (a j).app _ x
  naturality := by
    intro m n i
    ext x
    funext j
    exact NatTrans.naturality_apply (a j) i x

lemma choicesKan [B.Quasicategory] : (choices.{u,v} φ P B).KanComplex := by
  apply kanOfExtensions
  intro U T i hi a
  have h (j : Fin k) : (Core.slots.{u,v} P B φ j).KanComplex := by
    have : (operations.{u,v} P B (Core.arity φ j)).toSSet.Quasicategory := fullQuasi _
    exact coreKan
  choose b hb using fun j => extendKan i hi (a ≫ output φ P B j)
  refine ⟨chooseAll φ b,?_⟩
  ext m x
  funext j
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hb j) m) x

def unpackOp {n : ℕ} (a : T ⟶ source.{u,v} P B n) : power P n ⊗ T ⟶ B :=
  uncurry (a ≫ (core _).ι ≫ (operations.{u,v} P B n).ι)

def slice {A : SSet.{v}} (t : Vertex T) (a : A ⊗ T ⟶ B) := lift (𝟙 A) (SSet.const t) ≫ a

lemma sliceCurry {A : SSet.{v}} (t : Vertex T) (a : A ⊗ T ⟶ B) :
    unname ((curry a).app _ t) = slice t a := by
  rw [unname,← SSet.const_comp,uncurry_natural_left,uncurry_curry]
  rfl

lemma unpackLinear (a : T ⟶ source.{u,v} P B n) (t : Vertex T) :
    Linear.{u,v} (slice t (unpackOp a)) := by
  rw [← sliceCurry,unpackOp,curry_uncurry,← admissibleLinear]
  exact onPart (P := admissible.{u,v} P B n) (a.app _ t).val

def packOp [T.KanComplex] [D.Quasicategory] (a : power P n ⊗ T ⟶ D)
    (h : ∀ t : Vertex T, Linear.{u,v} (slice t a)) : T ⟶ source.{u,v} P D n := by
  let p := intoPart (P := admissible.{u,v} P D n) (curry a)
    (fun t => (admissibleLinear _).mpr (by rw [sliceCurry]; exact h t))
  exact factor p (fun e => Pointwise.good_map p (Pointwise.Comparison.kanGood _ e))

lemma unpackPack [T.KanComplex] [D.Quasicategory] (a : power P n ⊗ T ⟶ D)
    (h : ∀ t : Vertex T, Linear.{u,v} (slice t a)) :
    unpackOp (packOp a h) = a := uncurry_curry a

lemma unpackPre (a : T ⟶ source.{u,v} P B n) (i : U ⟶ T) :
    unpackOp (i ≫ a) = (power P n ◁ i) ≫ unpackOp a := by
  rw [unpackOp,unpackOp,Category.assoc,uncurry_natural_left]

def insertFamily (a : ∀ j, T ⟶ Core.slots.{u,v} P B φ j)
    (b : ∀ o, T ⟶ Core.slots.{u,v} B D ψ o) (o : Fin l) :
    power P (Core.arity (composite φ ψ) o) ⊗ T ⟶ D :=
  lift (collect fun j => (reindex P (position φ ψ o j) ▷ T) ≫
    unpackOp (a (inner ψ o j))) (snd _ _) ≫ unpackOp (b o)

lemma sliceInsert (a : ∀ j, T ⟶ Core.slots.{u,v} P B φ j)
    (b : ∀ o, T ⟶ Core.slots.{u,v} B D ψ o) (o : Fin l) (t : Vertex T) :
    slice t (insertFamily φ ψ a b o) =
      insert φ ψ (fun j => slice t (unpackOp (a j))) (fun j => slice t (unpackOp (b j))) o := by
  let e := collect fun j => reindex P (position φ ψ o j) ≫ slice t (unpackOp (a (inner ψ o j)))
  change _ = e ≫ lift (𝟙 _) (SSet.const t) ≫ unpackOp (b o)
  rw [← Category.assoc e,comp_lift,Category.comp_id,SSet.comp_const]
  unfold slice insertFamily
  rw [← Category.assoc]
  apply congrArg (· ≫ unpackOp (b o))
  apply CartesianMonoidalCategory.hom_ext
  · apply byEntry
    intro j
    have w : reindex P (position φ ψ o j) ≫ lift (𝟙 _) (SSet.const t) =
        lift (reindex P (position φ ψ o j)) (SSet.const t) := by
      rw [comp_lift,Category.comp_id,SSet.comp_const]
    exact congrArg (· ≫ unpackOp (a (inner ψ o j))) w.symm
  · rfl

lemma insertPre (a : ∀ j, T ⟶ Core.slots.{u,v} P B φ j)
    (b : ∀ o, T ⟶ Core.slots.{u,v} B D ψ o) (o : Fin l) (i : U ⟶ T) :
    (power P (Core.arity (composite φ ψ) o) ◁ i) ≫ insertFamily φ ψ a b o =
      insertFamily φ ψ (fun j => i ≫ a j) (fun j => i ≫ b j) o := by
  simp only [insertFamily,unpackPre]
  rfl

def insertSlots [B.Quasicategory] [D.Quasicategory] (hs : Expected.linear_substitution.{u,v})
    (a : ∀ j, T ⟶ Core.slots.{u,v} P B φ j)
    (b : ∀ o, T ⟶ Core.slots.{u,v} B D ψ o) (o : Fin l) :
    T ⟶ Core.slots.{u,v} P D (composite φ ψ) o := by
  have : (choices.{u,v} φ P B).KanComplex := choicesKan φ
  have : (choices.{u,v} ψ B D).KanComplex := choicesKan ψ
  have : (choices.{u,v} φ P B ⊗ choices.{u,v} ψ B D).KanComplex := productKan
  let α := fun j => fst _ (choices.{u,v} ψ B D) ≫ output.{u,v} φ P B j
  let β := fun j => snd (choices.{u,v} φ P B) _ ≫ output.{u,v} ψ B D j
  refine lift (chooseAll φ a) (chooseAll ψ b) ≫ packOp (insertFamily φ ψ α β o) ?_
  intro t
  rw [sliceInsert]
  exact linear φ ψ hs (fun j => unpackLinear (α j) t) (fun j => unpackLinear (β j) t) o

lemma unpackInsert [B.Quasicategory] [D.Quasicategory] (hs : Expected.linear_substitution.{u,v})
    (a : ∀ j, T ⟶ Core.slots.{u,v} P B φ j)
    (b : ∀ o, T ⟶ Core.slots.{u,v} B D ψ o) (o : Fin l) :
    unpackOp (insertSlots φ ψ hs a b o) = insertFamily φ ψ a b o := by
  have : (choices.{u,v} φ P B).KanComplex := choicesKan φ
  have : (choices.{u,v} ψ B D).KanComplex := choicesKan ψ
  have : (choices.{u,v} φ P B ⊗ choices.{u,v} ψ B D).KanComplex := productKan
  unfold insertSlots
  rw [unpackPre,unpackPack,insertPre]
  rfl
end GeoVolumeTwo.MotDay.Substitution
namespace GeoVolumeTwo.MotDay.Substitution
open Mot Operations Mot.SmallCategories Invariance MotMappingCore MonoidalClosed
variable {P B D T U : SSet.{v}} {n r k l : ℕ}
  (φ : Fin r → Option (Fin k)) (ψ : Fin k → Option (Fin l))

lemma combineEntry (f : Fin k → (T ⟶ (core (Mapping P B)).toSSet)) (j : Fin k) :
    uncurry (Core.combineMap f) ≫ entry B k j = uncurry (f j ≫ (core _).ι) := by
  rw [← uncurry_natural_right]
  apply congrArg uncurry
  ext m x
  apply Function.LeftInverse.injective (@Core.encode_family P B m.unop)
  change Core.family (((ihom P).map (entry B k j)).app m
    (Core.encode (collect fun i => Core.family ((f i).app m x).val))) =
    Core.family ((f j).app m x).val
  have h (a : (Mapping P (power B k)).obj m) :
      Core.family (((ihom P).map (entry B k j)).app m a) = Core.family a ≫ entry B k j := by
    rw [Core.family,← SSet.yonedaEquiv_symm_comp,uncurry_natural_right,Core.family,Category.assoc]
  rw [h,Core.family_encode]
  rfl

lemma realizeEntry (f : ∀ j, T ⟶ Core.slots.{u,v} P B φ j) (j : Fin k) :
    uncurry (Core.realizeMap φ f) ≫ entry B k j =
      (Core.select P φ j ▷ T) ≫ unpackOp (f j) := by
  rw [Core.realizeMap,Core.bundleMap,combineEntry,unpackOp,← uncurry_pre_app]
  rfl

lemma realizePre (a : ∀ j, T ⟶ Core.slots.{u,v} P B φ j) (i : U ⟶ T) :
    Core.realizeMap φ (fun j => i ≫ a j) = i ≫ Core.realizeMap φ a := rfl

lemma unpackInj :
    Function.Injective (unpackOp.{u,v} (T := T) (P := P) (B := B) (n := n)) := by
  intro a b h
  apply (cancel_mono (core _).ι).mp
  apply (cancel_mono (operations.{u,v} P B n).ι).mp
  rw [Category.assoc,Category.assoc]
  exact uncurry_injective h

lemma slotsPre [B.Quasicategory] [D.Quasicategory] (hs : Expected.linear_substitution.{u,v})
    (a : ∀ j, T ⟶ Core.slots.{u,v} P B φ j)
    (b : ∀ o, T ⟶ Core.slots.{u,v} B D ψ o) (o : Fin l) (i : U ⟶ T) :
    i ≫ insertSlots φ ψ hs a b o = insertSlots φ ψ hs (fun j => i ≫ a j) (fun j => i ≫ b j) o := by
  apply unpackInj
  rw [unpackPre,unpackInsert,insertPre,unpackInsert]

lemma realizeComposite [B.Quasicategory] [D.Quasicategory] (hs : Expected.linear_substitution.{u,v})
    (a : ∀ j, T ⟶ Core.slots.{u,v} P B φ j)
    (b : ∀ o, T ⟶ Core.slots.{u,v} B D ψ o) :
    uncurry (Core.realizeMap (composite φ ψ) (insertSlots φ ψ hs a b)) =
      lift (uncurry (Core.realizeMap φ a)) (snd _ _) ≫ uncurry (Core.realizeMap ψ b) := by
  apply byEntry
  intro o
  rw [realizeEntry,unpackInsert,insertFamily,Category.assoc,realizeEntry,
    ← Category.assoc,← Category.assoc]
  apply congrArg (· ≫ unpackOp (b o))
  apply CartesianMonoidalCategory.hom_ext
  · apply byEntry
    intro j
    change (Core.select P (composite φ ψ) o ▷ T) ≫ (reindex P (position φ ψ o j) ▷ T) ≫
      unpackOp (a (inner ψ o j)) =
      uncurry (Core.realizeMap φ a) ≫ entry B k (inner ψ o j)
    rw [← Category.assoc,← comp_whiskerRight,selectPosition,realizeEntry]
  · rfl

end GeoVolumeTwo.MotDay.Substitution

namespace GeoVolumeTwo.MotDay.Flags
open Mot Mot.SmallCategories Invariance Substitution Operations MotMappingCore
open SSet MonoidalClosed
variable {A B T : SSet.{v}} {r k : ℕ} {n m : SimplexCategory}

/-- Every realization of a family of slots factors through the core, since
the space of simultaneous choices is Kan. -/
def realize [B.Quasicategory] (φ : Fin r → Option (Fin k))
    (a : ∀ o, T ⟶ Core.slots.{u,v} A B φ o) :
    T ⟶ (core (Mapping (power A r) (power B k))).toSSet := by
  have : (choices.{u,v} φ A B).KanComplex := choicesKan φ
  let t := Core.realizeMap φ (output.{u,v} φ A B)
  exact chooseAll φ a ≫ factor t
    (fun e => Pointwise.good_map _ (Pointwise.Comparison.kanGood _ e))

lemma realize_eq [B.Quasicategory] (φ : Fin r → Option (Fin k))
    (a : ∀ o, T ⟶ Core.slots.{u,v} A B φ o) :
    realize φ a ≫ (core _).ι = Core.realizeMap φ a := rfl

lemma familyGood (x : (core (Mapping A B)).toSSet.obj (Opposite.op m)) :
    CoreFamily (Core.family x.val) := by
  intro e a
  have h := Pointwise.good_map (MappingCore.evaluate B a) (x.property e)
  have w := Pointwise.Prism.evaluate_un ((Mapping A B).map e.op x.val) a
  rw [Pointwise.Prism.un,← yonedaEquiv_symm_naturality_left,uncurry_natural_left] at w
  have z := congrArg SSet.yonedaEquiv w
  rw [Equiv.apply_symm_apply] at z
  rw [z] at h
  change Pointwise.Good ((uncurry (SSet.yonedaEquiv.symm x.val)).app _
    (A.map (⦋1⦌.const ⦋0⦌ 0).op a, stdSimplex.objEquiv.symm ((𝟙 ⦋1⦌) ≫ e))) at h
  rw [Category.id_comp,show ⦋1⦌.const ⦋0⦌ 0 = SimplexCategory.σ 0 by decide] at h
  exact h

variable {ob : Index n → InfinityCategory.{v}}

lemma coincide {i j : Index n}
    {f : Core.flags i j ⟶ (core (Mapping A B)).toSSet}
    {a : (Core.fixedFlags i j).toSSet ⟶ (core (Mapping A B)).toSSet}
    (e : (Core.fixedFlags i j).ι ≫ f = a)
    {s : Flag n m} (h : Admissible i j s) (w : Core.Fixed i j s) :
    Core.action f h = Core.fixedAction a h w := by subst a; rfl

def assemble (p : Core.Partial ob)
    (f : ∀ i j, Core.flags i j ⟶ (core (Mapping (ob i).val (ob j).val)).toSSet)
    (e : ∀ i j, (Core.fixedFlags i j).ι ≫ f i j = p.f i j) :
    CoherentSimplex SSet.Quasicategory true n where
  ob := ob
  act i j _ _ h := Core.action (f i j) h
  inv i j _ _ h _ := familyGood _
  natural i j m s h l a g := by
    let x : (Core.flags.{v} i j).obj (Opposite.op m) :=
      ULift.up (⟨s,h⟩ : {z : Flag n m // Admissible i j z})
    change Core.family ((f i j).app _ ((Core.flags i j).map a.op x)).val = _
    rw [NatTrans.naturality_apply]
    exact Core.family_natural ((f i j).app _ x).val a
  unit i _ s h _ x := by
    rw [coincide (e i i) h (Or.inl rfl)]
    exact p.unit _ _ _ _ _
  comp i j k m s t r h g d w x := by
    have a : i ≤ j := ((h.2 0).2.2 (h.2 0).1).2
    have b : j ≤ k := ((g.2 0).2.2 (g.2 0).1).2
    rcases a.eq_or_lt with a|a
    · subst j
      have eq : r = t := funext fun z => (w z).trans (Set.union_eq_self_of_subset_left
        ((h.2 z).2.2.trans (by simpa using (g.2 z).1)))
      subst r
      rw [coincide (e i i) h (Or.inl rfl),p.unit]
    rcases b.eq_or_lt with b|b
    · subst k
      have eq : r = s := funext fun z => (w z).trans (Set.union_eq_self_of_subset_right
        ((g.2 z).2.2.trans (by simpa using (h.2 z).2.1)))
      subst r
      rw [coincide (e j j) g (Or.inl rfl),p.unit]
    rw [coincide (e i j) h (Or.inr (Or.inr (Or.inl ⟨k,b⟩))),
      coincide (e j k) g (Or.inr (Or.inl ⟨i,a⟩)),
      coincide (e i k) d (Or.inr (Or.inr (Or.inr
        ⟨j,a,b,Or.inr fun z => by rw [w]; exact Or.inl (h.2 z).2.1⟩)))]
    exact p.comp _ _ _ a b _ _ _ _ h g d w x

lemma fullFlags {i j : Index n} (h : i ≠ 0 ∨ j ≠ Fin.last n.len) :
    ∃ s : Core.flags.{v} i j ⟶ (Core.fixedFlags i j).toSSet,
      (Core.fixedFlags i j).ι ≫ s = 𝟙 _ := by
  have k {m : SimplexCategory} (t : Flag n m) : Core.Fixed i j t := by
    rcases h with h|h
    · exact Or.inr (Or.inl ⟨0,(Fin.zero_le i).lt_of_ne h.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Fin.last _,(Fin.le_last j).lt_of_ne h⟩))
  exact ⟨{app _ := ↾fun x => ⟨x,k _⟩
          naturality _ _ _ := rfl},rfl⟩

abbrev firstIndex (n : SimplexCategory) : Index n := 0
abbrev lastIndex (n : SimplexCategory) : Index n := Fin.last n.len

/-- For a simplex with prescribed faces all freedom is in the long edge. -/
lemma completeLong (p : Core.Partial ob)
    (l : Core.flags (firstIndex n) (lastIndex n) ⟶
      (core (Mapping (ob (firstIndex n)).val (ob (lastIndex n)).val)).toSSet)
    (hl : (Core.fixedFlags _ _).ι ≫ l = p.f _ _) :
    ∃ f : ∀ i j, Core.flags i j ⟶ (core (Mapping (ob i).val (ob j).val)).toSSet,
      (∀ i j, (Core.fixedFlags i j).ι ≫ f i j = p.f i j) ∧ f (firstIndex n) (lastIndex n) = l := by
  have ex (i j : Index n) :
      ∃ f : Core.flags i j ⟶ (core (Mapping (ob i).val (ob j).val)).toSSet,
        (Core.fixedFlags i j).ι ≫ f = p.f i j ∧
        (i = firstIndex n → j = lastIndex n → HEq f l) := by
    by_cases h : i = firstIndex n ∧ j = lastIndex n
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨l,hl,fun _ _ => HEq.rfl⟩
    obtain ⟨s,e⟩ := fullFlags.{v} (i := i) (j := j) (not_and_or.mp h)
    exact ⟨s ≫ p.f i j,by rw [← Category.assoc,e,Category.id_comp],
      fun a b => (h ⟨a,b⟩).elim⟩
  choose f e w using ex
  exact ⟨f,e,eq_of_heq (w _ _ rfl rfl)⟩

abbrev long (n : SimplexCategory) := Core.flags.{v} (firstIndex n) (lastIndex n)
abbrev rim (n : SimplexCategory) := Core.fixedFlags.{v} (firstIndex n) (lastIndex n)

open Pointwise.Comparison

/-- A mixed simplex with prescribed short edges and composites. The initial
and terminal objects can be arbitrary models, with maps for converting from
and to powers. Only the long edge uses the new operations. -/
theorem extendMixed {X : SSet.{v}} [B.Quasicategory] (p : Core.Partial ob)
    (φ : Fin r → Option (Fin k)) (y : X ⟶ A)
    (hy : ∀ n, CategoricalEquivalence (restriction.{u,v} y B n))
    (s : (ob (firstIndex n)).val ⟶ power A r)
    (t : power B k ⟶ (ob (lastIndex n)).val)
    (a : ∀ o, (rim n).toSSet ⟶ Core.slots.{u,v} A B φ o)
    (b : ∀ o, long n ⟶ target X B (Core.arity φ o))
    (H : ∀ o, (rim n).toSSet ⟶ Arr (target X B (Core.arity φ o)))
    (hs : ∀ o, H o ≫ src _ = a o ≫ Mixed.onSlot.{u,v} y B φ o)
    (ht : ∀ o, H o ≫ tgt _ = (rim n).ι ≫ b o)
    (w : realize φ a ≫ Core.induced ((MonoidalClosed.pre s).app _ ≫ (ihom _).map t) =
      p.f (firstIndex n) (lastIndex n)) :
    ∃ (d : ∀ o, long n ⟶ Core.slots.{u,v} A B φ o)
      (K : ∀ o, long n ⟶ Arr (target X B (Core.arity φ o)))
      (Z : CoherentSimplex SSet.Quasicategory true n),
      (∀ o, (rim n).ι ≫ d o = a o) ∧ (∀ o, (rim n).ι ≫ K o = H o) ∧
      (∀ o, K o ≫ src _ = d o ≫ Mixed.onSlot.{u,v} y B φ o) ∧
      (∀ o, K o ≫ tgt _ = b o) ∧ Z.ob = ob ∧
      (∀ i j m (z : Flag n m) (h : Admissible i j z) (u : Core.Fixed i j z),
        HEq (Z.act i j m z h) (Core.fixedAction (p.f i j) h u)) ∧
      (∀ m (z : Flag n m) (h : Admissible (firstIndex n) (lastIndex n) z),
        HEq (Z.act _ _ m z h) (Core.action (realize φ d ≫
          Core.induced ((MonoidalClosed.pre s).app _ ≫ (ihom _).map t)) h)) := by
  obtain ⟨d,K,l,h,x,z⟩ := compareOutputs_conditional y hy (rim n).ι φ a b H hs ht
  have e : (rim n).ι ≫ realize φ d = realize φ a := by
    apply (cancel_mono (core _).ι).mp
    rw [Category.assoc,realize_eq,realize_eq,← realizePre,funext l]
  obtain ⟨f,hf,r⟩ := completeLong p
    (realize φ d ≫ Core.induced ((MonoidalClosed.pre s).app _ ≫ (ihom _).map t))
    (by rw [← Category.assoc,e,w])
  refine ⟨d,K,assemble p f hf,l,h,x,z,rfl,?_,?_⟩
  · intro i j m u hu v
    exact heq_of_eq (coincide (hf i j) hu v)
  · intro m u hu
    exact heq_of_eq (congrArg (fun q => Core.action q hu) r)

end GeoVolumeTwo.MotDay.Flags
namespace GeoVolumeTwo.MotDay.Flags
open Mot Mot.SmallCategories Invariance Substitution Operations MotMappingCore
open SSet MonoidalClosed Pointwise.Comparison
variable {A B : SSet.{v}} {r k : ℕ} {n : SimplexCategory}
  {ob : Index n → InfinityCategory.{v}}

abbrev longSpace (ob : Index n → InfinityCategory.{v}) :=
  (core (Mapping (ob (firstIndex n)).val (ob (lastIndex n)).val)).toSSet

/-- A mixed simplex with prescribed short edges and composites. The initial
and terminal objects can be arbitrary models, with maps for converting from
and to powers. Only the long edge uses the new operations. -/
theorem extendCompared {X : SSet.{v}} [B.Quasicategory] (p : Core.Partial ob)
    (φ : Fin r → Option (Fin k)) (y : X ⟶ A)
    (hy : ∀ n, CategoricalEquivalence (restriction.{u,v} y B n))
    (s : (ob (firstIndex n)).val ⟶ power A r)
    (t : power B k ⟶ (ob (lastIndex n)).val)
    (a : ∀ o, (rim n).toSSet ⟶ Core.slots.{u,v} A B φ o)
    (b : ∀ o, long n ⟶ target X B (Core.arity φ o))
    (H : ∀ o, (rim n).toSSet ⟶ Arr (target X B (Core.arity φ o)))
    (hs : ∀ o, H o ≫ src _ = a o ≫ Mixed.onSlot.{u,v} y B φ o)
    (ht : ∀ o, H o ≫ tgt _ = (rim n).ι ≫ b o)
    (W : (rim n).toSSet ⊗ Δ[1] ⟶ longSpace ob)
    (w₀ : ι₀ ≫ W = p.f (firstIndex n) (lastIndex n))
    (w₁ : ι₁ ≫ W = realize φ a ≫ Core.induced ((MonoidalClosed.pre s).app _ ≫ (ihom _).map t)) :
    ∃ (d : ∀ o, long n ⟶ Core.slots.{u,v} A B φ o)
      (K : ∀ o, long n ⟶ Arr (target X B (Core.arity φ o)))
      (L : long n ⊗ Δ[1] ⟶ longSpace ob)
      (Z : CoherentSimplex SSet.Quasicategory true n),
      (∀ o, (rim n).ι ≫ d o = a o) ∧ (∀ o, (rim n).ι ≫ K o = H o) ∧
      (∀ o, K o ≫ src _ = d o ≫ Mixed.onSlot.{u,v} y B φ o) ∧
      (∀ o, K o ≫ tgt _ = b o) ∧ Z.ob = ob ∧
      (∀ i j m (z : Flag n m) (h : Admissible i j z) (u : Core.Fixed i j z),
        HEq (Z.act i j m z h) (Core.fixedAction (p.f i j) h u)) ∧
      ((rim n).ι ▷ Δ[1]) ≫ L = W ∧
      ι₁ ≫ L = realize φ d ≫ Core.induced ((MonoidalClosed.pre s).app _ ≫ (ihom _).map t) ∧
      (∀ m (z : Flag n m) (h : Admissible (firstIndex n) (lastIndex n) z),
        HEq (Z.act _ _ m z h) (Core.action (ι₀ ≫ L) h)) := by
  obtain ⟨d,K,l,h,x,z⟩ := compareOutputs_conditional y hy (rim n).ι φ a b H hs ht
  have e : (rim n).ι ≫ realize φ d = realize φ a := by
    apply (cancel_mono (core _).ι).mp
    rw [Category.assoc,realize_eq,realize_eq,← realizePre,funext l]
  have : (ob (lastIndex n)).val.Quasicategory := (ob _).property
  have : (longSpace ob).KanComplex := coreKan
  obtain ⟨L,hl,hw⟩ := MotKan.extendHomotopy (rim n).ι
    (realize φ d ≫ Core.induced ((MonoidalClosed.pre s).app _ ≫ (ihom _).map t))
    W (by rw [← Category.assoc,e,w₁])
  obtain ⟨f,hf,r⟩ := completeLong p (ι₀ ≫ L) (by rw [← ι₀_comp_assoc,hw,w₀])
  refine ⟨d,K,L,assemble p f hf,l,h,x,z,rfl,?_,hw,hl,?_⟩
  · intro i j m u hu v
    exact heq_of_eq (coincide (hf i j) hu v)
  · intro m u hu
    exact heq_of_eq (congrArg (fun q => Core.action q hu) r)

end GeoVolumeTwo.MotDay.Flags
namespace GeoVolumeTwo.MotDay.Invariance
open Mot MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open Mot.MappingUniversal MotMappingPointwise MotMappingPointwise.Border
open MotYonedaFree MotYonedaFree.Transport MotMappingCopowers MotKan
open SSet MonoidalClosed MotMappingExistence
variable {A B C J T : SSet.{v}}

theorem reflectColimit [A.Quasicategory] [B.Quasicategory] {p : A ⟶ B}
    (hp : CategoricalEquivalence p) (f : J ⟶ A) (c : Vertex (Mot.cocones f))
    (hc : IsColimit (f ≫ p) ((mapCocone f p).app _ c)) : IsColimit f c := by
  apply (isColimit_iff _ _).mpr
  intro x
  let d := (mapCocone f p).app _ c
  let q := (ihom J).map p
  have e : (diagonal J B).app _ (p.app _ x) = q.app _ ((diagonal J A).app _ x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (diagNat J p) _) x
  have cb := (isColimit_iff _ _).mp hc (p.app _ x)
  rw [show apex (f ≫ p) d = p.app _ (apex f c) from rfl] at cb
  obtain ⟨b,s,hb,l,m,r⟩ := cb
  obtain ⟨a,t,tl,tm,tr⟩ := compositeCocone f c x
  refine ⟨a,t,?_,tl,tm,tr⟩
  have := mappingKan (apex f c) x
  have := mappingKan (Named f) ((diagonal J A).app _ x)
  have := mappingKan (q.app _ (Named f)) (q.app _ ((diagonal J A).app _ x))
  have := mappingKan (p.app _ (apex f c)) (p.app _ x)
  have := mappingKan (Named (f ≫ p)) ((diagonal J B).app _ (p.app _ x))
  let i := onMaps p (apex f c) x
  have hi : WeakEquivalence i := faithful hp _ _
  have w : WeakEquivalence (i ≫ b) :=
    (weakIso _).mpr (((weakIso _).mp hi).comp ((weakIso _).mp hb))
  have w' : ∃ a' : mappingSpace (apex f c) x ⟶
      mappingSpace (q.app _ (Named f)) (q.app _ ((diagonal J A).app _ x)),
      WeakEquivalence a' ∧
      (i ≫ s) ≫ edgeRestriction _ 1 = a' ≫ forgetEndpoints _ _ := by
    rw [← e,namedPost]
    exact ⟨_,w,by rw [Category.assoc,r,Category.assoc]⟩
  obtain ⟨a',wa,ta⟩ := w'
  apply cancelWeak (faithful (postCat hp J) (Named f) ((diagonal J A).app _ x))
  apply comparisonWeak wa (i ≫ s) (t ≫ (ihom Δ[2]).map q) ta
  · rw [postFace,tr,Category.assoc,Category.assoc,onMaps_eq]
  · rw [postFace,tl,const_comp,Category.assoc,l,comp_const]; rfl
  · rw [postFace,tm,Category.assoc i s,m,← Category.assoc i]
    unfold i q
    rw [onMaps_eq,Category.assoc,Category.assoc,act,act,act,act,
      ← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,diagNat]


theorem reflectPreserves [B.Quasicategory] [C.Quasicategory] {p : B ⟶ C}
    (hp : CategoricalEquivalence p) {q : A ⟶ B}
    (h : Relations.Preserves.{v,u} (q ≫ p)) : Relations.Preserves.{v,u} q := by
  intro J hj f c hc
  apply (imageCocone_iff _ _ _).mpr
  apply reflectColimit hp
  apply (imageCocone_iff _ _ _).mp
  obtain ⟨d,⟨l,r⟩,hd⟩ := h J hj f c hc
  refine ⟨d,⟨l,?_⟩,hd⟩
  rw [r,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  rfl

def atPoint (x : Vertex T) (B : SSet.{v}) : Mapping T B ⟶ B :=
  lift (SSet.const x) (𝟙 _) ≫ uncurry (𝟙 (Mapping T B))

lemma atPoint_curry (x : Vertex T) (a : T ⊗ A ⟶ B) :
    curry a ≫ atPoint x B = lift (SSet.const x) (𝟙 A) ≫ a := by
  have h := uncurry_natural_left (curry a) (𝟙 (Mapping T B))
  rw [Category.comp_id,uncurry_curry] at h
  rw [atPoint,← Category.assoc]
  have e : curry a ≫ lift (SSet.const x) (𝟙 _) =
      lift (SSet.const x) (𝟙 A) ≫ (T ◁ curry a) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rfl
  rw [e,Category.assoc,← h]

lemma atPointCat (x : Vertex T) (h : Mot.Kan.Trivial (toUnit T)) (B : SSet.{v}) :
    CategoricalEquivalence (atPoint x B) := by
  refine ⟨diagonal T B,?_,?_⟩
  · have e : atPoint x B ≫ diagonal T B = (pre (SSet.const (X := T) x)).app B := by
      rw [diagonal,← curry_natural_left]
      have w := curry_pre_app (SSet.const (X := T) x) (uncurry (𝟙 (Mapping T B)))
      rw [curry_uncurry,Category.id_comp] at w
      rw [w]
      congr 1
    rw [e]
    have w := preEquiv (equivalentOver _ h (SSet.const (X := T) x) (𝟙 T) (by subsingleton)) B
    simpa only [pre_id,NatTrans.id_app] using w
  · rw [diagonal,atPoint_curry,lift_snd]
    exact ⟨Iso.refl _⟩

open Mot.SmallCategories SSet.HomotopyCategory

lemma twoPoints [T.KanComplex] {x y : Vertex T} (e : Edge x y) :
    ∃ (K : SSet.{v}) (v w : Vertex K) (g : K ⟶ T),
      Mot.Kan.Trivial (toUnit K) ∧ g.app _ v = x ∧ g.app _ w = y := by
  let a := SSet.const (X := 𝟙_ SSet) x
  let K := fiberProduct a (src T)
  have tr : Mot.Kan.Trivial (first a (src T)) := by
    unfold Mot.Kan.Trivial
    exact MorphismProperty.of_isPullback (fiberProductSquare a (src T)).flip
      (endTrivial T 0)
  have aux {z : Vertex T} (d : Edge x z) :
      ∃ v : Vertex K, (endpoint a).app _ v = z := by
    obtain ⟨H,s,t⟩ := edgePath d
    let b := curry ((β_ _ _).hom ≫ H)
    have s' : b ≫ src T = SSet.const x := by
      rw [src,← end_uncurry]; unfold b; rw [uncurry_curry]; exact s
    have t' : b ≫ tgt T = SSet.const z := by
      rw [tgt,← end_uncurry]; unfold b; rw [uncurry_curry]; exact t
    let i : Vertex (Δ[0] : SSet.{v}) := stdSimplex.obj₀Equiv.symm 0
    let f := pairOver (toUnit (Δ[0] : SSet.{v})) b (show _ ≫ a = b ≫ src T by rw [s']; unfold a; rw [comp_const])
    have hf : f ≫ endpoint a = SSet.const z := t'
    refine ⟨f.app _ i,?_⟩
    change (f ≫ endpoint a).app _ i = z
    rw [hf,constVertex]
  obtain ⟨v,hv⟩ := aux (.id x)
  obtain ⟨w,hw⟩ := aux e
  exact ⟨K,v,w,endpoint a,tr,hv,hw⟩

lemma evaluateFamily {K : SSet.{v}} (g : K ⟶ Mapping A B) (x : Vertex K)
    (p : A ⟶ B) (hx : g.app _ x = Named p) :
    curry ((β_ K A).hom ≫ uncurry g) ≫ atPoint x B = p := by
  have eq : SSet.const (X := 𝟙_ SSet) x ≫ g = name p := by
    rw [const_comp,hx,constName]
    rfl
  have w := uncurry_natural_left (SSet.const (X := 𝟙_ SSet) x) g
  rw [eq,name,uncurry_curry] at w
  rw [atPoint_curry,← Category.assoc]
  have e : lift (SSet.const x) (𝟙 A) ≫ (β_ K A).hom =
      (ρ_ A).inv ≫ (A ◁ SSet.const (X := 𝟙_ SSet) x) := by
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · rw [Category.assoc (ρ_ A).inv,whiskerLeft_snd,comp_const]
      rfl
  rw [e,Category.assoc,← w]
  rfl

theorem preservesNatural [B.Quasicategory] {p q : A ⟶ B}
    (h : NaturallyEquivalent p q) (hp : Relations.Preserves.{v,u} p) :
    Relations.Preserves.{v,u} q := by
  have : (Mapping A B).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨e,he⟩ := representative h.some.hom
  have good : Good e.edge := by
    rw [good_iff,he]; exact ⟨h.some.inv,h.some.hom_inv_id,h.some.inv_hom_id⟩
  let M := (core (Mapping A B)).toSSet
  let a : M _⦋1⦌ := ⟨e.edge,edgeInCore good⟩
  have : M.KanComplex := coreKan
  obtain ⟨K,x,y,g,tr,l,r⟩ := twoPoints (Edge.mk' a)
  let G := g ≫ (core (Mapping A B)).ι
  have s := evaluateFamily G x p (by unfold G; rw [NatTrans.comp_app,ConcreteCategory.comp_apply,l]; exact e.src_eq)
  have t := evaluateFamily G y q (by unfold G; rw [NatTrans.comp_app,ConcreteCategory.comp_apply,r]; exact e.tgt_eq)
  have : (Mapping K B).Quasicategory := MotMappingCore.exponentials.2 _ _
  rw [← t]
  apply preserveComposite _ (preservesEquivalence (atPointCat y tr B))
  apply reflectPreserves (atPointCat x tr B)
  rwa [s]

lemma corePath (H : T ⊗ Δ[1] ⟶ (core (Mapping A B)).toSSet) (t : Vertex T) :
    NaturallyEquivalent (unname ((ι₁ ≫ H).app _ t).val)
      (unname ((ι₀ ≫ H).app _ t).val) := by
  let k := curry ((β_ _ _).hom ≫ (SSet.const (X := pt) t ▷ Δ[1]) ≫ H)
  have l : k ≫ src _ = SSet.const ((ι₀ ≫ H).app _ t) := by
    rw [src,← end_uncurry]; unfold k; rw [uncurry_curry,← const_comp,← ι₀_comp_assoc]
    rfl
  have r : k ≫ tgt _ = SSet.const ((ι₁ ≫ H).app _ t) := by
    rw [tgt,← end_uncurry]; unfold k; rw [uncurry_curry,← const_comp,← ι₁_comp_assoc]
    rfl
  let e := (edgeOf k l r).map (core _).ι
  have : IsIso (homMk e) := (good_iff e).mp (coreGood (edgeOf k l r).edge)
  rw [NaturallyEquivalent,namedUnname,namedUnname]
  exact ⟨(asIso (homMk e)).symm⟩

end GeoVolumeTwo.MotDay.Invariance

namespace GeoVolumeTwo.MotDay.Flags
open Mot Mot.SmallCategories MotYonedaFree MotYonedaFree.Transport Invariance Substitution Operations
open SSet MonoidalClosed
variable {A B T C D : SSet.{v}}

def singletonMap (P : SSet.{v}) : P ⟶ power P 1 := collect fun _ => 𝟙 _

lemma uniqueEntry {a b : T ⟶ power A 1} (h : a ≫ entry A 1 0 = b ≫ entry A 1 0) :
    a = b := by
  apply byEntry
  intro i
  rw [Subsingleton.elim i 0]; exact h

lemma readUnary (φ : Fin 1 → Option (Fin 1)) (hφ : φ 0 = some 0)
    (a : ∀ o, T ⟶ Core.slots.{u,v} A B φ o) (x : Vertex T) :
    Relations.Preserves.{v,u} (singletonMap A ≫
      unname ((Core.realizeMap φ a).app _ x) ≫ entry B 1 0) := by
  have e : unname ((Core.realizeMap φ a).app _ x) ≫ entry B 1 0 =
      Core.select A φ 0 ≫ Substitution.slice x (unpackOp (a 0)) := by
    have w := Substitution.sliceCurry x (uncurry (Core.realizeMap φ a))
    rw [curry_uncurry] at w
    rw [w,Substitution.slice,Category.assoc,Substitution.realizeEntry,Substitution.slice,← Category.assoc,← Category.assoc]
    congr 1
  rw [e,← Category.assoc]
  let i := (Substitution.index φ 0).symm ⟨0,hφ⟩
  apply Substitution.unpackLinear (a 0) x i
  · rfl
  · intro j hj
    exact False.elim (hj ((Substitution.index φ 0).injective (Subtype.ext (Subsingleton.elim _ _))))

lemma singletonCancel (A : SSet.{v}) : entry A 1 0 ≫ singletonMap A = 𝟙 _ :=
  uniqueEntry rfl


theorem unaryCompared [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    (φ : Fin 1 → Option (Fin 1)) (hφ : φ 0 = some 0)
    (a : ∀ o, T ⟶ Core.slots.{u,v} A B φ o)
    {s : C ⟶ power A 1} {t : power B 1 ⟶ D}
    (hs : CategoricalEquivalence s) (ht : CategoricalEquivalence t)
    (L : T ⊗ Δ[1] ⟶ (core (Mapping C D)).toSSet)
    (h : ι₁ ≫ L = realize φ a ≫ Core.induced ((MonoidalClosed.pre s).app _ ≫ (ihom _).map t))
    (x : Vertex T) :
    Relations.Preserves.{v,u} (unname ((ι₀ ≫ L).app _ x).val) := by
  apply preservesNatural (corePath L x)
  rw [h]
  let p := unname ((Core.realizeMap φ a).app _ x)
  change Relations.Preserves.{v,u} (unname (((ihom _).map t).app _
    (((MonoidalClosed.pre s).app _).app _ ((Core.realizeMap φ a).app _ x))))
  rw [← namedUnname ((Core.realizeMap φ a).app _ x),namedPre,namedPost,unnameNamed]
  have he (X : SSet.{v}) : CategoricalEquivalence (entry X 1 0) :=
    ⟨singletonMap X,by rw [singletonCancel]; exact ⟨Iso.refl _⟩,⟨Iso.refl _⟩⟩
  have hi : CategoricalEquivalence (singletonMap B) :=
    ⟨entry B 1 0,⟨Iso.refl _⟩,by rw [singletonCancel]; exact ⟨Iso.refl _⟩⟩
  have k := preserveComposite
    (preservesEquivalence (catComp hs (he A)))
    (preserveComposite (readUnary φ hφ a x) (preservesEquivalence (catComp hi ht)))
  simp only [Category.assoc,← Category.assoc (entry _ _ _) (singletonMap _),singletonCancel,
    Category.id_comp] at k
  simpa only [Category.assoc] using k
end GeoVolumeTwo.MotDay.Flags

namespace GeoVolumeTwo.MotDay.Invariance

theorem compareOutputs : Expected.compareOutputs.{u,v} :=
  @compareOutputs_conditional.{u,v}

theorem freeComponent : Expected.freeComponent.{u,v} :=
  @freeComponent_conditional.{u,v} Core.presheafHypotheses.{u,v}

theorem multilinearComponent : Expected.multilinearComponent.{u,v} :=
  @multilinearComponent_conditional.{u,v} Core.presheafHypotheses.{u,v}
    Operations.trivial.{u,max (u+1) v}

end GeoVolumeTwo.MotDay.Invariance
