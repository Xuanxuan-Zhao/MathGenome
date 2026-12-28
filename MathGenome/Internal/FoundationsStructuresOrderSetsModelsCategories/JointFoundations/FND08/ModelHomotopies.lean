import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ModelHomotopies
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.FiniteModels
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

open CategoryTheory Limits SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.Models
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08.Models.Prism
open KanProof FiniteProof
open SSet.modelCategoryQuillen HomotopicalAlgebra
universe u
set_option backward.isDefEq.respectTransparency false
variable {A T K X Y Z E D : SSet.{u}} {C : Diagram.{u}}

abbrev B : SSet.{u} := (Functor.const _).obj (ULift.{u} Bool)
def left (X : SSet.{u}) : X ⟶ X ⊗ B :=
  lift (𝟙 X) (SSet.const (X := X) (Y := B) ⟨false⟩)
def right (X : SSet.{u}) : X ⟶ X ⊗ B :=
  lift (𝟙 X) (SSet.const (X := X) (Y := B) ⟨true⟩)

def join (a b : X ⟶ Y) : X ⊗ B ⟶ Y where
  app d := ↾fun x => if x.2.down then b.app d x.1 else a.app d x.1
  naturality d e f := by
    ext ⟨x,⟨t⟩⟩
    cases t
    · exact ConcreteCategory.congr_hom (NatTrans.naturality a f) x
    · exact ConcreteCategory.congr_hom (NatTrans.naturality b f) x

def endsColimit (X : SSet.{u}) : IsColimit (BinaryCofan.mk (left X) (right X)) :=
  BinaryCofan.isColimitMk (fun s => join s.inl s.inr) (fun _ => rfl) (fun _ => rfl)
    (by
      intro s m h k
      ext d ⟨x,⟨t⟩⟩
      cases t
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) x
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app k d) x)

def j : B.{u} ⟶ Δ[1] where
  app _ := ↾fun t => stdSimplex.objMk (OrderHom.const _ (if t.down then 1 else 0))
  naturality _ _ _ := rfl

instance : Mono j.{u} where
  right_cancellation f g h := by
    ext d x
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app h d) x
    change j.app d (f.app d x) = j.app d (g.app d x) at e
    change f.app d x = g.app d x
    generalize f.app d x = a, g.app d x = b at *
    rcases a with ⟨_|_⟩ <;> rcases b with ⟨_|_⟩ <;> try rfl
    all_goals
      have k := congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom 0) e
    · exact (show (0 : Fin 2) ≠ 1 by decide) k |>.elim
    · exact (show (1 : Fin 2) ≠ 0 by decide) k |>.elim

lemma corners (i : A ⟶ T) :
    IsPullback (i ▷ B) (A ◁ j) (T ◁ j) (i ▷ Δ[1]) := by
  refine IsPullback.mk' rfl ?_ ?_
  · intro _ _ _ h k
    apply CartesianMonoidalCategory.hom_ext
    · simpa using k =≫ fst _ _
    · simpa using h =≫ snd _ _
  · intro _ a b h
    refine ⟨lift (b ≫ fst _ _) (a ≫ snd _ _), ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simpa using (h =≫ fst _ _).symm
      · simp
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa using h =≫ snd _ _

lemma left_j : left T ≫ T ◁ j = ι₀ := by ext d x <;> rfl
lemma right_j : right T ≫ T ◁ j = ι₁ := by ext d x <;> rfl

abbrev M (C : Diagram.{u}) (K X : SSet.{u}) := (ihom ((L C).obj X)).obj K
def res (C : Diagram.{u}) (K : SSet.{u}) (f : X ⟶ Y) : M C K Y ⟶ M C K X :=
  (pre ((L C).map f)).app K

@[reassoc] lemma rc (f : X ⟶ Y) (g : Y ⟶ Z) :
    res C K g ≫ res C K f = res C K (f ≫ g) := by
  simp only [res,Functor.map_comp,pre_map,NatTrans.comp_app]

lemma pairs [(L C).IsLeftAdjoint] (a b : Z ⟶ M C K X) :
    ∃ t : Z ⟶ M C K (X ⊗ B), t ≫ res C K (left X) = a ∧ t ≫ res C K (right X) = b := by
  have h := mapIsColimitOfPreservesOfIsColimit (L C ⋙ tensorRight Z) _ _ (endsColimit X)
  obtain ⟨t,l,r⟩ := BinaryCofan.IsColimit.desc' h (uncurry a) (uncurry b)
  refine ⟨curry t, ?_, ?_⟩
  · apply uncurry_injective
    rw [res,uncurry_pre_app,uncurry_curry]
    exact l
  · apply uncurry_injective
    rw [res,uncurry_pre_app,uncurry_curry]
    exact r

lemma pairs_ext [(L C).IsLeftAdjoint] {a b : Z ⟶ M C K (X ⊗ B)}
    (l : a ≫ res C K (left X) = b ≫ res C K (left X))
    (r : a ≫ res C K (right X) = b ≫ res C K (right X)) : a = b := by
  apply uncurry_injective
  apply BinaryCofan.IsColimit.hom_ext
    (mapIsColimitOfPreservesOfIsColimit (L C ⋙ tensorRight Z) _ _ (endsColimit X))
  · have e := congrArg uncurry l; simp only [res,uncurry_pre_app] at e; exact e
  · have e := congrArg uncurry r; simp only [res,uncurry_pre_app] at e; exact e

lemma endpoint [(L C).IsLeftAdjoint] [(L C).PreservesMonomorphisms] [KanComplex K]
    (i : A ⟶ T) [Mono i] {l : E ⟶ Δ[0]} {r : E ⟶ M C K T}
    {s : Δ[0] ⟶ M C K A} {l' : D ⟶ Δ[0]} {r' : D ⟶ M C K (T ⊗ Δ[1])}
    (h : IsPullback l r s (res C K i))
    (h' : IsPullback l' r' (s ≫ res C K (fst A Δ[1])) (res C K (i ▷ Δ[1])))
    (a b : D ⟶ E) (ha : a ≫ r = r' ≫ res C K ι₀) (hb : b ≫ r = r' ≫ res C K ι₁) :
    IsKanFibration (lift a b) := by
  let po := IsPushout.of_hasPushout (i ▷ B) (A ◁ j)
  let u := pushout.inl (i ▷ B) (A ◁ j)
  let v := pushout.inr (i ▷ B) (A ◁ j)
  let m := po.desc _ _ (corners i).w
  have hu : u ≫ m = T ◁ j := po.inl_desc _ _ _
  have hv : v ≫ m = i ▷ Δ[1] := po.inr_desc _ _ _
  have : Mono (T ◁ j) := (tensorLeft T).map_mono j
  have : Mono (i ▷ Δ[1]) := (tensorRight _).map_mono i
  have : Mono m := po.desc_mono_of_isPullback (corners i)
  have pb : IsPullback (res C K u) (res C K v) (res C K (i ▷ B)) (res C K (A ◁ j)) :=
    (po.map (L C)).op.flip.map (internalHom.flip.obj K)
  have uniq {W : SSet.{u}} {x y : W ⟶ M C K (pushout (i ▷ B) (A ◁ j))}
      (e : x ≫ res C K u ≫ res C K (left T) = y ≫ res C K u ≫ res C K (left T))
      (f : x ≫ res C K u ≫ res C K (right T) = y ≫ res C K u ≫ res C K (right T))
      (g : x ≫ res C K v = y ≫ res C K v) : x = y :=
    pb.hom_ext (pairs_ext (by rw [Category.assoc,Category.assoc,e])
      (by rw [Category.assoc,Category.assoc,f])) g
  obtain ⟨t,ht,kt⟩ := pairs (fst E E ≫ r) (snd E E ≫ r)
  let z := stdSimplex.isTerminalObj₀.from (E ⊗ E)
  have w : t ≫ res C K (i ▷ B) = (z ≫ s ≫ res C K (fst A Δ[1])) ≫ res C K (A ◁ j) := by
    apply pairs_ext
    · simp only [Category.assoc,rc]
      rw [show left A ≫ i ▷ B = i ≫ left T from rfl, ← rc, ← Category.assoc,ht,
        Category.assoc,← h.w,← Category.assoc,stdSimplex.ext₀ (f := fst E E ≫ l) (g := z)]
      have e : left A ≫ A ◁ j ≫ fst A Δ[1] = 𝟙 A := rfl
      simp only [e,res,CategoryTheory.Functor.map_id,pre_id,NatTrans.id_app,Category.comp_id]
    · simp only [Category.assoc,rc]
      rw [show right A ≫ i ▷ B = i ≫ right T from rfl, ← rc, ← Category.assoc,kt,
        Category.assoc,← h.w,← Category.assoc,stdSimplex.ext₀ (f := snd E E ≫ l) (g := z)]
      have e : right A ≫ A ◁ j ≫ fst A Δ[1] = 𝟙 A := rfl
      simp only [e,res,CategoryTheory.Functor.map_id,pre_id,NatTrans.id_app,Category.comp_id]
  let d := pb.lift _ _ w
  have dl : d ≫ res C K u ≫ res C K (left T) = fst E E ≫ r := by
    rw [← Category.assoc,pb.lift_fst]; exact ht
  have dr : d ≫ res C K u ≫ res C K (right T) = snd E E ≫ r := by
    rw [← Category.assoc,pb.lift_fst]; exact kt
  have dv : d ≫ res C K v = z ≫ s ≫ res C K (fst A Δ[1]) := pb.lift_snd _ _ _
  have ml : res C K m ≫ res C K u ≫ res C K (left T) = res C K ι₀ := by
    rw [← Category.assoc,rc,hu,rc,left_j]
  have mr : res C K m ≫ res C K u ≫ res C K (right T) = res C K ι₁ := by
    rw [← Category.assoc,rc,hu,rc,right_j]
  have mv : res C K m ≫ res C K v = res C K (i ▷ Δ[1]) := by rw [rc,hv]
  have base : IsPullback (lift a b) r' d (res C K m) := by
    refine IsPullback.mk' (uniq ?_ ?_ ?_) (fun _ _ _ _ e => h'.hom_ext stdSimplex.ext₀ e) ?_
    · rw [Category.assoc,dl,Category.assoc,ml,lift_fst_assoc,ha]
    · rw [Category.assoc,dr,Category.assoc,mr,lift_snd_assoc,hb]
    · rw [Category.assoc,dv,Category.assoc,mv,← h'.w,← Category.assoc]
      exact congrArg (· ≫ _) stdSimplex.ext₀
    · intro W x y e
      have k : (x ≫ z) ≫ s ≫ res C K (fst A Δ[1]) = y ≫ res C K (i ▷ Δ[1]) := by
        rw [Category.assoc,← dv,← Category.assoc,e,Category.assoc,mv]
      refine ⟨h'.lift _ _ k, ?_, h'.lift_snd _ _ _⟩
      apply CartesianMonoidalCategory.hom_ext
      · apply h.hom_ext stdSimplex.ext₀
        rw [Category.assoc,Category.assoc,lift_fst_assoc,ha,← Category.assoc,h'.lift_snd,
          ← ml,← Category.assoc,e.symm,Category.assoc,dl,Category.assoc _ (fst E E)]
      · apply h.hom_ext stdSimplex.ext₀
        rw [Category.assoc,Category.assoc,lift_snd_assoc,hb,← Category.assoc,h'.lift_snd,
          ← mr,← Category.assoc,e.symm,Category.assoc,dr,Category.assoc _ (snd E E)]
  apply (kanFibration_iff_fibration _).mpr
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact J.rlp.of_isPullback base.flip ((SSet.modelCategoryQuillen.fibration_iff _).mp
    ((kanFibration_iff_fibration _).mp (kanRestriction ((L C).map m) K)))

lemma projEquiv (X : SSet.{u}) : SimplicialHomotopyEquivalence (fst X Δ[1]) := by
  refine ⟨ι₁, .symm _ _ (.rel _ _ ⟨makeHom
    (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ shrink 1)) ?_ ?_⟩),
    .refl _⟩
  · ext d x
    · rfl
    · apply stdSimplex.objEquiv.injective
      ext i
      rfl
  · rfl

lemma cancel {f : X ⟶ Y} {g : Y ⟶ Z} (hf : SimplicialHomotopyEquivalence f)
    (h : SimplicialHomotopyEquivalence (f ≫ g)) : SimplicialHomotopyEquivalence g := by
  obtain ⟨i,a,b⟩ := hf
  obtain ⟨k,c,d⟩ := h
  refine ⟨k ≫ f, ?_, by rw [Category.assoc]; exact d⟩
  have e := sandwich c i f
  simp only [Category.assoc,Category.id_comp] at e
  have t := sandwich b (𝟙 Y) (g ≫ k ≫ f)
  simp only [Category.assoc,Category.id_comp] at t
  exact .trans _ _ _ (.symm _ _ t) (.trans _ _ _ e b)

lemma prismEquiv {q : C ⟶ stdSimplex} (hc : FiniteComparison q)
    (K X : SSet.{u}) [KanComplex K] [X.Finite] :
    SimplicialHomotopyEquivalence (res C K (fst X Δ[1])) := by
  apply cancel (hc X K).1.2.2.1
  have e := compEquiv (preEquiv K (projEquiv X)) (hc (X ⊗ Δ[1]) K).1.2.2.1
  rw [square] at e
  exact e

lemma paths [KanComplex X] {x y : X _⦋0⦌} (h : π₀.mk x = π₀.mk y) :
    Nonempty (Edge x y) := by
  suffices Nonempty (vertex x ⟶ vertex y) by
    obtain ⟨d,_⟩ := EdgeProof.surj (x := x) (y := y) this.some
    exact ⟨d⟩
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | refl => exact ⟨𝟙 _⟩
  | rel _ _ d => exact ⟨edgeClass d.some⟩
  | trans _ _ _ _ _ a b => exact ⟨a.some ≫ b.some⟩
  | symm _ _ _ a =>
    have := edgeTheory.groupoid a.some
    exact ⟨inv a.some⟩

lemma pointEq {f g : X ⟶ Y} (h : SimpliciallyHomotopic f g) (x : X _⦋0⦌) :
    π₀.mk (f.app _ x) = π₀.mk (g.app _ x) := by
  induction h with
  | refl => rfl
  | rel _ _ d => exact π₀.sound (vert d.some.toSimplicialObjectHomotopy x)
  | trans _ _ _ _ _ a b => exact a.trans b
  | symm _ _ _ a => exact a.symm

lemma classify [KanComplex E] {a b : D ⟶ E} {p : E ⟶ D}
    (hp : SimplicialHomotopyEquivalence p) (ha : p ≫ a = 𝟙 E) (hb : p ≫ b = 𝟙 E)
    (hf : IsKanFibration (lift a b)) (x y : E _⦋0⦌) :
    π₀.mk x = π₀.mk y ↔ ∃ z : D _⦋0⦌, a.app _ z = x ∧ b.app _ z = y := by
  constructor
  · intro h
    let e := (paths h.symm).some
    let t := p.app _ x
    have ex : a.app _ t = x := ConcreteCategory.congr_hom (NatTrans.congr_app ha _) x
    have ey : b.app _ t = x := ConcreteCategory.congr_hom (NatTrans.congr_app hb _) x
    let w : Edge (X := E ⊗ E) (x,y) ((lift a b).app _ t) :=
      Edge.mk ((Edge.id x).edge,e.edge)
        (Prod.ext (Edge.id x).src_eq e.src_eq)
        (Prod.ext ((Edge.id x).tgt_eq.trans ex.symm) (e.tgt_eq.trans ey.symm))
    obtain ⟨z,d,k⟩ := liftEnd hf w
    have eq := (d.map (lift a b)).src_eq.symm.trans
      ((congrArg ((E ⊗ E).δ (1 : Fin 2)) k).trans w.src_eq)
    exact ⟨z,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  · rintro ⟨z,rfl,rfl⟩
    obtain ⟨i,_,h⟩ := hp
    have r (f : D ⟶ E) (e : p ≫ f = 𝟙 E) :
        π₀.mk (i.app _ z) = π₀.mk (f.app _ z) := by
      simpa only [Category.id_comp,Category.assoc,e,Category.comp_id] using
        pointEq (sandwich h (𝟙 D) f) z
    exact (r a ha).symm.trans (r b hb)

def pt (f : X ⟶ Y) : Δ[0] ⟶ (ihom X).obj Y := curry (fst X Δ[0] ≫ f)
lemma pt_pre (f : X ⟶ Y) (g : Y ⟶ Z) :
    pt (f ≫ g) = pt g ≫ (pre f).app Z := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp]
  exact encode_pre f g

lemma pt_inj {f g : X ⟶ Y} (h : pt f = pt g) : f = g := by
  have k : encode f = encode g := congrArg yonedaEquiv h
  simpa only [decode_encode] using congrArg decode k

/-- With empty marking, the entire mapping complex serves as the fiber.
Apply also to the prism, since tensoring with the interval preserves initial objects. -/
lemma emptyFiber (ad : L C ⊣ R C) (empty : IsInitial A) (i : A ⟶ T)
    (v : (L C).obj A ⟶ K) :
    IsPullback (stdSimplex.isTerminalObj₀.from (M C K T)) (𝟙 (M C K T))
      (pt v) (res C K i) := by
  have : (L C).IsLeftAdjoint := ⟨_,⟨ad⟩⟩
  have a := IsInitial.isInitialObj (L C) _ empty
  refine IsPullback.mk' ?_ ?_ ?_
  · apply uncurry_injective
    exact (IsInitial.isInitialObj (tensorRight (M C K T)) _ a).hom_ext _ _
  · intro W f g _ e
    simpa using e
  · intro W f g _
    exact ⟨g,stdSimplex.ext₀,Category.comp_id _⟩

lemma vertexEquiv (ad : L C ⊣ R C) (i : A ⟶ T) (v : (L C).obj A ⟶ K)
    {l : E ⟶ Δ[0]} {r : E ⟶ M C K T}
    (h : IsPullback l r (pt v) (res C K i)) :
    ∃ e : { f : T ⟶ (R C).obj K // i ≫ f = ad.homEquiv _ _ v } ≃ E _⦋0⦌,
      ∀ f, r.app _ (e f) = encode ((ad.homEquiv _ _).symm f.val) := by
  let U := { f : T ⟶ (R C).obj K // i ≫ f = ad.homEquiv _ _ v }
  have w (f : U) : 𝟙 Δ[0] ≫ pt v =
      pt ((ad.homEquiv _ _).symm f.val) ≫ res C K i := by
    rw [Category.id_comp,res,← pt_pre,← ad.homEquiv_naturality_left_symm,f.property,
      Equiv.symm_apply_apply]
  let e : U → E _⦋0⦌ := fun f => yonedaEquiv (h.lift _ _ (w f))
  have he (f : U) : r.app _ (e f) = encode ((ad.homEquiv _ _).symm f.val) := by
    unfold e
    rw [← yonedaEquiv_comp,h.lift_snd]
    rfl
  have inj : Function.Injective e := by
    intro f g k
    apply Subtype.ext
    apply (ad.homEquiv _ _).symm.injective
    have a := (he f).symm.trans ((congrArg (fun x => r.app _ x) k).trans (he g))
    simpa only [decode_encode] using congrArg decode a
  have surj : Function.Surjective e := by
    intro x
    let m := decode (r.app _ x)
    have a : pt m = yonedaEquiv.symm x ≫ r := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp,Equiv.apply_symm_apply]
      exact encode_decode _
    have b : (L C).map i ≫ m = v := by
      apply pt_inj
      rw [pt_pre,a,Category.assoc,show (pre ((L C).map i)).app K = res C K i from rfl,
        ← h.w,← Category.assoc,stdSimplex.ext₀ (f := SSet.yonedaEquiv.symm x ≫ l) (g := 𝟙 Δ[0]),Category.id_comp]
    let f : U := ⟨ad.homEquiv _ _ m, by rw [← ad.homEquiv_naturality_left,b]⟩
    refine ⟨f, ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    apply h.hom_ext stdSimplex.ext₀
    rw [← a]
    unfold e
    rw [Equiv.symm_apply_apply,h.lift_snd]
    exact congrArg pt ((ad.homEquiv _ _).symm_apply_apply m)
  exact ⟨Equiv.ofBijective e ⟨inj,surj⟩,he⟩

lemma result {q : C ⟶ stdSimplex} (hc : Comparison q) (fin : FiniteComparison q) :
    PrismComparison C := by
  intro ad A T K _ _ _ i _ v E D l r l' r' h h'
  have : (L C).IsLeftAdjoint := ⟨_,⟨ad⟩⟩
  have : (L C).PreservesMonomorphisms := hc.2.2.2.1
  have : Mono (i ▷ Δ[1]) := (tensorRight _).map_mono i
  have : KanComplex E := fiberKan h
  have : KanComplex D := fiberKan h'
  change IsPullback l r (pt v) (res C K i) at h
  change IsPullback l' r' (pt ((L C).map (fst A Δ[1]) ≫ v)) (res C K (i ▷ Δ[1])) at h'
  obtain ⟨e,he⟩ := vertexEquiv ad i v h
  obtain ⟨d,hd⟩ := vertexEquiv ad _ _ h'
  rw [pt_pre] at h'
  change IsPullback l' r' (pt v ≫ res C K (fst A Δ[1])) (res C K (i ▷ Δ[1])) at h'
  have sq : res C K i ≫ res C K (fst A Δ[1]) =
      res C K (fst T Δ[1]) ≫ res C K (i ▷ Δ[1]) := by rw [rc,rc]; rfl
  have w : l ≫ pt v ≫ res C K (fst A Δ[1]) =
      (r ≫ res C K (fst T Δ[1])) ≫ res C K (i ▷ Δ[1]) := by
    rw [← Category.assoc,h.w,Category.assoc,sq,Category.assoc]
  let p := h'.lift _ _ w
  have pr : p ≫ r' = r ≫ res C K (fst T Δ[1]) := h'.lift_snd _ _ _
  have hp : SimplicialHomotopyEquivalence p := by
    have : KanComplex (Δ[0] : SSet.{u}) := pointKan
    exact JointFoundations.FND08.kanPullbackEquivalence h h'
      (kanRestriction ((L C).map i) K) (kanRestriction ((L C).map (i ▷ Δ[1])) K)
      (𝟙 _) _ _ p (Category.id_comp _).symm sq
      (by rw [Category.comp_id]; exact h'.lift_fst _ _ _) pr
      (isoEquiv _) (prismEquiv fin K T) (prismEquiv fin K A)
  have sectionMap (u : T ⟶ T ⊗ Δ[1]) (t : A ⟶ A ⊗ Δ[1])
      (nat : i ≫ u = t ≫ i ▷ Δ[1]) (et : t ≫ fst A Δ[1] = 𝟙 A)
      (eu : u ≫ fst T Δ[1] = 𝟙 T) :
      ∃ a : D ⟶ E, a ≫ r = r' ≫ res C K u ∧ p ≫ a = 𝟙 E := by
    have k : l' ≫ pt v = (r' ≫ res C K u) ≫ res C K i := by
      rw [Category.assoc,rc,nat,← rc,← Category.assoc,← h'.w,
        Category.assoc,Category.assoc,rc,et]
      simp only [res,CategoryTheory.Functor.map_id,pre_id,NatTrans.id_app,Category.comp_id]
    refine ⟨h.lift _ _ k,h.lift_snd _ _ _,h.hom_ext stdSimplex.ext₀ ?_⟩
    rw [Category.assoc,h.lift_snd,← Category.assoc,pr,Category.assoc,rc,eu]
    simp only [res,CategoryTheory.Functor.map_id,pre_id,NatTrans.id_app,Category.comp_id,Category.id_comp]
  obtain ⟨a,ha,pa⟩ := sectionMap ι₀ ι₀ rfl rfl rfl
  obtain ⟨b,hb,pb⟩ := sectionMap ι₁ ι₁ rfl rfl rfl
  have hf := endpoint i h h' a b ha hb
  refine ⟨p,a,b,pr,ha,hb,finish hp,hf,e,he,?_⟩
  intro f g
  rw [classify hp pa pb hf]
  have ends (u : T ⟶ T ⊗ Δ[1]) (c : D ⟶ E) (hc : c ≫ r = r' ≫ res C K u)
      (H : _) (F : _) :
      c.app _ (d H) = e F ↔ u ≫ H.val = F.val := by
    have eq : r.app _ (c.app _ (d H)) = encode ((ad.homEquiv _ _).symm (u ≫ H.val)) := by
      rw [ad.homEquiv_naturality_left_symm,encode_pre,← hd]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hc _) _
    constructor
    · intro k
      rw [k,he] at eq
      apply (ad.homEquiv _ _).symm.injective
      simpa only [decode_encode] using congrArg decode eq.symm
    · intro k
      rw [k,← he] at eq
      apply SSet.yonedaEquiv.symm.injective
      apply h.hom_ext stdSimplex.ext₀
      rw [yonedaEquiv_symm_comp,yonedaEquiv_symm_comp,eq]
  constructor
  · rintro ⟨z,hz,kz⟩
    obtain ⟨H,rfl⟩ := d.surjective z
    exact ⟨H.val,(ends _ _ ha H f).mp hz,(ends _ _ hb H g).mp kz,
      H.property.trans (ad.homEquiv_naturality_left _ _)⟩
  · rintro ⟨H,h₀,h₁,k⟩
    let H' : { H : T ⊗ Δ[1] ⟶ (R C).obj K //
        i ▷ Δ[1] ≫ H = ad.homEquiv _ _ ((L C).map (fst A Δ[1]) ≫ v) } :=
      ⟨H,k.trans (ad.homEquiv_naturality_left _ _).symm⟩
    exact ⟨d H',(ends _ _ ha H' f).mpr h₀,(ends _ _ hb H' g).mpr h₁⟩

end JointFoundations.FND08.Models.Prism
namespace JointFoundations.FND08.Models
universe u
theorem modelHomotopies : Specs.JointFoundations.FND08.Models.modelHomotopies.{u} :=
  ⟨Prism.result modelAdjunction.1 finiteModels.1, Prism.result modelAdjunction.2 finiteModels.2⟩
end JointFoundations.FND08.Models
