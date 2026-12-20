import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ProjectiveGridOperator
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TotalComparison
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

set_option maxHeartbeats 650000

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open P202Specs.CupProduct (H Cochain NaturalCohomologyRing CohomologyRing hPullback cup delta cocycleValue)
open P202Specs.RealProjectiveRing (cupPower)
open P202Specs.CohomologyPairs (ordinaryCochains)
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.CoverComplex.Spec (AbsolutePair Subordinate Tuple intersection)
open Specs.Geo0702.Spin.ProjectiveGridOperator (F₂)

namespace Geo0702.Spin.ProjectiveGridOperator

universe u v z

open Specs.Geo0702.Spin.ProjectiveGridOperator (Cycle Coordinates ComponentModel GridModel ProjectiveGridModel)

abbrev inverseImageCover {X Y : TopCat.{u}} {α : Type z} (f : X ⟶ Y)
    (U : OpenCover Y α) : OpenCover X α :=
  Specs.Geo0702.Spin.ProjectiveGridOperator.inverseImageCover f U

abbrev inverseImageSubordinate {X Y : TopCat.{u}} {α : Type z} [LinearOrder α]
    (f : X ⟶ Y) (U : OpenCover Y α) :
    Subordinate (P := AbsolutePair X) (Q := AbsolutePair Y) (inverseImageCover f U) U :=
  Specs.Geo0702.Spin.ProjectiveGridOperator.inverseImageSubordinate f U

abbrev powerRepresentative {X : TopCat.{u}} (C : CohomologyRing F₂ X)
    (x : H F₂ X 1) (j : ℕ) : Cycle X j :=
  Specs.Geo0702.Spin.ProjectiveGridOperator.powerRepresentative C x j

abbrev cochainComponent {X Y : TopCat.{u}} (f : X ⟶ Y) (q j : ℕ)
    (b : Cochain F₂ X j) : Cochain F₂ Y q →ₗ[F₂] Cochain F₂ X (q+j) :=
  Specs.Geo0702.Spin.ProjectiveGridOperator.cochainComponent f q j b

theorem intersection_inverseImage {X Y : TopCat.{u}} {α : Type z} [LinearOrder α]
    (f : X ⟶ Y) (U : OpenCover Y α) (p : ℕ) (t : Tuple α p) :
    intersection (P := AbsolutePair X) (inverseImageCover f U) t =
      f ⁻¹' intersection (P := AbsolutePair Y) U t := by
  ext x
  simp [intersection, inverseImageCover, Specs.Geo0702.Spin.ProjectiveGridOperator.inverseImageCover]

@[simp] theorem powerRepresentative_class {X : TopCat.{u}} (C : CohomologyRing F₂ X)
    (x : H F₂ X 1) (j : ℕ) :
    (ordinaryCochains F₂ F₂ X).homologyπ (j : ℤ) (powerRepresentative C x j) =
      cupPower C x j :=
  (Specs.Geo0702.Spin.ProjectiveGridOperator.class_surjective X j (cupPower C x j)).choose_spec

theorem cochainComponent_coboundary {X Y : TopCat.{u}} (f : X ⟶ Y)
    (q j : ℕ) (b : Cochain F₂ X j) (hb : delta F₂ X j b = 0) (a : Cochain F₂ Y q) :
    delta F₂ X (q+j) (cochainComponent f q j b a) =
      P202Specs.CupProduct.castCochain F₂ (by omega : q+1+j = q+j+1)
        (cochainComponent f (q+1) j b (delta F₂ Y q a)) := by
  change delta F₂ X (q+j) (cup F₂ X q j (P202Specs.CupProduct.pullback F₂ f q a) b) = _
  rw [P202.CupProduct.cup_leibniz, hb]
  have hn : delta F₂ X q (P202Specs.CupProduct.pullback F₂ f q a) =
      P202Specs.CupProduct.pullback F₂ f (q+1) (delta F₂ Y q a) := by
    apply LinearMap.ext
    intro c
    change a (((P202Specs.SingularChains.chainMap F₂ F₂ f).f q)
      (P202Specs.SingularChains.boundary F₂ F₂ X q c)) =
      a (P202Specs.SingularChains.boundary F₂ F₂ Y q
        (((P202Specs.SingularChains.chainMap F₂ F₂ f).f (q+1)) c))
    exact congrArg (fun g => a (g c)) (P202.SingularChains.chainMap_boundary F₂ F₂ f q).symm
  rw [hn]
  simp [cochainComponent, Specs.Geo0702.Spin.ProjectiveGridOperator.cochainComponent]

private theorem cochain_pullback_comp {X Y Z : TopCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (q : ℕ) (a : Cochain F₂ Z q) :
    P202Specs.CupProduct.pullback F₂ (f ≫ g) q a = P202Specs.CupProduct.pullback F₂ f q (P202Specs.CupProduct.pullback F₂ g q a) := by
  apply LinearMap.ext
  intro c
  change a (((P202Specs.SingularChains.chainMap F₂ F₂ (f ≫ g)).f q) c) =
    a (((P202Specs.SingularChains.chainMap F₂ F₂ g).f q)
      (((P202Specs.SingularChains.chainMap F₂ F₂ f).f q) c))
  rw [P202.SingularChains.chainMap_comp]
  rfl

/-- Pullback followed by right cup multiplication commutes with the restrictions
along a commuting square, provided the multiplying cocycle is also restricted. -/
theorem cochainComponent_natural {X X' Y Y' : TopCat.{u}}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {i : X' ⟶ X} {l : Y' ⟶ Y}
    (h : i ≫ f = f' ≫ l) (q j : ℕ) (b : Cochain F₂ X j) (a : Cochain F₂ Y q) :
    P202Specs.CupProduct.pullback F₂ i (q+j) (cochainComponent f q j b a) =
      cochainComponent f' q j (P202Specs.CupProduct.pullback F₂ i j b) (P202Specs.CupProduct.pullback F₂ l q a) := by
  change P202Specs.CupProduct.pullback F₂ i (q+j) (cup F₂ X q j (P202Specs.CupProduct.pullback F₂ f q a) b) =
    cup F₂ X' q j (P202Specs.CupProduct.pullback F₂ f' q (P202Specs.CupProduct.pullback F₂ l q a)) (P202Specs.CupProduct.pullback F₂ i j b)
  rw [P202.CupProduct.cup_natural, ← cochain_pullback_comp, h, cochain_pullback_comp]

/-- The cochain component represents the specified product on singular classes. -/
theorem cochainComponent_represents {X Y : TopCat.{u}} (f : X ⟶ Y)
    (μ : NaturalCohomologyRing.{0,u} F₂) (q j : ℕ)
    (a : (ordinaryCochains F₂ F₂ Y).cycles (q : ℤ))
    (b : (ordinaryCochains F₂ F₂ X).cycles (j : ℤ)) :
    ∃ c : (ordinaryCochains F₂ F₂ X).cycles ((q+j : ℕ) : ℤ),
      cocycleValue F₂ X (q+j) c =
        cochainComponent f q j (cocycleValue F₂ X j b) (cocycleValue F₂ Y q a) ∧
      (ordinaryCochains F₂ F₂ X).homologyπ ((q+j : ℕ) : ℤ) c =
        (μ.ring X).product q j
          (hPullback F₂ f q ((ordinaryCochains F₂ F₂ Y).homologyπ (q : ℤ) a))
          ((ordinaryCochains F₂ F₂ X).homologyπ (j : ℤ) b) := by
  let a' := cyclesMap ((P202Specs.CohomologyPairs.ordinaryCochainFunctor F₂ F₂).map f.op) (q : ℤ) a
  obtain ⟨c, hc, hclass⟩ := (μ.ring X).represents q j a' b
  refine ⟨c, ?_, ?_⟩
  · rw [hc]
    dsimp only [a']
    rw [P202.CupProduct.cocycleValue_pullback]
    rfl
  · rw [P202.CupProduct.hPullback_homologyπ]
    exact hclass.symm

section Shift

variable {M : Type u} [Category.{v} M] [HasZeroMorphisms M] [HasZeroObject M]

private abbrev rise (j : ℕ) : (up ℕ).Embedding (up ℕ) := embeddingUp'Add (1 : ℕ) j

private def shiftedAt {C D : CochainComplex M ℕ} (j : ℕ)
    (a : ∀ q, C.X q ⟶ D.X (q+j)) (n : ℕ) :
    (C.extend (rise j)).X n ⟶ D.X n :=
  if h : j ≤ n then
    let e : n-j+j = n := Nat.sub_add_cancel h
    (C.extendXIso (rise j) e).hom ≫ a (n-j) ≫ eqToHom (congrArg D.X e)
  else 0

private theorem shiftedAt_rise {C D : CochainComplex M ℕ} (j : ℕ)
    (a : ∀ q, C.X q ⟶ D.X (q+j)) (q : ℕ) :
    shiftedAt j a (q+j) = (C.extendXIso (rise j) (i := q) rfl).hom ≫ a q := by
  unfold shiftedAt
  rw [dite_eq_left (by omega : j ≤ q+j)]
  have aux (n : ℕ) (e : n+j = q+j) :
      (C.extendXIso (rise j) e).hom ≫ a n ≫ eqToHom (congrArg D.X e) =
        (C.extendXIso (rise j) (i := q) rfl).hom ≫ a q := by
    have hn := Nat.add_right_cancel e
    subst n
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  exact aux _ _

/-- A degree-raising cochain operator is a degree-zero map from the complex
extended by zero below the shift. -/
def ofShiftedComponents {C D : CochainComplex M ℕ} (j : ℕ)
    (a : ∀ q, C.X q ⟶ D.X (q+j))
    (ha : ∀ q, a q ≫ D.d (q+j) (q+1+j) = C.d q (q+1) ≫ a (q+1)) :
    C.extend (rise j) ⟶ D where
  f := shiftedAt j a
  comm' n n' h := by
    have hn' : n' = n+1 := h.symm
    subst n'
    by_cases hn : j ≤ n
    · obtain ⟨q, rfl⟩ : ∃ q, n = q+j := ⟨n-j, (Nat.sub_add_cancel hn).symm⟩
      have he : q+j+1 = q+1+j := by omega
      rw [he, shiftedAt_rise, shiftedAt_rise]
      change ((C.extendXIso (rise j) (i := q) rfl).hom ≫ a q) ≫ _ =
        (C.extend (rise j)).d (q+j) (q+1+j) ≫
          (C.extendXIso (rise j) (i := q+1) rfl).hom ≫ a (q+1)
      have hd := C.extend_d_eq (rise j)
        (i' := q+j) (j' := q+1+j) (i := q) (j := q+1) rfl rfl
      rw [hd]
      simp only [Category.assoc, ha]
      erw [Iso.inv_hom_id_assoc]
      rfl
    · apply (C.isZero_extend_X (rise j) n (fun i hi => by
        change i+j = n at hi
        omega)).eq_of_src

@[simp] theorem ofShiftedComponents_f {C D : CochainComplex M ℕ} (j : ℕ)
    (a : ∀ q, C.X q ⟶ D.X (q+j))
    (ha : ∀ q, a q ≫ D.d (q+j) (q+1+j) = C.d q (q+1) ≫ a (q+1)) (q : ℕ) :
    (ofShiftedComponents j a ha).f (q+j) =
      (C.extendXIso (rise j) (i := q) rfl).hom ≫ a q :=
  shiftedAt_rise j a q

/-- Assemble degree-raising components into a morphism of cochain grids. -/
def gridMapOfShiftedComponents
    {K L : Geo0702.CoverComplex.Spec.Grid M} (j : ℕ)
    (a : ∀ p q, (K.X p).X q ⟶ (L.X p).X (q+j))
    (hv : ∀ p q, a p q ≫ (L.X p).d (q+j) (q+1+j) =
      (K.X p).d q (q+1) ≫ a p (q+1))
    (hh : ∀ p q, a p q ≫ (L.d p (p+1)).f (q+j) =
      (K.d p (p+1)).f q ≫ a (p+1) q) :
    (((rise j).extendFunctor M).mapHomologicalComplex (up ℕ)).obj K ⟶ L where
  f p := ofShiftedComponents j (a p) (hv p)
  comm' p p' hp := by
    have h : p' = p+1 := hp.symm
    subst p'
    ext n
    by_cases hn : j ≤ n
    · obtain ⟨q, rfl⟩ : ∃ q, n = q+j := ⟨n-j, (Nat.sub_add_cancel hn).symm⟩
      change (ofShiftedComponents j (a p) (hv p)).f (q+j) ≫ (L.d p (p+1)).f (q+j) =
        (extendMap (K.d p (p+1)) (rise j)).f (q+j) ≫
          (ofShiftedComponents j (a (p+1)) (hv (p+1))).f (q+j)
      rw [ofShiftedComponents_f, ofShiftedComponents_f]
      have hd := extendMap_f (K.d p (p+1)) (rise j) (i' := q+j) (i := q) rfl
      rw [hd]
      let e₁ := (K.X p).extendXIso (rise j) (i' := q+j) (i := q) rfl
      let e₂ := (K.X (p+1)).extendXIso (rise j) (i' := q+j) (i := q) rfl
      change (e₁.hom ≫ a p q) ≫ (L.d p (p+1)).f (q+j) =
        (e₁.hom ≫ (K.d p (p+1)).f q ≫ e₂.inv) ≫ e₂.hom ≫ a (p+1) q
      simp only [Category.assoc, hh, Iso.inv_hom_id_assoc]
    · apply ((K.X p).isZero_extend_X (rise j) n (fun i hi => by
        change i+j = n at hi
        omega)).eq_of_src

/-- The cell morphism after transporting from the extended column. -/
theorem gridMapOfShiftedComponents_f
    {K L : Geo0702.CoverComplex.Spec.Grid M} (j : ℕ)
    (a : ∀ p q, (K.X p).X q ⟶ (L.X p).X (q+j))
    (hv : ∀ p q, a p q ≫ (L.X p).d (q+j) (q+1+j) =
      (K.X p).d q (q+1) ≫ a p (q+1))
    (hh : ∀ p q, a p q ≫ (L.d p (p+1)).f (q+j) =
      (K.d p (p+1)).f q ≫ a (p+1) q) (p q : ℕ) :
    ((gridMapOfShiftedComponents j a hv hh).f p).f (q+j) =
      ((K.X p).extendXIso (rise j) (i := q) rfl).hom ≫ a p q :=
  ofShiftedComponents_f j (a p) (hv p) q

end Shift
section CoverCup

open P202Specs.SingularChains (Simplex boundary face)
open P202Specs.AlexanderWhitney (interval intervalInclusion)
open Geo0702.CoverComplex.Spec (C Local LocalSimplex supported horizontal vertical pullback)
open private horizontal_apply vertical_apply pullback_apply_of_injective sorted_emb sortingPerm_point
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

variable {X : TopCat.{u}} {α : Type z} [LinearOrder α] {U : OpenCover X α}

private theorem intervalSupported {S : Set X} {n : ℕ} {s : Simplex X n}
    (hs : supported S s) (a k : ℕ) (h : a+k ≤ n) : supported S (interval s a k h) := by
  rintro _ ⟨x, rfl⟩
  exact hs ⟨(SimplexCategory.toTop₀.map (intervalInclusion a k n h)) x, rfl⟩

set_option maxHeartbeats 500000 in
/-- The restriction of right cup multiplication to one intersection. -/
def localCup {S : Set X} (q j n : ℕ) (h : q+j = n) (b : Cochain F₂ X j) :
    Local F₂ (AbsolutePair X) S q →ₗ[F₂] Local F₂ (AbsolutePair X) S n where
  toFun a := ⟨fun s => a.val ⟨interval s.val 0 q (by omega), intervalSupported s.2 0 q _⟩ *
    b (Finsupp.single (interval s.val q j (by omega)) 1), by
      intro s hs
      let pt : Convexity.StdSimplex ℝ (Fin (n+1)) := default
      exact False.elim (hs ⟨pt, rfl⟩)⟩
  map_add' _ _ := by
    apply Subtype.ext
    funext s
    exact add_mul _ _ _
  map_smul' _ _ := by
    apply Subtype.ext
    funext s
    exact mul_assoc _ _ _

/-- The component of multiplication on the cover cochains at one horizontal degree. -/
def coverCup (U : OpenCover X α) (p q j n : ℕ) (h : q+j = n) (b : Cochain F₂ X j) :
    C F₂ (AbsolutePair X) U p q →ₗ[F₂] C F₂ (AbsolutePair X) U p n :=
  LinearMap.pi fun _ => (localCup q j n h b).comp (LinearMap.proj _)

theorem coverCup_horizontal (U : OpenCover X α) (p q j n : ℕ) (h : q+j = n)
    (b : Cochain F₂ X j) (a : C F₂ (AbsolutePair X) U p q) :
    horizontal (P := AbsolutePair X) F₂ U p n (coverCup U p q j n h b a) =
      coverCup U (p+1) q j n h b (horizontal (P := AbsolutePair X) F₂ U p q a) := by
  funext t
  apply Subtype.ext
  funext s
  rw [horizontal_apply (P := AbsolutePair X) (U := U)]
  simp only [coverCup, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  change _ = (horizontal (P := AbsolutePair X) F₂ U p q a t).1
    ⟨interval s.val 0 q (by omega), intervalSupported s.2 0 q _⟩ *
      b (Finsupp.single (interval s.val q j (by omega)) 1)
  rw [horizontal_apply (P := AbsolutePair X) (U := U), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  exact (mul_assoc _ _ _).symm

private def ambientExtension {S : Set X} {q : ℕ}
    (a : Local F₂ (AbsolutePair X) S q) : Cochain F₂ X q := by
  classical
  exact Finsupp.llift F₂ F₂ F₂ _ fun s => if h : supported S s then a.val ⟨s,h⟩ else 0

private theorem ambientExtension_value {S : Set X} {q : ℕ}
    (a : Local F₂ (AbsolutePair X) S q) (s : LocalSimplex (AbsolutePair X) S q) :
    ambientExtension a (Finsupp.single s.val 1) = a.val s := by
  simp [ambientExtension, s.property]

private theorem ambientExtension_delta (p q : ℕ) (a : C F₂ (AbsolutePair X) U p q)
    (t : Tuple α p) (s : LocalSimplex (AbsolutePair X) (intersection U t) (q+1)) :
    delta F₂ X q (ambientExtension (a t)) (Finsupp.single s.val 1) =
      (vertical (P := AbsolutePair X) F₂ U p q a t).val s := by
  change ambientExtension (a t) (boundary F₂ F₂ X q (Finsupp.single s.val 1)) = _
  rw [P202.SingularChains.boundary_single, vertical_apply (P := AbsolutePair X) (U := U), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  have he := ambientExtension_value (a t) ⟨face i s.val, Geo0702.CoverComplex.Spec.face_supported s.2 i⟩
  rw [he]
  simp

theorem coverCup_vertical (U : OpenCover X α) (p q j : ℕ)
    (b : Cochain F₂ X j) (hb : delta F₂ X j b = 0) (a : C F₂ (AbsolutePair X) U p q) :
    vertical (P := AbsolutePair X) F₂ U p (q+j) (coverCup U p q j (q+j) rfl b a) =
      coverCup U p (q+1) j (q+j+1) (by omega) b (vertical (P := AbsolutePair X) F₂ U p q a) := by
  funext t
  apply Subtype.ext
  funext s
  have he := P202.CupProduct.cup_boundary_left F₂ X q j (ambientExtension (a t)) b hb
  have h := congrArg (fun c : Cochain F₂ X (q+j+1) => c (Finsupp.single s.val 1)) he
  rw [P202.CupProduct.cast_cup_single] at h
  change _ = cup F₂ X q j (ambientExtension (a t)) b
    (boundary F₂ F₂ X (q+j) (Finsupp.single s.val 1)) at h
  rw [P202.SingularChains.boundary_single, map_sum] at h
  rw [vertical_apply (P := AbsolutePair X) (U := U)]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, P202.CupProduct.cup_single, one_mul]
    have hf := intervalSupported (Geo0702.CoverComplex.Spec.face_supported s.2 i) 0 q (by omega)
    rw [ambientExtension_value (a t) ⟨_, hf⟩]
    simp [coverCup, localCup]
  · have hd := ambientExtension_delta p q a t
      ⟨interval s.val 0 (q+1) (by omega), intervalSupported s.2 0 (q+1) _⟩
    rw [hd]
    rfl

private theorem coverCup_degreeTransport (U : OpenCover X α) (p q j n n' : ℕ)
    (h : q+j = n) (e : n = n') (b : Cochain F₂ X j) :
    ModuleCat.ofHom (coverCup U p q j n h b) ≫
      eqToHom (congrArg (fun k => ModuleCat.of F₂ (C F₂ (AbsolutePair X) U p k)) e) =
      ModuleCat.ofHom (coverCup U p q j n' (h.trans e) b) := by
  subst n'
  simp

open Geo0702.CoverComplex (coverBicomplex column columnMap bicomplexPullback)

/-- Multiplication by a global cocycle makes a morphism of cover grids
from the vertical shift. -/
def coverCupGrid (U : OpenCover X α) (j : ℕ) (b : Cochain F₂ X j)
    (hb : delta F₂ X j b = 0) :
    (((rise j).extendFunctor _).mapHomologicalComplex (up ℕ)).obj
      (coverBicomplex F₂ (P := AbsolutePair X) U) ⟶ coverBicomplex F₂ (P := AbsolutePair X) U :=
  gridMapOfShiftedComponents j
    (fun p q => ModuleCat.ofHom (coverCup U p q j (q+j) rfl b))
    (by
      intro p q
      change ModuleCat.ofHom (coverCup U p q j (q+j) rfl b) ≫
        (column F₂ (P := AbsolutePair X) U p).d (q+j) (q+1+j) =
        (column F₂ (P := AbsolutePair X) U p).d q (q+1) ≫
          ModuleCat.ofHom (coverCup U p (q+1) j (q+1+j) rfl b)
      have he : q+j+1 = q+1+j := by omega
      simp only [column, CochainComplex.of_d]
      rw [CochainComplex.of.d, dite_eq_left he, ← Category.assoc]
      have hv : ModuleCat.ofHom (coverCup U p q j (q+j) rfl b) ≫
          ModuleCat.ofHom (vertical (P := AbsolutePair X) F₂ U p (q+j)) =
          ModuleCat.ofHom (vertical (P := AbsolutePair X) F₂ U p q) ≫
            ModuleCat.ofHom (coverCup U p (q+1) j (q+j+1) he.symm b) := by
        apply ModuleCat.hom_ext
        ext a : 1
        exact coverCup_vertical U p q j b hb a
      rw [hv, Category.assoc]
      exact congrArg (fun x => ModuleCat.ofHom (vertical (P := AbsolutePair X) F₂ U p q) ≫ x)
        (coverCup_degreeTransport U p (q+1) j (q+j+1) (q+1+j) he.symm he b))
    (by
      intro p q
      simp only [coverBicomplex, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      ext a : 1
      exact coverCup_horizontal U p q j (q+j) rfl b a)

/-- The component from the shifted base grid to the inverse-image grid. -/
def projectiveGridComponent {Y : TopCat.{u}} (f : X ⟶ Y) (U : OpenCover Y α) (j : ℕ)
    (b : Cochain F₂ X j) (hb : delta F₂ X j b = 0) :
    (((rise j).extendFunctor _).mapHomologicalComplex (up ℕ)).obj
      (coverBicomplex F₂ (P := AbsolutePair Y) U) ⟶
      coverBicomplex F₂ (P := AbsolutePair X) (inverseImageCover f U) :=
  (((rise j).extendFunctor _).mapHomologicalComplex (up ℕ)).map
      (bicomplexPullback (R := F₂) (inverseImageSubordinate f U)) ≫
    coverCupGrid (inverseImageCover f U) j b hb

/-- After identifying the shifted cell with the original cell, the
component is the ordinary cover pullback followed by right cup. -/
theorem projectiveGridComponent_f {Y : TopCat.{u}} (f : X ⟶ Y) (U : OpenCover Y α)
    (j : ℕ) (b : Cochain F₂ X j) (hb : delta F₂ X j b = 0) (p q : ℕ) :
    let e := ((coverBicomplex F₂ (P := AbsolutePair Y) U).X p).extendXIso
      (rise j) (i := q) (i' := q+j) rfl
    ((projectiveGridComponent f U j b hb).f p).f (q+j) =
      e.hom ≫ ModuleCat.ofHom (pullback F₂ (inverseImageSubordinate f U) p q) ≫
        ModuleCat.ofHom (coverCup (inverseImageCover f U) p q j (q+j) rfl b) := by
  let g := bicomplexPullback (R := F₂) (inverseImageSubordinate f U)
  change (extendMap (g.f p) (rise j)).f (q+j) ≫
      ((coverCupGrid (inverseImageCover f U) j b hb).f p).f (q+j) = _
  rw [extendMap_f (g.f p) (rise j) (i' := q+j) (i := q) rfl]
  have hc : ((coverCupGrid (inverseImageCover f U) j b hb).f p).f (q+j) =
      (((coverBicomplex F₂ (P := AbsolutePair X) (inverseImageCover f U)).X p).extendXIso
        (rise j) (i := q) (i' := q+j) rfl).hom ≫
          ModuleCat.ofHom (coverCup (inverseImageCover f U) p q j (q+j) rfl b) :=
    by
      erw [coverCupGrid, gridMapOfShiftedComponents_f]
      rfl
  rw [hc]
  repeat erw [Category.assoc]
  erw [Iso.inv_hom_id_assoc]
  all_goals rfl

theorem projectiveGridComponent_f_below {Y : TopCat.{u}} (f : X ⟶ Y) (U : OpenCover Y α)
    (j : ℕ) (b : Cochain F₂ X j) (hb : delta F₂ X j b = 0) (p n : ℕ) (hn : n < j) :
    ((projectiveGridComponent f U j b hb).f p).f n = 0 := by
  apply (((coverBicomplex F₂ (P := AbsolutePair Y) U).X p).isZero_extend_X (rise j) n
    (fun i hi => by change i+j = n at hi; omega)).eq_of_src

/-- Identity on the cover indices leaves the tuple and its ordering unchanged. -/
theorem inverseImagePullback_apply {Y : TopCat.{u}} (f : X ⟶ Y) (U : OpenCover Y α)
    (p q : ℕ) (a : C F₂ (AbsolutePair Y) U p q) (t : Tuple α p)
    (s : LocalSimplex (AbsolutePair X) (intersection (inverseImageCover f U) t) q) :
    (pullback F₂ (inverseImageSubordinate f U) p q a t).val s =
      (a t).val ⟨Geo0702.CoverComplex.Spec.mapSimplex f s.val,
        Geo0702.CoverComplex.Spec.map_supported f (by
          rw [intersection_inverseImage f U p t]
          exact fun _ hx => hx) s.property⟩ := by
  rw [pullback_apply_of_injective (inverseImageSubordinate f U) a t t.injective]
  change (Equiv.Perm.sign (Geo0702.CoverComplex.Spec.sortingPerm t t.injective) : ℤ) •
    (a (Geo0702.CoverComplex.Spec.sorted t t.injective)).val _ = _
  have hs : Geo0702.CoverComplex.Spec.sortingPerm t t.injective = 1 := by
    ext i : 1
    apply t.injective
    simpa only [sorted_emb, Equiv.Perm.one_apply] using sortingPerm_point t t.injective i
  simp only [hs, map_one, Units.val_one, one_zsmul]
  have eval_eq (l : Tuple α p) (hl : l = t)
      (s' : LocalSimplex (AbsolutePair Y) (intersection U l) q)
      (he : s'.val = Geo0702.CoverComplex.Spec.mapSimplex f s.val) :
      (a l).val s' = (a t).val ⟨_, Geo0702.CoverComplex.Spec.map_supported f (by
        rw [intersection_inverseImage f U p t]
        exact fun _ hx => hx) s.property⟩ := by
    subst l
    exact congrArg (a t).val (Subtype.ext he)
  exact eval_eq _ (sorted_emb t) _ rfl

/-- The canonical grid has the required local simplex values and differentials. -/
def coverCoordinates (U : OpenCover X α) :
    Coordinates U (coverBicomplex F₂ (P := AbsolutePair X) U) where
  cell _ _ := Iso.refl _
  horizontal p q := by
    simp only [Iso.refl_hom]
    erw [Category.id_comp, Category.comp_id]
    simp [coverBicomplex, columnMap, Geo0702.CoverComplex.horizontal]
    rfl
  vertical p q := by simp [coverBicomplex, column]

/-- The concrete component acts on the same tuple by the singular front/back formula. -/
theorem projectiveGridComponent_model {Y : TopCat.{u}} (f : X ⟶ Y) (U : OpenCover Y α)
    (j : ℕ) (b : Cycle X j) :
    ComponentModel (coverCoordinates U) (coverCoordinates (inverseImageCover f U)) j b
      (projectiveGridComponent f U j (cocycleValue F₂ X j b)
        (P202.CupProduct.cocycleValue_delta F₂ X j b)) := by
  refine ⟨projectiveGridComponent_f_below f U j _ _, ?_⟩
  intro p q a t s
  dsimp only [coverCoordinates, Iso.refl_hom, Iso.refl_inv]
  erw [Category.id_comp, Category.comp_id, projectiveGridComponent_f, Iso.inv_hom_id_assoc]
  change (coverCup (inverseImageCover f U) p q j (q+j) rfl (cocycleValue F₂ X j b)
      (pullback F₂ (inverseImageSubordinate f U) p q a) t).val s = _
  change (pullback F₂ (inverseImageSubordinate f U) p q a t).val
      ⟨interval s.val 0 q (by omega), intervalSupported s.property 0 q _⟩ * _ = _
  rw [inverseImagePullback_apply]
  rfl

/-- Sum the shifted pullback-and-cup operators for any chosen cocycles. -/
def projectiveGridMapOfCycles {Y : TopCat.{u}} (f : X ⟶ Y) (U : OpenCover Y α)
    (r : ℕ) (b : ∀ j : Fin r, Cycle X j.val) :
    Geo0702.TotalComparison.shiftedGridSum r
      (fun _ => coverBicomplex F₂ (P := AbsolutePair Y) U) Fin.val ⟶
      coverBicomplex F₂ (P := AbsolutePair X) (inverseImageCover f U) :=
  ∑ j : Fin r, Pi.π _ j ≫ projectiveGridComponent f U j.val
    (cocycleValue F₂ X j.val (b j)) (P202.CupProduct.cocycleValue_delta F₂ X j.val (b j))

/-- Choose representatives of the powers and form their shifted sum. -/
def projectiveGridMap {Y : TopCat.{u}} (f : X ⟶ Y) (U : OpenCover Y α)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (r : ℕ) :
    Geo0702.TotalComparison.shiftedGridSum r
      (fun _ => coverBicomplex F₂ (P := AbsolutePair Y) U) Fin.val ⟶
      coverBicomplex F₂ (P := AbsolutePair X) (inverseImageCover f U) :=
  projectiveGridMapOfCycles f U r (fun j => powerRepresentative (μ.ring X) x j.val)

/-- In each cell the map is the sum of the component maps applied after
projection to their shifted summands. -/
theorem projectiveGridMapOfCycles_f {Y : TopCat.{u}} (f : X ⟶ Y) (U : OpenCover Y α)
    (r : ℕ) (b : ∀ j : Fin r, Cycle X j.val) (p n : ℕ) :
    ((projectiveGridMapOfCycles f U r b).f p).f n =
      ∑ j : Fin r, (((Pi.π (fun i : Fin r => Geo0702.TotalComparison.shiftedGrid i.val
          (coverBicomplex F₂ (P := AbsolutePair Y) U)) j).f p).f n) ≫
        ((projectiveGridComponent f U j.val (cocycleValue F₂ X j.val (b j))
          (P202.CupProduct.cocycleValue_delta F₂ X j.val (b j))).f p).f n := by
  let M := ModuleCat.{max u z} F₂
  let ev := HomologicalComplex.eval (CochainComplex M ℕ) (up ℕ) p ⋙
    HomologicalComplex.eval M (up ℕ) n
  change ev.map (∑ j : Fin r, Pi.π _ j ≫ projectiveGridComponent f U j.val
    (cocycleValue F₂ X j.val (b j)) (P202.CupProduct.cocycleValue_delta F₂ X j.val (b j))) = _
  erw [Functor.map_sum]
  rfl

theorem projectiveGridMapOfCycles_model {Y : TopCat.{u}} (f : X ⟶ Y) (U : OpenCover Y α)
    (r : ℕ) (b : ∀ j : Fin r, Cycle X j.val) :
    GridModel (coverCoordinates U) (coverCoordinates (inverseImageCover f U)) b
      (projectiveGridMapOfCycles f U r b) :=
  ⟨_, fun j => projectiveGridComponent_model f U j.val (b j), rfl⟩

theorem projectiveGridMap_model {Y : TopCat.{u}} (f : X ⟶ Y) (U : OpenCover Y α)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (r : ℕ) :
    ProjectiveGridModel (coverCoordinates U) (coverCoordinates (inverseImageCover f U)) μ x
      (projectiveGridMap f U μ x r) :=
  ⟨_, fun j => powerRepresentative_class (μ.ring X) x j.val,
    projectiveGridMapOfCycles_model f U r _⟩

end CoverCup

theorem gridOperator : Specs.Geo0702.Spin.ProjectiveGridOperator.gridOperator_type.{u,z} := by
  intro X Y α _ f U
  refine ⟨_, _, coverCoordinates U, coverCoordinates (inverseImageCover f U), ?_⟩
  intro r b
  exact ⟨projectiveGridMapOfCycles f U r b, projectiveGridMapOfCycles_model f U r b⟩

theorem projectiveGridOperator :
    Specs.Geo0702.Spin.ProjectiveGridOperator.projectiveGridOperator_type.{u,z} := by
  intro X Y α _ f U
  refine ⟨_, _, coverCoordinates U, coverCoordinates (inverseImageCover f U), ?_⟩
  intro μ x r
  exact ⟨projectiveGridMap f U μ x r, projectiveGridMap_model f U μ x r⟩

end Geo0702.Spin.ProjectiveGridOperator
