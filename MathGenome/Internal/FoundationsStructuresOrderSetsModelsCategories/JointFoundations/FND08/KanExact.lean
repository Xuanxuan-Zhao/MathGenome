import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanExact
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanProduct
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.BasedTests
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

noncomputable section
open SSet.modelCategoryQuillen
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
open Specs.JointFoundations.FND08.KanSequence
namespace JointFoundations.FND08
namespace KSeq
universe u
variable {V W X Y : SSet.{u}} {n : ℕ} {v : V _⦋0⦌} {q : V ⟶ W}
abbrev H (n : ℕ) := (Λ[n+1, Fin.last (n+1)] : SSet.{u})
abbrev B (n : ℕ) := (∂Δ[n] : SSet.{u})
abbrev i (n : ℕ) := BoundaryInclusion.{u} n
abbrev j (n : ℕ) : H.{u} n ⟶ B (n+1) :=
  SSet.Subcomplex.homOfLE (by
    rw [SSet.horn_eq_iSup]
    exact iSup_le fun _ => SSet.face_singleton_compl_le_boundary _)
abbrev k (n : ℕ) := SSet.boundary.ι.{u} (Fin.last (n+1))

lemma overlap {d : ℕ} (x : (Δ[n] : SSet.{u}) _⦋d⦌) :
    (face n).app _ x ∈ (Λ[n+1, Fin.last (n+1)]).obj _ ↔ x ∈ ∂Δ[n].obj _ := by
  rw [SSet.mem_horn_iff_notMem_range, SSet.mem_boundary_iff_notMem_range]
  change (∃ a, ∃ (_ : a ≠ Fin.last (n+1)), a ∉ Set.range (fun z => (Fin.last (n+1)).succAbove (x z))) ↔ _
  simp only [Fin.succAbove_last_apply]
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨a.castPred ha, ?_⟩
    rintro ⟨z,hz⟩
    exact he ⟨z, by dsimp; rw [hz, Fin.castSucc_castPred]⟩
  · rintro ⟨a, ha⟩
    refine ⟨a.castSucc, Fin.castSucc_ne_last _, ?_⟩
    rintro ⟨z,hz⟩
    exact ha ⟨z, Fin.castSucc_injective _ hz⟩

def t (n : ℕ) : B.{u} n ⟶ H n :=
  SSet.Subcomplex.lift (i n ≫ face n) (by
    rintro ⟨⟨d⟩⟩ _ ⟨x,rfl⟩
    exact (overlap x.val).mpr x.property)

lemma glue (n : ℕ) : IsPushout (t.{u} n) (i n) (j n) (k n) where
  w := rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨d⟩⟩ => by
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).symm (IsPushout.isColimit ?_)
    refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
    · rw [Types.isPullback_iff]
      refine ⟨rfl, fun x y h => Subtype.ext h.2, ?_⟩
      intro x y h
      have e : x.val = (face n).app _ y := congrArg Subtype.val h
      exact ⟨⟨y, (overlap y).mp (e ▸ x.property)⟩, Subtype.ext e.symm, rfl⟩
    · apply Set.eq_univ_of_forall
      intro x
      by_cases h : x.val ∈ (Λ[n+1, Fin.last (n+1)]).obj _
      · exact Or.inl ⟨⟨_,h⟩,rfl⟩
      · right
        obtain ⟨a,ha⟩ := (SSet.mem_boundary_iff_notMem_range x.val).mp x.property
        have he : a = Fin.last (n+1) := by
          by_contra hn
          exact h ((SSet.mem_horn_iff_notMem_range _ _).mpr ⟨a, hn, ha⟩)
        subst a
        have hx : x.val ∈ (SSet.Subcomplex.range (face n)).obj _ := by
          unfold face
          rw [SSet.stdSimplex.range_δ]
          simpa using ha
        obtain ⟨y,hy⟩ := hx
        exact ⟨y, Subtype.ext hy⟩
    · intro x y _ _ h
      exact (CategoryTheory.mono_iff_injective ((face.{u} n).app (Opposite.op ⦋d⦌))).mp
        inferInstance (congrArg Subtype.val h))⟩

abbrev I := (Δ[1] : SSet.{u})
def z (X : SSet.{u}) : X ⟶ X ⊗ Δ[0] :=
  lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
lemma zinv (X : SSet.{u}) : fst X Δ[0] ≫ z X = 𝟙 _ :=
  CartesianMonoidalCategory.hom_ext _ _ rfl SSet.stdSimplex.ext₀

def ep (X : SSet.{u}) (e : Fin 2) : X ⟶ X ⊗ I := z X ≫ X ◁ SSet.stdSimplex.δ e
@[reassoc] lemma ep_nat (f : X ⟶ Y) (e : Fin 2) :
    ep X e ≫ f ▷ I = f ≫ ep Y e := rfl
@[reassoc] lemma ep_fst (X : SSet.{u}) (e : Fin 2) : ep X e ≫ fst _ _ = 𝟙 _ := rfl
lemma ep1 (X : SSet.{u}) : ep X 1 = SSet.ι₀ := by
  unfold ep; rw [SSet.stdSimplex.δ_one_eq_const]; rfl
lemma ep0 (X : SSet.{u}) : ep X 0 = SSet.ι₁ := by
  unfold ep; rw [SSet.stdSimplex.δ_zero_eq_const]; rfl

lemma product {A C : SSet.{u}} (a : A ⟶ X) (c : C ⟶ Y)
    (p : V ⟶ W)
    (hp : ∀ s : (curriedTensor SSet).PushoutObjObj a c, HasLiftingProperty s.ι p)
    (f : X ⊗ C ⟶ V) (g : A ⊗ Y ⟶ V) (b : X ⊗ Y ⟶ W)
    (w : a ▷ C ≫ f = A ◁ c ≫ g)
    (hf : f ≫ p = X ◁ c ≫ b) (hg : g ≫ p = a ▷ Y ≫ b) :
    ∃ l : X ⊗ Y ⟶ V, X ◁ c ≫ l = f ∧ a ▷ Y ≫ l = g ∧ l ≫ p = b := by
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) a c
  have := hp s
  let m := s.isPushout.desc f g w
  have hm : s.inl ≫ m = f := s.isPushout.inl_desc _ _ _
  have hn : s.inr ≫ m = g := s.isPushout.inr_desc _ _ _
  have sq : CommSq m s.ι p b := by
    constructor
    apply s.hom_ext
    · rw [← Category.assoc, hm, s.inl_ι_assoc]; exact hf
    · rw [← Category.assoc, hn, s.inr_ι_assoc]; exact hg
  exact ⟨sq.lift, (s.inl_ι_assoc _).symm.trans (by rw [sq.fac_left, hm]),
    (s.inr_ι_assoc _).symm.trans (by rw [sq.fac_left, hn]), sq.fac_right⟩

lemma extend (hq : IsKanFibration q) (a : X ⟶ Y) [Mono a] (e : Fin 2)
    (f : Y ⟶ V) (g : X ⊗ I ⟶ V) (b : Y ⊗ I ⟶ W)
    (w : a ≫ f = ep X e ≫ g)
    (hf : f ≫ q = ep Y e ≫ b) (hg : g ≫ q = a ▷ I ≫ b) :
    ∃ l : Y ⊗ I ⟶ V, ep Y e ≫ l = f ∧ a ▷ I ≫ l = g ∧ l ≫ q = b := by
  obtain ⟨l,hl,hl',hl''⟩ := product a (SSet.stdSimplex.δ e) q
    (kanHomotopyExtension a q hq e) (fst _ _ ≫ f) g b (by
      rw [whiskerRight_fst_assoc, w]; unfold ep
      rw [Category.assoc, ← Category.assoc, zinv, Category.id_comp]) (by
      rw [Category.assoc, hf]; unfold ep
      rw [Category.assoc, ← Category.assoc, zinv, Category.id_comp]) hg
  exact ⟨l, by unfold ep; rw [Category.assoc, hl]; rfl, hl', hl''⟩

lemma hornzero : horn.{u} 0 = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  apply SSet.horn.hom_ext
  intro a ha
  have : a = 0 := by revert ha; fin_cases a <;> decide
  subst a
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
  change SSet.horn.ι _ _ ha ≫ _ = _ ≫ _
  unfold horn Specs.JointFoundations.FND08.HornInclusion
  rw [SSet.horn.ι_ι, SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]

lemma ends (hq : IsKanFibration q) (f g : Δ[n+1] ⟶ V) (b : Δ[n+1] ⊗ I ⟶ W)
    (hf : horn n ≫ f = SSet.const v) (hg : horn n ≫ g = SSet.const v)
    (wf : f ≫ q = ep _ 1 ≫ b) (wg : g ≫ q = ep _ 0 ≫ b)
    (hb : horn n ▷ I ≫ b = SSet.const (base q v)) :
    ∃ l : Δ[n+1] ⊗ I ⟶ V, ep _ 1 ≫ l = f ∧ ep _ 0 ≫ l = g ∧
      horn n ▷ I ≫ l = SSet.const v ∧ l ≫ q = b := by
  let X := (Δ[n+1] : SSet.{u})
  have s : IsPushout (X ◁ t 0) (X ◁ i 0) (X ◁ j 0) (X ◁ k 0) :=
    (tensorLeft X).map_isPushout (glue 0)
  have w : X ◁ t 0 ≫ fst _ _ ≫ g = X ◁ i 0 ≫ fst _ _ ≫ f := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
    have h := x.2.property
    simp [SSet.boundary_zero] at h
  let a := s.desc _ _ w
  have ag : X ◁ j 0 ≫ a = fst _ _ ≫ g := s.inl_desc _ _ w
  have af : X ◁ k 0 ≫ a = fst _ _ ≫ f := s.inr_desc _ _ w
  have h0 : X ◁ horn 0 = fst _ _ ≫ ep X 0 := by
    rw [hornzero, ep0]; rfl
  have h1 : X ◁ face 0 = fst _ _ ≫ ep X 1 := by
    change X ◁ SSet.stdSimplex.δ (1 : Fin 2) = _
    rw [SSet.stdSimplex.δ_one_eq_const, ep1]; rfl
  have hc : horn n ▷ B 1 ≫ a = H n ◁ i 1 ≫ SSet.const v := by
    apply ((tensorLeft (H n)).map_isPushout (glue 0)).hom_ext
    · change H n ◁ j 0 ≫ _ = H n ◁ j 0 ≫ _
      rw [← Category.assoc, whisker_exchange, Category.assoc, ag,
        whiskerRight_fst_assoc, hg, SSet.comp_const, SSet.comp_const, SSet.comp_const]
    · change H n ◁ k 0 ≫ _ = H n ◁ k 0 ≫ _
      rw [← Category.assoc, whisker_exchange, Category.assoc, af,
        whiskerRight_fst_assoc, hf, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  have ha : a ≫ q = X ◁ i 1 ≫ b := by
    apply s.hom_ext
    · rw [← Category.assoc, ag, Category.assoc, wg, ← Category.assoc, ← h0]; rfl
    · rw [← Category.assoc, af, Category.assoc, wf, ← Category.assoc, ← h1]; rfl
  obtain ⟨l,hl,hl',hl''⟩ := product (horn n) (i 1) q (fun sq =>
    SSet.anodyneExtensions_pushoutObjObjι' sq (SSet.anodyneExtensions.horn_ι _) q
      ((HomotopicalAlgebra.fibration_iff q).mp ((kanFibration_iff_fibration q).mp hq)))
    a (SSet.const v) b hc ha (by rw [hb, SSet.const_comp])
  refine ⟨l, ?_, ?_, hl', hl''⟩
  · calc
      _ = z X ≫ X ◁ k 0 ≫ X ◁ i 1 ≫ l := rfl
      _ = _ := by rw [hl, af]; rfl
  · let u : X ⟶ X ⊗ H 0 := lift (𝟙 X) (SSet.const (SSet.horn.face 1 0 (by decide)))
    calc
      _ = u ≫ X ◁ horn 0 ≫ l := by rw [h0]; rfl
      _ = u ≫ X ◁ j 0 ≫ X ◁ i 1 ≫ l := rfl
      _ = _ := by rw [hl, ag]; rfl

def zero (v : V _⦋0⦌) (n : ℕ) : Rep v n := ⟨SSet.const v,rfl⟩
lemma zero_cls (v : V _⦋0⦌) (n : ℕ) : cls v n (zero v n) = basedPoint v n := by
  cases n with
  | succ m => exact basedClass_const _ _
  | zero => exact congrArg (SSet.π₀.mk (X := V)) (SSet.yonedaEquiv_const v)

def post {w : W _⦋0⦌} (q : V ⟶ W) (h : q.app _ v = w) (x : Rep v n) : Rep w n :=
  ⟨x.val ≫ q, by rw [← Category.assoc, x.property, SSet.const_comp, h]⟩
lemma map_cls {w : W _⦋0⦌} (q : V ⟶ W) (h : q.app _ v = w) (x : Rep v n) :
    basedMap v q h n (cls v n x) = cls w n (post q h x) := by
  cases n with
  | succ m => exact basedMap_class v q h x
  | zero =>
    apply congrArg (SSet.π₀.mk (X := W)) (a₁ := q.app _ (SSet.yonedaEquiv x.val))
      (a₂ := SSet.yonedaEquiv (x.val ≫ q))
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

def vertex (v x : V _⦋0⦌) : Rep v 0 := ⟨SSet.const x, SSet.boundary.hom_ext₀⟩
lemma surj (v : V _⦋0⦌) (n : ℕ) : Function.Surjective (cls v n) := by
  cases n with
  | succ m => exact basedClass_surjective _ _
  | zero =>
    intro c
    obtain ⟨x,rfl⟩ := SSet.π₀.mk_surjective (X := V) c
    exact ⟨vertex v x, congrArg (SSet.π₀.mk (X := V)) (SSet.yonedaEquiv_const x)⟩

def Step (a b : Rep v n) : Prop :=
  ∃ h : Δ[n] ⊗ I ⟶ V, ep _ 1 ≫ h = a.val ∧ ep _ 0 ≫ h = b.val ∧
    i n ▷ I ≫ h = SSet.const v

lemma epsnd (e : Fin 2) : ep (Δ[0] : SSet.{u}) e ≫ snd _ _ = SSet.stdSimplex.δ e := by
  change (z Δ[0] ≫ snd _ _) ≫ SSet.stdSimplex.δ e = _
  rw [show z (Δ[0] : SSet.{u}) ≫ snd _ _ = 𝟙 _ from SSet.stdSimplex.ext₀, Category.id_comp]

lemma sound {a b : Rep v n} (s : Step a b) : cls v n a = cls v n b := by
  obtain ⟨h,ha,hb,hc⟩ := s
  cases n with
  | succ m =>
    apply (basedClass_eq_iff v a b).mpr
    apply Relation.EqvGen.rel
    rw [ep1] at ha
    rw [ep0] at hb
    exact ⟨h,ha,hb,by rw [a.property,SSet.comp_const]; exact hc⟩
  | zero =>
    let u : I ⟶ Δ[0] ⊗ I := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
    have hu (e : Fin 2) : SSet.stdSimplex.δ e ≫ u = ep _ e :=
      CartesianMonoidalCategory.hom_ext _ _ SSet.stdSimplex.ext₀ (epsnd e).symm
    change SSet.π₀.mk (X := V) (SSet.yonedaEquiv a.val) =
      SSet.π₀.mk (X := V) (SSet.yonedaEquiv b.val)
    rw [← ha, ← hb, ← hu, ← hu, Category.assoc, Category.assoc,
      SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact SSet.π₀.sound (SSet.Edge.mk' _)

lemma chain {a b : Rep v n} (h : cls v n a = cls v n b) : Relation.EqvGen Step a b := by
  cases n with
  | succ m =>
    have e := (basedClass_eq_iff v a b).mp h
    clear h
    induction e with
    | rel x y s =>
      obtain ⟨H,h₀,h₁,hb⟩ := s
      rw [x.property, SSet.comp_const] at hb
      exact .rel _ _ ⟨H, by rw [ep1]; exact h₀, by rw [ep0]; exact h₁, hb⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ l r => exact .trans _ _ _ l r
  | zero =>
    have aux (x y : V _⦋0⦌) (e : SameComponent x y) :
        Relation.EqvGen Step (vertex v x) (vertex v y) := by
      induction e with
      | rel x y s =>
        obtain ⟨z,rfl,rfl⟩ := s.some
        refine .rel _ _ ⟨snd _ _ ≫ SSet.yonedaEquiv.symm z, ?_, ?_, ?_⟩
        · rw [← Category.assoc, epsnd]
          rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]; rfl
        · rw [← Category.assoc, epsnd]
          rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]; rfl
        · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
          have hp := p.1.property
          simp [SSet.boundary_zero] at hp
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ l r => exact .trans _ _ _ l r
    have ev (x : Rep v 0) : vertex v (SSet.yonedaEquiv x.val) = x := by
      apply Subtype.ext
      exact (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
    simpa only [ev] using aux _ _ ((component_eq_iff (SSet.yonedaEquiv a.val)
      (SSet.yonedaEquiv b.val)).mp h)

@[reassoc] lemma incq (q : V ⟶ W) (v : V _⦋0⦌) :
    (fiber q v).ι ≫ q = SSet.const (base q v) := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
  exact x.property

def into (q : V ⟶ W) (v : V _⦋0⦌) (f : X ⟶ V) (h : f ≫ q = SSet.const (base q v)) :
    X ⟶ (fiber q v).toSSet :=
  SSet.Subcomplex.lift f (by
    rintro m _ ⟨x,rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) x)

def restrict (q : V ⟶ W) (v : V _⦋0⦌) (a : Rep v n)
    (h : a.val ≫ q = SSet.const (base q v)) : Rep (mark q v) n :=
  ⟨into q v _ h, by
    rw [← cancel_mono (fiber q v).ι, Category.assoc, SSet.const_comp]
    exact a.property⟩

lemma face_eq {l : Δ[n+1] ⟶ V} (h : horn n ≫ l = SSet.const v) :
    i n ≫ face n ≫ l = SSet.const v := by
  change t n ≫ horn n ≫ l = _
  rw [h, SSet.comp_const]

lemma part {b : Rep v (n+1)} : horn n ≫ b.val = SSet.const v ∧
    face n ≫ b.val = SSet.const v := by
  change j n ≫ i (n+1) ≫ b.val = _ ∧ k n ≫ i (n+1) ≫ b.val = _
  rw [show i _ ≫ b.val = _ from b.property, SSet.comp_const, SSet.comp_const]
  exact ⟨rfl,rfl⟩

lemma full {l : Δ[n+1] ⟶ V} (h : horn n ≫ l = SSet.const v)
    (e : face n ≫ l = SSet.const v) : i (n+1) ≫ l = SSet.const v := by
  apply (glue n).hom_ext
  · rw [SSet.comp_const]; exact h
  · rw [SSet.comp_const]; exact e

variable (q v) in
def Good (b : Rep (base q v) (n+1)) (a : Rep (mark q v) n) : Prop :=
  ∃ l, Lift q v b l ∧ a.val ≫ (fiber q v).ι = face n ≫ l

variable {b c : Rep (base q v) (n+1)} {a d : Rep (mark q v) n}
lemma missing {l : Δ[n+1] ⟶ V} (h : Lift q v b l) :
    ∃ a : Rep (mark q v) n, a.val ≫ (fiber q v).ι = face n ≫ l := by
  exact ⟨restrict q v ⟨_, face_eq h.1⟩ (by
    change (face n ≫ l) ≫ q = _
    rw [Category.assoc, h.2]; exact part.2), rfl⟩

lemma exists_good (hq : IsKanFibration q) (b : Rep (base q v) (n+1)) :
    ∃ a, Good v q b a := by
  have := hq n (Fin.last (n+1))
  have s : CommSq (SSet.const v) (horn n) q b.val :=
    ⟨by rw [SSet.const_comp]; exact part.1.symm⟩
  have hl : Lift q v b s.lift := ⟨s.fac_left, s.fac_right⟩
  obtain ⟨a,ha⟩ := missing hl
  exact ⟨a,_,hl,ha⟩

lemma compare (hq : IsKanFibration q) (h : Step b c)
    (ha : Good v q b a) (hd : Good v q c d) : cls _ _ a = cls _ _ d := by
  obtain ⟨f,hf,fa⟩ := ha
  obtain ⟨g,hg,gd⟩ := hd
  obtain ⟨p,pf,pg,pc⟩ := h
  have ph : horn n ▷ I ≫ p = SSet.const (base q v) := by
    change j n ▷ I ≫ i (n+1) ▷ I ≫ p = _
    rw [pc, SSet.comp_const]
  obtain ⟨l,lf,lg,lh,lp⟩ := ends hq f g p hf.1 hg.1 (hf.2.trans pf.symm) (hg.2.trans pg.symm) ph
  have he : (face n ▷ I ≫ l) ≫ q = SSet.const (base q v) := by
    rw [Category.assoc, lp]
    change k n ▷ I ≫ i (n+1) ▷ I ≫ p = _
    rw [pc,SSet.comp_const]
  apply sound
  refine ⟨into q v _ he, ?_, ?_, ?_⟩
  · rw [← cancel_mono (fiber q v).ι, Category.assoc, fa]
    change ep _ 1 ≫ face n ▷ I ≫ l = _
    rw [ep_nat_assoc, lf]
  · rw [← cancel_mono (fiber q v).ι, Category.assoc, gd]
    change ep _ 0 ≫ face n ▷ I ≫ l = _
    rw [ep_nat_assoc, lg]
  · rw [← cancel_mono (fiber q v).ι, Category.assoc, SSet.const_comp]
    change t n ▷ I ≫ horn n ▷ I ≫ l = SSet.const v
    rw [lh, SSet.comp_const]

lemma unique (hq : IsKanFibration q) (h : cls _ _ b = cls _ _ c)
    (ha : Good v q b a) (hd : Good v q c d) : cls _ _ a = cls _ _ d := by
  have e := chain h
  clear h
  induction e generalizing a d with
  | rel _ _ s => exact compare hq s ha hd
  | refl x =>
    apply compare hq _ ha hd
    exact ⟨fst _ _ ≫ x.val, rfl,rfl,by rw [whiskerRight_fst_assoc,x.property,SSet.comp_const]⟩
  | symm _ _ _ ih => exact (ih hd ha).symm
  | trans _ y _ _ _ l r =>
    obtain ⟨z,hz⟩ := exists_good hq y
    exact (l ha hz).trans (r hz hd)

lemma invariant (P : Rep v n → Prop)
    (move : ∀ (a b : Rep v n) (p : Δ[n] ⊗ I ⟶ V) (e f : Fin 2),
      ep _ e ≫ p = a.val → ep _ f ≫ p = b.val → i n ▷ I ≫ p = SSet.const v →
      P a → P b)
    {a b : Rep v n} (h : cls _ _ a = cls _ _ b) : P a ↔ P b := by
  have e := chain h
  clear h
  induction e with
  | rel x y s =>
    obtain ⟨p,hx,hy,hc⟩ := s
    exact ⟨move x y p 1 0 hx hy hc, move y x p 0 1 hy hx hc⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ l r => exact l.trans r

lemma shift (hq : IsKanFibration q) (x : Rep v n) (y : Rep (base q v) n)
    (h : cls _ _ (post q rfl x) = cls _ _ y) :
    ∃ z : Rep v n, cls _ _ z = cls _ _ x ∧ z.val ≫ q = y.val := by
  let P := fun u : Rep (base q v) n => ∃ z : Rep v n, cls _ _ z = cls _ _ x ∧ z.val ≫ q = u.val
  refine (invariant P ?_ h).mp ⟨x,rfl,rfl⟩
  rintro a b p e f ha hb hc ⟨z,hz,za⟩
  obtain ⟨l,le,lc,lp⟩ := extend hq (i n) e z.val (SSet.const v) p
    (by rw [SSet.comp_const]; exact z.property) (za.trans ha.symm)
    (by rw [hc, SSet.const_comp])
  have bound (r : Fin 2) : i n ≫ ep _ r ≫ l = SSet.const v := by
    rw [← ep_nat_assoc, lc,SSet.comp_const]
  let u (r : Fin 2) : Rep v n := ⟨_,bound r⟩
  have eq : cls _ _ (u 1) = cls _ _ (u 0) := sound ⟨l,rfl,rfl,lc⟩
  refine ⟨u f, ?_, by change (ep _ f ≫ l) ≫ q = _; rw [Category.assoc,lp,hb]⟩
  rw [← hz, ← show u e = z from Subtype.ext le]
  fin_cases e <;> fin_cases f
  · rfl
  · exact eq
  · exact eq.symm
  · rfl

lemma vary (hq : IsKanFibration q) (l : Δ[n+1] ⟶ V) (hl : horn n ≫ l = SSet.const v)
    (p : Δ[n] ⊗ I ⟶ V) (e f : Fin 2) (he : ep _ e ≫ p = face n ≫ l)
    (hc : i n ▷ I ≫ p = SSet.const v)
    (hp : p ≫ q = fst _ _ ≫ face n ≫ l ≫ q) :
    ∃ m : Δ[n+1] ⟶ V, horn n ≫ m = SSet.const v ∧ face n ≫ m = ep _ f ≫ p ∧
      m ≫ q = l ≫ q := by
  have s := (tensorRight I).map_isPushout (glue n)
  have w : t n ▷ I ≫ SSet.const v = i n ▷ I ≫ p := by rw [hc,SSet.comp_const]
  let a := s.desc _ _ w
  have aj : j n ▷ I ≫ a = SSet.const v := s.inl_desc _ _ w
  have ak : k n ▷ I ≫ a = p := s.inr_desc _ _ w
  have ae : i (n+1) ≫ l = ep _ e ≫ a := by
    apply (glue n).hom_ext
    · rw [← ep_nat_assoc, aj, SSet.comp_const]; exact hl
    · rw [← ep_nat_assoc, ak, he]; rfl
  have aq : a ≫ q = i (n+1) ▷ I ≫ fst _ _ ≫ l ≫ q := by
    apply s.hom_ext
    · change j n ▷ I ≫ _ = j n ▷ I ≫ _
      rw [← Category.assoc, aj, whiskerRight_fst_assoc, whiskerRight_fst_assoc]
      change _ = fst _ _ ≫ horn n ≫ l ≫ q
      rw [← Category.assoc (horn n), hl,SSet.const_comp,SSet.const_comp,SSet.comp_const]
    · change k n ▷ I ≫ _ = k n ▷ I ≫ _
      rw [← Category.assoc, ak, whiskerRight_fst_assoc, whiskerRight_fst_assoc]; exact hp
  obtain ⟨L,hL,hA,hQ⟩ := extend hq (i (n+1)) e l a (fst _ _ ≫ l ≫ q) ae rfl aq
  refine ⟨ep _ f ≫ L, ?_, ?_, ?_⟩
  · change j n ≫ i (n+1) ≫ ep _ f ≫ L = _
    rw [← ep_nat_assoc, hA, ← ep_nat_assoc, aj, SSet.comp_const]
  · change k n ≫ i (n+1) ≫ ep _ f ≫ L = _
    rw [← ep_nat_assoc, hA, ← ep_nat_assoc, ak]
  · rw [Category.assoc,hQ]; rfl

lemma good_change (hq : IsKanFibration q) (ha : Good v q b a)
    (h : cls _ _ a = cls _ _ d) : Good v q b d := by
  refine (invariant (Good v q b) ?_ h).mp ha
  rintro x y p e f hx hy hc ⟨l,hl,hx'⟩
  obtain ⟨m,hm,hm',hm''⟩ := vary hq l hl.1 (p ≫ (fiber q v).ι) e f
    (by rw [← Category.assoc, hx, hx'])
    (by rw [← Category.assoc, hc, SSet.const_comp]; rfl)
    (by rw [Category.assoc, incq, SSet.comp_const, hl.2,
          show face n ≫ b.val = _ from part.2, SSet.comp_const])
  exact ⟨m, ⟨hm,hm''.trans hl.2⟩, by rw [hm', ← Category.assoc, hy]⟩

def Bounds (a : Rep v n) : Prop :=
  ∃ l : Δ[n+1] ⟶ V, horn n ≫ l = SSet.const v ∧ face n ≫ l = a.val

lemma bounds_iff [IsKanComplex V] (a : Rep v n) :
    Bounds a ↔ cls _ _ a = basedPoint v n := by
  have hq := (kanFibration_iff_fibration (terminal.from V)).mpr inferInstance
  constructor
  · rintro ⟨l,hl,he⟩
    obtain ⟨p,hp,hp',hc,_⟩ := ends hq l (SSet.const v) (terminal.from _) hl rfl
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [← zero_cls]
    apply sound
    refine ⟨face n ▷ I ≫ p, by rw [ep_nat_assoc,hp,he], by rw [ep_nat_assoc,hp']; rfl, ?_⟩
    change t n ▷ I ≫ horn n ▷ I ≫ p = _
    rw [hc, SSet.comp_const]
  · intro h
    rw [← zero_cls] at h
    refine (invariant Bounds ?_ h).mpr ⟨SSet.const v,rfl,rfl⟩
    rintro x y p e f hx hy hc ⟨l,hl,he⟩
    obtain ⟨m,hm,hm',_⟩ := vary hq l hl p e f (hx.trans he.symm) hc (Subsingleton.elim _ _)
    exact ⟨m,hm,hm'.trans hy⟩

lemma total (hq : IsKanFibration q) (v : V _⦋0⦌) (n : ℕ)
    (x : BasedClasses (base q v) (n+1)) :
    ∃ y : BasedClasses (mark q v) n, ∀ b : Rep (base q v) (n+1), cls _ _ b = x →
      ∀ a, Good v q b a → y = cls _ _ a := by
  obtain ⟨b,rfl⟩ := surj _ _ x
  obtain ⟨a,ha⟩ := exists_good hq b
  exact ⟨cls _ _ a, fun _ h _ hd => unique hq h.symm ha hd⟩

def delta : Connecting.{u} := fun _q hq v n x => (total hq v n x).choose

lemma value (hq : IsKanFibration q) (h : Good v q b a) :
    delta q hq v n (cls _ _ b) = cls _ _ a :=
  (total hq v n _).choose_spec b rfl a h

lemma projected (q : V ⟶ W) (x : Rep v (n+1)) :
    Good v q (post q rfl x) (zero (mark q v) n) :=
  ⟨x.val, ⟨part.1,rfl⟩, by rw [show face n ≫ x.val = _ from part.2]; exact SSet.const_comp _ _⟩

lemma vanishes (hq : IsKanFibration q) (v : V _⦋0⦌) (n : ℕ) (x : BasedClasses v (n+1)) :
    delta q hq v n (basedMap v q rfl (n+1) x) = basedPoint _ _ := by
  obtain ⟨a,rfl⟩ := surj _ _ x
  rw [map_cls, value hq (projected q a), zero_cls]

lemma exactV (hq : IsKanFibration q) (v : V _⦋0⦌) (n : ℕ) (x : BasedClasses v (n+1)) :
    basedMap v q rfl (n+1) x = basedPoint (base q v) _ ↔
      ∃ y, basedMap (mark q v) (fiber q v).ι (w := v) rfl (n+1) y = x := by
  constructor
  · obtain ⟨a,rfl⟩ := surj _ _ x
    rw [map_cls, ← zero_cls]
    intro h
    obtain ⟨z,hz,he⟩ := shift hq a (zero (base q v) _) h
    exact ⟨cls _ _ (restrict q v z he), (map_cls _ rfl _).trans hz⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := surj _ _ y
    erw [map_cls, map_cls, ← zero_cls]
    apply congrArg (cls _ _)
    apply Subtype.ext
    change (a.val ≫ (fiber q v).ι) ≫ q = SSet.const (base q v)
    rw [Category.assoc,incq,SSet.comp_const]

lemma exactW (hq : IsKanFibration q) (v : V _⦋0⦌) (n : ℕ) (x : BasedClasses (base q v) (n+1)) :
    delta q hq v n x = basedPoint _ _ ↔ ∃ y, basedMap v q rfl (n+1) y = x := by
  constructor
  · obtain ⟨b,rfl⟩ := surj _ _ x
    obtain ⟨a,ha⟩ := exists_good hq b
    rw [value hq ha, ← zero_cls]
    intro h
    obtain ⟨l,hl,he⟩ := good_change hq ha h
    have hf : face n ≫ l = SSet.const v := he.symm.trans (SSet.const_comp _ _)
    refine ⟨cls v (n+1) ⟨l, full hl.1 hf⟩, ?_⟩
    rw [map_cls]
    exact congrArg (cls _ _) (Subtype.ext hl.2)
  · rintro ⟨y,rfl⟩
    exact vanishes hq v n y

lemma exactD (hq : IsKanFibration q) (v : V _⦋0⦌) (n : ℕ) [IsKanComplex V]
    (x : BasedClasses (mark q v) n) :
    basedMap (mark q v) (fiber q v).ι (w := v) rfl n x = basedPoint v n ↔
      ∃ y, delta q hq v n y = x := by
  constructor
  · obtain ⟨a,rfl⟩ := surj _ _ x
    erw [map_cls, ← bounds_iff]
    rintro ⟨l,hl,he⟩
    have hb : i (n+1) ≫ l ≫ q = SSet.const (base q v) := by
      apply full
      · rw [← Category.assoc,hl,SSet.const_comp]
      · rw [← Category.assoc,he]
        change (a.val ≫ (fiber q v).ι) ≫ q = _
        rw [Category.assoc,incq,SSet.comp_const]
    exact ⟨cls _ _ ⟨_,hb⟩, value hq ⟨l,⟨hl,rfl⟩,he.symm⟩⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨b,rfl⟩ := surj _ _ y
    obtain ⟨a,ha⟩ := exists_good hq b
    erw [value hq ha, map_cls, ← bounds_iff]
    obtain ⟨l,hl,he⟩ := ha
    exact ⟨l,hl.1,he.symm⟩

end KSeq
open KSeq

theorem kanExact : Specs.JointFoundations.FND08.KanSequence.kanExact.{u} := by
  refine ⟨delta, ?_, ?_⟩
  · intro V W q hq v n
    refine ⟨?_, ?_, exactV hq v n, exactW hq v n, fun _ => exactD hq v n⟩
    · intro b
      obtain ⟨a,l,h,_⟩ := exists_good hq b
      refine ⟨⟨l,h⟩, ?_⟩
      intro m hm
      obtain ⟨d,hd⟩ := missing hm
      exact ⟨d,hd,value hq ⟨m,hm,hd⟩⟩
    · have h := vanishes hq v n (basedPoint v _)
      rwa [basedMap_point] at h
  · intro V W V' W' q r hq hr v v' f g hf h
    have hg : g.app _ (base q v) = base r v' := by
      subst v'
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) v
    have he : ((fiber q v).ι ≫ f) ≫ r = SSet.const (base r v') := by
      rw [Category.assoc, ← h, ← Category.assoc, incq, SSet.const_comp,hg]
    let u := into r v' _ he
    have hu : u.app _ (mark q v) = mark r v' := Subtype.ext hf
    refine ⟨u,hu,hg,rfl,?_⟩
    intro n x
    obtain ⟨b,rfl⟩ := surj _ _ x
    obtain ⟨a,ha⟩ := exists_good hq b
    change basedMap _ u hu n (delta q hq v n (cls _ _ b)) = delta r hr v' n (basedMap _ g hg (n+1) (cls _ _ b))
    erw [value hq ha,map_cls,map_cls]
    symm
    apply value
    obtain ⟨l,hl,ha⟩ := ha
    refine ⟨l ≫ f, ⟨?_,?_⟩,?_⟩
    · rw [← Category.assoc,hl.1,SSet.const_comp,hf]
    · rw [Category.assoc,← h,← Category.assoc,hl.2]; rfl
    · change (a.val ≫ (fiber q v).ι) ≫ f = _
      rw [ha,Category.assoc]

end JointFoundations.FND08
