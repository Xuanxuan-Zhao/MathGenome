import Mathlib.Data.Set.Card
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalResolution
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalCylinders
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSegalLocality
open Mot MotCategoriesComparison Weighted MotMappingEnriched Extension
namespace Pieces
variable {X Y W : SSet.{u}} {p : X ⟶ Y} {b : Y ⟶ W} {c : X ⊗ Δ[1] ⟶ W}

variable (po : IsPushout p ι₀ b c) {m : SimplexCategoryᵒᵖ}
include po in
lemma cases (z : W.obj m) :
    (∃ y, b.app m y = z) ∨ ∃ (x : X.obj m) (t : (Δ[1] : SSet.{u}).obj m),
      t ≠ stdSimplex.const 1 0 m ∧ c.app m (x,t) = z := by
  rcases Types.eq_or_eq_of_isPushout' (po.app m) z with h|⟨⟨x,t⟩,e,h⟩
  · exact .inl h
  · exact .inr ⟨x,t,fun w => h ⟨x,Prod.ext rfl w.symm⟩,e⟩

open Classical in
def decode (po : IsPushout p ι₀ b c) (m : SimplexCategoryᵒᵖ) :
    W.obj m ⟶ Y.obj m ⊕ (X ⊗ Δ[1]).obj m :=
  (po.app m).desc (↾Sum.inl) (↾fun a =>
    if a.2 = stdSimplex.const 1 0 m then Sum.inl (p.app m a.1) else Sum.inr a)
    (by ext x : 3; exact (ite_eq_left rfl).symm)

lemma base (y : Y.obj m) : decode po m (b.app m y) = Sum.inl y := by
  change (b.app m ≫ decode po m) y = _
  rw [decode,(po.app m).inl_desc]
  rfl

lemma wall (x : X.obj m) {t : (Δ[1] : SSet.{u}).obj m}
    (ht : t ≠ stdSimplex.const 1 0 m) :
    decode po m (c.app m (x,t)) = Sum.inr (x,t) := by
  change (c.app m ≫ decode po m) (x,t) = _
  rw [decode,(po.app m).inr_desc]
  exact ite_eq_right ht

structure Part (p : X ⟶ Y) where
  src : X.Subcomplex
  dst : Y.Subcomplex
  compat : ∀ {m} {x : X.obj m}, x ∈ src.obj m → p.app m x ∈ dst.obj m

namespace Part
variable (D : Part p)
def arrow : D.src.toSSet ⟶ D.dst.toSSet :=
  Subcomplex.lift (D.src.ι ≫ p) (by rintro m _ ⟨x,rfl⟩; exact D.compat x.property)

abbrev square := IsPushout.of_hasPushout D.arrow ι₀

def into (po : IsPushout p ι₀ b c) :=
  D.square.desc (D.dst.ι ≫ b) ((D.src.ι ▷ Δ[1]) ≫ c)
    (by rw [← Category.assoc,ι₀_comp_assoc,← po.w]; rfl)

lemma into_base (y : D.dst.toSSet.obj m) :
    (D.into po).app m ((pushout.inl D.arrow ι₀).app m y) = b.app m y.val := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (D.square.inl_desc _ _ _) m) y

lemma into_wall (x : D.src.toSSet.obj m) (t : (Δ[1] : SSet.{u}).obj m) :
    (D.into po).app m ((pushout.inr D.arrow ι₀).app m (x,t)) = c.app m (x.val,t) := by
  change (pushout.inr D.arrow ι₀ ≫ D.into po).app m (x,t) = _
  rw [into,D.square.inr_desc]
  rfl

lemma into_mono : Mono (D.into po) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [CategoryTheory.mono_iff_injective]
  intro x y e
  have q := congrArg (decode po m) e
  rcases cases D.square x with ⟨a,rfl⟩|⟨a,t,ht,rfl⟩ <;>
    rcases cases D.square y with ⟨d,rfl⟩|⟨d,s,hs,rfl⟩
  · rw [into_base,into_base,base,base] at q
    rw [show a = d from Subtype.ext (Sum.inl.inj q)]
  · rw [into_base,into_wall,base,wall po _ hs] at q
    contradiction
  · rw [into_wall,into_base,wall po _ ht,base] at q
    contradiction
  · rw [into_wall,into_wall,wall po _ ht,wall po _ hs] at q
    have h := Sum.inr.inj q
    rw [show a = d from Subtype.ext (congrArg Prod.fst h),show t = s from congrArg Prod.snd h]

def region := Subcomplex.range (D.into po)

lemma mem_base (y : Y.obj m) :
    b.app m y ∈ (D.region po).obj m ↔ y ∈ D.dst.obj m := by
  constructor
  · rintro ⟨z,e⟩
    have q := congrArg (decode po m) e
    rcases cases D.square z with ⟨a,rfl⟩|⟨a,t,ht,rfl⟩
    · rw [into_base,base,base] at q
      rw [← Sum.inl.inj q]
      exact a.property
    · rw [into_wall,wall po _ ht,base] at q
      contradiction
  · intro h
    exact ⟨_,D.into_base po ⟨y,h⟩⟩

lemma mem_wall (x : X.obj m) {t : (Δ[1] : SSet.{u}).obj m}
    (ht : t ≠ stdSimplex.const 1 0 m) :
    c.app m (x,t) ∈ (D.region po).obj m ↔ x ∈ D.src.obj m := by
  constructor
  · rintro ⟨z,e⟩
    have q := congrArg (decode po m) e
    rcases cases D.square z with ⟨a,rfl⟩|⟨a,s,hs,rfl⟩
    · rw [into_base,base,wall po _ ht] at q
      contradiction
    · rw [into_wall,wall po _ hs,wall po _ ht] at q
      rw [← show a.val = x from congrArg Prod.fst (Sum.inr.inj q)]
      exact a.property
  · intro h
    exact ⟨_,D.into_wall po ⟨x,h⟩ t⟩

lemma covered (h : CylinderGood D.arrow) :
    Faces.Covered (Subcomplex.range (ι₁ ≫ c)) (D.region po) := by
  have hm := D.into_mono po
  have hf := freeMono p b c po
  let v := D.src.ι ≫ ι₁ ≫ c
  have eq : Subcomplex.range (ι₁ ≫ c) ⊓ D.region po = Subcomplex.range v := by
    ext m z
    have ht : stdSimplex.const.{u} 1 1 m ≠ stdSimplex.const 1 0 m :=
      fun e => one_ne_zero (congrArg (fun w => stdSimplex.asOrderHom w 0) e)
    constructor
    · rintro ⟨⟨x,rfl⟩,hx⟩
      exact ⟨⟨x,(D.mem_wall po x ht).mp hx⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x.val,rfl⟩,(D.mem_wall po x.val ht).mpr x.property⟩
  unfold Faces.Covered
  rw [eq]
  let g := ι₁ ≫ pushout.inr D.arrow ι₀
  have fac : g ≫ D.into po = v := by
    unfold g into v
    rw [Category.assoc,D.square.inr_desc,ι₁_comp_assoc]
  have le : Subcomplex.range v ≤ D.region po := by
    rintro m _ ⟨x,rfl⟩
    exact ⟨g.app m x,ConcreteCategory.congr_hom (NatTrans.congr_app fac m) x⟩
  refine ⟨le,?_⟩
  apply cancel_anodyne (Subcomplex.toRange v) _ (anodyneExtensions.of_isIso _)
  have e : Subcomplex.toRange v ≫ Subcomplex.homOfLE le =
      g ≫ Subcomplex.toRange (D.into po) := by
    apply (cancel_mono (D.region po).ι).mp
    exact fac.symm
  rw [e]
  have hi : IsIso (Subcomplex.toRange (D.into po)) := by infer_instance
  exact anodyneExtensions.comp_mem _ _ (h _ _ D.square) (anodyneExtensions.of_isIso (Subcomplex.toRange (D.into po)))
end Part

lemma glue {I : Type} (D : Set I → Part p) (J : Finset (Set I))
    (sx : ∀ s t, (D (s ∩ t)).src = (D s).src ⊓ (D t).src)
    (sy : ∀ s t, (D (s ∩ t)).dst = (D s).dst ⊓ (D t).dst)
    (cx : ∀ m (x : X.obj m), ∃ s ∈ J, x ∈ (D s).src.obj m)
    (cy : ∀ m (y : Y.obj m), ∃ s ∈ J, y ∈ (D s).dst.obj m)
    (localGood : ∀ s ∈ J, ∀ t ⊆ s, CylinderGood (D t).arrow) :
    CylinderGood p := by
  intro W b c po
  let F := fun s => (D s).region po
  have eq (s t) : F (s ∩ t) = F s ⊓ F t := by
    ext m z
    change z ∈ (F _).obj m ↔ z ∈ (F s).obj m ∧ z ∈ (F t).obj m
    rcases cases po z with ⟨y,rfl⟩|⟨x,u,hu,rfl⟩
    · simp only [F,Part.mem_base,sy]
      rfl
    · simp only [F,Part.mem_wall po _ _ hu,sx]
      rfl
  have all : J.sup F = ⊤ := by
    apply top_unique
    intro m z _
    rcases cases po z with ⟨y,rfl⟩|⟨x,u,hu,rfl⟩
    · obtain ⟨s,hs,h⟩ := cy m y
      exact (Finset.le_sup (f := F) hs : F s ≤ J.sup F) m ((Part.mem_base po _ _).mpr h)
    · obtain ⟨s,hs,h⟩ := cx m x
      exact (Finset.le_sup (f := F) hs : F s ≤ J.sup F) m ((Part.mem_wall po _ _ hu).mpr h)
  have cov := Faces.finite_union (Subcomplex.range (ι₁ ≫ c)) F eq J
    (fun s hs t ht => Part.covered po _ (localGood s hs t ht))
  rw [all,Faces.Covered,inf_eq_left.mpr le_top] at cov
  have hm := freeMono p b c po
  change anodyneExtensions (Subcomplex.toRange (ι₁ ≫ c) ≫
    Subcomplex.homOfLE cov.choose ≫ (Subcomplex.topIso W).hom)
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
    (anodyneExtensions.comp_mem _ _ cov.choose_spec (anodyneExtensions.of_isIso _))

end Pieces

namespace Panels
open Crossing Pieces
variable {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (N : ℕ) (k : SimplexCategoryᵒᵖ)
abbrev Labels (N : ℕ) := Option (Index ⦋N⦌)
abbrev Source := (partialResolution i ⦋N⦌).obj k
abbrev Target := (prescribedBox i ∂Δ[N].ι).obj k
abbrev out := (boxMap i ∂Δ[N].ι).app k
abbrev proj := (partialProjection i N).app k

variable {m : SimplexCategoryᵒᵖ}

def active (x : (Source i N k).obj m) : Set (Fin 3 × Index ⦋N⦌) :=
  Crossing.support (i := i) (n := ⦋N⦌) (k := k) (m := m.unop) x.val

def src (s : Set (Labels N)) : (Source i N k).Subcomplex where
  obj _ := {x | ∀ y ∈ active i N k x, some y.2 ∈ s ∧ (y.1 = 1 → none ∈ s)}
  map f x hx _ hy := hx _ (support_restrict x.val f.unop hy)

def dst (s : Set (Labels N)) : (Target i N k).Subcomplex where
  obj m := {x | (none ∈ s ∨ ∃ y, i.app k y = ((out i N k).app m x).1) ∧
    ∀ j, some ((stdSimplex.objEquiv ((out i N k).app m x).2).toOrderHom j) ∈ s}
  map := by
    intro m l f x hx
    simp only [Set.mem_preimage,Set.mem_ofPred_eq] at *
    erw [NatTrans.naturality_apply (out i N k) f x]
    exact ⟨hx.1,fun j => hx.2 (f.unop.toOrderHom j)⟩

lemma compatible (s : Set (Labels N)) {x : (Source i N k).obj m}
    (h : x ∈ (src i N k s).obj m) : (proj i N k).app m x ∈ (dst i N k s).obj m := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (partialMap_fac i N k) m) x
  change (out i N k).app m ((proj i N k).app m x) =
    ((projection i ⦋N⦌).app k).app m x.val at e
  change (_ ∨ ∃ y, i.app k y = ((out i N k).app m _).1) ∧
    ∀ j, some ((stdSimplex.objEquiv ((out i N k).app m _).2).toOrderHom j) ∈ s
  rw [e]
  obtain ⟨x,hx⟩ := x
  induction x using Quot.ind with
  | _ z =>
    constructor
    · by_cases hn : none ∈ s
      · exact Or.inl hn
      have no : ∀ y ∈ z.support, y.1 ≠ 1 := fun y hy w => hn ((h y hy).2 w)
      have w := active_last z.h z.lo 0
      let a := (flagTime _ z.h z.lo).toOrderHom 0
      have ha : z.t.toOrderHom a = 0 :=
        (show ∀ v : Fin 3, v ≠ 1 → cut.toOrderHom v = 0 → v = 0 by decide) _
          (no _ ⟨a,w,rfl⟩) (time_spec _ z.h z.lo 0).1.2
      obtain ⟨y,hy⟩ := z.x.property (le_antisymm
        ((z.t.toOrderHom.monotone ((z.h.2 0).2.2 (time_spec _ z.h z.lo 0).1.1).1).trans_eq ha)
        (Fin.zero_le _))
      exact Or.inr ⟨A.map (z.F.map (homOfLE (leEnds z.h)) ≫ z.out) y,by
        rw [NatTrans.naturality_apply,hy]; rfl⟩
    · intro j
      exact (h _ ⟨_,active_last z.h z.lo j,rfl⟩).1

def panel (s : Set (Labels N)) : Part (proj i N k) :=
  ⟨src i N k s,dst i N k s,fun h => compatible i N k s h⟩

omit [Mono i] in
lemma target_known (x : (Target i N k).obj m) :
    (∃ y, i.app k y = ((out i N k).app m x).1) ∨
    ¬ Function.Surjective (stdSimplex.objEquiv ((out i N k).app m x).2).toOrderHom := by
  let f := horiz i (∂Δ[N] : SSet)
  let g := vert A ∂Δ[N].ι
  rcases Types.eq_or_eq_of_isPushout (((IsPushout.of_hasPushout f g).app k).app m) x with
    ⟨a,rfl⟩|⟨a,rfl⟩
  · have e : pushout.inl f g ≫ boxMap i ∂Δ[N].ι = vert B ∂Δ[N].ι := by
      unfold boxMap f g
      rw [pushout.inl_desc]
    have q := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e k) m) a
    right
    rw [show (out i N k).app m (((pushout.inl f g).app k).app m a) = _ from q]
    exact a.2.property
  · have e : pushout.inr f g ≫ boxMap i ∂Δ[N].ι = horiz i Δ[N] := by
      unfold boxMap f g
      rw [pushout.inr_desc]
    have q := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e k) m) a
    left
    rw [show (out i N k).app m (((pushout.inr f g).app k).app m a) = _ from q]
    exact ⟨a.1,rfl⟩

theorem assemble (good : ∀ s : Set (Labels N), s ≠ Set.univ →
    CylinderGood (panel i N k s).arrow) : CylinderGood (proj i N k) := by
  classical
  let J := Finset.univ.filter (fun s : Set (Labels N) => s ≠ Set.univ)
  have mem (a : Labels N) : {b | b ≠ a} ∈ J := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e => ?_⟩
    exact (show a ∈ {b | b ≠ a} by rw [e]; trivial) rfl
  apply Pieces.glue (panel i N k) J
  · intro s t
    ext m x
    constructor
    · intro h
      exact ⟨fun y hy => ⟨(h y hy).1.1,fun e => ((h y hy).2 e).1⟩,
        fun y hy => ⟨(h y hy).1.2,fun e => ((h y hy).2 e).2⟩⟩
    · rintro ⟨a,b⟩ y hy
      exact ⟨⟨(a y hy).1,(b y hy).1⟩,fun e => ⟨(a y hy).2 e,(b y hy).2 e⟩⟩
  · intro s t
    ext m x
    constructor
    · rintro ⟨h,w⟩
      exact ⟨⟨h.imp_left And.left,fun j => (w j).1⟩,⟨h.imp_left And.right,fun j => (w j).2⟩⟩
    · rintro ⟨⟨a,v⟩,⟨b,w⟩⟩
      exact ⟨(a.elim (fun ha => b.imp_left (fun hb => ⟨ha,hb⟩)) Or.inr),fun j => ⟨v j,w j⟩⟩
  · intro m x
    rcases (show Known (active i N k x) from x.property) with h|⟨j,h⟩
    · exact ⟨_,mem none,fun y hy => ⟨by simp,fun w => (h y hy w).elim⟩⟩
    · exact ⟨_,mem (some j),fun y hy => ⟨fun e => h y hy (Option.some.inj e),by simp⟩⟩
  · intro m x
    rcases target_known i N k x with h|h
    · exact ⟨_,mem none,Or.inr h,fun _ => by simp⟩
    · obtain ⟨j,hj⟩ := not_forall.mp h
      exact ⟨_,mem (some j),Or.inl (by simp),fun a e => hj ⟨a,Option.some.inj e⟩⟩
  · intro s hs t ht
    apply good
    exact fun e => (Finset.mem_filter.mp hs).2 (Set.eq_univ_of_univ_subset (e ▸ ht))

variable (s : Set (Labels N))
abbrev Y := (dst i N k s).toSSet
abbrev coord := (dst i N k s).ι ≫ out i N k
def point (a : Index ⦋N⦌) : (Y i N k s).Subcomplex where
  obj m := {x | ∀ j, (stdSimplex.objEquiv ((coord i N k s).app m x).2).toOrderHom j = a}
  map := by
    intro m l f x hx
    simp only [Set.mem_preimage,Set.mem_ofPred_eq] at *
    erw [NatTrans.naturality_apply (coord i N k s) f x]
    exact fun j => hx (f.unop.toOrderHom j)

omit [Mono i] in
lemma liftCoord (hs : s ≠ Set.univ) (y : B.obj k) (v : (Δ[N] : SSet.{u}).obj m)
    (h : none ∈ s ∨ ∃ x, i.app k x = y)
    (w : ∀ j, some ((stdSimplex.objEquiv v).toOrderHom j) ∈ s) :
    ∃ z, (coord i N k s).app m z = (y,v) := by
  suffices ∃ z, (out i N k).app m z = (y,v) by
    obtain ⟨z,hz⟩ := this
    refine ⟨⟨z,?_⟩,hz⟩
    change (_ ∨ ∃ a, i.app k a = ((out i N k).app m z).1) ∧
      ∀ j, some ((stdSimplex.objEquiv ((out i N k).app m z).2).toOrderHom j) ∈ s
    rw [hz]
    exact ⟨h,w⟩
  let f := horiz i (∂Δ[N] : SSet)
  let g := vert A ∂Δ[N].ι
  rcases h with h|⟨x,rfl⟩
  · have hv : v ∈ (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).obj m := by
      intro sur
      apply hs
      apply Set.eq_univ_of_univ_subset
      rintro (_|j) _
      · exact h
      obtain ⟨d,rfl⟩ := sur j
      exact w d
    have e : pushout.inl f g ≫ boxMap i ∂Δ[N].ι = vert B ∂Δ[N].ι := by
      unfold boxMap f g
      rw [pushout.inl_desc]
    exact ⟨((pushout.inl f g).app k).app m (y,⟨v,hv⟩),
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e k) m) ((y,⟨v,hv⟩) : ((external B (∂Δ[N] : SSet)).obj k).obj m)⟩
  · have e : pushout.inr f g ≫ boxMap i ∂Δ[N].ι = horiz i Δ[N] := by
      unfold boxMap f g
      rw [pushout.inr_desc]
    exact ⟨((pushout.inr f g).app k).app m (x,v),
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e k) m) ((x,v) : ((external A Δ[N]).obj k).obj m)⟩

variable (a : Index ⦋N⦌) (ha : IsGreatest {j | some j ∈ s} a)
include ha in
def slide : Y i N k s ⊗ Δ[1] ⟶ (external B Δ[N]).obj k where
  app m := ↾fun x => (((coord i N k s).app m x.1).1,stdSimplex.objMk
    ⟨fun j => if stdSimplex.asOrderHom x.2 j = 1 then a else
       stdSimplex.asOrderHom ((coord i N k s).app m x.1).2 j,by
      intro j l h
      have e := (stdSimplex.asOrderHom x.2).monotone h
      dsimp only
      split_ifs with r t u
      · exact le_rfl
      · exact (t (le_antisymm (Fin.le_last _) (r ▸ e))).elim
      · exact ha.2 (x.1.property.2 j)
      · exact (stdSimplex.asOrderHom ((coord i N k s).app m x.1).2).monotone h⟩)
  naturality := by
    intro m l f
    ext x : 3
    obtain ⟨y,t⟩ := x
    have q := NatTrans.naturality_apply (coord i N k s) f y
    apply Prod.ext
    · have e := congrArg Prod.fst q; exact e
    · apply stdSimplex.ext
      intro j
      change (if stdSimplex.asOrderHom ((Δ[1] : SSet).map f t) j = 1 then a else
        stdSimplex.asOrderHom ((coord i N k s).app l ((Y i N k s).map f y)).2 j) = _
      erw [q]
      rfl

lemma deformation {Z : SSet.{u}} (D : Z.Subcomplex) (H : Z ⊗ Δ[1] ⟶ Z)
    (start : Subcomplex.range (ι₁ ≫ H) ≤ D) (stop : ι₀ ≫ H = 𝟙 _)
    (fix : (D.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ D.ι) : anodyneExtensions D.ι := by
  let r := Subcomplex.lift _ start
  have fac : r ≫ D.ι = ι₁ ≫ H := rfl
  have e : D.ι ≫ r = 𝟙 _ := by
    apply (cancel_mono D.ι).mp
    rw [Category.assoc,fac,← ι₁_comp_assoc,fix,ι₁_fst_assoc,Category.id_comp]
  intro E S p hp
  have : HomotopicalAlgebra.Fibration p := (HomotopicalAlgebra.fibration_iff _).mpr hp
  constructor
  intro a b sq
  obtain ⟨L,_,h,l⟩ := MotKan.prism D p 1 (r ≫ a) (fst _ _ ≫ a) (H ≫ b)
    (by rw [Category.assoc,sq.w,← Category.assoc,fac,Category.assoc]; rfl)
    (by rw [Category.assoc,sq.w,← Category.assoc (D.ι ▷ _),fix,Category.assoc])
    (by rw [← Category.assoc D.ι,e,Category.id_comp]; rfl)
  refine ⟨⟨ι₀ ≫ L,?_,?_⟩⟩
  · rw [← ι₀_comp_assoc,h,ι₀_fst_assoc]
  · rw [Category.assoc,l,← Category.assoc,stop,Category.id_comp]

include ha in
lemma targetAnodyne (hs : s ≠ Set.univ) :
    anodyneExtensions (point i N k s a).ι := by
  have mo : Mono (out i N k) := boxMono i ∂Δ[N].ι k
  have mc : Mono (coord i N k s) := by unfold coord; infer_instance
  let F := slide i N k s a ha
  have sub : Subcomplex.range F ≤ Subcomplex.range (coord i N k s) := by
    rintro m _ ⟨⟨x,t⟩,rfl⟩
    apply liftCoord i N k s hs _ _ x.property.1
    intro j
    change some (if stdSimplex.asOrderHom t j = 1 then a else
      stdSimplex.asOrderHom ((coord i N k s).app m x).2 j) ∈ s
    split
    · exact ha.1
    · exact x.property.2 j
  let H := Subcomplex.lift F sub ≫ inv (Subcomplex.toRange (coord i N k s))
  have e : H ≫ coord i N k s = F := by
    unfold H
    conv => lhs; rhs; rw [← Subcomplex.toRange_ι (coord i N k s)]
    rw [Category.assoc,IsIso.inv_hom_id_assoc,Subcomplex.lift_ι]
  apply deformation _ H
  · rintro m _ ⟨x,rfl⟩ j
    change (stdSimplex.objEquiv (((ι₁ ≫ H) ≫ coord i N k s).app m x).2).toOrderHom j = a
    rw [Category.assoc,e]
    rfl
  · apply (cancel_mono (coord i N k s)).mp
    rw [Category.assoc,e,Category.id_comp]
    ext m x : 4
    refine Prod.ext rfl ?_
    apply stdSimplex.ext
    intro j
    rfl
  · apply (cancel_mono (coord i N k s)).mp
    rw [Category.assoc,e]
    ext m x : 4
    refine Prod.ext rfl ?_
    apply stdSimplex.ext
    intro j
    change (if stdSimplex.asOrderHom x.2 j = 1 then a else
      stdSimplex.asOrderHom ((coord i N k s).app m x.1.val).2 j) = _
    split
    · exact (x.1.property j).symm
    · rfl

open Classical in
def tag : ⦋1⦌ ⟶ ⦋2⦌ :=
  if none ∈ s then SimplexCategory.δ 0 else SimplexCategory.δ 1

abbrev P := (point i N k s a).toSSet
abbrev R := (src i N k s).toSSet

def seed (x : (P i N k s a).obj m) : Record i ⦋N⦌ k m.unop where
  l := ⦋1⦌
  F := (CategoryTheory.Functor.const _).obj k
  t := tag N s
  time := (⦋1⦌).const ⦋N⦌ a
  a := 0
  b := 1
  s := fun _ => Set.univ
  h := ⟨fun _ _ _ => le_rfl,fun _ => ⟨trivial,trivial,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
  lo := by unfold tag; split <;> rfl
  hi := by unfold tag; split <;> rfl
  x := ⟨((coord i N k s).app m x.val).1,by
    intro e
    rcases x.val.property.1 with h|h
    · rw [tag,ite_eq_left h] at e
      exact False.elim (one_ne_zero e)
    · exact h⟩
  out := 𝟙 _

include ha in
omit [Mono i] in
lemma allowed (x : (P i N k s a).obj m) :
    ∀ y ∈ (seed i N k s a x).support, some y.2 ∈ s ∧ (y.1 = 1 → none ∈ s) := by
  rintro _ ⟨j,_,rfl⟩
  refine ⟨ha.1,?_⟩
  change (tag N s).toOrderHom j = 1 → _
  unfold tag
  split
  · exact fun _ => ‹none ∈ s›
  · intro w
    exact False.elim ((show ∀ j, (SimplexCategory.δ (1 : Fin 3)).toOrderHom j ≠ 1 by decide) j w)

include ha in
def anchor (hs : s ≠ Set.univ) : P i N k s a ⟶ R i N k s where
  app m := ↾fun x => ⟨⟨(seed i N k s a x).cls,by
    have h := allowed i N k s a ha x
    by_cases e : none ∈ s
    · right
      by_contra! bad
      apply hs
      apply Set.eq_univ_of_univ_subset
      rintro (_|j) _
      · exact e
      obtain ⟨y,hy,rfl⟩ := bad j
      exact (h _ hy).1
    · exact Or.inl (fun y hy w => e ((h y hy).2 w))⟩,allowed i N k s a ha x⟩
  naturality := by
    intro m l f
    ext x : 4
    apply Subtype.ext
    apply Subtype.ext
    have q := NatTrans.naturality_apply (coord i N k s) f x.val
    have eq := congrArg Prod.fst q
    change (seed i N k s a ((P i N k s a).map f x)).cls =
      ((seed i N k s a x).restrict f.unop).cls
    apply congrArg Record.cls
    unfold seed Record.restrict
    congr 1
    exact Subtype.ext eq

include ha in
lemma anchor_fac (hs : s ≠ Set.univ) :
    anchor i N k s a ha hs ≫ (panel i N k s).arrow = (point i N k s a).ι := by
  have mo : Mono (out i N k) := boxMono i ∂Δ[N].ι k
  have mc : Mono (coord i N k s) := by unfold coord; infer_instance
  apply (cancel_mono (coord i N k s)).mp
  ext m x : 4
  let z := seed i N k s a x
  have q := ConcreteCategory.congr_hom (NatTrans.congr_app (partialMap_fac i N k) m)
    ((anchor i N k s a ha hs).app m x).val
  refine q.trans ?_
  change z.project = (coord i N k s).app m x.val
  apply Prod.ext
  · change B.map (𝟙 k ≫ 𝟙 k) _ = _
    rw [Category.id_comp, B.map_id]
    rfl
  · apply stdSimplex.ext
    intro j
    exact (x.property j).symm

lemma emptyGood (h : ¬ ∃ j, some j ∈ s) : CylinderGood (panel i N k s).arrow := by
  let f := (panel i N k s).arrow
  have emp (m) (y : (Y i N k s).obj m) : False := h ⟨_,y.property.2 0⟩
  have : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro m
    rw [CategoryTheory.isIso_iff_bijective]
    exact ⟨fun x _ _ => (emp m (f.app m x)).elim,fun y => (emp m y).elim⟩
  apply Span.good
  exact ⟨_,𝟙 _,anodyneExtensions.of_isIso _,by rw [Category.id_comp]; exact anodyneExtensions.of_isIso f⟩

theorem ofAnchors
    (h : ∀ (s : Set (Labels N)) (a : Index ⦋N⦌) (ha : IsGreatest {j | some j ∈ s} a)
      (hs : s ≠ Set.univ), anodyneExtensions (anchor i N k s a ha hs)) :
    CylinderGood (proj i N k) := by
  classical
  apply assemble
  intro s hs
  by_cases e : ∃ j, some j ∈ s
  · let T := {j | some j ∈ s}
    have ne : T.toFinset.Nonempty := ⟨e.choose,Set.mem_toFinset.mpr e.choose_spec⟩
    let a := T.toFinset.max' ne
    have ha : IsGreatest T a := ⟨Set.mem_toFinset.mp (Finset.max'_mem _ ne),
      fun j hj => Finset.le_max' _ _ (Set.mem_toFinset.mpr hj)⟩
    apply Span.good
    refine ⟨_,_,h s a ha hs,?_⟩
    erw [anchor_fac i N k s a ha hs]
    exact targetAnodyne i N k s a ha hs
  · exact emptyGood i N k s e

/-- Horizontal output, constant under all the vertical simplicial operators. -/
abbrev output : R i N k s ⟶ Strict.disc (B.obj k) :=
  (panel i N k s).arrow ≫ coord i N k s ≫ fst _ _

def fiber (y : B.obj k) : (R i N k s).Subcomplex where
  obj m := {x | (output i N k s).app m x = y}
  map f x hx := by
    exact (NatTrans.naturality_apply (output i N k s) f x).trans (show (output i N k s).app _ x = y from hx)

def Eligible (y : B.obj k) : Prop := none ∈ s ∨ ∃ x, i.app k x = y

lemma eligible (x : (R i N k s).obj m) :
    Eligible i N k s ((output i N k s).app m x) :=
  ((panel i N k s).arrow.app m x).property.1

abbrev dataMap : P i N k s a ⟶ Strict.disc (B.obj k) :=
  (point i N k s a).ι ≫ coord i N k s ≫ fst _ _

lemma data_inj (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((dataMap i N k s a).app m) := by
  have mo : Mono (out i N k) := boxMono i ∂Δ[N].ι k
  have mc : Mono (coord i N k s) := by unfold coord; infer_instance
  intro x y h
  apply Subtype.ext
  apply (CategoryTheory.mono_iff_injective ((coord i N k s).app m)).mp inferInstance
  refine Prod.ext h ?_
  apply stdSimplex.ext
  intro j
  exact (x.property j).trans (y.property j).symm

variable (y : B.obj k) (hy : Eligible i N k s y) (hs : s ≠ Set.univ)
omit [Mono i] in
include ha hy hs in
lemma data_exists (m : SimplexCategoryᵒᵖ) :
    ∃ x, (dataMap i N k s a).app m x = y := by
  obtain ⟨z,hz⟩ := liftCoord i N k s hs y (stdSimplex.const N a m) hy (fun _ => ha.1)
  have h : z ∈ (point i N k s a).obj m := by
    intro j
    rw [hz]
    rfl
  refine ⟨⟨z,h⟩,?_⟩
  have q := congrArg Prod.fst hz
  exact q

include ha hy hs in
def pick : Δ[0] ⟶ P i N k s a where
  app m := ↾fun _ => (data_exists i N k s a ha y hy hs m).choose
  naturality := by
    intro m l f
    ext x : 3
    apply data_inj
    exact (data_exists i N k s a ha y hy hs l).choose_spec.trans
      (((NatTrans.naturality_apply (dataMap i N k s a) f _).trans
        (data_exists i N k s a ha y hy hs m).choose_spec).symm)

include ha in
lemma anchor_output (x : (P i N k s a).obj m) :
    (output i N k s).app m ((anchor i N k s a ha hs).app m x) =
      (dataMap i N k s a).app m x := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (anchor_fac i N k s a ha hs) m) x
  exact congrArg ((coord i N k s ≫ fst _ _).app m) e

include ha hy hs in
def center : Δ[0] ⟶ (fiber i N k s y).toSSet :=
  Subcomplex.lift (pick i N k s a ha y hy hs ≫ anchor i N k s a ha hs) (by
    rintro m _ ⟨x,rfl⟩
    exact (anchor_output i N k s a ha hs _).trans
      (data_exists i N k s a ha y hy hs m).choose_spec)

include ha hs in
theorem anchor_of_fibers (h : ∀ y (hy : Eligible i N k s y),
    anodyneExtensions (center i N k s a ha y hy hs)) :
    anodyneExtensions (anchor i N k s a ha hs) := by
  intro E S p hp
  constructor
  intro f g sq
  have localLift (y : B.obj k) (hy : Eligible i N k s y) :
      ∃ d : (fiber i N k s y).toSSet ⟶ E,
        center i N k s a ha y hy hs ≫ d = pick i N k s a ha y hy hs ≫ f ∧
        d ≫ p = (fiber i N k s y).ι ≫ g := by
    have := h y hy p hp
    let q : CommSq (pick i N k s a ha y hy hs ≫ f) (center i N k s a ha y hy hs) p
        ((fiber i N k s y).ι ≫ g) := ⟨by rw [Category.assoc,sq.w]; rfl⟩
    exact ⟨q.lift,q.fac_left,q.fac_right⟩
  choose d left right using localLift
  let L : R i N k s ⟶ E :=
    { app m := ↾fun x => (d _ (eligible i N k s x)).app m ⟨x,rfl⟩
      naturality := by
        intro m l u
        ext x : 3
        have aux (y) (hy : Eligible i N k s y)
            (e : (output i N k s).app l ((R i N k s).map u x) = y) :
            (d _ (eligible i N k s ((R i N k s).map u x))).app l ⟨_,rfl⟩ =
              (d y hy).app l ⟨_,e⟩ := by subst y; rfl
        exact (aux _ (eligible i N k s x) (NatTrans.naturality_apply (output i N k s) u x)).trans
          (NatTrans.naturality_apply (d _ (eligible i N k s x)) u ⟨x,rfl⟩) }
  refine ⟨⟨L,?_,?_⟩⟩
  · ext m x : 4
    let z := (anchor i N k s a ha hs).app m x
    let y := (output i N k s).app m z
    have hy := eligible i N k s z
    let t := stdSimplex.const.{u} 0 0 m
    have eq : (pick i N k s a ha y hy hs).app m t = x :=
      data_inj i N k s a m ((data_exists i N k s a ha y hy hs m).choose_spec.trans
        (anchor_output i N k s a ha hs x))
    have eq' : (center i N k s a ha y hy hs).app m t = ⟨z,rfl⟩ :=
      Subtype.ext (congrArg ((anchor i N k s a ha hs).app m) eq)
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (left y hy) m) t
    change (d y hy).app m ((center i N k s a ha y hy hs).app m t) =
      f.app m ((pick i N k s a ha y hy hs).app m t) at e
    rw [eq',eq] at e
    exact e
  · ext m x : 4
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (right _ (eligible i N k s x)) m) ⟨x,rfl⟩

/-- A chain is admissible for a panel if all vertices, including those
outside the active portion of its flag, use allowed labels. -/
def OnPanel {d : SimplexCategory} (z : Record i ⦋N⦌ k d) : Prop :=
  z.project.1 = y ∧ ∀ j, some (z.time.toOrderHom j) ∈ s ∧
    (z.t.toOrderHom j = 1 → none ∈ s)

lemma representative (x : (fiber i N k s y).toSSet.obj m) :
    ∃ z : Record i ⦋N⦌ k m.unop, OnPanel i N k s y z ∧ z.cls = x.val.val.val := by
  have aux (w : ((resolution i ⦋N⦌).obj k).obj m) :
      ∃ z : Record i ⦋N⦌ k m.unop, z.cls = w ∧
        ∀ j, (z.t.toOrderHom j,z.time.toOrderHom j) ∈
          Crossing.support (i := i) (n := ⦋N⦌) (k := k) (m := m.unop) w := by
    induction w using Quot.ind with
    | _ z => exact normalize z
  obtain ⟨z,e,h⟩ := aux x.val.val.val
  refine ⟨z,⟨?_,fun j => x.val.property _ (h j)⟩,e⟩
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app (partialMap_fac i N k) m) x.val.val
  have v : ((projection i ⦋N⦌).app k).app m x.val.val.val =
      (out i N k).app m ((proj i N k).app m x.val.val) := eq.symm
  change (((projection i ⦋N⦌).app k).app m z.cls).1 = y
  rw [e,v]
  exact x.property

include hs in
lemma realizeRecord {d : SimplexCategory} (z : Record i ⦋N⦌ k d)
    (h : OnPanel i N k s y z) :
    ∃ x : (fiber i N k s y).toSSet.obj (op d), x.val.val.val = z.cls := by
  have ok : ∀ w ∈ z.support, some w.2 ∈ s ∧ (w.1 = 1 → none ∈ s) := by
    rintro _ ⟨j,_,rfl⟩
    exact h.2 j
  have known : Known z.support := by
    by_cases e : none ∈ s
    · right
      by_contra! bad
      apply hs
      apply Set.eq_univ_of_univ_subset
      rintro (_|j) _
      · exact e
      obtain ⟨w,hw,rfl⟩ := bad j
      exact (ok _ hw).1
    · exact Or.inl (fun w hw v => e ((ok w hw).2 v))
  let x : (R i N k s).obj (op d) := ⟨⟨z.cls,known⟩,ok⟩
  refine ⟨⟨x,?_⟩,rfl⟩
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app (partialMap_fac i N k) (op d)) x.val
  have v := congrArg Prod.fst eq
  exact v.trans h.1

theorem ofCenters
    (h : ∀ (N : ℕ) (k : SimplexCategoryᵒᵖ) (s : Set (Labels N)) (a : Index ⦋N⦌)
      (ha : IsGreatest {j | some j ∈ s} a) (y : B.obj k) (hy : Eligible i N k s y)
      (hs : s ≠ Set.univ), anodyneExtensions (center i N k s a ha y hy hs)) :
    Assembly.Cylinders i := by
  intro N k
  apply ofAnchors
  intro s a ha hs
  exact anchor_of_fibers i N k s a ha hs (fun y hy => h N k s a ha y hy hs)

end Panels
open Crossing
namespace Cells
variable {A B : SSet.{u}} {i : A ⟶ B} {n m l d e : SimplexCategory}
  {k : SimplexCategoryᵒᵖ}

structure Path (i : A ⟶ B) (n : SimplexCategory) (k : SimplexCategoryᵒᵖ) where
  l : SimplexCategory
  F : Index l ⥤ SimplexCategoryᵒᵖ
  t : l ⟶ ⦋2⦌
  time : l ⟶ n
  lo : (t ≫ cut).toOrderHom 0 = 0
  hi : (t ≫ cut).toOrderHom (Fin.last l.len) = 1
  x : Input i F t 0
  out : F.obj (Fin.last l.len) ⟶ k

abbrev Act (z : Record i n k m) := Active (z.t ≫ cut) z.s

lemma bounds {z : Record i n k m} {j} (h : Act z j) : z.a ≤ j ∧ j ≤ z.b := by
  obtain ⟨u,hu⟩ := h.1
  exact (z.h.2 u).2.2 hu

structure Visits (z : Record i n k m) (f : d ⟶ z.l) (s : Flag d m) : Prop where
  active (j) : Act z (f.toOrderHom j)
  marked (j) (v) : j ∈ s v → f.toOrderHom j ∈ z.s v
  lo : (z.t ≫ cut).toOrderHom (f.toOrderHom 0) = 0
  hi : (z.t ≫ cut).toOrderHom (f.toOrderHom (Fin.last d.len)) = 1

def read (z : Record i n k m) (f : d ⟶ z.l) {s : Flag d m} (h : Visits z f s) :
    Path i n k where
  l := d
  F := f.toOrderHom.toFunctor ⋙ z.F
  t := f ≫ z.t
  time := f ≫ z.time
  lo := h.lo
  hi := h.hi
  x := carry (F := z.F) (t := z.t) (a := z.a) (b := f.toOrderHom 0) (bounds (h.active 0)).1 z.x
  out := z.F.map (homOfLE (bounds (h.active _)).2) ≫ z.out

def Occurs (z : Record i n k m) (s : Flag d m) (P : Path i n k) : Prop :=
  ∃ (f : d ⟶ z.l) (h : Visits z f s), read z f h = P

def Rigid (P : Path i n k) : Prop :=
  ∀ {m d} (z : Record i n k m) (s : Flag d m) (f : d ⟶ z.l)
    (h : Visits z f s), read z f h = P → StrictMono f.toOrderHom

lemma activeLift {p : l ⟶ ⦋1⦌} {s : Flag d m} (hs : Monotone s)
    (f : d ⟶ l) {j} (hj : Active p (imageFlag f s) j) :
    ∃ x, Active (f ≫ p) s x ∧ f.toOrderHom x = j ∧
      ∀ v, j ∈ imageFlag f s v → x ∈ s v := by
  classical
  let T := {v | j ∈ imageFlag f s v}
  have ne : T.toFinset.Nonempty := ⟨hj.1.choose,Set.mem_toFinset.mpr hj.1.choose_spec⟩
  let v := T.toFinset.min' ne
  have hv : j ∈ imageFlag f s v := (show v ∈ T from Set.mem_toFinset.mp (Finset.min'_mem _ ne))
  have aux (x) (e : f.toOrderHom x = j) (w : x ∈ s v) (a : Active (f ≫ p) s x) :
      ∃ x, Active (f ≫ p) s x ∧ f.toOrderHom x = j ∧
        ∀ u, j ∈ imageFlag f s u → x ∈ s u :=
    ⟨x,a,e,fun u hu => hs (Finset.min'_le T.toFinset u (Set.mem_toFinset.mpr hu)) w⟩
  by_cases h : j ∈ imageFlag f s 0
  · obtain ⟨x,hx,e⟩ := active_lift (s := fun _ : Index m => s 0) (p := p) f
      (j := j) ⟨⟨0,h⟩,hj.2⟩
    obtain ⟨u,hu⟩ := hx.1
    exact aux x e (hs (Fin.zero_le _) hu) ⟨⟨0,hu⟩,hx.2⟩
  obtain ⟨x,hx,e⟩ := hv
  apply aux x e hx
  refine ⟨⟨v,hx⟩,?_,?_⟩
  · intro b hb u
    by_contra! w
    have eq := le_antisymm (hj.2.1 _ (Set.mem_image_of_mem _ hb) u)
      (e ▸ f.toOrderHom.monotone w.le)
    exact h ⟨b,hb,eq⟩
  · intro b hb u
    by_contra! w
    have eq := le_antisymm ((f.toOrderHom.monotone w.le).trans_eq e)
      (hj.2.2 _ (Set.mem_image_of_mem _ hb) u)
    exact h ⟨b,hb,eq⟩

lemma visitCongr {z : Record i n k m} {s : Flag d m} {f g : d ⟶ z.l}
    (hf : Visits z f s) (h : f = g) :
    ∃ hg : Visits z g s, read z g hg = read z f hf := by
  subst g
  exact ⟨hf,rfl⟩

lemma reindex {F : Index l ⥤ SimplexCategoryᵒᵖ} {t : l ⟶ ⦋2⦌} {p : l ⟶ n} (f : e ⟶ l)
    {a b : Index e} {u : Flag e m} (h : Admissible a b u)
    (lo : ((f ≫ t) ≫ cut).toOrderHom a = 0) (hi : ((f ≫ t) ≫ cut).toOrderHom b = 1)
    (x : Input i F t (f.toOrderHom a)) (v : F.obj (f.toOrderHom b) ⟶ k)
    (s : Flag d m) (P : Path i n k) :
    Occurs ⟨e,f.toOrderHom.toFunctor ⋙ F,f ≫ t,f ≫ p,a,b,u,h,lo,hi,x,v⟩ s P ↔
      Occurs ⟨l,F,t,p,_,_,_,admissible_image f h,lo,hi,x,v⟩ s P := by
  let z : Record i n k m := ⟨e,f.toOrderHom.toFunctor ⋙ F,f ≫ t,f ≫ p,a,b,u,h,lo,hi,x,v⟩
  let w : Record i n k m := ⟨l,F,t,p,_,_,_,admissible_image f h,lo,hi,x,v⟩
  constructor
  · rintro ⟨g,hg,rfl⟩
    have q : Visits w (g ≫ f) s :=
      ⟨fun j => active_image (p := t ≫ cut) f (hg.active j),
       fun j r h' => Set.mem_image_of_mem _ (hg.marked j r h'),hg.lo,hg.hi⟩
    exact ⟨_,q,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    let T := {j // Act w j}
    have ex (j : T) := activeLift (p := t ≫ cut) h.1 f j.property
    choose r hr er mr using ex
    let b' : Index d → T := fun j => ⟨g.toOrderHom j,hg.active j⟩
    have mono : Monotone (r ∘ b') := by
      intro j j' hj
      rcases (g.toOrderHom.monotone hj).eq_or_lt with he|he
      · exact le_of_eq (congrArg r (show b' j = b' j' from Subtype.ext he))
      · by_contra! bad
        have hh := f.toOrderHom.monotone bad.le
        simp only [Function.comp_apply,er] at hh
        exact he.not_ge hh
    let q := SimplexCategory.Hom.mk (⟨r ∘ b',mono⟩ : Index d →o Index e)
    have he : g = q ≫ f := by
      ext j : 3
      exact (er (b' j)).symm
    obtain ⟨hv,ev⟩ := visitCongr hg he
    have hv' : Visits z q s :=
      ⟨fun j => hr (b' j),fun j t h' => mr (b' j) _ (hg.marked j t h'),hv.lo,hv.hi⟩
    exact ⟨_,hv',ev⟩

lemma occurs_ident {z w : Record i n k m} (h : Ident i n k m z w)
    (s : Flag d m) (P : Path i n k) : Occurs z s P ↔ Occurs w s P := by
  cases h with
  | reindex F t p f h lo hi x v => exact reindex f h lo hi x v _ _
  | @before l F t p a b c lft rt all h g q eq lo mi hi x v =>
    let z : Record i n k m := ⟨l,F,t,p,a,c,all,q,lo,hi,x,v⟩
    let w : Record i n k m := ⟨l,F,t,p,b,c,rt,g,mi,hi,carry (leEnds h) x,v⟩
    have same (f : d ⟶ l) (hz : Visits z f s) (hw : Visits w f s) :
        read z f hz = read w f hw := by
      unfold read
      congr 1
      apply Subtype.ext
      dsimp only [z,w,carry]
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← F.map_comp]
      rfl
    constructor
    · rintro ⟨f,hf,rfl⟩
      have hw : Visits w f s := by
        refine ⟨fun j => (active_before h g eq mi _).mp (hf.active j),?_,hf.lo,hf.hi⟩
        intro j r hj
        have u : f.toOrderHom j ∈ all r := hf.marked _ _ hj
        rw [eq] at u
        rcases u with u|u
        · have e := le_antisymm ((h.2 r).2.2 u).2
            ((active_before h g eq mi _).mp (hf.active j) |>.2.1 b (g.2 0).1 mi)
          rw [e]
          exact (g.2 r).1
        · exact u
      exact ⟨_,hw,(same f hf hw).symm⟩
    · rintro ⟨f,hf,rfl⟩
      have hz : Visits z f s := by
        refine ⟨fun j => (active_before h g eq mi _).mpr (hf.active j),?_,hf.lo,hf.hi⟩
        intro j r hj
        change f.toOrderHom j ∈ all r
        rw [eq]
        exact Or.inr (hf.marked j r hj)
      exact ⟨_,hz,same f hz hf⟩
  | @after l F t p a b c lft rt all h g q eq lo mi hi x v =>
    let z : Record i n k m := ⟨l,F,t,p,a,c,all,q,lo,hi,x,v⟩
    let w : Record i n k m := ⟨l,F,t,p,a,b,lft,h,lo,mi,x,F.map (homOfLE (leEnds g)) ≫ v⟩
    have same (f : d ⟶ l) (hz : Visits z f s) (hw : Visits w f s) :
        read z f hz = read w f hw := by
      unfold read
      congr 1
      dsimp only [z,w]
      rw [← Category.assoc,← Functor.map_comp]
      rfl
    constructor
    · rintro ⟨f,hf,rfl⟩
      have hw : Visits w f s := by
        refine ⟨fun j => (active_after h g eq mi _).mp (hf.active j),?_,hf.lo,hf.hi⟩
        intro j r hj
        have u : f.toOrderHom j ∈ all r := hf.marked _ _ hj
        rw [eq] at u
        rcases u with u|u
        · exact u
        · have e := le_antisymm
            ((active_after h g eq mi _).mp (hf.active j) |>.2.2 b (h.2 0).2.1 mi)
            ((g.2 r).2.2 u).1
          rw [e]
          exact (h.2 r).2.1
      exact ⟨_,hw,(same f hf hw).symm⟩
    · rintro ⟨f,hf,rfl⟩
      have hz : Visits z f s := by
        refine ⟨fun j => (active_after h g eq mi _).mpr (hf.active j),?_,hf.lo,hf.hi⟩
        intro j r hj
        change f.toOrderHom j ∈ all r
        rw [eq]
        exact Or.inl (hf.marked j r hj)
      exact ⟨_,hz,same f hz hf⟩

lemma occurs_eq {z w : Record i n k m} (h : z.cls = w.cls)
    (s : Flag d m) (P : Path i n k) : Occurs z s P ↔ Occurs w s P :=
  Iff.of_eq (congrArg (Quot.lift (fun r : Record i n k m => Occurs r s P)
    (fun _ _ e => propext (occurs_ident e s P))) h)

def Full (z : Record i n k m) : Prop := ∀ j, Act z j

abbrev MinLength (z : Record i n k m) : Prop :=
  ∀ w : Record i n k m, w.cls = z.cls → z.l.len ≤ w.l.len

lemma shorten (z : Record i n k m) :
    ∃ w : Record i n k m, w.cls = z.cls ∧ MinLength w := by
  classical
  let T (r : ℕ) := ∃ w : Record i n k m, w.cls = z.cls ∧ w.l.len = r
  have ne : ∃ r, T r := ⟨_,z,rfl,rfl⟩
  obtain ⟨w,h,e⟩ := Nat.find_spec ne
  exact ⟨w,h,fun u hu => e.trans_le (Nat.find_min' ne ⟨u,hu.trans h,rfl⟩)⟩

lemma dropUnused (z : Record i n k m) (hz : MinLength z) :
    ∀ j, j ∈ z.s (Fin.last m.len) := by
  classical
  let S := (z.s (Fin.last m.len)).toFinset
  have mem (j) (a) (h : a ∈ z.s j) : a ∈ S :=
    Set.mem_toFinset.mpr (z.h.1 (Fin.le_last _) h)
  have pos : 0 < S.card := Finset.card_pos.mpr ⟨_,mem 0 _ (z.h.2 0).1⟩
  let d := ⦋S.card-1⦌
  have e : S.card = d.len+1 := (Nat.sub_add_cancel pos).symm
  let f : d ⟶ z.l := SimplexCategory.Hom.mk (S.orderEmbOfFin e).toOrderHom
  have sur (j) (a) (h : a ∈ z.s j) : ∃ b, f.toOrderHom b = a := by
    change a ∈ Set.range (S.orderEmbOfFin e)
    rw [Finset.range_orderEmbOfFin]
    exact mem j a h
  obtain ⟨a,ha⟩ := sur _ _ (z.h.2 0).1
  obtain ⟨b,hb⟩ := sur _ _ (z.h.2 0).2.1
  let s : Flag d m := fun j => f.toOrderHom ⁻¹' z.s j
  have h : Admissible a b s := by
    refine ⟨fun _ _ w => Set.preimage_mono (z.h.1 w),fun j => ⟨?_,?_,?_⟩⟩
    · exact Set.mem_preimage.mpr (ha.symm ▸ (z.h.2 j).1)
    · exact Set.mem_preimage.mpr (hb.symm ▸ (z.h.2 j).2.1)
    · intro x hx
      have w := (z.h.2 j).2.2 (Set.mem_preimage.mp hx)
      exact ⟨(S.orderEmbOfFin e).le_iff_le.mp (ha.trans_le w.1),
        (S.orderEmbOfFin e).le_iff_le.mp (w.2.trans_eq hb.symm)⟩
  have eq : imageFlag f s = z.s := by
    ext j y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hy
      obtain ⟨x,rfl⟩ := sur _ _ hy
      exact ⟨x,hy,rfl⟩
  have lo : (z.t ≫ cut).toOrderHom (f.toOrderHom a) = 0 := by rw [ha,z.lo]
  have hi : (z.t ≫ cut).toOrderHom (f.toOrderHom b) = 1 := by rw [hb,z.hi]
  obtain ⟨x,v,hv⟩ := recordEq z.time z.h z.lo z.hi z.x z.out ha hb eq
    (admissible_image f h) lo hi
  have le : z.l.len ≤ d.len := hz _ ((Quot.sound (Ident.reindex z.F z.t z.time f h lo hi x v)).trans hv)
  have hh : S = Finset.univ := Finset.eq_univ_of_card S (by
    have a := Finset.card_le_univ S
    simp only [Index,Fintype.card_fin] at a ⊢
    omega)
  exact fun j => Set.mem_toFinset.mp (show j ∈ S by rw [hh]; simp)

open MotMappingCore.LongHom

lemma ends (z : Record i n k m) (hz : MinLength z) :
    z.a = 0 ∧ z.b = Fin.last z.l.len := by
  exact ⟨le_antisymm (((z.h.2 _).2.2 (dropUnused z hz 0)).1) (Fin.zero_le _),
    le_antisymm (Fin.le_last _) (((z.h.2 _).2.2 (dropUnused z hz _)).2)⟩

lemma minFull (z : Record i n k m) (hz : MinLength z) : Full z := by
  intro j
  refine ⟨⟨_,dropUnused z hz j⟩,?_⟩
  have mid (b) (hb : b ∈ z.s 0) :
      ((z.t ≫ cut).toOrderHom b = 0 → b ≤ j) ∧
      ((z.t ≫ cut).toOrderHom b = 1 → j ≤ b) := by
    obtain ⟨l,r⟩ := (z.h.2 0).2.2 hb
    have hm (t) := z.h.1 (Fin.zero_le t) hb
    have left := part_ok z.h.1 (fun t => (z.h.2 t).1) hm l
    have right := part_ok z.h.1 hm (fun t => (z.h.2 t).2.1) r
    have eq (t) : z.s t = part z.s z.a b t ∪ part z.s b z.b t := by
      rw [← part_join z.s l r]
      exact (Set.inter_eq_self_of_subset_left (z.h.2 t).2.2).symm
    constructor
    · intro mi
      let w : Record i n k m := ⟨_,z.F,z.t,z.time,b,z.b,_,right,mi,z.hi,carry l z.x,z.out⟩
      have e : z.cls = w.cls :=
        Quot.sound (Ident.before z.F z.t z.time left right z.h eq z.lo mi z.hi z.x z.out)
      exact ((w.h.2 _).2.2 (dropUnused w (fun u hu => hz u (hu.trans e.symm)) j)).1
    · intro mi
      let w : Record i n k m := ⟨_,z.F,z.t,z.time,z.a,b,_,left,z.lo,mi,z.x,
        z.F.map (homOfLE r) ≫ z.out⟩
      have e : z.cls = w.cls :=
        Quot.sound (Ident.after z.F z.t z.time left right z.h eq z.lo mi z.hi z.x z.out)
      exact ((w.h.2 _).2.2 (dropUnused w (fun u hu => hz u (hu.trans e.symm)) j)).2
  exact ⟨fun b hb => (mid b hb).1,fun b hb => (mid b hb).2⟩

def Path.record (P : Path i n k) {s : Flag P.l m}
    (h : Admissible 0 (Fin.last P.l.len) s) : Record i n k m :=
  ⟨_,P.F,P.t,P.time,_,_,s,h,P.lo,P.hi,P.x,P.out⟩

lemma minPath (z : Record i n k m) (hz : MinLength z) :
    ∃ (P : Path i n k) (s : Flag P.l m) (h : Admissible 0 (Fin.last P.l.len) s),
      P.record h = z := by
  obtain ⟨ha,hb⟩ := ends z hz
  obtain ⟨l,F,t,p,a,b,s,h,lo,hi,x,v⟩ := z
  change a = 0 at ha
  change b = Fin.last l.len at hb
  subst a b
  exact ⟨⟨l,F,t,p,lo,hi,x,v⟩,s,h,rfl⟩

lemma factor_len (P : Path i n k) {s : Flag P.l m}
    (h : Admissible 0 (Fin.last P.l.len) s) (hz : MinLength (P.record h))
    {f : P.l ⟶ d} {F : Index d ⥤ SimplexCategoryᵒᵖ} {t : d ⟶ ⦋2⦌} {p : d ⟶ n}
    (hf : P.F = f.toOrderHom.toFunctor ⋙ F) (ht : P.t = f ≫ t) (hp : P.time = f ≫ p) :
    P.l.len ≤ d.len := by
  obtain ⟨l,G,u,q,lo,hi,x,v⟩ := P
  revert f
  intro (f : l ⟶ d) hf ht hp
  change G = f.toOrderHom.toFunctor ⋙ F at hf
  change u = f ≫ t at ht
  change q = f ≫ p at hp
  subst G u q
  exact hz _ (Quot.sound (Ident.reindex F t p f h lo hi x v)).symm

lemma minRigid (P : Path i n k) {s : Flag P.l m}
    (h : Admissible 0 (Fin.last P.l.len) s) (hz : MinLength (P.record h)) : Rigid P := by
  intro m' d z u f v eq
  subst P
  have le : d.len ≤ (image f).len := by
    apply factor_len (read z f v) h hz (f := factorThruImage f)
      (F := (image.ι f).toOrderHom.toFunctor ⋙ z.F)
      (t := image.ι f ≫ z.t) (p := image.ι f ≫ z.time)
    · change f.toOrderHom.toFunctor ⋙ z.F =
        (factorThruImage f ≫ image.ι f).toOrderHom.toFunctor ⋙ z.F
      rw [image.fac]
    · exact (image.fac_assoc f z.t).symm
    · exact (image.fac_assoc f z.time).symm
  have iso : IsIso (factorThruImage f) :=
    (SimplexCategory.isIso_iff_of_epi (factorThruImage f)).mpr (le_antisymm le
      (SimplexCategory.len_le_of_epi (factorThruImage f)))
  have mf : Mono f := by rw [← image.fac f]; infer_instance
  exact f.toOrderHom.monotone.strictMono_of_injective
    (SimplexCategory.mono_iff_injective.mp mf)

lemma read_id (P : Path i n k) {s : Flag P.l m}
    (h : Admissible 0 (Fin.last P.l.len) s) (hv : Visits (P.record h) (𝟙 P.l) s) :
    read (P.record h) (𝟙 P.l) hv = P := by
  unfold read
  congr 1
  · exact Category.id_comp _
  · exact Category.id_comp _
  · apply Subtype.ext
    change B.map (P.F.map (𝟙 _)) P.x.val = P.x.val
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
    rfl
  · change P.F.map (𝟙 _) ≫ P.out = P.out
    rw [CategoryTheory.Functor.map_id,Category.id_comp]

lemma occurs_self (P : Path i n k) {s : Flag P.l m}
    (h : Admissible 0 (Fin.last P.l.len) s) (hz : Full (P.record h)) :
    Occurs (P.record h) s P := by
  have hv : Visits (P.record h) (𝟙 P.l) s := ⟨hz,fun _ _ hj => hj,P.lo,P.hi⟩
  exact ⟨_,hv,read_id P h hv⟩

lemma rigid_min (P : Path i n k) (r : Rigid P) {s : Flag P.l m}
    (h : Admissible 0 (Fin.last P.l.len) s) (hz : Full (P.record h)) :
    MinLength (P.record h) := by
  intro w e
  obtain ⟨f,v,q⟩ := (occurs_eq e s P).mpr (occurs_self P h hz)
  have : Mono f := SimplexCategory.mono_iff_injective.mpr (r w s f v q).injective
  exact @SimplexCategory.len_le_of_mono _ _ f this

lemma compare_flags (P : Path i n k) {s : Flag P.l m}
    (h : Admissible 0 (Fin.last P.l.len) s) (hz : MinLength (P.record h))
    (z : Record i n k m) (e : (P.record h).cls = z.cls) :
    ∃ f : P.l ⟶ z.l, Mono f ∧ ∀ j v, j ∈ s v → f.toOrderHom j ∈ z.s v := by
  obtain ⟨f,v,q⟩ := (occurs_eq e s P).mp (occurs_self P h (minFull _ hz))
  exact ⟨f,SimplexCategory.mono_iff_injective.mpr (minRigid _ h hz z s f v q).injective,v.marked⟩

lemma minUnique (z w : Record i n k m) (hz : MinLength z) (hw : MinLength w)
    (e : z.cls = w.cls) : z = w := by
  obtain ⟨P,s,h,rfl⟩ := minPath z hz
  obtain ⟨Q,t,g,rfl⟩ := minPath w hw
  have le : P.l = Q.l := SimplexCategory.ext (le_antisymm (hz _ e.symm) (hw _ e))
  obtain ⟨f,v,q⟩ := (occurs_eq e s P).mp (occurs_self P h (minFull _ hz))
  have mf : Mono f := SimplexCategory.mono_iff_injective.mpr
    (minRigid _ h hz _ s f v q).injective
  obtain ⟨u,mu,mar⟩ := compare_flags Q g hw _ e.symm
  obtain ⟨l,F,T,p,lo,hi,x,out⟩ := P
  obtain ⟨l',G,U,p',lo',hi',x',out'⟩ := Q
  change l = l' at le
  subst l'
  have ef : f = 𝟙 l := @SimplexCategory.eq_id_of_mono l f mf
  have eu : u = 𝟙 l := @SimplexCategory.eq_id_of_mono l u mu
  subst f u
  have st : s = t := by
    funext j
    exact Set.Subset.antisymm (fun _ h => v.marked _ j h) (fun _ h => mar _ j h)
  subst t
  have eq := (read_id _ g v).symm.trans q
  cases eq
  rfl

theorem normalForm (z : Record i n k m) :
    ∃! w : Record i n k m, w.cls = z.cls ∧ MinLength w := by
  obtain ⟨w,e,h⟩ := shorten z
  exact ⟨w,⟨e,h⟩,fun u hu => minUnique _ _ hu.2 h (hu.1.trans e.symm)⟩

lemma full_iff (P : Path i n k) {s : Flag P.l m}
    (h : Admissible 0 (Fin.last P.l.len) s) :
    Full (P.record h) ↔ ∀ j, j ≠ 0 → j ≠ Fin.last P.l.len →
      j ∉ s 0 ∧ j ∈ s (Fin.last m.len) := by
  constructor
  · intro hf j hj he
    obtain ⟨v,hv⟩ := (hf j).1
    refine ⟨fun h0 => ?_,h.1 (Fin.le_last v) hv⟩
    rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) ((P.t ≫ cut).toOrderHom j) with t|t
    · exact hj (le_antisymm ((hf 0).2.1 j h0 t) (Fin.zero_le _))
    · exact he (le_antisymm (Fin.le_last _) ((hf _).2.2 j h0 t))
  · intro a j
    have mem : j ∈ s (Fin.last m.len) := by
      by_cases u : j = 0
      · exact u.symm ▸ (h.2 _).1
      by_cases v : j = Fin.last P.l.len
      · exact v.symm ▸ (h.2 _).2.1
      exact (a j u v).2
    have ends' (b) (hb : b ∈ s 0) : b = 0 ∨ b = Fin.last P.l.len :=
      or_iff_not_imp_left.mpr (fun hv => by_contra fun he => (a b hv he).1 hb)
    refine ⟨⟨Fin.last m.len,mem⟩,?_,?_⟩
    · intro b hb e
      rcases ends' b hb with rfl|rfl
      · exact Fin.zero_le _
      · exact (zero_ne_one (e.symm.trans P.hi)).elim
    · intro b hb e
      rcases ends' b hb with rfl|rfl
      · exact (zero_ne_one (P.lo.symm.trans e)).elim
      · exact Fin.le_last _

end Cells

namespace Attachment
universe v
variable {W : SSet.{u}} {I : Type v} (v₀ : Δ[0] ⟶ W)
  (X : I → SSet.{u}) (D : ∀ i, (X i).Subcomplex) (f : ∀ i, X i ⟶ W)
  (r : I → I → Prop)

structure Diagram : Prop where
  wf : WellFounded r
  boundary (i) : anodyneExtensions (D i).ι
  cover {m} (z : W.obj m) : (∃ a, v₀.app m a = z) ∨
    ∃ i x, x ∉ (D i).obj m ∧ (f i).app m x = z
  lower (i) {m} (x : (X i).obj m) : x ∈ (D i).obj m →
    (∃ a, v₀.app m a = (f i).app m x) ∨
    ∃ j, r j i ∧ ∃ y, y ∉ (D j).obj m ∧ (f j).app m y = (f i).app m x
  away (i) {m} (x : (X i).obj m) : x ∉ (D i).obj m →
    ∀ a, v₀.app m a ≠ (f i).app m x
  unique {m} (i j) (x : (X i).obj m) (y : (X j).obj m) :
    x ∉ (D i).obj m → y ∉ (D j).obj m → (f i).app m x = (f j).app m y →
    (⟨i,x⟩ : Σ j, (X j).obj m) = ⟨j,y⟩

variable {v₀ X D f r} (G : Diagram v₀ X D f r)
  {E S : SSet.{u}} {p : E ⟶ S} {a : Δ[0] ⟶ E} {b : W ⟶ S}
  (sq : CommSq a v₀ p b)

def Fits (i : I) (d : X i ⟶ E) (earlier : ∀ j, r j i → (X j ⟶ E))
    (a : Δ[0] ⟶ E) (p : E ⟶ S) (b : W ⟶ S) (v₀ : Δ[0] ⟶ W)
    (D : ∀ i, (X i).Subcomplex) (f : ∀ i, X i ⟶ W) : Prop :=
  d ≫ p = f i ≫ b ∧
  ∀ m (x : (X i).obj m), x ∈ (D i).obj m →
    (∀ z, v₀.app m z = (f i).app m x → d.app m x = a.app m z) ∧
    ∀ j (h : r j i) y, y ∉ (D j).obj m → (f j).app m y = (f i).app m x →
      d.app m x = (earlier j h).app m y

include G in
lemma chooseMaps (a : Δ[0] ⟶ E) (p : E ⟶ S) (b : W ⟶ S) :
    ∃ d : ∀ i, X i ⟶ E, ∀ i,
      (∃ u, Fits i u (fun j (_ : r j i) => d j) a p b v₀ D f) →
      Fits i (d i) (fun j (_ : r j i) => d j) a p b v₀ D f := by
  classical
  let step (i : I) (rec : ∀ j, r j i → (X j ⟶ E)) :=
    if h : ∃ u, Fits i u rec a p b v₀ D f then h.choose
    else stdSimplex.isTerminalObj₀.from (X i) ≫ a
  let d := G.wf.fix (C := fun i => X i ⟶ E) step
  refine ⟨d,fun i h => ?_⟩
  have e : d i = step i (fun j _ => d j) := G.wf.fix_eq step i
  rw [e]
  unfold step
  rw [dite_eq_left h]
  exact h.choose_spec

include G in
lemma values (a : Δ[0] ⟶ E) (d : ∀ i, X i ⟶ E) :
    ∃ val : ∀ m, W.obj m → E.obj m,
    (∀ m z, val m (v₀.app m z) = a.app m z) ∧
    ∀ i m x, x ∉ (D i).obj m → val m ((f i).app m x) = (d i).app m x := by
  have aux (m) (z : W.obj m) :
      ∃ t : E.obj m, (∀ x, v₀.app m x = z → t = a.app m x) ∧
        ∀ i y, y ∉ (D i).obj m → (f i).app m y = z → t = (d i).app m y := by
    rcases G.cover z with ⟨x,rfl⟩|⟨i,y,h,rfl⟩
    · refine ⟨a.app m x,fun w _ => congrArg (a.app m) (stdSimplex.ext x w (fun j => by omega)),?_⟩
      exact fun i y hy e => (G.away i y hy x e.symm).elim
    · refine ⟨(d i).app m y,fun w e => (G.away i y h w e).elim,?_⟩
      intro j w hw eq
      exact congrArg (fun v : Σ j, (X j).obj m => (d v.1).app m v.2)
        (G.unique i j y w h hw eq.symm)
  choose val hv using aux
  exact ⟨val,fun m z => (hv _ _).1 _ rfl,fun i m x h => (hv _ _).2 i x h rfl⟩

include G in
theorem attach : anodyneExtensions v₀ := by
  intro E S p hp
  constructor
  intro a b sq
  obtain ⟨d,fix⟩ := chooseMaps G a p b
  obtain ⟨val,base,cell⟩ := values G a d
  have good (i : I) : (d i ≫ p = f i ≫ b) ∧
      ∀ m x, val m ((f i).app m x) = (d i).app m x := by
    induction i using G.wf.induction with
    | h i ih =>
      have low (m) (x : (D i).toSSet.obj m) :
          p.app m (val m ((f i).app m x.val)) = b.app m ((f i).app m x.val) ∧
          ∀ l (u : m ⟶ l), val l (W.map u ((f i).app m x.val)) =
            E.map u (val m ((f i).app m x.val)) := by
        rcases G.lower i x.val x.property with ⟨z,e⟩|⟨j,h,y,_,e⟩
        · rw [← e,base]
          refine ⟨ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) z,?_⟩
          intro l u
          rw [← NatTrans.naturality_apply,base,NatTrans.naturality_apply]
        · rw [← e,(ih j h).2]
          refine ⟨ConcreteCategory.congr_hom (NatTrans.congr_app (ih j h).1 m) y,?_⟩
          intro l u
          rw [← NatTrans.naturality_apply,(ih j h).2,NatTrans.naturality_apply]
      let t : (D i).toSSet ⟶ E :=
        { app m := ↾fun x => val m ((f i).app m x.val)
          naturality := by
            intro m l u
            ext x : 3
            exact (congrArg (val l) (NatTrans.naturality_apply (f i) u x.val)).trans
              ((low m x).2 l u) }
      have := G.boundary i p hp
      let q : CommSq t (D i).ι p (f i ≫ b) := ⟨by
        ext m x : 4
        exact (low m x).1⟩
      have h : Fits i q.lift (fun j (_ : r j i) => d j) a p b v₀ D f := by
        refine ⟨q.fac_right,?_⟩
        intro m x hx
        have eq : q.lift.app m x = val m ((f i).app m x) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app q.fac_left m) ⟨x,hx⟩
        rw [eq]
        exact ⟨fun z e => by rw [← e,base],fun j _ y hy e => by rw [← e,cell _ _ _ hy]⟩
      obtain ⟨e,w⟩ := fix i ⟨_,h⟩
      refine ⟨e,fun m x => ?_⟩
      by_cases hx : x ∈ (D i).obj m
      · rcases G.lower i x hx with ⟨z,ez⟩|⟨j,hj,y,hy,ey⟩
        · rw [(w _ x hx).1 _ ez,← ez,base]
        · rw [(w _ x hx).2 j hj y hy ey,← ey,cell _ _ _ hy]
      · exact cell _ _ _ hx
  let L : W ⟶ E :=
    { app m := ↾val m
      naturality := by
        intro m l u
        ext x : 3
        change val l (W.map u x) = E.map u (val m x)
        rcases G.cover x with ⟨z,rfl⟩|⟨i,y,_,rfl⟩
        · rw [← NatTrans.naturality_apply,base,base,NatTrans.naturality_apply]
        · rw [← NatTrans.naturality_apply,(good i).2,(good i).2,NatTrans.naturality_apply] }
  refine ⟨⟨L,?_,?_⟩⟩
  · ext m x : 4
    exact base m x
  · ext m x : 4
    change p.app m (val m x) = b.app m x
    rcases G.cover x with ⟨z,rfl⟩|⟨i,y,_,rfl⟩
    · rw [base]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) z
    · rw [(good i).2]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (good i).1 m) y

end Attachment

namespace Cells
variable {A B : SSet.{u}} {i : A ⟶ B} {n m l d : SimplexCategory}
  {k : SimplexCategoryᵒᵖ}

/-- One coordinate per internal vertex of the chain. -/
def cube (l : SimplexCategory) : SSet.{u} where
  obj m := ULift.{u} {s : Flag l m.unop // Admissible 0 (Fin.last l.len) s}
  map f := ↾fun x => ⟨⟨x.down.val ∘ f.unop.toOrderHom,
    ⟨x.down.property.1.comp f.unop.toOrderHom.monotone,fun _ => x.down.property.2 _⟩⟩⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl

variable {M L : SimplexCategoryᵒᵖ}
abbrev flag (x : (cube.{u} l).obj M) := x.down.val

lemma cube_ext {x y : (cube.{u} l).obj M}
    (h : ∀ v j, j ∈ flag x v ↔ j ∈ flag y v) : x = y :=
  ULift.ext (Subtype.ext (funext fun v => Set.ext (h v)))

def Inside (j : Index l) : Prop := j ≠ 0 ∧ j ≠ Fin.last l.len
def Varies (x : (cube.{u} l).obj M) (j : Index l) : Prop :=
  j ∉ flag x 0 ∧ j ∈ flag x (Fin.last M.unop.len)

lemma varies_map {x : (cube.{u} l).obj M} {j} {f : M ⟶ L}
    (h : Varies ((cube l).map f x) j) : Varies x j :=
  ⟨fun e => h.1 (x.down.property.1 (Fin.zero_le (f.unop.toOrderHom 0)) e),
   x.down.property.1 (Fin.le_last (f.unop.toOrderHom _)) h.2⟩

def bit (x : (cube.{u} l).obj M) (j : Index l) : (Δ[1] : SSet.{u}).obj M := by
  classical
  exact stdSimplex.objMk ⟨fun v => if j ∈ flag x v then 1 else 0,by
    intro a b h
    dsimp only
    split_ifs with p q r
    · exact le_rfl
    · exact (q (x.down.property.1 h p)).elim
    · exact Fin.zero_le _
    · exact le_rfl⟩

lemma bit_one (x : (cube.{u} l).obj M) (j : Index l) (v) :
    stdSimplex.asOrderHom (bit x j) v = 1 ↔ j ∈ flag x v := by
  classical
  change (if j ∈ flag x v then (1 : Fin 2) else 0) = 1 ↔ _
  simp

def side (j : Index l) : (cube.{u} l).Subcomplex where
  obj _ := {x | ¬ ∀ b, Inside b → b ≠ j → Varies x b}
  map f _ hx h := hx fun b hb e => varies_map (f := f) (h b hb e)

def box (j : Index l) (c : Fin 2) : (cube.{u} l).Subcomplex where
  obj m := {x | x ∈ (side j).obj m ∨ bit x j = stdSimplex.const 1 c m}
  map := by
    intro m n f x hx
    rcases hx with h|h
    · exact Or.inl ((side j).map f h)
    · right
      exact congrArg ((Δ[1] : SSet.{u}).map f) h

variable {j : Index l} (hj : Inside j)
include hj in
def replaceBit : cube.{u} l ⊗ Δ[1] ⟶ cube l where
  app m := ↾fun x => ⟨⟨fun v => {b | if b = j then stdSimplex.asOrderHom x.2 v = 1
      else b ∈ flag x.1 v},by
    constructor
    · intro v w h b hb
      simp only [Set.mem_ofPred_eq] at *
      split_ifs at * with e
      · exact le_antisymm (Fin.le_last _) (hb ▸ (stdSimplex.asOrderHom x.2).monotone h)
      · exact x.1.down.property.1 h hb
    · intro v
      exact ⟨by rw [Set.mem_ofPred_eq,ite_eq_right (Ne.symm hj.1)]; exact (x.1.down.property.2 v).1,
        by rw [Set.mem_ofPred_eq,ite_eq_right (Ne.symm hj.2)]; exact (x.1.down.property.2 v).2.1,
        fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩⟩
  naturality := by intros; rfl

include hj in
lemma replaced (x : (cube.{u} l).obj M) (t : (Δ[1] : SSet.{u}).obj M) :
    bit ((replaceBit hj).app M (x,t)) j = t := by
  apply stdSimplex.ext
  intro v
  have h := bit_one ((replaceBit hj).app M (x,t)) j v
  change _ ↔ (if j = j then stdSimplex.asOrderHom t v = 1 else j ∈ flag x v) at h
  rw [ite_eq_left rfl] at h
  change stdSimplex.asOrderHom (bit ((replaceBit hj).app M (x,t)) j) v = stdSimplex.asOrderHom t v
  omega

include hj in
lemma side_replace (x : (side.{u} j).toSSet.obj M) (t : (Δ[1] : SSet.{u}).obj M) :
    (replaceBit hj).app M (x.val,t) ∈ (side j).obj M := by
  intro h
  apply x.property
  intro b hb he
  have eq (v) : b ∈ flag ((replaceBit hj).app M (x.val,t)) v ↔ b ∈ flag x.val v :=
    iff_of_eq (ite_eq_right he)
  exact ⟨fun hv => (h b hb he).1 ((eq _).mpr hv),(eq _).mp (h b hb he).2⟩

def graph (j : Index l) : cube.{u} l ⟶ cube l ⊗ Δ[1] where
  app m := ↾fun x => (x,bit x j)
  naturality := by intros; rfl

include hj in
lemma graph_replace : graph.{u} j ≫ replaceBit hj = 𝟙 _ := by
  ext m x : 4
  apply cube_ext
  intro v b
  change (if b = j then stdSimplex.asOrderHom (bit x j) v = 1 else b ∈ flag x v) ↔ b ∈ flag x v
  split
  · subst b
    exact bit_one _ _ _
  · rfl

include hj in
theorem box_anodyne (c : Fin 2) : anodyneExtensions (box.{u} j c).ι := by
  let D := box.{u} j c
  let H := replaceBit.{u} hj
  let R := side.{u} j
  have h₀ : Subcomplex.range (MotKan.endpoint _ c ≫ H) ≤ D := by
    rintro m _ ⟨x,rfl⟩
    exact Or.inr (replaced hj x (stdSimplex.const 1 c m))
  have h₁ : Subcomplex.range ((R.ι ▷ Δ[1]) ≫ H) ≤ D := by
    rintro m _ ⟨⟨x,t⟩,rfl⟩
    exact Or.inl (side_replace hj x t)
  let g := Subcomplex.lift _ h₀
  let w := Subcomplex.lift _ h₁
  intro E S p hp
  have : HomotopicalAlgebra.Fibration p := (HomotopicalAlgebra.fibration_iff _).mpr hp
  constructor
  intro a b sq
  obtain ⟨L,e,r,h⟩ := MotKan.prism R p c (g ≫ a) (w ≫ a) (H ≫ b)
    (by rw [Category.assoc,sq.w]; rfl)
    (by rw [Category.assoc,sq.w]; rfl)
    (by rfl)
  refine ⟨⟨graph j ≫ L,?_,?_⟩⟩
  · ext m x : 4
    have fix : H.app m (x.val,bit x.val j) = x.val :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (graph_replace hj) m) x.val
    rcases x.property with hx|hx
    · have eq := ConcreteCategory.congr_hom (NatTrans.congr_app r m)
        ((⟨x.val,hx⟩,bit x.val j) : (R.toSSet ⊗ Δ[1]).obj m)
      exact eq.trans (congrArg (a.app m) (Subtype.ext fix))
    · change L.app m (x.val,bit x.val j) = _
      rw [hx]
      rw [hx] at fix
      have eq := ConcreteCategory.congr_hom (NatTrans.congr_app e m) x.val
      exact eq.trans (congrArg (a.app m) (Subtype.ext fix))
  · rw [Category.assoc,h,← Category.assoc,graph_replace,Category.id_comp]
end Cells
namespace Cells
variable {A B : SSet.{u}} {i : A ⟶ B} {n m l d e : SimplexCategory}
  {k : SimplexCategoryᵒᵖ}

variable {M L : SimplexCategoryᵒᵖ} {N : ℕ} [Mono i]
  {s : Set (Panels.Labels N)} {y : B.obj k}

def Path.result (P : Path i n k) :=
  B.map (P.F.map (homOfLE (show (0 : Index P.l) ≤ Fin.last P.l.len from Fin.zero_le _)) ≫ P.out)
    P.x.val

structure Tile (i : A ⟶ B) (N : ℕ) (k : SimplexCategoryᵒᵖ)
    (s : Set (Panels.Labels N)) (y : B.obj k) extends Path i ⦋N⦌ k where
  rigid : Rigid toPath
  result_eq : toPath.result = y
  labels (j : Index l) : some (time.toOrderHom j) ∈ s ∧ (t.toOrderHom j = 1 → none ∈ s)

abbrev Fib (i : A ⟶ B) [Mono i] (N : ℕ) (k : SimplexCategoryᵒᵖ)
    (s : Set (Panels.Labels N)) (y : B.obj k) := (Panels.fiber i N k s y).toSSet

abbrev underlying (x : (Fib i N k s y).obj M) := x.val.val.val

lemma fib_ext {x x' : (Fib i N k s y).obj M} (h : underlying x = underlying x') : x = x' :=
  Subtype.ext (Subtype.ext (Subtype.ext h))

variable (hs : s ≠ Set.univ)

namespace Tile
variable (P : Tile i N k s y)
abbrev recOf (x : (cube.{u} P.l).obj M) := P.toPath.record x.down.property

include hs in
lemma existsPoint (x : (cube.{u} P.l).obj M) :
    ∃ z : (Fib i N k s y).obj M, underlying z = (P.recOf x).cls :=
  Panels.realizeRecord i N k s y hs (P.recOf x) ⟨P.result_eq,P.labels⟩

include hs in
def realize : cube P.l ⟶ Fib i N k s y where
  app _ := ↾fun x => (P.existsPoint hs x).choose
  naturality := by
    intro m l f
    ext x : 3
    apply fib_ext
    exact (P.existsPoint hs _).choose_spec.trans
      (congrArg (((resolution i ⦋N⦌).obj k).map f) (P.existsPoint hs x).choose_spec.symm)

include hs in
lemma realize_eq (x : (cube.{u} P.l).obj M) :
    underlying ((P.realize hs).app M x) = (P.recOf x).cls :=
  (P.existsPoint hs x).choose_spec

def Interior (x : (cube.{u} P.l).obj M) := ∀ j, Inside j → Varies x j

omit [Mono i] in
lemma min_iff (x : (cube.{u} P.l).obj M) :
    MinLength (P.recOf x) ↔ P.Interior x := by
  rw [show P.Interior x ↔ Full (P.recOf x) from
    (show P.Interior x ↔ ∀ j, j ≠ 0 → j ≠ Fin.last P.l.len → Varies x j from
      ⟨fun h j u v => h j ⟨u,v⟩,fun h j v => h j v.1 v.2⟩).trans
        (full_iff P.toPath x.down.property).symm]
  exact ⟨minFull _,rigid_min P.toPath P.rigid _⟩
end Tile

lemma presentation (x : (Fib i N k s y).obj M) :
    ∃ (P : Tile i N k s y) (v : (cube.{u} P.l).obj M),
      P.Interior v ∧ (P.recOf v).cls = underlying x := by
  obtain ⟨z,zp,ze⟩ := Panels.representative i N k s y x
  obtain ⟨w,we,h⟩ := shorten z
  obtain ⟨Q,t,g,rfl⟩ := minPath w h
  have out : Q.result = y := by
    have e := congrArg (((projection i ⦋N⦌).app k).app M) we
    exact (congrArg Prod.fst e).trans zp.1
  have labels (j : Index Q.l) :
      some (Q.time.toOrderHom j) ∈ s ∧ (Q.t.toOrderHom j = 1 → none ∈ s) := by
    have e : (Q.record g).support = z.support :=
      congrArg (fun a => Crossing.support (i := i) (n := ⦋N⦌) (k := k) (m := M.unop) a) we
    have mem : (Q.t.toOrderHom j,Q.time.toOrderHom j) ∈ z.support :=
      e ▸ (show (Q.t.toOrderHom j,Q.time.toOrderHom j) ∈ (Q.record g).support from
        ⟨j,minFull _ h j,rfl⟩)
    obtain ⟨r,_,er⟩ := mem
    rw [← (Prod.mk.inj er).1,← (Prod.mk.inj er).2]
    exact zp.2 r
  let P : Tile i N k s y := ⟨Q,minRigid Q g h,out,labels⟩
  let v : (cube.{u} P.l).obj M := ⟨⟨t,g⟩⟩
  exact ⟨P,v,(P.min_iff v).mp h,we.trans ze⟩

omit [Mono i] in
lemma tile_unique {P Q : Tile i N k s y} {x : (cube.{u} P.l).obj M} {z : (cube.{u} Q.l).obj M}
    (hx : P.Interior x) (hz : Q.Interior z) (e : (P.recOf x).cls = (Q.recOf z).cls) :
    (⟨P,x⟩ : Σ T : Tile i N k s y, (cube.{u} T.l).obj M) = ⟨Q,z⟩ := by
  have eq := minUnique _ _ ((P.min_iff _).mpr hx) ((Q.min_iff _).mpr hz) e
  obtain ⟨⟨l,F,t,p,lo,hi,a,b⟩,_,_,_⟩ := P
  obtain ⟨⟨l',F',t',p',lo',hi',a',b'⟩,_,_,_⟩ := Q
  obtain ⟨⟨s,h⟩⟩ := x
  obtain ⟨⟨s',h'⟩⟩ := z
  dsimp only [Tile.recOf,Path.record] at eq
  injection eq
  subst_vars
  rfl

include hs in
lemma uniqueRealization {P Q : Tile i N k s y} {x : (cube.{u} P.l).obj M} {z : (cube.{u} Q.l).obj M}
    (hx : P.Interior x) (hz : Q.Interior z)
    (e : (P.realize hs).app M x = (Q.realize hs).app M z) :
    (⟨P,x⟩ : Σ T : Tile i N k s y, (cube.{u} T.l).obj M) = ⟨Q,z⟩ :=
  tile_unique hx hz (((P.realize_eq hs x).symm.trans (congrArg underlying e)).trans
    (Q.realize_eq hs z))

/-- Face of a cube used as the free face. For c = 0 it trims at an
upper vertex, and for c = 1 it deletes an unused lower vertex. -/
structure Frame (T : Tile i N k s y) where
  d : SimplexCategory
  j : Index T.l
  hj : Inside j
  c : Fin 2
  f : d ⟶ T.l
  mono : StrictMono f.toOrderHom
  first : f.toOrderHom 0 = 0
  last : f.toOrderHom (Fin.last d.len) = if c = 0 then j else Fin.last T.l.len
  skip : ∀ b, f.toOrderHom b ≠ (if c = 0 then Fin.last T.l.len else j)
  range : ∀ b, b ≠ (if c = 0 then Fin.last T.l.len else j) → ∃ u, f.toOrderHom u = b
  upper : (T.t ≫ cut).toOrderHom (f.toOrderHom (Fin.last d.len)) = 1

namespace Frame
variable {T : Tile i N k s y} (F : Frame T)

omit [Mono i]
lemma internal (b : Index F.d) :
    Inside b ↔ Inside (F.f.toOrderHom b) ∧ F.f.toOrderHom b ≠ F.j := by
  constructor
  · rintro ⟨h,e⟩
    have p := F.mono (lt_of_le_of_ne (Fin.zero_le b) (Ne.symm h))
    have q := F.mono (lt_of_le_of_ne (Fin.le_last b) e)
    rw [F.first] at p
    rw [F.last] at q
    split at q
    · exact ⟨⟨p.ne', (q.trans_le (Fin.le_last _)).ne⟩,q.ne⟩
    · refine ⟨⟨p.ne',q.ne⟩,?_⟩
      exact (show F.f.toOrderHom b ≠ F.j by simpa [*] using F.skip b)
  · rintro ⟨⟨h,e⟩,u⟩
    refine ⟨fun a => h (a ▸ F.first),?_⟩
    intro a
    subst b
    rw [F.last] at e u
    split at e <;> simp_all

lemma mem_other {b} (hb : Inside b) (e : b ≠ F.j) :
    ∃ u, Inside u ∧ F.f.toOrderHom u = b := by
  obtain ⟨u,rfl⟩ := F.range b (by split; exact hb.2; exact e)
  exact ⟨_,(F.internal u).mpr ⟨hb,e⟩,rfl⟩

def injectFlag (x : (cube.{u} F.d).obj M) : (cube.{u} T.l).obj M :=
  ⟨⟨fun v => imageFlag F.f (flag x) v ∪ {Fin.last T.l.len}, by
    have h := admissible_image F.f x.down.property
    exact ⟨fun _ _ e => Set.union_subset_union (h.1 e) le_rfl,
      fun v => ⟨Or.inl (F.first ▸ (h.2 v).1),Or.inr rfl,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩⟩⟩

lemma inject_mem (x : (cube.{u} F.d).obj M) (v) (b) :
    F.f.toOrderHom b ∈ flag (F.injectFlag x) v ↔ b ∈ flag x v := by
  constructor
  · rintro (⟨w,hw,e⟩|h)
    · exact F.mono.injective e ▸ hw
    · have eq : F.f.toOrderHom b = Fin.last T.l.len := h
      have w : b = Fin.last F.d.len := F.mono.injective (le_antisymm
        (F.mono.monotone (Fin.le_last _)) ((Fin.le_last _).trans_eq eq.symm))
      rw [w]
      exact (x.down.property.2 v).2.1
  · exact fun h => Or.inl ⟨b,h,rfl⟩

lemma inject_inj : Function.Injective (fun x : (cube.{u} F.d).obj M => F.injectFlag x) := by
  intro x y h
  apply cube_ext
  intro v b
  change F.injectFlag x = F.injectFlag y at h
  rw [← F.inject_mem x,← F.inject_mem y,h]

lemma pivot (x : (cube.{u} F.d).obj M) (v) :
    F.j ∈ flag (F.injectFlag x) v ↔ F.c = 0 := by
  constructor
  · rintro (⟨w,_,e⟩|h)
    · by_contra bad
      exact F.skip w (by rw [ite_eq_right bad]; exact e)
    · exact (F.hj.2 h).elim
  · intro h
    exact Or.inl ⟨_,(x.down.property.2 v).2.1,F.last.trans (ite_eq_left h)⟩

lemma insert_not_box (x : (cube.{u} F.d).obj M) (h : ∀ b, Inside b → Varies x b) :
    F.injectFlag x ∉ (box F.j F.c).obj M := by
  rintro (bad|e)
  · apply bad
    intro j hj ne
    obtain ⟨b,hb,rfl⟩ := F.mem_other hj ne
    exact ⟨fun t => (h b hb).1 ((F.inject_mem x _ _).mp t),
      (F.inject_mem x _ _).mpr (h b hb).2⟩
  · have u := (bit_one (F.injectFlag x) F.j 0).trans (F.pivot x 0)
    rw [e] at u
    change F.c = 1 ↔ F.c = 0 at u
    omega

lemma insert_not_interior (x : (cube.{u} F.d).obj M) : ¬ T.Interior (F.injectFlag x) := by
  intro h
  obtain ⟨u,v⟩ := h F.j F.hj
  exact u ((F.pivot x _).mpr ((F.pivot x _).mp v))

lemma outside (x : (cube.{u} T.l).obj M) (h : x ∉ (box F.j F.c).obj M) :
    T.Interior x ∨ ∃ z : (cube.{u} F.d).obj M,
      (∀ b, Inside b → Varies z b) ∧ F.injectFlag z = x := by
  have other (b) (hb : Inside b) (e : b ≠ F.j) : Varies x b :=
    by_contra fun u => h (Or.inl fun w => u (w b hb e))
  by_cases hv : Varies x F.j
  · left
    intro b hb
    by_cases e : b = F.j
    · exact e.symm ▸ hv
    exact other b hb e
  right
  have piv (v) : F.j ∈ flag x v ↔ F.c = 0 := by
    have fixed (u w) (hu : F.j ∈ flag x u) : F.j ∈ flag x w := by
      by_contra e
      exact hv ⟨fun a => e (x.down.property.1 (Fin.zero_le _) a),
        x.down.property.1 (Fin.le_last _) hu⟩
    by_contra bad
    apply h
    right
    apply stdSimplex.ext
    intro w
    have q := (bit_one x F.j w).trans (show F.j ∈ flag x w ↔ F.j ∈ flag x v from
      ⟨fixed _ _,fixed _ _⟩)
    change stdSimplex.asOrderHom (bit x F.j) w = F.c
    change (stdSimplex.asOrderHom (bit x F.j) w : Fin 2) = 1 ↔ F.j ∈ flag x v at q
    by_cases hv : F.j ∈ flag x v
    · simp only [hv,iff_true] at q
      simp only [hv,true_iff] at bad
      exact q.trans ((show ∀ a : Fin 2, a ≠ 0 → 1 = a by decide) _ bad)
    · simp only [hv,iff_false] at q
      simp only [hv,false_iff] at bad
      exact ((show ∀ a : Fin 2, a ≠ 1 → a = 0 by decide) _ q).trans (not_not.mp bad).symm
  let z : (cube.{u} F.d).obj M :=
    ⟨⟨fun v => F.f.toOrderHom ⁻¹' flag x v, by
      refine ⟨fun _ _ e => Set.preimage_mono (x.down.property.1 e),fun v => ⟨?_,?_,
        fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
      · rw [Set.mem_preimage,F.first]
        exact (x.down.property.2 v).1
      · rw [Set.mem_preimage,F.last]
        split
        · exact (piv v).mpr ‹_›
        · exact (x.down.property.2 v).2.1⟩⟩
  refine ⟨z,fun b hb => other _ ((F.internal b).mp hb).1 ((F.internal b).mp hb).2,?_⟩
  apply cube_ext
  intro v b
  by_cases hb : b = F.j
  · rw [hb,F.pivot,piv]
  by_cases he : b = Fin.last T.l.len
  · subst b
    exact iff_of_true ((F.injectFlag z).down.property.2 _).2.1 (x.down.property.2 _).2.1
  obtain ⟨u,rfl⟩ := F.range b (by split; exact he; exact hb)
  exact F.inject_mem z v u

def short : Path i ⦋N⦌ k where
  l := F.d
  F := F.f.toOrderHom.toFunctor ⋙ T.F
  t := F.f ≫ T.t
  time := F.f ≫ T.time
  lo := by change (T.t ≫ cut).toOrderHom (F.f.toOrderHom 0) = 0; rw [F.first,T.lo]
  hi := F.upper
  x := carry (F := T.F) (t := T.t) (a := 0) (b := F.f.toOrderHom 0) (Fin.zero_le _) T.x
  out := T.F.map (homOfLE (Fin.le_last (F.f.toOrderHom (Fin.last F.d.len)))) ≫ T.out

lemma short_eq (x : (cube.{u} F.d).obj M) :
    (F.short.record x.down.property).cls = (T.recOf (F.injectFlag x)).cls := by
  let b := F.f.toOrderHom (Fin.last F.d.len)
  let v := T.F.map (homOfLE (Fin.le_last b)) ≫ T.out
  let a := F.f.toOrderHom 0
  have lo : (T.t ≫ cut).toOrderHom a = 0 := F.short.lo
  let input : Input i T.F T.t a := carry (Fin.zero_le a) T.x
  have eq := Ident.reindex T.F T.t T.time F.f x.down.property lo F.upper input v
  refine (Quot.sound eq).trans ?_
  have left := admissible_image F.f x.down.property
  have mid : Admissible 0 b (imageFlag F.f (flag x)) := F.first ▸ left
  let last := Fin.last T.l.len
  let tail : Flag T.l M.unop := fun _ => {b,last}
  have h : Admissible b last tail := by
    refine ⟨fun _ _ _ => le_rfl,fun _ => ⟨by simp [tail],by simp [tail],?_⟩⟩
    rintro j (rfl|e)
    · exact ⟨le_rfl,Fin.le_last _⟩
    · rw [show j = last from e]
      exact ⟨Fin.le_last _,le_rfl⟩
  have w (r) : flag (F.injectFlag x) r = imageFlag F.f (flag x) r ∪ tail r := by
    ext j
    change (j ∈ imageFlag F.f (flag x) r ∨ j = last) ↔
      j ∈ imageFlag F.f (flag x) r ∨ j = b ∨ j = last
    have mb : b ∈ imageFlag F.f (flag x) r := (left.2 r).2.1
    grind
  have e := Ident.after T.F T.t T.time mid h (F.injectFlag x).down.property w
    T.lo F.upper T.hi T.x T.out
  refine Eq.trans ?_ (Quot.sound e).symm
  apply congrArg Record.cls
  have start : a = 0 := F.first
  change Record.mk _ T.F T.t T.time a b _ left lo F.upper (carry (Fin.zero_le a) T.x) v =
    Record.mk _ T.F T.t T.time 0 b _ mid T.lo F.upper T.x v
  suffices ∀ a' : Index T.l, a' = 0 → ∀ (lft : Admissible a' b (imageFlag F.f (flag x)))
      (e : (T.t ≫ cut).toOrderHom a' = 0),
      Record.mk _ T.F T.t T.time a' b _ lft e F.upper (carry (Fin.zero_le a') T.x) v =
      Record.mk _ T.F T.t T.time 0 b _ mid T.lo F.upper T.x v from this a start left lo
  rintro _ rfl lft e
  congr 1
  apply Subtype.ext
  change B.map (T.F.map (𝟙 _)) T.x.val = T.x.val
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  rfl

def bottom (r : Rigid F.short) : Tile i N k s y where
  toPath := F.short
  rigid := r
  result_eq := by
    let x : (cube.{u} F.d).obj (op ⦋0⦌) :=
      ⟨⟨fun _ => Set.univ,⟨fun _ _ _ => le_rfl,fun _ =>
        ⟨trivial,trivial,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩⟩⟩
    have e := congrArg (((projection i ⦋N⦌).app k).app (op ⦋0⦌)) (F.short_eq x)
    exact (congrArg Prod.fst e).trans T.result_eq
  labels j := T.labels (F.f.toOrderHom j)

lemma box_not_full {x : (cube.{u} T.l).obj M} (h : x ∈ (box F.j F.c).obj M) :
    ¬ T.Interior x := by
  intro hi
  rcases h with h|h
  · exact h fun j hj _ => hi j hj
  · have a := (bit_one x F.j 0).not.mpr (hi F.j F.hj).1
    have b := (bit_one x F.j (Fin.last M.unop.len)).mpr (hi F.j F.hj).2
    rw [h] at a b
    exact a b

end Frame

omit [Mono i] in
lemma Frame.boundary_misses {T : Tile i N k s y} (F : Frame T)
    {x : (cube.{u} T.l).obj M} (h : x ∈ (box F.j F.c).obj M) :
    ∃ b, ¬ Act (T.recOf x) (F.f.toOrderHom b) := by
  by_contra! all
  have z : Act (T.recOf x) 0 := F.first ▸ all 0
  have l := all (Fin.last F.d.len)
  have fixed (b) (hb : b ∈ flag x 0) :
      b = 0 ∨ b = F.f.toOrderHom (Fin.last F.d.len) ∨ b = Fin.last T.l.len := by
    rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) ((T.t ≫ cut).toOrderHom b) with e|e
    · exact Or.inl (le_antisymm (z.2.1 b hb e) (Fin.zero_le _))
    right
    by_cases he : b = Fin.last T.l.len
    · exact .inr he
    left
    have le := l.2.2 b hb e
    by_cases q : F.c = 0
    · obtain ⟨u,rfl⟩ := F.range b (by rw [ite_eq_left q]; exact he)
      exact le_antisymm (F.mono.monotone (Fin.le_last _)) le
    · rw [F.last,ite_eq_right q] at le ⊢
      exact le_antisymm (Fin.le_last _) le
  rcases h with h|h
  · apply h
    intro b hb he
    obtain ⟨u,_,rfl⟩ := F.mem_other hb he
    constructor
    · intro a
      rcases fixed _ a with p|p|p
      · exact hb.1 p
      · rw [F.last] at p
        split at p
        · exact he p
        · exact hb.2 p
      · exact hb.2 p
    · obtain ⟨v,hv⟩ := (all u).1
      exact x.down.property.1 (Fin.le_last v) hv
  · have q (v) : F.c = 1 ↔ F.j ∈ flag x v := by
      have a := bit_one x F.j v
      rw [h] at a
      exact a
    by_cases e : F.c = 0
    · obtain ⟨v,hv⟩ := l.1
      rw [F.last,ite_eq_left e] at hv
      exact (by decide : (0 : Fin 2) ≠ 1) (e.symm.trans ((q v).mpr hv))
    · have a := fixed _ ((q 0).mp ((show ∀ c : Fin 2, c ≠ 0 → c = 1 by decide) _ e))
      rw [F.last,ite_eq_right e] at a
      exact a.elim F.hj.1 (fun u => F.hj.2 (u.elim id id))

structure Pair (i : A ⟶ B) (N : ℕ) (k : SimplexCategoryᵒᵖ)
    (s : Set (Panels.Labels N)) (y : B.obj k) where
  top : Tile i N k s y
  frame : Frame top
  rigid : Rigid frame.short

namespace Pair
variable (U : Pair i N k s y)
abbrev lower := U.frame.bottom U.rigid
abbrev wall := box.{u} U.frame.j U.frame.c

def Earlier (Q : Tile i N k s y) : Prop :=
  ∃ (m : SimplexCategoryᵒᵖ) (x : (cube.{u} U.top.l).obj m)
    (g : Q.l ⟶ U.top.l) (t : Flag Q.l m.unop) (v : Visits (U.top.recOf x) g t),
    StrictMono g.toOrderHom ∧ read (U.top.recOf x) g v = Q.toPath ∧
      ∃ j, U.frame.f.toOrderHom j ∉ Set.range g.toOrderHom

omit [Mono i] in
lemma on_boundary {Q : Tile i N k s y} {x : (cube.{u} U.top.l).obj M}
    {z : (cube.{u} Q.l).obj M} (hx : x ∈ U.wall.obj M) (hz : Q.Interior z)
    (e : (Q.recOf z).cls = (U.top.recOf x).cls) : U.Earlier Q := by
  obtain ⟨g,v,h⟩ := (occurs_eq e (flag z) Q.toPath).mp
    (occurs_self Q.toPath z.down.property (minFull _ ((Q.min_iff z).mpr hz)))
  obtain ⟨j,hj⟩ := U.frame.boundary_misses hx
  refine ⟨M,x,g,flag z,v,Q.rigid _ _ _ _ h,h,j,?_⟩
  rintro ⟨b,hb⟩
  exact hj (hb ▸ v.active b)

omit [Mono i]
lemma classified {x : (cube.{u} U.top.l).obj M} (h : x ∉ U.wall.obj M) :
    U.top.Interior x ∨ ∃ z : (cube.{u} U.lower.l).obj M,
      U.lower.Interior z ∧ U.frame.injectFlag z = x :=
  U.frame.outside _ h

lemma top_off {x : (cube.{u} U.top.l).obj M} (h : U.top.Interior x) : x ∉ U.wall.obj M :=
  fun w => U.frame.box_not_full w h

lemma lower_off {z : (cube.{u} U.lower.l).obj M} (h : U.lower.Interior z) :
    U.frame.injectFlag z ∉ U.wall.obj M := U.frame.insert_not_box z h

lemma lower_eq (z : (cube.{u} U.lower.l).obj M) :
    (U.lower.recOf z).cls = (U.top.recOf (U.frame.injectFlag z)).cls := U.frame.short_eq z

lemma top_or_lower {x : (cube.{u} U.top.l).obj M} {Q : Tile i N k s y}
    {z : (cube.{u} Q.l).obj M} (h : x ∉ U.wall.obj M) (hz : Q.Interior z)
    (e : (U.top.recOf x).cls = (Q.recOf z).cls) :
    U.top = Q ∨ U.lower = Q := by
  rcases U.classified h with hx|⟨w,hw,rfl⟩
  · exact .inl (congrArg Sigma.fst (tile_unique hx hz e))
  · exact .inr (congrArg Sigma.fst (tile_unique hw hz ((U.lower_eq w).trans e)))

lemma inject {x z : (cube.{u} U.top.l).obj M} (h : x ∉ U.wall.obj M) (g : z ∉ U.wall.obj M)
    (ne : U.top ≠ U.lower) (e : (U.top.recOf x).cls = (U.top.recOf z).cls) :
    x = z := by
  rcases U.classified h with hx|⟨x,hx,rfl⟩ <;> rcases U.classified g with hz|⟨z,hz,rfl⟩
  · exact eq_of_heq (Sigma.mk.inj (tile_unique hx hz e)).2
  · exact (ne (congrArg Sigma.fst (tile_unique hx hz (e.trans (U.lower_eq z).symm)))).elim
  · exact (ne (congrArg Sigma.fst (tile_unique hz hx (e.symm.trans (U.lower_eq x).symm)))).elim
  · have w := tile_unique hx hz (((U.lower_eq x).trans e).trans (U.lower_eq z).symm)
    rw [show x = z from eq_of_heq (Sigma.mk.inj w).2]
end Pair

variable {a : Index ⦋N⦌} (ha : IsGreatest {j | some j ∈ s} a)
  (hy : Panels.Eligible i N k s y)

omit [Mono i] in
lemma short_min (z : Record i n k m) (h : z.l.len = 1) : MinLength z := by
  intro w _
  rw [h]
  by_contra! bad
  have eq : w.a = w.b := Fin.ext (by have := w.a.isLt; have := w.b.isLt; omega)
  have e := w.lo
  rw [eq,w.hi] at e
  contradiction

include ha hy hs in
def root : Tile i N k s y := by
  let m := op ⦋0⦌
  let x := (Panels.pick i N k s a ha y hy hs).app m (stdSimplex.const 0 0 m)
  let z := Panels.seed i N k s a x
  let P : Path i ⦋N⦌ k := ⟨⦋1⦌,z.F,z.t,z.time,z.lo,z.hi,z.x,z.out⟩
  refine ⟨P,minRigid P (s := z.s) z.h (short_min _ rfl),?_,?_⟩
  · change B.map (𝟙 k ≫ 𝟙 k) _ = _
    rw [Category.id_comp,B.map_id]
    exact (Panels.data_exists i N k s a ha y hy hs m).choose_spec
  · intro j
    exact Panels.allowed i N k s a ha x _ ⟨j,minFull z (short_min _ rfl) j,rfl⟩

include ha hy hs in
lemma root_eq (x : (cube.{u} (root hs ha hy).l).obj M) (t : (Δ[0] : SSet.{u}).obj M) :
    ((root hs ha hy).recOf x).cls =
      underlying ((Panels.center i N k s a ha y hy hs).app M t) := by
  let m := op ⦋0⦌
  let z := Panels.seed i N k s a ((Panels.pick i N k s a ha y hy hs).app m (stdSimplex.const 0 0 m))
  let w := Panels.seed i N k s a ((Panels.pick i N k s a ha y hy hs).app M t)
  change ((root hs ha hy).recOf x).cls = w.cls
  apply congrArg Record.cls
  have h : flag x = fun _ => Set.univ := by
    ext v j
    have q : j = 0 ∨ j = Fin.last (root hs ha hy).l.len :=
      (show ∀ j : Fin 2, j = 0 ∨ j = Fin.last 1 by decide) j
    rcases q with rfl|rfl
    · exact iff_of_true (x.down.property.2 v).1 trivial
    · exact iff_of_true (x.down.property.2 v).2.1 trivial
  have e : z.x = w.x := Subtype.ext
    (((Panels.data_exists i N k s a ha y hy hs m).choose_spec).trans
      ((Panels.data_exists i N k s a ha y hy hs M).choose_spec).symm)
  unfold Tile.recOf Path.record
  congr 1

include ha hy hs in
lemma root_full (x : (cube.{u} (root hs ha hy).l).obj M) :
    (root hs ha hy).Interior x :=
  ((root hs ha hy).min_iff x).mp (short_min _ rfl)

universe v
structure Matching (C : Tile i N k s y) (I : Type v) where
  pair : I → Pair i N k s y
  rel : I → I → Prop
  wf : WellFounded rel
  top_inj : Function.Injective (fun u => (pair u).top)
  lower_inj : Function.Injective (fun u => (pair u).lower)
  disjoint (u v) : (pair u).top ≠ (pair v).lower
  away (u) : (pair u).top ≠ C ∧ (pair u).lower ≠ C
  cover (Q : Tile i N k s y) : Q = C ∨ ∃ u, Q = (pair u).top ∨ Q = (pair u).lower
  earlier (v u) : (pair u).Earlier (pair v).top ∨ (pair u).Earlier (pair v).lower → rel v u

namespace Matching
variable {I : Type v} (H : Matching (root hs ha hy) I)

include H in
lemma open_cover (x : (Fib i N k s y).obj M) :
    (∃ t, (Panels.center i N k s a ha y hy hs).app M t = x) ∨
    ∃ u z, z ∉ (H.pair u).wall.obj M ∧ ((H.pair u).top.realize hs).app M z = x := by
  obtain ⟨Q,z,h,e⟩ := presentation x
  rcases H.cover Q with rfl|⟨u,rfl|rfl⟩
  · exact Or.inl ⟨stdSimplex.const 0 0 M,fib_ext ((root_eq hs ha hy z _).symm.trans e)⟩
  · exact Or.inr ⟨u,z,(H.pair u).top_off h,
      fib_ext (((H.pair u).top.realize_eq hs z).trans e)⟩
  · exact Or.inr ⟨u,_,(H.pair u).lower_off h,
      fib_ext (((H.pair u).top.realize_eq hs _).trans (((H.pair u).lower_eq z).symm.trans e))⟩

include H in
theorem anodyne : anodyneExtensions (Panels.center i N k s a ha y hy hs) := by
  let X := fun u => cube.{u} (H.pair u).top.l
  let D := fun u => (H.pair u).wall
  let f := fun u => (H.pair u).top.realize hs
  apply Attachment.attach (X := X) (D := D) (f := f) (r := H.rel)
  refine ⟨H.wf,fun u => box_anodyne (H.pair u).frame.hj _,open_cover hs ha hy H,?_,?_,?_⟩
  · intro u m x hx
    rcases open_cover hs ha hy H ((f u).app m x) with e|⟨v,z,hz,e⟩
    · exact Or.inl e
    refine Or.inr ⟨v,?_,z,hz,e⟩
    apply H.earlier
    have eq := (((H.pair v).top.realize_eq hs z).symm.trans (congrArg underlying e)).trans
      ((H.pair u).top.realize_eq hs x)
    rcases (H.pair v).classified hz with h|⟨p,h,rfl⟩
    · exact Or.inl ((H.pair u).on_boundary hx h eq)
    · exact Or.inr ((H.pair u).on_boundary hx h (((H.pair v).lower_eq p).trans eq))
  · intro u m x hx t e
    let z : (cube.{u} (root hs ha hy).l).obj m :=
      ⟨⟨fun _ => Set.univ,⟨fun _ _ _ => le_rfl,fun _ =>
        ⟨trivial,trivial,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩⟩⟩
    have eq := (((H.pair u).top.realize_eq hs x).symm.trans (congrArg underlying e.symm)).trans
      (root_eq hs ha hy z t).symm
    exact ((H.pair u).top_or_lower hx (root_full hs ha hy z) eq).elim
      (H.away u).1 (H.away u).2
  · intro m u v x z hx hz e
    have eq := (((H.pair u).top.realize_eq hs x).symm.trans (congrArg underlying e)).trans
      ((H.pair v).top.realize_eq hs z)
    have uv : u = v := by
      rcases (H.pair v).classified hz with h|⟨p,h,rfl⟩
      · exact ((H.pair u).top_or_lower hx h eq).elim (fun e => H.top_inj e)
          (fun e => (H.disjoint v u e.symm).elim)
      · exact ((H.pair u).top_or_lower hx h (eq.trans ((H.pair v).lower_eq p).symm)).elim
          (fun e => (H.disjoint u v e).elim) (fun e => H.lower_inj e)
    subst v
    rw [(H.pair u).inject hx hz (H.disjoint u u) eq]
end Matching
end Cells
namespace Cells
variable {A B : SSet.{u}} {i : A ⟶ B} {n m l d e : SimplexCategory}
  {k : SimplexCategoryᵒᵖ}

variable {M L : SimplexCategoryᵒᵖ} {N : ℕ} [Mono i]
  {s : Set (Panels.Labels N)} {y : B.obj k}

namespace Path
variable (P : Path i n k)

abbrev endPt := Fin.last P.l.len
abbrev edge {j b : Index P.l} (h : j ≤ b) := P.F.map (homOfLE h)
abbrev dest (j : Index P.l) := P.edge (Fin.le_last j) ≫ P.out

def IdStep {j b : Index P.l} (h : j ≤ b) :=
  P.t.toOrderHom j = P.t.toOrderHom b ∧ P.time.toOrderHom j = P.time.toOrderHom b ∧
  ∃ e : P.F.obj j = P.F.obj b, P.edge h = eqToHom e

def Reduced :=
  ∀ (j b : Index P.l) (h : j ≤ b), b.val = j.val + 1 → ¬ P.IdStep h

omit [Mono i]

lemma rigid_of_reduced (hr : P.Reduced) : Rigid P := by
  intro m d z t f v e
  subst P
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  have h : j.castSucc ≤ j.succ := Fin.castSucc_lt_succ.le
  refine lt_of_le_of_ne (f.toOrderHom.monotone h) (fun w => ?_)
  apply hr j.castSucc j.succ h rfl
  refine ⟨congrArg z.t.toOrderHom w,congrArg z.time.toOrderHom w,congrArg z.F.obj w,?_⟩
  change z.F.map (homOfLE (f.toOrderHom.monotone h)) = _
  rw [show homOfLE (f.toOrderHom.monotone h) = eqToHom w from Subsingleton.elim _ _,
    CategoryTheory.eqToHom_map]
  rfl

lemma id_step_endomorphism {j b : Index P.l} (h : j ≤ b) (suc : b.val = j.val+1)
    (e : P.IdStep h) :
    ∃ f : P.l ⟶ P.l, (∀ t, f.toOrderHom t ≤ t) ∧ f.toOrderHom b = j ∧
      (∀ t, P.t.toOrderHom (f.toOrderHom t) = P.t.toOrderHom t) ∧
      (∀ t, P.time.toOrderHom (f.toOrderHom t) = P.time.toOrderHom t) ∧
      ∀ t (ht : f.toOrderHom t ≤ t), ∃ q, P.edge ht = eqToHom q := by
  let f : P.l ⟶ P.l := SimplexCategory.Hom.mk ⟨fun x => if x = b then j else x,by
    intro a c w
    dsimp only
    split_ifs <;> omega⟩
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro t; change (if t = b then j else t) ≤ t; split; subst t; exact h; exact le_rfl
  · change (if b = b then j else b) = j; simp
  · intro t; change P.t.toOrderHom (if t = b then j else t) = _
    split
    · subst t; exact e.1
    · rfl
  · intro t; change P.time.toOrderHom (if t = b then j else t) = _
    split
    · subst t; exact e.2.1
    · rfl
  · intro t
    by_cases w : t = b
    · subst t
      have q : f.toOrderHom b = j := by change (if b = b then j else b) = j; simp
      rw [q]
      exact fun _ => e.2.2
    · have q : f.toOrderHom t = t := by change (if t = b then j else t) = t; simp [w]
      rw [q]
      intro _
      exact ⟨rfl,P.F.map_id _⟩

lemma reduced_of_rigid (hr : Rigid P) : P.Reduced := by
  intro j b h suc e
  obtain ⟨f,le,v,t,u,w⟩ := P.id_step_endomorphism h suc e
  choose eq he using fun a => w a (le a)
  have G : f.toOrderHom.toFunctor ⋙ P.F = P.F := by
    refine CategoryTheory.Functor.ext eq ?_
    intro a b r
    change P.edge (f.toOrderHom.monotone (leOfHom r)) = _
    apply (cancel_mono (eqToHom (eq b))).mp
    rw [Category.assoc,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id,
      ← he,← he]
    unfold edge
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl
  let s : Flag P.l ⦋1⦌ := fun v => {j | v = 1 ∨ j = 0 ∨ j = P.endPt}
  have g : Admissible 0 P.endPt s := by
    refine ⟨?_,fun _ => ⟨Or.inr (Or.inl rfl),Or.inr (Or.inr rfl),
      fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
    rintro a b h j (u|u)
    · exact Or.inl (le_antisymm (Fin.le_last _) (u ▸ h))
    · exact Or.inr u
  have full : Full (P.record g) := (full_iff P g).mpr fun j a b =>
    ⟨fun h => h.elim (by decide : (0 : Fin 2) ≠ 1) (fun w => w.elim a b),Or.inl rfl⟩
  have mn := rigid_min P hr g full
  have l : P.l.len ≤ (image f).len := by
    apply factor_len P g mn (f := factorThruImage f)
      (F := (image.ι f).toOrderHom.toFunctor ⋙ P.F)
      (t := image.ι f ≫ P.t) (p := image.ι f ≫ P.time)
    · change P.F = (factorThruImage f ≫ image.ι f).toOrderHom.toFunctor ⋙ P.F
      rw [image.fac,G]
    · rw [image.fac_assoc]; ext a : 3; exact (t a).symm
    · rw [image.fac_assoc]; ext a : 3; exact (u a).symm
  have m : IsIso (factorThruImage f) :=
    (SimplexCategory.isIso_iff_of_epi (factorThruImage f)).mpr
      (le_antisymm l (SimplexCategory.len_le_of_epi (factorThruImage f)))
  have mf : Mono f := by rw [← image.fac f]; infer_instance
  rw [SimplexCategory.eq_id_of_mono f] at v
  change b = j at v
  subst b; exact Nat.ne_of_lt (Nat.lt_succ_self _) suc

def stamp (j : Index P.l) : Fin 3 × Index n × Arrow SimplexCategoryᵒᵖ :=
  (P.t.toOrderHom j,P.time.toOrderHom j,Arrow.mk (P.dest j))

lemma stamp_last :
    P.stamp P.endPt = (P.t.toOrderHom P.endPt,P.time.toOrderHom P.endPt,Arrow.mk P.out) := by
  unfold stamp dest edge
  rw [show homOfLE (Fin.le_last P.endPt) = 𝟙 _ from rfl,CategoryTheory.Functor.map_id,
    Category.id_comp]

lemma stamp_edge {j b : Index P.l} (h : j ≤ b) :
    P.edge h ≫ P.dest b = P.dest j := by
  unfold dest edge
  rw [← Category.assoc,← Functor.map_comp]
  rfl

lemma no_repeat (hr : Rigid P) {j b : Index P.l} (h : j ≤ b) (suc : b.val = j.val + 1)
    (a : Index n) (t : Fin 3)
    (e : P.stamp j = (t,a,Arrow.mk (𝟙 k))) (e' : P.stamp b = (t,a,Arrow.mk (𝟙 k))) :
    False := by
  obtain ⟨u,q⟩ := Prod.mk.inj e
  obtain ⟨v,w⟩ := Prod.mk.inj q
  obtain ⟨u',q'⟩ := Prod.mk.inj e'
  obtain ⟨v',w'⟩ := Prod.mk.inj q'
  obtain ⟨l,r,z⟩ := (Arrow.mk_eq_mk_iff _ _).mp w
  obtain ⟨l',r',z'⟩ := (Arrow.mk_eq_mk_iff _ _).mp w'
  simp only [eqToHom_refl,Category.comp_id] at z z'
  apply P.reduced_of_rigid hr _ _ h suc
  refine ⟨u.trans u'.symm,v.trans v'.symm,l.trans l'.symm,?_⟩
  have f := P.stamp_edge h
  rw [z,z'] at f
  apply (cancel_mono (eqToHom l')).mp
  rw [f,eqToHom_trans]

lemma len_pos : 0 < P.l.len := by
  by_contra! h
  have q : P.endPt = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
  have e := P.hi
  change (P.t ≫ cut).toOrderHom P.endPt = 1 at e
  rw [q,P.lo] at e
  contradiction

abbrev pen : Index P.l := ⟨P.l.len-1,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
lemma pen_succ : P.endPt.val = P.pen.val + 1 := (Nat.sub_add_cancel P.len_pos).symm
lemma pen_lt : P.pen < P.endPt := Fin.lt_def.mpr (by rw [P.pen_succ]; omega)
lemma le_pen {j : Index P.l} (h : j < P.endPt) : j ≤ P.pen :=
  Fin.le_def.mpr (Nat.le_sub_one_of_lt (Fin.lt_def.mp h))

abbrev Upper (j : Index P.l) : Prop := (P.t ≫ cut).toOrderHom j = 1

lemma upper_mono {j b : Index P.l} (h : j ≤ b) (e : P.Upper j) : P.Upper b :=
  le_antisymm (Fin.le_last _) (e ▸ (P.t ≫ cut).toOrderHom.monotone h)

lemma upper_two {j : Index P.l} : P.Upper j ↔ P.t.toOrderHom j = 2 :=
  (show ∀ t : Fin 3, cut.toOrderHom t = 1 ↔ t = 2 by decide) _

end Path

omit [Mono i]

lemma Frame.size {T : Tile i N k s y} (F : Frame T) : T.l.len = F.d.len + 1 := by
  let b : Index T.l := if F.c = 0 then Fin.last T.l.len else F.j
  have eq : Set.range F.f.toOrderHom = {b}ᶜ := by
    ext j
    constructor
    · rintro ⟨w,rfl⟩
      exact F.skip _
    · exact F.range j
  have e := Set.ncard_range_of_injective F.mono.injective
  rw [eq, Set.ncard_compl] at e
  simp [Index] at e
  omega

lemma Frame.stamp {T : Tile i N k s y} (F : Frame T) (j : Index F.d) :
    F.short.stamp j = T.toPath.stamp (F.f.toOrderHom j) := by
  refine Prod.ext rfl ?_
  refine Prod.ext rfl ?_
  apply congrArg Arrow.mk
  exact T.toPath.stamp_edge (F.mono.monotone (Fin.le_last j))

lemma Pair.embed {U : Pair i N k s y} {Q : Tile i N k s y} (h : U.Earlier Q) :
    ∃ g : Q.l ⟶ U.top.l, StrictMono g.toOrderHom ∧
      (∀ j, Q.toPath.stamp j = U.top.toPath.stamp (g.toOrderHom j)) ∧
      ∃ j, U.frame.f.toOrderHom j ∉ Set.range g.toOrderHom := by
  obtain ⟨m,x,g,t,v,hm,hg,e⟩ := h
  refine ⟨g,hm,?_,e⟩
  have q : ∀ j, (read (U.top.recOf x) g v).stamp j = U.top.toPath.stamp (g.toOrderHom j) := by
    intro j
    refine Prod.ext rfl ?_
    refine Prod.ext rfl ?_
    apply congrArg Arrow.mk
    exact U.top.toPath.stamp_edge (hm.monotone (Fin.le_last j))
  have he : HEq (read (U.top.recOf x) g v).stamp Q.toPath.stamp := by rw [hg]
  exact eq_of_heq he ▸ q

lemma lengthDrop (f : d ⟶ l) (h : StrictMono f.toOrderHom)
    {j} (miss : j ∉ Set.range f.toOrderHom) :
    d.len < l.len ∧ (l.len = d.len+1 → ∀ u, u ≠ j → u ∈ Set.range f.toOrderHom) := by
  have inc : Set.range f.toOrderHom ⊆ {j}ᶜ := by
    rintro _ ⟨x,rfl⟩ e
    exact miss ⟨x,e⟩
  have hc := Set.ncard_le_ncard inc
  rw [Set.ncard_range_of_injective h.injective,Set.ncard_compl] at hc
  simp at hc
  refine ⟨by omega,fun e u hu => ?_⟩
  have eq : Set.range f.toOrderHom = {j}ᶜ := Set.eq_of_subset_of_ncard_le inc (by
    rw [Set.ncard_range_of_injective h.injective,Set.ncard_compl]
    simp [e])
  exact eq.symm ▸ (show u ∈ ({j}ᶜ : Set _) from hu)


variable {a : Index ⦋N⦌}
def high (k : SimplexCategoryᵒᵖ) (a : Index ⦋N⦌) := ((2 : Fin 3),a,Arrow.mk (𝟙 k))
def low (k : SimplexCategoryᵒᵖ) (s : Set (Panels.Labels N)) (a : Index ⦋N⦌) :=
  ((Panels.tag N s).toOrderHom 0,a,Arrow.mk (𝟙 k))

namespace Tile
variable (T : Tile i N k s y) (a : Index ⦋N⦌)
def Done := T.stamp T.endPt = high k a
def Ready := T.stamp T.pen = low k s a
def Major := T.Done a ∧ (T.Upper T.pen ∨ T.Ready a)
def Minor := ¬ T.Done a ∨ (T.Done a ∧ ¬ T.Upper T.pen ∧ ¬ T.Ready a)

lemma exclusive : T.Major a → ¬ T.Minor a := by
  unfold Major Minor
  tauto

lemma low_side (h : T.Ready a) : ¬ T.Upper T.pen := by
  intro q
  have e := congrArg Prod.fst h
  change T.t.toOrderHom T.pen = (Panels.tag N s).toOrderHom 0 at e
  rw [T.upper_two.mp q] at e
  unfold Panels.tag at e
  split at e <;> revert e <;> decide

lemma long (h : T.Upper T.pen) : 1 < T.l.len := by
  by_contra! e
  have eq : T.pen = 0 := Fin.ext (Nat.sub_eq_zero_of_le e)
  rw [eq] at h
  exact (by decide : (0 : Fin 2) ≠ 1) (T.lo.symm.trans h)
end Tile

structure Canonical (a : Index ⦋N⦌) (U : Pair i N k s y) : Prop where
  pen : U.frame.j = U.top.pen
  last : U.top.Done a
  side : U.frame.c ≠ 0 → U.top.Ready a

namespace Canonical
variable {U V : Pair i N k s y} (h : Canonical a U)
include h

lemma upper (e : U.frame.c = 0) : U.top.Upper U.top.pen := by
  have q := U.frame.upper
  rw [U.frame.last,ite_eq_left e,h.pen] at q
  exact q

lemma major : U.top.Major a :=
  ⟨h.last, (eq_or_ne U.frame.c 0).imp h.upper h.side⟩

lemma long : 1 < U.top.l.len := by
  have v := U.frame.hj.1
  rw [h.pen] at v
  exact Nat.lt_of_not_ge fun w => v (Fin.ext (Nat.sub_eq_zero_of_le w))

lemma last_gap (e : U.frame.c = 0) : ¬ U.lower.Done a := by
  intro q
  have w := U.frame.stamp (Fin.last U.frame.d.len)
  rw [U.frame.last,ite_eq_left e,h.pen] at w
  exact U.top.no_repeat U.top.rigid U.top.pen_lt.le U.top.pen_succ a 2
    (w.symm.trans q) h.last

lemma lower_done (e : U.frame.c ≠ 0) : U.lower.Done a := by
  have w := U.frame.stamp (Fin.last U.frame.d.len)
  rw [U.frame.last,ite_eq_right e] at w
  exact w.trans h.last

lemma before_pen (e : U.frame.c ≠ 0) :
    U.frame.f.toOrderHom U.lower.pen < U.top.pen := by
  have ne := U.frame.skip U.lower.pen
  rw [ite_eq_right e,h.pen] at ne
  exact lt_of_le_of_ne (U.top.le_pen (lt_of_lt_of_le
    (U.frame.mono U.lower.pen_lt) (Fin.le_last _))) ne

lemma lower_not_upper (e : U.frame.c ≠ 0) : ¬ U.lower.Upper U.lower.pen :=
  fun v => U.top.low_side a (h.side e) (U.top.upper_mono (h.before_pen e).le
    (show U.top.Upper (U.frame.f.toOrderHom U.lower.pen) from v))

omit h in
lemma prev {P Q : Path i n k} {g : P.l ⟶ Q.l}
    (hm : StrictMono g.toOrderHom) (b : Index Q.l)
    (e : g.toOrderHom P.endPt = Q.endPt)
    (hb : g.toOrderHom P.pen < b) (ht : b < Q.endPt)
    (hd : Q.l.len = P.l.len + 1) : b.val = (g.toOrderHom P.pen).val + 1 := by
  have miss : b ∉ Set.range g.toOrderHom := by
    rintro ⟨j,rfl⟩
    rcases (Fin.le_last j).eq_or_lt with rfl|u
    · exact ht.ne e
    · exact hb.not_ge (hm.monotone (P.le_pen u))
  by_contra bad
  let u : Index Q.l := ⟨(g.toOrderHom P.pen).val+1,lt_of_le_of_lt
    (Fin.lt_def.mp hb) b.isLt⟩
  obtain ⟨j,hj⟩ := (lengthDrop g hm miss).2 hd u (fun he => bad (congrArg Fin.val he.symm))
  rcases (Fin.le_last j).eq_or_lt with rfl|w
  · rw [e] at hj
    exact (lt_irrefl _ (lt_of_le_of_lt (show u ≤ b from Fin.le_def.mpr (Fin.lt_def.mp hb))
      (ht.trans_eq hj)))
  · have l := hm.monotone (P.le_pen w)
    rw [hj] at l
    exact Nat.not_succ_le_self _ (Fin.le_def.mp l)

lemma minor : U.lower.Minor a := by
  by_cases e : U.frame.c = 0
  · exact Or.inl (h.last_gap e)
  refine Or.inr ⟨h.lower_done e,h.lower_not_upper e,fun q => ?_⟩
  have last := U.frame.last.trans (ite_eq_right e)
  have w := prev (P := U.lower.toPath) (Q := U.top.toPath) (g := U.frame.f)
    U.frame.mono _ last (h.before_pen e) U.top.pen_lt U.frame.size
  exact U.top.no_repeat U.top.rigid (h.before_pen e).le w a _
    ((U.frame.stamp U.lower.pen).symm.trans q) (h.side e)

omit h in
def rank (U : Pair i N k s y) : ℕ := 2 * U.top.l.len + if U.frame.c = 0 then 1 else 0

lemma earlier (hv : Canonical a V) (e : U.Earlier V.top ∨ U.Earlier V.lower) :
    rank V < rank U := by
  unfold rank
  rcases e with e|e
  · obtain ⟨g,hm,_,j,hj⟩ := Pair.embed e
    have := (lengthDrop g hm hj).1
    split_ifs <;> omega
  obtain ⟨g,hm,q,j,hj⟩ := Pair.embed e
  obtain ⟨lt,sur⟩ := lengthDrop g hm hj
  have l : V.top.l.len = V.lower.l.len + 1 := V.frame.size
  rcases (show V.top.l.len ≤ U.top.l.len by omega).eq_or_lt with eq|lt
  case inr => split_ifs <;> omega
  have len : U.top.l.len = V.lower.l.len + 1 := eq.symm.trans l
  have gl : g.toOrderHom V.lower.endPt = U.top.endPt := by
    by_cases c : U.frame.c = 0
    · obtain ⟨b,hb⟩ := sur len U.top.endPt (by
        have w := U.frame.skip j
        rw [ite_eq_left c] at w
        exact w.symm)
      exact le_antisymm (Fin.le_last _) (hb ▸ hm.monotone (Fin.le_last b))
    · by_contra bad
      have he := U.top.le_pen (lt_of_le_of_ne (Fin.le_last _) bad)
      have hu := U.top.upper_two.mpr ((congrArg Prod.fst (q V.lower.endPt)).symm.trans
        (V.lower.upper_two.mp V.lower.hi))
      exact U.top.low_side a (h.side c) (U.top.upper_mono he hu)
  have doneV : V.lower.Done a :=
    (q V.lower.endPt).trans ((congrArg U.top.toPath.stamp gl).trans h.last)
  have cv : V.frame.c ≠ 0 := fun w => hv.last_gap w doneV
  have cu : U.frame.c = 0 := by
    by_contra c
    have ne := U.frame.skip j
    rw [ite_eq_right c,h.pen] at ne
    obtain ⟨b,hb⟩ := sur len U.top.pen ne.symm
    have lower : b < V.lower.endPt := hm.lt_iff_lt.mp (by
      rw [hb,gl]; exact U.top.pen_lt)
    have w : g.toOrderHom V.lower.pen = U.top.pen :=
      le_antisymm (U.top.le_pen ((hm V.lower.pen_lt).trans_eq gl))
        (hb ▸ hm.monotone (V.lower.le_pen lower))
    have ready : V.lower.Ready a :=
      (q V.lower.pen).trans ((congrArg U.top.toPath.stamp w).trans (h.side c))
    exact hv.minor.elim (fun z => z doneV) (fun z => z.2.2 ready)
  rw [ite_eq_right cv,ite_eq_left cu,eq]
  omega
end Canonical

lemma Frame.prefix {T : Tile i N k s y} (F : Frame T) (p : F.j = T.pen)
    {b : Index F.d} (h : b < Fin.last F.d.len) : (F.f.toOrderHom b).val = b.val := by
  have len := F.size
  have aux (u : Index F.d) (e : u < Fin.last F.d.len) :
      (F.f.toOrderHom u).val = u.val := by
    induction u using Fin.induction with
    | zero => rw [F.first]; rfl
    | succ v ih =>
      have lt := F.mono (show v.castSucc < v.succ from Fin.castSucc_lt_succ)
      have hp := ih (Fin.castSucc_lt_succ.trans e)
      let j : Index T.l := ⟨v.succ.val,by
        have w := Fin.lt_def.mp e
        rw [Fin.val_last] at w
        omega⟩
      have hj : j < T.pen := by
        have w := Fin.lt_def.mp e
        rw [Fin.val_last] at w
        change v.succ.val < T.l.len - 1
        omega
      obtain ⟨u,hu⟩ := F.range j (by
        split
        · exact (hj.trans T.pen_lt).ne
        · rw [p]; exact hj.ne)
      have k : v.castSucc < u := F.mono.lt_iff_lt.mp (by
        rw [hu,Fin.lt_def,hp]
        exact Fin.castSucc_lt_succ)
      have w : v.succ ≤ u := Fin.le_def.mpr (Fin.lt_def.mp k)
      have le : F.f.toOrderHom v.succ ≤ j := (F.mono.monotone w).trans_eq hu
      exact le_antisymm (Fin.le_def.mp le)
        (by have r := Fin.lt_def.mp lt; rw [hp] at r; exact r)
  exact aux b h

lemma Frame.short_rigid {T : Tile i N k s y} (F : Frame T) (p : F.j = T.pen)
    (low : F.c ≠ 0 → ¬ T.Upper T.pen) : Rigid F.short := by
  apply Path.rigid_of_reduced
  intro j b h e step
  have lt : j < b := Fin.lt_def.mpr (e ▸ Nat.lt_succ_self _)
  have v := F.prefix p (lt.trans_le (Fin.le_last b))
  have r : (F.f.toOrderHom b).val = (F.f.toOrderHom j).val + 1 := by
    rw [v,← e]
    rcases (Fin.le_last b).eq_or_lt with hb|hb
    · subst b
      change (F.f.toOrderHom (Fin.last F.d.len)).val = F.d.len
      rw [F.last,p]
      split
      · change T.l.len-1 = F.d.len
        rw [F.size,Nat.add_sub_cancel]
      · rename_i hn
        exfalso
        have u : T.Upper (F.f.toOrderHom j) := by
          have e' : T.t.toOrderHom (F.f.toOrderHom j) =
              T.t.toOrderHom (F.f.toOrderHom (Fin.last F.d.len)) := step.1
          exact T.upper_two.mpr (e'.trans (T.upper_two.mp F.upper))
        apply low hn
        exact T.upper_mono (T.le_pen ((F.mono lt).trans_le (Fin.le_last _))) u
    · exact F.prefix p hb
  exact T.reduced_of_rigid T.rigid _ _ (F.mono.monotone h) r step

lemma makeFrame (T : Tile i N k s y) (h : 1 < T.l.len) (c : Fin 2)
    (upper : c = 0 → T.Upper T.pen) :
    ∃ F : Frame T, F.c = c ∧ F.j = T.pen := by
  let d := ⦋T.l.len - 1⦌
  have e : d.len + 1 = T.l.len := Nat.sub_add_cancel T.len_pos
  let b := if c = 0 then T.endPt else T.pen
  let f : d ⟶ T.l := SimplexCategory.Hom.mk
    ⟨fun j => b.succAbove (Fin.cast e j), (Fin.strictMono_succAbove b).monotone.comp
      (show Monotone (Fin.cast e) from fun _ _ h => h)⟩
  have ne : T.pen ≠ 0 := fun q => by
    have w : T.l.len - 1 = 0 := congrArg Fin.val q
    omega
  have hb : b ≠ 0 := by
    unfold b
    split
    · exact fun q => ne (le_antisymm (T.pen_lt.le.trans_eq q) (Fin.zero_le _))
    · exact ne
  have first : f.toOrderHom 0 = 0 := by
    change b.succAbove (Fin.cast e 0) = 0
    rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · exact lt_of_le_of_ne (Fin.zero_le _) hb.symm
  have q : (Fin.cast e (Fin.last d.len)).castSucc = T.pen := by
    apply Fin.ext
    change d.len = T.l.len-1
    rfl
  have last : f.toOrderHom (Fin.last d.len) = if c = 0 then T.pen else T.endPt := by
    change b.succAbove (Fin.cast e (Fin.last d.len)) = _
    unfold b
    split
    · rw [Fin.succAbove_last_apply]
      exact q
    · rw [Fin.succAbove_of_le_castSucc _ _ q.ge]
      exact Fin.ext e
  have u : T.Upper (f.toOrderHom (Fin.last d.len)) := by
    rw [last]
    split
    · exact upper ‹_›
    · exact T.hi
  refine ⟨⟨d,T.pen,⟨ne,T.pen_lt.ne⟩,c,f,?_,first,last,fun _ => Fin.succAbove_ne b _,?_,u⟩,rfl,rfl⟩
  · exact fun _ _ hj => Fin.strictMono_succAbove b (show Fin.cast e _ < Fin.cast e _ from hj)
  · intro j hj
    obtain ⟨x,hx⟩ := Fin.exists_succAbove_eq (show j ≠ b from hj)
    refine ⟨Fin.cast e.symm x,?_⟩
    change b.succAbove (Fin.cast e (Fin.cast e.symm x)) = j
    simpa using hx

namespace Path
variable {P Q R : Path i n k}

def initial (P : Path i n k) : Σ j, B.obj j := ⟨P.F.obj 0,P.x.val⟩

def unitAt (P : Path i n k) (j : Index P.l) : Prop :=
  Arrow.mk (P.dest j) = Arrow.mk (𝟙 k)

lemma unit_edge {j b : Index P.l} (h : j ≤ b) (u : P.unitAt b) :
    Arrow.mk (P.edge h) = Arrow.mk (P.dest j) := by
  obtain ⟨l,_,w⟩ := (Arrow.mk_eq_mk_iff _ _).mp u
  simp only [eqToHom_refl,Category.comp_id] at w
  rw [← P.stamp_edge h,w]
  exact (Arrow.mk_eq_mk_iff _ _).mpr ⟨rfl,l,by simp⟩

structure Agree (P Q : Path i n k) (z : ℕ) : Prop where
  input : P.initial = Q.initial
  vertex (j : Index P.l) (b : Index Q.l) : j.val = b.val → j.val < z →
    P.stamp j = Q.stamp b
  edge_eq {j b : Index P.l} {u v : Index Q.l} (h : j ≤ b) (g : u ≤ v) :
    j.val = u.val → b.val = v.val → b.val < z →
    Arrow.mk (P.edge h) = Arrow.mk (Q.edge g)

variable {z : ℕ}

lemma Agree.symm (h : Agree P Q z) : Agree Q P z :=
  ⟨h.input.symm,fun _ _ e l => (h.vertex _ _ e.symm (e ▸ l)).symm,
    fun f g e d l => (h.edge_eq g f e.symm d.symm (d ▸ l)).symm⟩

lemma Agree.trans (h : Agree P Q z) (g : Agree Q R z) (w : z ≤ Q.l.len+1) :
    Agree P R z := by
  refine ⟨h.input.trans g.input,?_,?_⟩
  · intro j b e l
    exact (h.vertex j ⟨j.val,l.trans_le w⟩ rfl l).trans (g.vertex _ b e l)
  · intro j b u v f a e d l
    have q : (⟨j.val,(Fin.le_def.mp f).trans_lt (l.trans_le w)⟩ : Index Q.l) ≤
        ⟨b.val,l.trans_le w⟩ := Fin.le_def.mpr (Fin.le_def.mp f)
    exact (h.edge_eq f q rfl rfl l).trans (g.edge_eq q a e d l)

lemma Agree.finish (h : Agree P Q z) (len : P.l.len = Q.l.len)
    (tail : ∀ j b, (j : Index P.l).val = (b : Index Q.l).val → z ≤ j.val →
      P.stamp j = Q.stamp b ∧ P.unitAt j) : P = Q := by
  obtain ⟨l,F,t,p,lo,hi,x,out⟩ := P
  obtain ⟨l',G,u,q,lo',hi',x',out'⟩ := Q
  have el : l = l' := SimplexCategory.ext len
  subst l'
  let P : Path i n k := ⟨l,F,t,p,lo,hi,x,out⟩
  let Q : Path i n k := ⟨l,G,u,q,lo',hi',x',out'⟩
  have e (j : Index l) : P.stamp j = Q.stamp j := by
    rcases lt_or_ge j.val z with e|e
    · exact h.vertex _ _ rfl e
    · exact (tail j j rfl e).1
  have arr (j b : Index l) (hb : j ≤ b) : Arrow.mk (P.edge hb) = Arrow.mk (Q.edge hb) := by
    rcases lt_or_ge b.val z with l|l
    · exact h.edge_eq hb hb rfl rfl l
    have w := (tail b b rfl l).2
    have eq (a) : Arrow.mk (P.dest a) = Arrow.mk (Q.dest a) := congrArg (fun z => z.2.2) (e a)
    have w' : Q.unitAt b := (eq b).symm.trans w
    rw [unit_edge hb w,unit_edge hb w',eq]
  have obj (j : Index l) : F.obj j = G.obj j :=
    congrArg (fun z => z.2.2.left) (e j)
  have FG : F = G := by
    refine CategoryTheory.Functor.ext obj ?_
    intro j b f
    obtain ⟨_,_,w⟩ := (Arrow.mk_eq_mk_iff _ _).mp (arr j b (leOfHom f))
    exact w
  have tu : t = u := by ext j : 3; exact congrArg Prod.fst (e j)
  have pq : p = q := by ext j : 3; exact congrArg (fun z => z.2.1) (e j)
  have oo : Arrow.mk out = Arrow.mk out' := by
    have w : P.stamp P.endPt = Q.stamp Q.endPt := e _
    rw [stamp_last,stamp_last] at w
    exact congrArg (fun z => z.2.2) w
  have ineq : (⟨F.obj 0,x.val⟩ : Σ j, B.obj j) = ⟨G.obj 0,x'.val⟩ := h.input
  subst G u q
  have ex : x = x' := Subtype.ext (eq_of_heq (Sigma.mk.inj ineq).2)
  obtain ⟨_,_,w⟩ := (Arrow.mk_eq_mk_iff _ _).mp oo
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id] at w
  subst x' out'
  rfl
end Path

lemma Tile.ext_path {P Q : Tile i N k s y} (h : P.toPath = Q.toPath) : P = Q := by
  cases P; cases Q; cases h; rfl

def reach (r : ℕ) (c : Fin 2) := if c = 0 then r+1 else r

namespace Canonical
variable {U V : Pair i N k s y} (h : Canonical a U)
include h

lemma agree : Path.Agree U.lower.toPath U.top.toPath (reach U.lower.l.len U.frame.c) := by
  have eq (j : Index U.lower.l) (w : j.val < reach U.lower.l.len U.frame.c) :
      (U.frame.f.toOrderHom j).val = j.val := by
    rcases (Fin.le_last j).eq_or_lt with e|e
    · subst j
      unfold reach at w
      rw [Fin.val_last] at w
      split at w
      · change (U.frame.f.toOrderHom (Fin.last U.frame.d.len)).val = U.frame.d.len
        rw [U.frame.last,ite_eq_left ‹_›,h.pen]
        change U.top.l.len - 1 = U.frame.d.len
        rw [U.frame.size,Nat.add_sub_cancel]
      · exact (lt_irrefl _ w).elim
    · exact U.frame.prefix h.pen e
  constructor
  · suffices ∀ b : Index U.top.l, b = 0 →
        (⟨U.top.F.obj b,B.map (U.top.edge (Fin.zero_le b)) U.top.x.val⟩ : Σ j, B.obj j) =
          U.top.initial from this _ U.frame.first
    rintro _ rfl
    change (⟨_,B.map (U.top.F.map (𝟙 _)) U.top.x.val⟩ : Σ j, B.obj j) = _
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
    rfl
  · intro j b e w
    exact (U.frame.stamp j).trans (congrArg U.top.toPath.stamp (Fin.ext ((eq _ w).trans e)))
  · intro j b u v l m e d w
    have ej : U.frame.f.toOrderHom j = u := Fin.ext
      ((eq _ ((Fin.le_def.mp l).trans_lt w)).trans e)
    have eb : U.frame.f.toOrderHom b = v := Fin.ext ((eq _ w).trans d)
    subst u v
    rfl

lemma phase : U.frame.c = 0 ↔ ¬ U.lower.Done a :=
  ⟨h.last_gap,fun w => by_contra fun e => w (h.lower_done e)⟩

lemma phase_top : U.frame.c = 0 ↔ U.top.Upper U.top.pen :=
  ⟨h.upper,fun w => by_contra fun e => U.top.low_side a (h.side e) w⟩

lemma unique_frame (g : Canonical a V) (e : U.top = V.top) : U = V := by
  have c : U.frame.c = V.frame.c := by
    have q : U.frame.c = 0 ↔ V.frame.c = 0 := h.phase_top.trans (by rw [e]; exact g.phase_top.symm)
    exact (show ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b by decide) _ _ q
  have p := h.pen
  have p' := g.pen
  have sz := U.frame.size
  have sz' := V.frame.size
  obtain ⟨T,⟨l,j,m,c₁,f,hf,a₁,b₁,_,_,_⟩,r⟩ := U
  obtain ⟨T',⟨l',j',m',c₂,f',hg,a₂,b₂,_,_,_⟩,r'⟩ := V
  change T = T' at e
  subst T'
  change j = T.pen at p
  change j' = T.pen at p'
  change c₁ = c₂ at c
  subst j j' c₂
  have eq : l = l' := SimplexCategory.ext (Nat.add_right_cancel (sz.symm.trans sz'))
  subst l'
  suffices f = f' by subst f'; rfl
  ext b : 3
  rcases (Fin.le_last b).eq_or_lt with eb|eb
  · subst b
    exact b₁.trans b₂.symm
  · exact Fin.ext (((Frame.prefix _ h.pen eb)).trans (Frame.prefix _ g.pen eb).symm)

lemma unique_lower (g : Canonical a V) (e : U.lower = V.lower) : U = V := by
  apply h.unique_frame g
  apply Tile.ext_path
  have c : U.frame.c = V.frame.c := by
    have q : U.frame.c = 0 ↔ V.frame.c = 0 := h.phase.trans (by rw [e]; exact g.phase.symm)
    exact (show ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b by decide) _ _ q
  have w := g.agree
  rw [← e,← c] at w
  have le : reach U.lower.l.len U.frame.c ≤ U.lower.l.len + 1 := by unfold reach; split <;> omega
  have len : U.top.l.len = V.top.l.len :=
    U.frame.size.trans ((congrArg (fun T : Tile i N k s y => T.l.len + 1) e).trans V.frame.size.symm)
  apply (h.agree.symm.trans w le).finish len
  intro j b eq l
  have sz : U.top.l.len = U.lower.l.len + 1 := U.frame.size
  rcases (Fin.le_last j).eq_or_lt with ej|ej
  · have eb : b = V.top.endPt := Fin.ext (eq.symm.trans ((congrArg Fin.val ej).trans len))
    subst b
    subst j
    exact ⟨h.last.trans g.last.symm,(Prod.mk.inj (Prod.mk.inj h.last).2).2⟩
  · unfold reach at l
    split at l
    · exact ((Fin.lt_def.mp ej).not_ge (sz.trans_le l)).elim
    · rename_i ne
      have v := Fin.lt_def.mp ej
      rw [Fin.val_last] at v
      have uj : j = U.top.pen := Fin.ext (show j.val = U.top.l.len - 1 by omega)
      have vb : b = V.top.pen := Fin.ext (show b.val = V.top.l.len - 1 by omega)
      subst j b
      exact ⟨(h.side ne).trans (g.side (c ▸ ne)).symm,(Prod.mk.inj (Prod.mk.inj (h.side ne)).2).2⟩
end Canonical
end Cells
namespace Cells
variable {A B : SSet.{u}} {i : A ⟶ B} {n m l d e : SimplexCategory}
  {k : SimplexCategoryᵒᵖ}

variable {M L : SimplexCategoryᵒᵖ} {N : ℕ} [Mono i]
  {s : Set (Panels.Labels N)} {y : B.obj k}

section
omit [Mono i]
namespace Path
variable {P Q : Path i n k}

lemma IdStep.same {j b : Index P.l} {h : j ≤ b} (e : P.IdStep h) :
    P.stamp j = P.stamp b := by
  obtain ⟨u,v,l,r⟩ := e
  refine Prod.ext u (Prod.ext v ?_)
  change Arrow.mk (P.dest j) = Arrow.mk (P.dest b)
  exact (Arrow.mk_eq_mk_iff _ _).mpr ⟨l,rfl,by
    rw [← P.stamp_edge h,r,eqToHom_refl,Category.comp_id]⟩

lemma Agree.no_step {z} (e : Agree P Q z) (hr : Rigid P) (le : z ≤ P.l.len+1)
    {j b : Index Q.l} (h : j ≤ b) (suc : b.val = j.val+1)
    (hb : b.val < z) : ¬ Q.IdStep h := by
  intro bad
  let u : Index P.l := ⟨j.val,(Fin.le_def.mp h).trans_lt (hb.trans_le le)⟩
  let v : Index P.l := ⟨b.val,hb.trans_le le⟩
  have hv : u ≤ v := h
  have w := (e.vertex u j rfl ((Fin.le_def.mp h).trans_lt hb)).trans
    (bad.same.trans (e.vertex v b rfl hb).symm)
  obtain ⟨x,y⟩ := Prod.mk.inj w
  apply P.reduced_of_rigid hr u v hv suc
  obtain ⟨l,r,g⟩ := (Arrow.mk_eq_mk_iff _ _).mp (e.edge_eq hv h rfl rfl hb)
  obtain ⟨a,t⟩ := bad.2.2
  exact ⟨x,(Prod.mk.inj y).1,l.trans (a.trans r.symm),by rw [g,t,eqToHom_trans,eqToHom_trans]⟩

lemma input_of_unit (P : Path i n k) (u : P.unitAt 0) :
    P.initial = (⟨k,P.result⟩ : Σ j, B.obj j) := by
  obtain ⟨e,t,w⟩ := (Arrow.mk_eq_mk_iff _ _).mp u
  simp only [eqToHom_refl,Category.comp_id] at w
  change (⟨_,P.x.val⟩ : Σ j, B.obj j) = ⟨k,B.map (P.dest 0) P.x.val⟩
  rw [w]
  suffices ∀ j j' (e : j = j') (x : B.obj j),
      (⟨j,x⟩ : Σ j, B.obj j) = ⟨j',B.map (eqToHom e) x⟩ from this _ _ e _
  rintro j _ rfl x
  rw [eqToHom_refl,CategoryTheory.Functor.map_id]; rfl

end Path

variable {a : Index ⦋N⦌}

lemma major_pair (T : Tile i N k s y) (h : T.Major a) (l : 1 < T.l.len) :
    ∃ U : Pair i N k s y, Canonical a U ∧ U.top = T := by
  classical
  let c : Fin 2 := if T.Upper T.pen then 0 else 1
  have e : c = 0 ↔ T.Upper T.pen := by simp [c,Path.Upper]
  obtain ⟨F,hc,hp⟩ := makeFrame T l c e.mp
  have w : F.c ≠ 0 → T.Ready a := fun bad =>
    h.2.resolve_left (fun u => bad (hc.trans (e.mpr u)))
  exact ⟨⟨T,F,F.short_rigid hp (fun ne => T.low_side a (w ne))⟩,⟨hp,h.1,w⟩,rfl⟩

lemma low_ne_high : low k s a ≠ high k a := by
  intro e
  have h := congrArg Prod.fst e
  change (Panels.tag N s).toOrderHom 0 = 2 at h
  unfold Panels.tag at h
  split at h <;> revert h <;> decide

lemma high_tag (T : Tile i N k s y) (j : Index T.l)
    (h : T.stamp j = high k a) : T.Upper j :=
  T.upper_two.mpr (Prod.mk.inj h).1

namespace Grow
variable (P : Tile i N k s y) (a : Index ⦋N⦌) (c : Fin 2)
abbrev big := ⦋P.l.len+1⦌
abbrev lim := reach P.l.len c
abbrev pos (j : Index (big P)) : Index P.l :=
  ⟨min j.val P.l.len,Nat.lt_succ_of_le (min_le_right _ _)⟩

def clamp : Index (big P) →o Index P.l :=
  ⟨pos P,fun _ _ h => Fin.le_def.mpr (min_le_min (Fin.le_def.mp h) le_rfl)⟩

def mask : Index (big P) →o Fin 2 :=
  ⟨fun j => if j.val < lim P c then 0 else 1,by
    intro j b h
    dsimp only
    split_ifs with u v w
    · exact le_rfl
    · exact Fin.zero_le _
    · exact (u ((Fin.le_def.mp h).trans_lt w)).elim
    · exact le_rfl⟩

def cone : P.F ⟶ (CategoryTheory.Functor.const _).obj k where
  app := P.dest
  naturality := by
    intro j b g
    change P.F.map g ≫ P.dest b = P.dest j ≫ 𝟙 _
    rw [Category.comp_id]
    exact P.stamp_edge (leOfHom g)

abbrev diagram := Functor.uncurry.obj (ComposableArrows.mk₁ (cone P))
def chain : Index (big P) ⥤ SimplexCategoryᵒᵖ :=
  ((mask P c).toFunctor.prod' (clamp P).toFunctor) ⋙ diagram P

def clock (j : Index (big P)) :=
  if j.val < lim P c then P.time.toOrderHom (pos P j) else a

def tag (j : Index (big P)) : Fin 3 :=
  if j.val < lim P c then P.t.toOrderHom (pos P j) else
    if j.val = P.l.len + 1 then 2 else (Panels.tag N s).toOrderHom 0

lemma lim_le : lim P c ≤ P.l.len+1 := by unfold lim reach; split <;> omega
lemma lim_pos : 0 < lim P c := by
  unfold lim reach
  split
  · exact Nat.zero_lt_succ _
  · exact P.len_pos

lemma end_outside : ¬ (Fin.last (big P).len).val < lim P c :=
  Nat.not_lt.mpr (lim_le P c)

lemma cmp (u : Fin 3) (h : cut.toOrderHom u ≠ 1) (e : u = 1 → none ∈ s) :
    u ≤ (Panels.tag N s).toOrderHom 0 := by
  unfold Panels.tag
  split
  · exact (show ∀ t : Fin 3, cut.toOrderHom t ≠ 1 →
      t ≤ (SimplexCategory.δ 0).toOrderHom 0 by decide) _ h
  · exact (show ∀ t : Fin 3, cut.toOrderHom t ≠ 1 → t ≠ 1 →
      t ≤ (SimplexCategory.δ 1).toOrderHom 0 by decide) _ h (fun u => ‹none ∉ s› (e u))

variable {P a c}
lemma time_mono (P : Tile i N k s y) (ha : IsGreatest {j | some j ∈ s} a)
    (c : Fin 2) : Monotone (clock P a c) := by
  intro j b h
  unfold clock
  split_ifs with u v w
  · exact P.time.toOrderHom.monotone ((clamp P).monotone h)
  · exact ha.2 (P.labels _).1
  · exact (u ((Fin.le_def.mp h).trans_lt w)).elim
  · exact le_rfl

lemma tag_mono (lo : c ≠ 0 → ¬ P.Upper P.pen) : Monotone (tag P c) := by
  intro j b h
  have jb := Fin.le_def.mp h
  have max : b.val ≤ P.l.len+1 := Nat.le_of_lt_succ b.isLt
  unfold tag
  split_ifs with u v w e f <;> try exact Fin.le_last _
  · exact P.t.toOrderHom.monotone ((clamp P).monotone h)
  · apply cmp _ _ (P.labels _).2
    intro q
    have ne : c ≠ 0 := by
      intro eq
      unfold lim reach at v
      rw [ite_eq_left eq] at v
      omega
    apply lo ne
    apply P.upper_mono _ (show P.Upper (pos P j) from q)
    apply P.le_pen
    unfold lim reach at u
    rw [ite_eq_right ne] at u
    exact Fin.lt_def.mpr ((min_le_left _ _).trans_lt u)
  all_goals first | exact le_rfl | omega

variable (P a c)
lemma at_start : (chain P c).obj 0 = P.F.obj 0 := by
  change (diagram P).obj ((mask P c) 0,pos P 0) = _
  have e : (mask P c) 0 = 0 := ite_eq_left (lim_pos P c)
  rw [e]
  rfl

lemma at_end : (chain P c).obj (Fin.last (big P).len) = k := by
  change (diagram P).obj ((mask P c) _,pos P _) = _
  have e : (mask P c) (Fin.last (big P).len) = 1 := ite_eq_right (end_outside P c)
  rw [e]
  rfl

lemma edge_before {j b : Index (big P)} (h : j ≤ b) (w : b.val < lim P c) :
    Arrow.mk ((chain P c).map (homOfLE h)) =
      Arrow.mk (P.edge (show pos P j ≤ pos P b from (clamp P).monotone h)) := by
  have l : (mask P c) j = 0 := ite_eq_left ((Fin.le_def.mp h).trans_lt w)
  have r : (mask P c) b = 0 := ite_eq_left w
  suffices ∀ e f : Fin 2, e = 0 → f = 0 → ∀ le : e ≤ f,
      Arrow.mk ((diagram P).map (show (e,pos P j) ⟶ (f,pos P b) from
        (homOfLE le,homOfLE (show pos P j ≤ pos P b from (clamp P).monotone h)))) =
        Arrow.mk (P.edge (show pos P j ≤ pos P b from (clamp P).monotone h)) from
    this _ _ l r ((mask P c).monotone h)
  rintro _ _ rfl rfl le
  change Arrow.mk (P.edge _ ≫ 𝟙 _) = _
  rw [Category.comp_id]

lemma edge_across {j b : Index (big P)} (h : j ≤ b) (w : ¬ b.val < lim P c) :
    Arrow.mk ((chain P c).map (homOfLE h)) =
      if j.val < lim P c then Arrow.mk (P.dest (pos P j)) else Arrow.mk (𝟙 k) := by
  have r : (mask P c) b = 1 := ite_eq_right w
  suffices ∀ e f : Fin 2, e = (mask P c) j → f = 1 → ∀ le : e ≤ f,
      Arrow.mk ((diagram P).map (show (e,pos P j) ⟶ (f,pos P b) from
        (homOfLE le,homOfLE (show pos P j ≤ pos P b from (clamp P).monotone h)))) =
        if j.val < lim P c then Arrow.mk (P.dest (pos P j)) else Arrow.mk (𝟙 k) from
    this _ _ rfl r ((mask P c).monotone h)
  rintro _ _ rfl rfl
  by_cases e : j.val < lim P c
  · rw [show (mask P c) j = 0 from ite_eq_left e,ite_eq_left e]
    intro _
    change Arrow.mk (P.dest (pos P j) ≫ 𝟙 k) = _
    rw [Category.comp_id]
  · rw [show (mask P c) j = 1 from ite_eq_right e,ite_eq_right e]
    intro _
    change Arrow.mk (𝟙 k ≫ 𝟙 k) = _
    rw [Category.id_comp]

variable {P a c}
lemma start_input (P : Tile i N k s y) 
    {l : SimplexCategory} (F : Index l ⥤ SimplexCategoryᵒᵖ)
    (t : l ⟶ ⦋2⦌) (eq : F.obj 0 = P.F.obj 0) (h : t.toOrderHom 0 = P.t.toOrderHom 0) :
    ∃ x : Input i F t 0, (⟨F.obj 0,x.val⟩ : Σ r, B.obj r) = P.initial := by
  suffices ∀ j (u : Fin 3), j = P.F.obj 0 → u = P.t.toOrderHom 0 →
      ∃ x : B.obj j, (u = 0 → ∃ y, i.app j y = x) ∧ (⟨j,x⟩ : Σ r, B.obj r) = P.initial by
    obtain ⟨x,hx,w⟩ := this _ _ eq h
    exact ⟨⟨x,hx⟩,w⟩
  rintro _ _ rfl rfl
  exact ⟨P.x.val,P.x.property,rfl⟩

lemma build (ha : IsGreatest {j | some j ∈ s} a)
    (lo : c ≠ 0 → ¬ P.Upper P.pen) :
    ∃ Q : Path i ⦋N⦌ k, Q.l.len = P.l.len + 1 ∧
      Path.Agree P.toPath Q (lim P c) ∧
      Q.stamp Q.endPt = high k a ∧
      (c ≠ 0 → Q.stamp Q.pen = low k s a) ∧
      ∀ j, some (Q.time.toOrderHom j) ∈ s ∧ (Q.t.toOrderHom j = 1 → none ∈ s) := by
  let t : big P ⟶ ⦋2⦌ := SimplexCategory.Hom.mk ⟨tag P c,tag_mono lo⟩
  let p : big P ⟶ ⦋N⦌ := SimplexCategory.Hom.mk ⟨clock P a c,time_mono P ha c⟩
  have first : t.toOrderHom 0 = P.t.toOrderHom 0 := ite_eq_left (lim_pos P c)
  have last : t.toOrderHom (Fin.last (big P).len) = 2 := by
    change tag P c _ = _
    unfold tag
    rw [ite_eq_right (end_outside P c)]; exact ite_eq_left rfl
  obtain ⟨x,hx⟩ := start_input P (chain P c) t (at_start P c) first
  have l : (t ≫ cut).toOrderHom 0 = 0 := (congrArg cut.toOrderHom first).trans P.lo
  have u : (t ≫ cut).toOrderHom (Fin.last (big P).len) = 1 := (congrArg cut.toOrderHom last).trans rfl
  let Q : Path i ⦋N⦌ k := ⟨_,chain P c,t,p,l,u,x,eqToHom (at_end P c)⟩
  have stamp (j : Index (big P)) :
      Q.stamp j = (tag P c j,clock P a c j,
        if j.val < lim P c then Arrow.mk (P.dest (pos P j)) else Arrow.mk (𝟙 k)) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change Arrow.mk ((chain P c).map (homOfLE (Fin.le_last j)) ≫ eqToHom (at_end P c)) = _
    refine Eq.trans ?_ (edge_across P c (Fin.le_last j) (end_outside P c))
    exact (Arrow.mk_eq_mk_iff _ _).mpr ⟨rfl,(at_end P c).symm,by simp⟩
  have old (b : Index P.l) (j : Index (big P)) (e : b.val = j.val) :
      pos P j = b := Fin.ext ((min_eq_left (e ▸ Nat.le_of_lt_succ b.isLt)).trans e.symm)
  refine ⟨Q,rfl,⟨hx.symm,?_,?_⟩,?_,?_,?_⟩
  · intro b j e w
    have lt : j.val < lim P c := e ▸ w
    rw [stamp]
    unfold tag clock
    rw [ite_eq_left lt,ite_eq_left lt,ite_eq_left lt,old b j e]
    rfl
  · intro b d j r f g e h w
    refine Eq.trans ?_ (edge_before P c g (h ▸ w)).symm
    have he := old b j e
    have hd := old d r h
    subst b d
    rfl
  · change Q.stamp (Fin.last (big P).len) = _
    rw [stamp]
    unfold tag clock
    simp only [ite_eq_right (end_outside P c)]
    exact Prod.ext (ite_eq_left rfl) rfl
  · intro ne
    let j : Index (big P) := ⟨P.l.len,by simp⟩
    have he : Q.pen = j := rfl
    have h : ¬ j.val < lim P c := by unfold lim reach; rw [ite_eq_right ne]; exact lt_irrefl _
    have w : j.val ≠ P.l.len + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
    rw [he,stamp]
    unfold tag clock
    simp only [ite_eq_right h,ite_eq_right w]
    rfl
  · intro j
    change some (clock P a c j) ∈ s ∧ (tag P c j = 1 → none ∈ s)
    unfold tag clock
    split
    · exact P.labels _
    · refine ⟨ha.1,?_⟩
      split
      · exact fun h => ((by decide : (2 : Fin 3) ≠ 1) h).elim
      · unfold Panels.tag
        split
        · exact fun _ => ‹_›
        · exact fun h => ((by decide : (SimplexCategory.δ (1 : Fin 3)).toOrderHom 0 ≠ 1) h).elim

lemma result_same {Q : Path i ⦋N⦌ k} (h : Path.Agree P.toPath Q (lim P c)) :
    P.result = Q.result := by
  have w : Arrow.mk (P.dest 0) = Arrow.mk (Q.dest 0) :=
    (Prod.mk.inj (Prod.mk.inj (h.vertex 0 0 rfl (lim_pos P c))).2).2
  have x := h.input
  suffices ∀ {j j' : SimplexCategoryᵒᵖ} (u : B.obj j) (v : B.obj j')
      (f : j ⟶ k) (g : j' ⟶ k), (⟨j,u⟩ : Σ b, B.obj b) = ⟨j',v⟩ →
        Arrow.mk f = Arrow.mk g → B.map f u = B.map g v from this _ _ _ _ x w
  intro j j' u v f g he hw
  cases he
  obtain ⟨_,_,r⟩ := (Arrow.mk_eq_mk_iff _ _).mp hw
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id] at r
  rw [r]

lemma grow (ha : IsGreatest {j | some j ∈ s} a)
    (e : c = 0 ↔ ¬ P.Done a) (w : P.Minor a) :
    ∃ T : Tile i N k s y, T.Major a ∧ T.l.len = P.l.len+1 ∧
    Path.Agree P.toPath T.toPath (lim P c) ∧ (c = 0 ↔ T.Upper T.pen) := by
  have gap (ne : c ≠ 0) : P.Done a ∧ ¬ P.Upper P.pen ∧ ¬ P.Ready a :=
    w.resolve_left (fun t => ne (e.mpr t))
  obtain ⟨Q,len,ag,highQ,lowQ,lab⟩ := build ha (fun h => (gap h).2.1)
  have pen : Q.pen.val = P.l.len := by
    change Q.l.len-1 = P.l.len
    omega
  have top (h : c = 0) : Q.stamp Q.pen = P.stamp P.endPt :=
    (ag.vertex _ _ pen.symm (by unfold lim reach; rw [ite_eq_left h]; exact Nat.lt_succ_self _)).symm
  have side : c = 0 ↔ Q.Upper Q.pen := by
    rw [Q.upper_two]
    constructor
    · intro h
      exact (Prod.mk.inj (top h)).1.trans (P.upper_two.mp P.hi)
    · intro h
      by_contra bad
      have eq := h.symm.trans (Prod.mk.inj (lowQ bad)).1
      change (2 : Fin 3) = (Panels.tag N s).toOrderHom 0 at eq
      unfold Panels.tag at eq
      split at eq <;> revert eq <;> decide
  have red : Q.Reduced := by
    intro j b h suc bad
    by_cases old : b.val < lim P c
    · exact ag.no_step P.rigid (lim_le P c) h suc old bad
    have eq := bad.same
    have le : b.val ≤ Q.l.len := Nat.le_of_lt_succ b.isLt
    by_cases last : b.val = Q.l.len
    · have eb : b = Q.endPt := Fin.ext last
      have ej : j = Q.pen := Fin.ext (by omega)
      rw [eb,ej] at eq
      by_cases hc : c = 0
      · exact (e.mp hc) (((top hc).symm.trans eq).trans highQ)
      · exact low_ne_high (((lowQ hc).symm.trans eq).trans highQ)
    · unfold lim reach at old
      split at old
      · omega
      · rename_i hc
        have eb : b = Q.pen := Fin.ext (by omega)
        have ej : j.val = P.pen.val := by
          change j.val = P.l.len - 1
          omega
        have lt : P.pen.val < lim P c := by
          unfold lim reach
          rw [ite_eq_right hc]
          exact Fin.lt_def.mp P.pen_lt
        rw [eb] at eq
        exact (gap hc).2.2 (((ag.vertex _ _ ej.symm lt).trans eq).trans (lowQ hc))
  let T : Tile i N k s y :=
    ⟨Q,Q.rigid_of_reduced red,(result_same ag).symm.trans P.result_eq,lab⟩
  exact ⟨T,⟨highQ,(eq_or_ne c 0).imp side.mp lowQ⟩,len,ag,side⟩

lemma partner (ha : IsGreatest {j | some j ∈ s} a) (w : P.Minor a) :
    ∃ U : Pair i N k s y, Canonical a U ∧ U.lower = P := by
  classical
  let c : Fin 2 := if P.Done a then 1 else 0
  have e : c = 0 ↔ ¬ P.Done a := by simp [c]
  obtain ⟨T,h,len,ag,side⟩ := grow ha e w
  obtain ⟨U,hU,rfl⟩ := major_pair T h (by have := P.len_pos; omega)
  have hc : U.frame.c = c := (show ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b by decide)
    _ _ (hU.phase_top.trans side.symm)
  have l : U.lower.l.len = P.l.len := Nat.add_right_cancel (U.frame.size.symm.trans len)
  have fg := hU.agree
  rw [hc,l] at fg
  refine ⟨U,hU,Tile.ext_path ?_⟩
  apply (fg.trans ag.symm ((lim_le P c).trans (by omega))).finish l
  intro j b eq ge
  have le : j.val ≤ P.l.len := (Nat.le_of_lt_succ b.isLt).trans_eq rfl |>.trans' (le_of_eq eq)
  unfold reach at ge
  split at ge
  · omega
  · rename_i ne
    have ej : j = U.lower.endPt := Fin.ext ((le_antisymm le ge).trans l.symm)
    have eb : b = P.endPt := Fin.ext (eq.symm.trans (le_antisymm le ge))
    subst j b
    have x := hU.lower_done (hc ▸ ne)
    have d := not_not.mp (mt e.mpr ne)
    exact ⟨x.trans d.symm,(Prod.mk.inj (Prod.mk.inj x).2).2⟩
end Grow
end
variable {a : Index ⦋N⦌}

variable (hs : s ≠ Set.univ) (ha : IsGreatest {j | some j ∈ s} a)
  (hy : Panels.Eligible i N k s y)

include hs ha hy

lemma root_major : (root hs ha hy).Major a := by
  constructor
  · unfold Tile.Done
    rw [Path.stamp_last]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    exact (root hs ha hy).upper_two.mp (root hs ha hy).hi
  · right
    change ((Panels.tag N s).toOrderHom 0,a,Arrow.mk (𝟙 k ≫ 𝟙 k)) = low k s a
    rw [Category.id_comp]
    rfl

lemma base_case {P : Tile i N k s y} (h : P.Major a) (e : ¬ 1 < P.l.len) :
    P = root hs ha hy := by
  let C := root hs ha hy
  have l : P.l.len = 1 := by have := P.len_pos; omega
  have q := h.2.resolve_left (fun w => e (P.long w))
  have d : C.Ready a := (root_major hs ha hy).2.resolve_left
    (fun w => (lt_irrefl 1) (C.long w))
  have u : P.pen = 0 := Fin.ext (show P.l.len-1 = 0 by omega)
  have v : C.pen = 0 := rfl
  have pe : P.stamp 0 = low k s a := u ▸ (show P.stamp P.pen = _ from q)
  have ce : C.stamp 0 = low k s a := d
  have pm := (Prod.mk.inj (Prod.mk.inj pe).2).2
  have cm := (Prod.mk.inj (Prod.mk.inj ce).2).2
  have ag : P.Agree C.toPath 0 := by
    refine ⟨?_,fun _ _ _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    rw [P.input_of_unit pm,C.input_of_unit cm,P.result_eq,C.result_eq]
  apply Tile.ext_path
  apply ag.finish l
  intro j b eq _
  by_cases ej : j = 0
  · subst j
    have eb : b = 0 := Fin.ext eq.symm
    subst b
    exact ⟨pe.trans ce.symm,pm⟩
  have ne : j.val ≠ 0 := fun w => ej (Fin.ext w)
  have ee : j.val = 1 := by have := j.isLt; omega
  have eb : b = C.endPt := Fin.ext (eq.symm.trans ee)
  have ew : j = P.endPt := Fin.ext (ee.trans l.symm)
  subst j b
  exact ⟨h.1.trans (root_major hs ha hy).1.symm,(Prod.mk.inj (Prod.mk.inj h.1).2).2⟩

abbrev Family (i : A ⟶ B) (N : ℕ) (k : SimplexCategoryᵒᵖ)
    (s : Set (Panels.Labels N)) (a : Index ⦋N⦌) (y : B.obj k) :=
  {U : Pair i N k s y // Canonical a U}

def matching : Matching (root hs ha hy) (Family i N k s a y) where
  pair u := u.val
  rel v u := Canonical.rank v.val < Canonical.rank u.val
  wf := InvImage.wf (fun u : Family i N k s a y => Canonical.rank u.val) Nat.lt_wfRel.wf
  top_inj := fun u v e => Subtype.ext (u.property.unique_frame v.property e)
  lower_inj := fun u v e => Subtype.ext (u.property.unique_lower v.property e)
  disjoint u v e := by
    have h := u.property.major
    rw [e] at h
    exact v.val.lower.exclusive a h v.property.minor
  away u := by
    constructor
    · intro e
      have h := u.property.long
      rw [e] at h
      exact lt_irrefl 1 h
    · intro e
      have h := u.property.minor
      rw [e] at h
      exact (root hs ha hy).exclusive a (root_major hs ha hy) h
  cover Q := by
    by_cases h : Q.Major a
    · by_cases e : 1 < Q.l.len
      · obtain ⟨U,r,hU⟩ := major_pair Q h e
        exact Or.inr ⟨⟨U,r⟩,Or.inl hU.symm⟩
      · exact Or.inl (base_case hs ha hy h e)
    · have g : Q.Minor a := by
        unfold Tile.Major at h
        unfold Tile.Minor
        tauto
      obtain ⟨U,r,hU⟩ := Grow.partner ha g
      exact Or.inr ⟨⟨U,r⟩,Or.inr hU.symm⟩
  earlier v u := u.property.earlier v.property

theorem center_anodyne : anodyneExtensions (Panels.center i N k s a ha y hy hs) :=
  Matching.anodyne hs ha hy (matching hs ha hy)

end Cells

theorem cylinders (A B : SSet.{u}) (i : A ⟶ B) [Mono i] : Assembly.Cylinders i :=
  Panels.ofCenters i (fun _ _ _ _ ha _ hy hs => Cells.center_anodyne hs ha hy)

end GeoVolumeTwo.MotSegalLocality
