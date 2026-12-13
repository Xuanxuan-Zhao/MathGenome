import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedSmash
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaAssembly
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockRetractions
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockBinaryProduct
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks.Binary
variable {X Y Z : Listing n}
variable {A : Listing two.{u}}
open Limits
set_option backward.isDefEq.respectTransparency false
variable {m l : SimplexCategoryᵒᵖ}
variable {T U : Listing two.{u+1}}
lemma square {V W X Y : SSet.{u}} (t : V ⟶ W) (l : V ⟶ X) (r : W ⟶ Y) (b : X ⟶ Y)
    (comm : t ≫ r = l ≫ b)
    (il : ∀ m, Function.Injective (l.app m))
    (ir : ∀ m, Function.Injective (r.app m))
    (pb : ∀ m x, b.app m x ∈ Set.range (r.app m) → x ∈ Set.range (l.app m))
    (cover : ∀ m y, y ∈ Set.range (r.app m) ∨ y ∈ Set.range (b.app m))
    (inj : ∀ m x x', x ∉ Set.range (l.app m) → x' ∉ Set.range (l.app m) →
      b.app m x = b.app m x' → x = x') :
    IsPushout t l r b where
  w := comm
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun m => by
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    change IsPushout (t.app m) (l.app m) (r.app m) (b.app m)
    let : Mono (r.app m) := (mono_iff_injective _).mpr (ir m)
    refine Types.isPushout_of_isPullback_of_mono' ?_ (Set.eq_univ_of_forall (cover m)) (inj m)
    have e : t.app m ≫ r.app m = l.app m ≫ b.app m := congrArg (·.app m) comm
    refine (Types.isPullback_iff _ _ _ _).mpr ⟨e,fun _ _ h => il m h.2,?_⟩
    intro w x h
    obtain ⟨v,rfl⟩ := pb m x ⟨w,h⟩
    exact ⟨v,ir m ((ConcreteCategory.congr_hom e v).trans h.symm),rfl⟩)⟩

lemma fold_pushout :
    IsPushout (rim.{u}.ι ≫ forgetB prod) rim.ι (pointB total) (post collapse) := by
  apply square
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
    exact congrArg (tag p.val.1) (Eq.symm (show p.val.2 ≫ collapse = zero _ _ from p.property))
  · exact fun _ _ _ h => Subtype.ext h
  · exact point_inj
  · rintro m ⟨x,f⟩ ⟨y,h⟩
    obtain rfl : y = x := congrArg Sigma.fst h
    exact ⟨⟨⟨_,f⟩, (tag_eq h).symm⟩, rfl⟩
  · rintro m ⟨x,f⟩
    rcases only_total f (last_basic x) with h|⟨e,h⟩
    · exact .inl ⟨x,congrArg (tag x) h.symm⟩
    · exact .inr ⟨⟨x,eqToHom e⟩,congrArg (tag x) h.symm⟩
  · rintro m ⟨x,f⟩ ⟨y,g⟩ h k e
    obtain rfl : x = y := congrArg Sigma.fst e
    obtain ⟨a,rfl⟩ := only_live f (last_basic _) (fun z => h ⟨⟨_,z⟩,rfl⟩)
    obtain ⟨b,rfl⟩ := only_live g (last_basic _) (fun z => k ⟨⟨_,z⟩,rfl⟩)
    rfl

lemma side_inj (i : Fin 2) (m) : Function.Injective ((includeSide.{u} i).app m) := by
  rintro ⟨x,f⟩ ⟨y,g⟩ e
  obtain rfl : x = y := congrArg (fun p => p.val.1) e
  have k : f ≫ axis i = g ≫ axis i := tag_eq (congrArg Subtype.val e)
  have a := congrArg (· ≫ project i) k
  rw [Category.assoc, Category.assoc, axis_project, Category.comp_id, Category.comp_id] at a
  exact congrArg (tag x) a

lemma zero_axis (i : Fin 2) : zero A (atom i) ≫ axis i = zero _ _ := by
  apply Operation.ext
  funext s
  ext j
  exact iff_of_false (fun h => h.2) (fun h => h)

lemma axes_pushout :
    IsPushout (pointB (atom (n := two.{u+1}) 0)) (pointB (atom 1))
      (includeSide 0) (includeSide 1) := by
  apply square
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
    exact Subtype.ext (congrArg (tag x) ((zero_axis 0).trans (zero_axis 1).symm))
  · exact point_inj
  · exact side_inj _
  · rintro m ⟨x,f⟩ ⟨y,h⟩
    obtain ⟨y,g⟩ := y
    obtain rfl : y = x := congrArg (fun p => p.val.1) h
    have e : g ≫ axis 0 = f ≫ axis 1 := tag_eq (congrArg Subtype.val h)
    have a := congrArg (· ≫ project 1) e
    rw [Category.assoc,Category.assoc,axis_project,axis_zero 0 1 (by decide),comp_zero,
      Category.comp_id] at a
    exact ⟨y,congrArg (tag y) a⟩
  · rintro m ⟨⟨x,f⟩,h⟩
    obtain ⟨i,g,e,_⟩ := (boundary f).mp h
    fin_cases i
    · exact .inl ⟨⟨x,g⟩,Subtype.ext (congrArg (tag x) e)⟩
    · exact .inr ⟨⟨x,g⟩,Subtype.ext (congrArg (tag x) e)⟩
  · exact fun _ _ _ _ _ e => side_inj _ _ e

instance point_mono : Mono (pointB T) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ ?_
  intro m
  exact (mono_iff_injective _).mpr (point_inj m)

/-- Dual chain description for the right extension along toBasic. -/
lemma pre_inj (f : T ⟶ U) (g : U ⟶ T) (e : g ≫ f = 𝟙 _) (m) :
    Function.Injective ((preS f).app m) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  obtain rfl : x = y := congrArg Sigma.fst h
  have k := congrArg (g ≫ ·) (show f ≫ a = f ≫ b from mark_eq h)
  rw [← Category.assoc,← Category.assoc,e,Category.id_comp,Category.id_comp] at k
  exact congrArg (mark _) k

lemma proj_inj (i : Fin 2) (m) :
    Function.Injective ((preS (project (n := two.{u+1}) i)).app m) :=
  pre_inj _ (axis i) (axis_project _) m

lemma root_inj (i : Fin 2) (m) : Function.Injective ((preS (toRoot.{u} i)).app m) :=
  pre_inj _ (zero _ _) ((to_nil _).trans (to_nil (𝟙 _)).symm) m

instance root_mono (i : Fin 2) : Mono (preS (toRoot.{u} i)) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ ?_
  intro m
  exact (mono_iff_injective _).mpr (root_inj i m)

lemma factors_proj (x : S.{u}.obj m) (f : prod ⟶ firstS x) :
    ∃ i : Fin 2, ∃ g : atom i ⟶ firstS x, project i ≫ g = f := by
  suffices ∀ A : Listing two.{u+1}, Words.good A → ∀ a : prod ⟶ A,
      ∃ i : Fin 2, ∃ g : atom i ⟶ A, project i ≫ g = a from
    this _ (Words.vertices x 0) f
  rintro A (h|⟨i,h⟩) a
  · exact ⟨0,zero _ _,(comp_zero _).trans (by subst A; exact (to_nil _).symm)⟩
  · subst A
    by_cases d : (0 : Fin 1) ∈ a.run Set.univ
    · have e : a.run Set.univ = Set.univ := Set.eq_univ_of_forall fun j =>
        by change Fin 1 at j; rw [Subsingleton.elim j 0]; exact d
      refine ⟨i,𝟙 _,?_⟩
      rw [Category.comp_id]
      exact (congrArg (quotient _) e.symm).trans (quotient_unique _ a)
    · exact ⟨i,zero _ _,(comp_zero _).trans (run_empty a
        (Set.eq_empty_of_forall_notMem fun j => by
          change Fin 1 at j; rw [Subsingleton.elim j 0]; exact d)).symm⟩

lemma projections_pushout :
    IsPushout (preS (toRoot.{u} 0)) (preS (toRoot 1)) (preS (project 0)) (preS (project 1)) := by
  apply square
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
    rintro ⟨x,a⟩
    apply congrArg (mark x)
    change project 0 ≫ toRoot 0 ≫ a = project 1 ≫ toRoot 1 ≫ a
    rw [← Category.assoc,← Category.assoc,to_nil (project 0 ≫ _),to_nil (project 1 ≫ _)]
  · exact root_inj _
  · exact proj_inj _
  · rintro m ⟨x,f⟩ ⟨⟨y,g⟩,h⟩
    obtain rfl : x = y := congrArg Sigma.fst (Eq.symm h)
    have e : project 0 ≫ g = project 1 ≫ f := mark_eq h
    have k := congrArg (axis 1 ≫ ·) e
    rw [← Category.assoc,← Category.assoc,axis_project,axis_zero 1 0 (by decide),
      Category.id_comp] at k
    refine ⟨mark _ (zero _ _ ≫ g),congrArg (mark _) ?_⟩
    rw [← Category.assoc,comp_zero]
    exact k
  · rintro m ⟨x,f⟩
    obtain ⟨i,g,e⟩ := factors_proj x f
    fin_cases i
    · exact .inl ⟨mark x g,congrArg (mark _) e⟩
    · exact .inr ⟨mark x g,congrArg (mark _) e⟩
  · exact fun _ _ _ _ _ e => proj_inj _ _ e

open GeoVolumeTwo.MotMappingCore MappingCore GeoVolumeTwo.MotYonedaFree
namespace Prism
variable {C : Type u} [Category.{0} C] {d : ℕ}
variable {X Y : ComposableArrows C d}
def cone {T : C} (f : X.obj (Fin.last _) ⟶ T) :
    X ⟶ (Functor.const _).obj T where
  app i := X.map (homOfLE (Fin.le_last i)) ≫ f
  naturality := by
    intro i j g
    rw [← Category.assoc,← X.map_comp]
    exact (Category.comp_id _).symm

def prism (T : Listing two.{u+1}) : Δ[1] ⊗ overB T ⟶ K 2 where
  app _ := ↾fun p => chain (cone (X := seqB p.2.1) p.2.2) (SSet.stdSimplex.asOrderHom p.1)
  naturality := by
    intro m l a
    apply ConcreteCategory.hom_ext
    rintro ⟨t,x,f⟩
    let b := a.unop.toOrderHom
    have e (i : Fin (l.unop.len+1)) :
        (cone (X := seqB (B.map a x)) (tailMap a x ≫ f)).app i =
        (cone (X := seqB x) f).app (b i) := by
      change (seqB x).map (homOfLE (b.monotone (Fin.le_last i))) ≫
        (seqB x).map (homOfLE (Fin.le_last _)) ≫ f = _
      rw [← Category.assoc,← Functor.map_comp]
      rfl
    apply Functor.hext
    · intro; rfl
    intro i j g
    exact heq_of_eq (congrArg (fun z => step ((seqB x).map (homOfLE (b.monotone (leOfHom g))))
      (𝟙 T) z _ _ ((SSet.stdSimplex.asOrderHom t).monotone (b.monotone (leOfHom g)))) (e j))

def compare (T : Listing two.{u+1}) :
    overB T ⟶ Transport.elements (Basic 2).ι (nerveEquiv.symm T) :=
  makePath (forgetB T) (prism T) (by
    constructor
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
      rintro ⟨x,f⟩
      exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
      rintro ⟨x,f⟩
      exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))

lemma compare_objects (T : Listing two.{u+1}) :
    compare T ≫ Transport.objects _ _ = forgetB T := rfl

lemma compare_arrows (T : Listing two.{u+1}) :
    MonoidalClosed.uncurry (compare T ≫ Transport.arrows _ _) = prism T :=
  MonoidalClosed.uncurry_curry _

def lastEdge (m : SimplexCategoryᵒᵖ) : m ⟶ op ⦋1⦌ :=
  (SimplexCategory.const ⦋1⦌ m.unop (Fin.last _)).op

def vertical (T : Listing two.{u+1}) (z : (overB T).obj m) :
    ComposableArrows (Listing two.{u+1}) 1 :=
  (prism T).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), (overB T).map (lastEdge m) z)

lemma vertical_hom (x : B.{u}.obj m) (f : lastB x ⟶ T) : (vertical T (tag x f)).hom = f := by
  let e := (seqB x).map (𝟙 (Fin.last _))
  change e ≫ e ≫ e ≫ f = f
  rw [show e = 𝟙 _ from (seqB x).map_id _,Category.id_comp,Category.id_comp,Category.id_comp]

lemma compare_inj (m) : Function.Injective ((compare T).app m) := by
  rintro ⟨x,f⟩ ⟨y,g⟩ h
  obtain rfl : x = y := congrArg (fun z => z.val.1) h
  have k := congrArg ((Transport.elements (Basic 2).ι (nerveEquiv.symm T)).map (lastEdge m)) h
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at k
  have e : vertical T (tag x f) = vertical T (tag x g) := by
    unfold vertical
    rw [← compare_arrows]
    rw [MonoidalClosed.uncurry_natural_left]
    exact congrArg (fun a => (MonoidalClosed.uncurry (Transport.arrows (Basic 2).ι
      (nerveEquiv.symm T))).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),a)) k
  have aux {a b : ComposableArrows (Listing two.{u+1}) 1} (p : a = b) : HEq a.hom b.hom := by subst b; rfl
  have q : (vertical T (tag x f)).hom = (vertical T (tag x g)).hom :=
    eq_of_heq (aux e)
  exact congrArg (tag x) ((vertical_hom x f).symm.trans (q.trans (vertical_hom x g)))
instance compare_mono (T : Listing two.{u+1}) : Mono (compare T) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ ?_
  intro m
  exact (mono_iff_injective _).mpr (compare_inj m)

end Prism
end GeoVolumeTwo.Mot.Based.Blocks.Binary

namespace GeoVolumeTwo.Mot.Based.Blocks.Binary.Prism
open GeoVolumeTwo.MotMappingCore MappingCore GeoVolumeTwo.MotYonedaFree
set_option backward.isDefEq.respectTransparency false


variable {C : Type u} [Category.{0} C] {d : ℕ}
variable {X : ComposableArrows C d}
lemma nerve_ext {A : SSet.{u}} {p q : A ⟶ nerve C}
    (h : ∀ a : A _⦋1⦌, p.app _ a = q.app _ a) : p = q := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro a
  have e (i j : Fin (m.unop.len+1)) (l : i ≤ j) :
      (nerve C).map (SimplexCategory.mkOfLe i j l).op (p.app _ a) =
      (nerve C).map (SimplexCategory.mkOfLe i j l).op (q.app _ a) := by
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h]
  apply Functor.hext
  · intro i
    exact Functor.congr_obj (e i i le_rfl) 0
  intro i j f
  have aux {x y : ComposableArrows C 1} (r : x = y) : HEq x.hom y.hom := by subst y; rfl
  exact aux (e i j (leOfHom f))

lemma tri {x y : (nerve C) _⦋2⦌} (a : (nerve C).δ 2 x = (nerve C).δ 2 y)
    (b : (nerve C).δ 0 x = (nerve C).δ 0 y) : (nerve C).δ 1 x = (nerve C).δ 1 y := by
  exact congrArg _ (ComposableArrows.ext₂_of_arrow (f := x) (g := y)
    (congrArg ComposableArrows.arrowEquiv a) (congrArg ComposableArrows.arrowEquiv b))

abbrev E (i j : Fin (d+1)) (h : i ≤ j) : (Δ[d] : SSet.{u}) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe i j h)
abbrev I := E.{u} (d := 1) 0 1 (by decide)
abbrev box (d : ℕ) := (Δ[1] ⊗ Δ[d] : SSet.{u})

abbrev hor (i : Fin 2) (a : (Δ[d] : SSet.{u}) _⦋1⦌) : (box d) _⦋1⦌ :=
  (atEnd i Δ[d]).app _ a
abbrev V (i : Fin (d+1)) : (box.{u} d) _⦋1⦌ := (I,E i i le_rfl)

lemma triangle {p q : box d ⟶ nerve C} (x y : (box.{u} d) _⦋2⦌)
    (a : p.app _ ((box d).δ 2 x) = q.app _ ((box d).δ 2 y))
    (b : p.app _ ((box d).δ 0 x) = q.app _ ((box d).δ 0 y)) :
    p.app _ ((box d).δ 1 x) = q.app _ ((box d).δ 1 y) := by
  simp only [SSet.δ_naturality_apply] at *
  exact tri a b

variable (i j : Fin (d+1)) (h : i ≤ j)
abbrev lo : (box.{u} d) _⦋2⦌ := (Δ[1].σ 0 I, Δ[d].σ 1 (E i j h))
abbrev hi : (box.{u} d) _⦋2⦌ := (Δ[1].σ 1 I, Δ[d].σ 0 (E i j h))
lemma lo₂ : (box d).δ 2 (lo.{u} i j h) = hor 0 (E i j h) := by
  apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
lemma lo₁ : (box d).δ 1 (lo.{u} i j h) = (I,E i j h) := by
  apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
lemma lo₀ : (box d).δ 0 (lo.{u} i j h) = V j := by
  apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl


lemma hi₂ : (box d).δ 2 (hi.{u} i j h) = V i := by
  apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
lemma hi₁ : (box d).δ 1 (hi.{u} i j h) = (I,E i j h) := by
  apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
lemma hi₀ : (box d).δ 0 (hi.{u} i j h) = hor 1 (E i j h) := by
  apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

variable {p q : box d ⟶ nerve C}
lemma lower (a : atEnd 0 _ ≫ p = atEnd 0 _ ≫ q)
    (b : p.app _ (V j) = q.app _ (V j)) :
    p.app _ (I,E i j h) = q.app _ (I,E i j h) := by
  rw [← lo₁]
  apply triangle
  · rw [lo₂]; exact ConcreteCategory.congr_hom (NatTrans.congr_app a _) _
  · rw [lo₀]; exact b

lemma upper (a : atEnd 1 _ ≫ p = atEnd 1 _ ≫ q)
    (b : p.app _ (V i) = q.app _ (V i)) :
    p.app _ (I,E i j h) = q.app _ (I,E i j h) := by
  rw [← hi₁]
  apply triangle
  · rw [hi₂]; exact b
  · rw [hi₀]; exact ConcreteCategory.congr_hom (NatTrans.congr_app a _) _

lemma upper_const {z : Vertex (nerve C)} (a : atEnd 1 _ ≫ p = SSet.const z) :
    p.app _ (I,E i j h) = p.app _ (V i) := by
  unfold V
  rw [← hi₁, ← hi₁ i i]
  apply triangle
  · rw [hi₂,hi₂]
  · rw [hi₀,hi₀]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app a _) (E i j h)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app a _) (E i i le_rfl)).symm

lemma by_edges (a : atEnd 0 _ ≫ p = atEnd 0 _ ≫ q)
    (b : atEnd 1 _ ≫ p = atEnd 1 _ ≫ q)
    (v : ∀ i, p.app _ (V i) = q.app _ (V i)) : p = q := by
  apply nerve_ext
  rintro ⟨t,x⟩
  have ex {n : ℕ} (r : (Δ[n] : SSet.{u}) _⦋1⦌) :
      ∃ i j h, r = E (d := n) i j h := by
    refine ⟨r 0,r 1,(SSet.stdSimplex.asOrderHom r).monotone (by decide : (0 : Fin 2) ≤ 1),?_⟩
    apply SSet.stdSimplex.ext
    intro k; fin_cases k <;> rfl
  obtain ⟨i,j,h,rfl⟩ := ex x
  obtain ⟨r,s,l,rfl⟩ := ex t
  fin_cases r <;> fin_cases s
  · have e : (E.{u} (d := 1) 0 0 l,E i j h) = hor 0 (E i j h) := by
      refine Prod.ext ?_ rfl; apply SSet.stdSimplex.ext; intro k; fin_cases k <;> rfl
    exact (congrArg (p.app _ ·) e).trans ((ConcreteCategory.congr_hom (NatTrans.congr_app a _) (E i j h)).trans (congrArg (q.app _ ·) e.symm))
  · exact lower i j h a (v j)
  · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) l)
  · have e : (E.{u} (d := 1) 1 1 l,E i j h) = hor 1 (E i j h) := by
      refine Prod.ext ?_ rfl; apply SSet.stdSimplex.ext; intro k; fin_cases k <;> rfl
    exact (congrArg (p.app _ ·) e).trans ((ConcreteCategory.congr_hom (NatTrans.congr_app b _) (E i j h)).trans (congrArg (q.app _ ·) e.symm))


lemma by_last {z : Vertex (nerve C)} (a : atEnd 0 _ ≫ p = atEnd 0 _ ≫ q)
    (b : atEnd 1 _ ≫ p = SSet.const z) (c : atEnd 1 _ ≫ q = SSet.const z)
    (v : p.app _ (V (Fin.last d)) = q.app _ (V (Fin.last d))) : p = q := by
  apply by_edges a (b.trans c.symm)
  intro i
  rw [← upper_const i _ (Fin.le_last i) b, ← upper_const i _ (Fin.le_last i) c]
  exact lower _ _ _ a v

lemma lower_const {z : Vertex (nerve C)} (a : atEnd 0 _ ≫ p = SSet.const z) :
    p.app _ (I,E i j h) = p.app _ (V j) := by
  unfold V
  rw [← lo₁, ← lo₁ j j]
  apply triangle
  · rw [lo₂,lo₂]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app a _) (E i j h)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app a _) (E j j le_rfl)).symm
  · rw [lo₀,lo₀]

lemma by_first {z : Vertex (nerve C)} (a : atEnd 1 _ ≫ p = atEnd 1 _ ≫ q)
    (b : atEnd 0 _ ≫ p = SSet.const z) (c : atEnd 0 _ ≫ q = SSet.const z)
    (v : p.app _ (V 0) = q.app _ (V 0)) : p = q := by
  apply by_edges (b.trans c.symm) a
  intro i
  rw [← lower_const _ i (Fin.zero_le i) b, ← lower_const _ i (Fin.zero_le i) c]
  exact upper _ _ _ a v

lemma extract (k : Fin (d+1)) {x y : C}
    (a : (atEnd 0 _ ≫ p).app _ (Δ[d].δ 1 (E k k le_rfl)) = nerveEquiv.symm x)
    (b : (atEnd 1 _ ≫ p).app _ (Δ[d].δ 0 (E k k le_rfl)) = nerveEquiv.symm y) :
    ∃ f : x ⟶ y, p.app _ (V k) = ComposableArrows.mk₁ f := by
  let e : (nerve C).Edge (nerveEquiv.symm x) (nerveEquiv.symm y) :=
    ⟨p.app _ (V k),by
      exact (SSet.δ_naturality_apply p 1 (V k)).symm.trans (Eq.trans (congrArg (p.app _ ·) (show (box d).δ 1 (V k) = (atEnd 0 Δ[d]).app _ (Δ[d].δ 1 (E k k le_rfl)) by refine Prod.ext ?_ rfl; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl)) a),by
      exact (SSet.δ_naturality_apply p 0 (V k)).symm.trans (Eq.trans (congrArg (p.app _ ·) (show (box d).δ 0 (V k) = (atEnd 1 Δ[d]).app _ (Δ[d].δ 0 (E k k le_rfl)) by refine Prod.ext ?_ rfl; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl)) b)⟩
  obtain ⟨f,hf⟩ := nerve.edgeMk_surjective e
  exact ⟨f,congrArg SSet.Edge.edge hf.symm⟩


open MonoidalClosed
variable {T : Listing two.{u+1}}
abbrev elem (T : Listing two.{u+1}) := Transport.elements (Basic 2).ι (nerveEquiv.symm T)
abbrev face (w : Δ[d] ⟶ elem T) := uncurry (w ≫ Transport.arrows _ _)

lemma face_end (w : Δ[d] ⟶ elem T) :
    atEnd 0 _ ≫ face w = (w ≫ Transport.objects _ _) ≫ (Basic 2).ι ∧
    atEnd 1 _ ≫ face w = SSet.const (nerveEquiv.symm T) := by
  exact ⟨(condition w).1,(condition w).2.trans (SSet.comp_const _ _)⟩

lemma extract_last (w : Δ[d] ⟶ elem T) :
    ∃ f : lastB (SSet.yonedaEquiv (w ≫ Transport.objects _ _)) ⟶ T,
      (face w).app _ (V (Fin.last d)) = ComposableArrows.mk₁ f := by
  apply extract
  · rw [(face_end w).1]
    let a := w ≫ Transport.objects _ _
    change ((a ≫ (Basic 2).ι).app _ _) = _
    have e := SSet.yonedaEquiv.symm_apply_apply a
    rw [← e]
    simp only [NatTrans.comp_app,types_comp_apply,SSet.yonedaEquiv_symm_app]
    exact ComposableArrows.ext₀ rfl
  · rw [(face_end w).2]
    exact ComposableArrows.ext₀ rfl


lemma face_vertical (x : B.{u} _⦋d⦌) (f : lastB x ⟶ T) :
    (face (SSet.yonedaEquiv.symm (tag x f) ≫ compare T)).app _ (V (Fin.last d)) =
      ComposableArrows.mk₁ f := by
  unfold face
  rw [Category.assoc,uncurry_natural_left,compare_arrows]
  change (prism T).app _ (I,(SSet.yonedaEquiv.symm (tag x f)).app _ (E _ _ _)) = _
  rw [SSet.yonedaEquiv_symm_app]
  have a : I.{u+1} = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply SSet.stdSimplex.ext; intro k; fin_cases k <;> rfl
  have b : (SSet.stdSimplex.objEquiv (E.{u+1} (Fin.last d) (Fin.last d) le_rfl)).op =
      lastEdge (op ⦋d⦌) := by
    apply Quiver.Hom.unop_inj
    ext k; fin_cases k <;> rfl
  rw [a,b]
  exact (ComposableArrows.mk₁_hom (vertical T (tag x f))).symm.trans
    (congrArg (fun z : lastB x ⟶ T => ComposableArrows.mk₁ z) (vertical_hom x f))


lemma compare_surj (m) : Function.Surjective ((compare T).app m) := by
  obtain ⟨⟨d⟩⟩ := m
  intro z
  let w : Δ[d] ⟶ elem T := SSet.yonedaEquiv.symm z
  obtain ⟨f,hf⟩ := extract_last w
  let x := SSet.yonedaEquiv (w ≫ Transport.objects _ _)
  let r := SSet.yonedaEquiv.symm (tag x f)
  have a : (r ≫ compare T) ≫ Transport.objects _ _ = w ≫ Transport.objects _ _ := by
    apply SSet.yonedaEquiv.injective
    rw [Category.assoc,compare_objects,SSet.yonedaEquiv_comp]
    unfold r
    rw [Equiv.apply_symm_apply]
    rfl
  have e : r ≫ compare T = w := by
    refine over_ext a (uncurry_injective ?_)
    change face _ = face _
    refine by_last ?_ (face_end _).2 (face_end _).2 ?_
    · rw [(face_end _).1,(face_end w).1,a]
    · exact (face_vertical x f).trans hf.symm
  refine ⟨tag x f,?_⟩
  have b := congrArg SSet.yonedaEquiv e
  unfold r w at b
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at b
  exact b

instance compare_iso (T : Listing two.{u+1}) : IsIso (compare T) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro m
  exact (isIso_iff_bijective _).mpr ⟨compare_inj m,compare_surj m⟩


def cocone {T : C} (f : T ⟶ X.obj 0) :
    (Functor.const _).obj T ⟶ X where
  app i := f ≫ X.map (homOfLE (Fin.zero_le i))
  naturality := by
    intro i j g
    change 𝟙 T ≫ _ = _
    rw [Category.id_comp,Category.assoc,← X.map_comp]
    rfl

abbrev sourceOf (z : Vertex B.{u}) : Listing two.{u+1} := nerveEquiv z.val

def backward (T : Listing two.{u+1}) : Δ[1] ⊗ underS T ⟶ K 2 where
  app _ := ↾fun p => chain (cocone (X := seqS p.2.1) p.2.2) (SSet.stdSimplex.asOrderHom p.1)
  naturality := by
    intro m l a
    apply ConcreteCategory.hom_ext
    rintro ⟨t,x,f⟩
    let b := a.unop.toOrderHom
    have e (i : Fin (l.unop.len+1)) :
        (cocone (X := seqS (S.map a x)) (f ≫ headMap a x)).app i =
        (cocone (X := seqS x) f).app (b i) := by
      change (f ≫ (seqS x).map (homOfLE (Fin.zero_le _))) ≫
        (seqS x).map (homOfLE (b.monotone (Fin.zero_le i))) = _
      rw [Category.assoc,← Functor.map_comp]
      rfl
    apply Functor.hext
    · intro; rfl
    intro i j g
    exact heq_of_eq (congrArg (fun z => step (𝟙 T) ((seqS x).map (homOfLE (b.monotone (leOfHom g))))
      z _ _ ((SSet.stdSimplex.asOrderHom t).monotone (b.monotone (leOfHom g)))) (e j))

def forgetS (T : Listing two.{u+1}) : underS T ⟶ S where
  app _ := ↾fun p => p.1
  naturality := by intros; rfl

lemma back_ends (z : Vertex B.{u}) :
    atEnd 0 _ ≫ backward (sourceOf z) = SSet.const z.val ∧
    atEnd 1 _ ≫ backward (sourceOf z) = forgetS _ ≫ toBasic 2 ≫ (Basic 2).ι := by
  constructor
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
    rintro ⟨x,f⟩
    apply Functor.hext
    · intro; rfl
    intro i j g
    exact heq_of_eq (z.val.map_id _).symm
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
    rintro ⟨x,f⟩
    exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

def backBasic (z : Vertex B.{u}) : Δ[1] ⊗ underS (sourceOf z) ⟶ B :=
  SSet.Subcomplex.lift (backward (sourceOf z)) (by
    rintro m _ ⟨w,rfl⟩ a
    rw [← NatTrans.naturality_apply]
    generalize (Δ[1] ⊗ underS (sourceOf z) : SSet).map a w = t
    obtain ⟨r,x⟩ := t
    obtain ⟨i,rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective r
    fin_cases i
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app (back_ends z).1 _) x
      have e : (SSet.stdSimplex.obj₀Equiv.{u+1} (n := 1)).symm (0 : Fin 2) =
          ((atEnd 0 _).app _ x).1 := by apply SSet.stdSimplex.ext; intro; rfl
      apply Eq.mpr (congrArg (fun r => elementary 2 ((backward (sourceOf z)).app _ (r,x))) e)
      apply Eq.mpr (congrArg (elementary 2) h)
      exact z.property (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app (back_ends z).2 _) x
      have e : (SSet.stdSimplex.obj₀Equiv.{u+1} (n := 1)).symm (1 : Fin 2) =
          ((atEnd 1 _).app _ x).1 := by apply SSet.stdSimplex.ext; intro; rfl
      apply Eq.mpr (congrArg (fun r => elementary 2 ((backward (sourceOf z)).app _ (r,x))) e)
      apply Eq.mpr (congrArg (elementary 2) h)
      have k := ((forgetS _ ≫ toBasic 2).app _ x).property (𝟙 _)
      rw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at k
      exact k)

abbrev underElem (z : Vertex B.{u}) := paths (SSet.const z) (toBasic 2)
def compareUnder (z : Vertex B.{u}) : underS (sourceOf z) ⟶ underElem z :=
  makePath (forgetS _) (backBasic z) (by
    constructor
    · rw [SSet.comp_const]
      apply (cancel_mono (Basic 2).ι).mp
      rw [SSet.const_comp]
      exact (back_ends z).1
    · apply (cancel_mono (Basic 2).ι).mp
      exact (back_ends z).2)


variable {z : Vertex B.{u}}
abbrev underFace (w : Δ[d] ⟶ underElem z) : box d ⟶ K 2 :=
  uncurry (w ≫ second _ _) ≫ (Basic 2).ι

lemma underEnds (w : Δ[d] ⟶ underElem z) :
    atEnd 0 _ ≫ underFace w = SSet.const z.val ∧
    atEnd 1 _ ≫ underFace w = (w ≫ first _ _) ≫ (smallObjects 2).ι := by
  unfold underFace
  rw [← Category.assoc,← Category.assoc (atEnd 1 _),(condition w).1,(condition w).2,
    SSet.comp_const,SSet.const_comp]
  exact ⟨rfl,rfl⟩

lemma extract_first (w : Δ[d] ⟶ underElem z) :
    ∃ f : sourceOf z ⟶ firstS (SSet.yonedaEquiv (w ≫ first _ _)),
      (underFace w).app _ (V 0) = ComposableArrows.mk₁ f := by
  apply extract
  · rw [(underEnds w).1]
    exact ComposableArrows.ext₀ rfl
  · rw [(underEnds w).2]
    let a := w ≫ first _ _
    change ((a ≫ (smallObjects 2).ι).app _ _) = _
    have e := SSet.yonedaEquiv.symm_apply_apply a
    rw [← e]
    simp only [NatTrans.comp_app,types_comp_apply,SSet.yonedaEquiv_symm_app]
    exact ComposableArrows.ext₀ rfl


lemma under_vertical (x : S.{u} _⦋d⦌) (f : sourceOf z ⟶ firstS x) :
    (underFace (SSet.yonedaEquiv.symm (mark x f) ≫ compareUnder z)).app _ (V 0) =
      ComposableArrows.mk₁ f := by
  unfold underFace
  rw [Category.assoc,uncurry_natural_left,show uncurry (compareUnder z ≫ second _ _) =
    backBasic z from uncurry_curry _]
  change (backward (sourceOf z)).app _ (I,(SSet.yonedaEquiv.symm (mark x f)).app _ (E _ _ _)) = _
  rw [SSet.yonedaEquiv_symm_app]
  refine (ComposableArrows.mk₁_hom (C := Listing two.{u+1}) _).symm.trans ?_
  let e := (seqS x).map (𝟙 0)
  change ComposableArrows.mk₁ (𝟙 (sourceOf z) ≫ (f ≫ e) ≫ e) = _
  rw [show e = 𝟙 _ from (seqS x).map_id _,Category.id_comp,Category.comp_id,Category.comp_id]


lemma under_surj (m) : Function.Surjective ((compareUnder z).app m) := by
  obtain ⟨⟨d⟩⟩ := m
  intro y
  let w : Δ[d] ⟶ underElem z := SSet.yonedaEquiv.symm y
  obtain ⟨f,hf⟩ := extract_first w
  let x := SSet.yonedaEquiv (w ≫ first _ _)
  let r := SSet.yonedaEquiv.symm (mark x f)
  have a : (r ≫ compareUnder z) ≫ first _ _ = w ≫ first _ _ := by
    apply SSet.yonedaEquiv.injective
    rw [Category.assoc,SSet.yonedaEquiv_comp]
    unfold r
    rw [Equiv.apply_symm_apply]
    rfl
  have e : r ≫ compareUnder z = w := by
    refine over_ext a (uncurry_injective ((cancel_mono (Basic 2).ι).mp ?_))
    change underFace _ = underFace _
    refine by_first ?_ (underEnds _).1 (underEnds _).1 ?_
    · rw [(underEnds _).2,(underEnds w).2,a]
    · exact (under_vertical x f).trans hf.symm
  refine ⟨mark x f,?_⟩
  have b := congrArg SSet.yonedaEquiv e
  unfold r w at b
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at b
  exact b

lemma under_inj (m) : Function.Injective ((compareUnder z).app m) := by
  obtain ⟨⟨d⟩⟩ := m
  rintro ⟨x,f⟩ ⟨y,g⟩ h
  obtain rfl : x = y := congrArg (fun a => a.val.1) h
  have e : SSet.yonedaEquiv.symm (mark x f) ≫ compareUnder z =
      SSet.yonedaEquiv.symm (mark x g) ≫ compareUnder z := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact h
  have k := congrArg (fun p => (underFace p).app _ (V 0)) e
  rw [under_vertical,under_vertical] at k
  have aux {a b : ComposableArrows (Listing two.{u+1}) 1} (p : a = b) : HEq a.hom b.hom := by subst b; rfl
  exact congrArg (mark x) (show f = g from eq_of_heq (aux k))

instance compareUnder_iso (z : Vertex B.{u}) : IsIso (compareUnder z) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro m
  exact (isIso_iff_bijective _).mpr ⟨under_inj m,under_surj m⟩

end GeoVolumeTwo.Mot.Based.Blocks.Binary.Prism

namespace GeoVolumeTwo.Mot.Based.Blocks.Binary.Reindex
open GeoVolumeTwo.MotMappingCore MappingCore GeoVolumeTwo.MotYonedaFree
set_option backward.isDefEq.respectTransparency false
open MonoidalClosed
variable {A C D J L : SSet.{u}}

def postPaths {f g : A ⟶ C} {h k : A ⟶ D} (p : C ⟶ D)
    (a : f ≫ p = h) (b : g ≫ p = k) : paths f g ⟶ paths h k :=
  makePath (first _ _) (uncurry (second _ _) ≫ p) (by
    have e := condition (𝟙 (paths f g))
    simp only [Category.id_comp] at e
    rw [← Category.assoc,← Category.assoc (atEnd 1 _),e.1,e.2,Category.assoc,
      Category.assoc,a,b]
    exact ⟨rfl,rfl⟩)

lemma postLeg {f g : A ⟶ C} {h k : A ⟶ D} (p : C ⟶ D)
    (a : f ≫ p = h) (b : g ≫ p = k) :
    postPaths p a b ≫ second _ _ = second _ _ ≫ (ihom Δ[1]).map p := by
  apply uncurry_injective
  rw [uncurry_natural_right]
  exact uncurry_curry _

lemma postCancel {f g : A ⟶ C} {h k : A ⟶ D} {p : C ⟶ D} {q : D ⟶ C}
    {a : f ≫ p = h} {b : g ≫ p = k} {c : h ≫ q = f} {d : k ≫ q = g}
    (e : p ≫ q = 𝟙 _) : postPaths p a b ≫ postPaths q c d = 𝟙 _ := by
  apply over_ext
  · rfl
  rw [Category.assoc,postLeg,← Category.assoc,postLeg,Category.assoc,
    ← CategoryTheory.Functor.map_comp,e,CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]

def pathsIso {f g : A ⟶ C} {h k : A ⟶ D} (p : C ≅ D)
    (a : f ≫ p.hom = h) (b : g ≫ p.hom = k) : paths f g ≅ paths h k :=
  ⟨postPaths p.hom a b, postPaths p.inv (by rw [← a]; simp)
    (by rw [← b]; simp),postCancel p.hom_inv_id,postCancel p.inv_hom_id⟩

lemma moveContract (p : C ≅ D) {x y : Vertex C} (h : Contractible (mappingSpace x y)) :
    Contractible (mappingSpace (p.hom.app _ x) (p.hom.app _ y)) := by
  let e : mappingSpace x y ≅ mappingSpace (p.hom.app _ x) (p.hom.app _ y) :=
    pathsIso p (SSet.const_comp _ _) (SSet.const_comp _ _)
  intro n a
  obtain ⟨b,hb⟩ := h n (a ≫ e.inv)
  exact ⟨b ≫ e.hom,by rw [← Category.assoc,hb]; simp⟩

def restrictIso (e : L ≅ J) (C : SSet.{u}) : Mapping J C ≅ Mapping L C :=
  ⟨(pre e.hom).app C,(pre e.inv).app C,
    by rw [← NatTrans.comp_app,← pre_map,e.inv_hom_id,pre_id]; rfl,
    by rw [← NatTrans.comp_app,← pre_map,e.hom_inv_id,pre_id]; rfl⟩

lemma restrictFixed (e : L ≅ J) (f : J ⟶ C) :
    fixedDiagram f ≫ (restrictIso e C).hom = fixedDiagram (e.hom ≫ f) := by
  change fixedDiagram f ≫ (pre e.hom).app C = _
  rw [fixedDiagram,fixedDiagram,Category.assoc,name,name,curry_pre_app]
  rfl

lemma restrictDiag (e : L ≅ J) (C : SSet.{u}) :
    diagonal J C ≫ (restrictIso e C).hom = diagonal L C := by
  change diagonal J C ≫ (pre e.hom).app C = _
  rw [diagonal,diagonal,curry_pre_app]
  rfl

def line {a b : A ⟶ Mapping J C} (c : Vertex (paths a b)) : J ⟶ Mapping Δ[1] C :=
  curry ((β_ _ _).hom ≫ uncurry (Transport.unname c.val.2))

lemma line_pre (e : L ≅ J) {a b : A ⟶ Mapping J C} {a' b' : A ⟶ Mapping L C}
    (s : a ≫ (restrictIso e C).hom = a') (t : b ≫ (restrictIso e C).hom = b')
    (c : Vertex (paths a b)) :
    line ((pathsIso (restrictIso e C) s t).hom.app _ c) = e.hom ≫ line c := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (postLeg _ s t) _) c
  change ((pathsIso (restrictIso e C) s t).hom.app _ c).val.2 =
    ((ihom Δ[1]).map ((pre e.hom).app C)).app _ c.val.2 at h
  unfold line Transport.unname
  rw [h,← SSet.const_comp,uncurry_natural_right,← Category.assoc,uncurry_pre_app]
  apply uncurry_injective
  rw [uncurry_curry,uncurry_natural_left e.hom,uncurry_curry,← Category.assoc,← Category.assoc]
  rfl


lemma colimit (e : L ≅ J) (f : J ⟶ C) (c : Vertex (cocones f)) (hc : IsColimit _ c) :
    ∃ d : Vertex (cocones (e.hom ≫ f)), apex _ d = apex _ c ∧
      legs _ d = e.hom ≫ legs _ c ∧ IsColimit _ d := by
  let p := pathsIso (restrictIso e C) (restrictFixed e f) (restrictDiag e C)
  refine ⟨p.hom.app _ c,rfl,line_pre _ _ _ _,?_⟩
  intro y
  have h := moveContract p (hc (p.inv.app _ y))
  change Contractible (mappingSpace (p.hom.app _ c) ((p.inv ≫ p.hom).app _ y)) at h
  rw [p.inv_hom_id] at h
  exact h

lemma limit (e : L ≅ J) (f : J ⟶ C) (c : Vertex (cones f)) (hc : IsLimit _ c) :
    ∃ d : Vertex (cones (e.hom ≫ f)), d.val.1 = c.val.1 ∧
      coneLegs _ d = e.hom ≫ coneLegs _ c ∧ IsLimit _ d := by
  let p := pathsIso (restrictIso e C) (restrictDiag e C) (restrictFixed e f)
  refine ⟨p.hom.app _ c,rfl,line_pre _ _ _ _,?_⟩
  intro y
  have h := moveContract p (hc (p.inv.app _ y))
  change Contractible (mappingSpace ((p.inv ≫ p.hom).app _ y) (p.hom.app _ c)) at h
  rw [p.inv_hom_id] at h
  exact h


open Prism
variable {D' : SSet.{u+1}}
lemma over_colimit (p : K 2 ⟶ D') (hp : Calculated 2 p) (T : Listing two.{u+1}) :
    ∃ c : Vertex (cocones ((forgetB T ≫ (Basic 2).ι) ≫ p)),
      apex _ c = p.app (op ⦋0⦌) (nerveEquiv.symm T) ∧
      legs _ c = curry (prism T ≫ p) ∧ IsColimit _ c := by
  obtain ⟨a,h,k,l⟩ := hp.1 (nerveEquiv.symm T)
  obtain ⟨c,b,r,s⟩ := colimit (asIso (compare T)) _ a l
  refine ⟨c,b.trans h,r.trans ?_,s⟩
  rw [k,← Category.assoc]
  apply uncurry_injective
  rw [uncurry_natural_right,uncurry_curry]
  exact congrArg (· ≫ p) (compare_arrows T)

lemma under_limit (p : K 2 ⟶ D') (hp : Calculated 2 p) (z : Vertex B.{u}) :
    ∃ c : Vertex (cones ((forgetS (sourceOf z) ≫ (smallObjects 2).ι) ≫ p)),
      c.val.1 = p.app _ z.val ∧
      coneLegs _ c = curry (backward (sourceOf z) ≫ p) ∧ IsLimit _ c := by
  obtain ⟨a,h,k,l⟩ := hp.2 z
  obtain ⟨c,b,r,s⟩ := limit (asIso (compareUnder z)) _ a l
  refine ⟨c,b.trans h,r.trans ?_,s⟩
  rw [k,← Category.assoc]
  apply uncurry_injective
  rw [uncurry_natural_right,uncurry_curry]
  exact congrArg (· ≫ ((Basic 2).ι ≫ p)) (show uncurry (compareUnder z ≫ second _ _) =
    backBasic z from uncurry_curry _)



variable {W X Y Z : SSet.{u}} {i : W ⟶ X} {j : W ⟶ Y} {r : X ⟶ Z} {s : Y ⟶ Z}

lemma mapping_pullback (P : IsPushout i j r s) (C : SSet.{u}) :
    IsPullback ((pre r).app C) ((pre s).app C) ((pre i).app C) ((pre j).app C) := by
  apply IsPullback.mk'
  · rw [← NatTrans.comp_app,← NatTrans.comp_app,← pre_map,← pre_map,P.w]
  · intro T a b h k
    apply uncurry_injective
    have Q : IsPushout (i ▷ T) (j ▷ T) (r ▷ T) (s ▷ T) := P.map (tensorRight T)
    apply Q.hom_ext
    · rw [← uncurry_pre_app,← uncurry_pre_app,h]
    · rw [← uncurry_pre_app,← uncurry_pre_app,k]
  · intro T a b h
    have Q : IsPushout (i ▷ T) (j ▷ T) (r ▷ T) (s ▷ T) := P.map (tensorRight T)
    obtain ⟨l,hl,kl⟩ := Q.exists_desc (uncurry a) (uncurry b)
      (by rw [← uncurry_pre_app,← uncurry_pre_app,h])
    exact ⟨curry l,by rw [curry_pre_app,hl,curry_uncurry],by rw [curry_pre_app,kl,curry_uncurry]⟩

abbrev hLeg {f g : A ⟶ W} (a : C ⟶ paths f g) := uncurry (a ≫ second _ _)

lemma leg_post {f g : A ⟶ W} {f' g' : A ⟶ X} (a : C ⟶ paths f g)
    (h : f ≫ i = f') (k : g ≫ i = g') :
    hLeg (a ≫ postPaths i h k) = hLeg a ≫ i := by
  unfold hLeg
  rw [Category.assoc,postLeg,← Category.assoc,uncurry_natural_right]

lemma path_ext {f g : A ⟶ W} {a b : C ⟶ paths f g}
    (h : a ≫ first _ _ = b ≫ first _ _) (k : hLeg a = hLeg b) : a = b :=
  over_ext h (uncurry_injective k)


lemma first_post {f g : A ⟶ W} {f' g' : A ⟶ X} (a : C ⟶ paths f g)
    (h : f ≫ i = f') (k : g ≫ i = g') :
    (a ≫ postPaths i h k) ≫ first _ _ = a ≫ first _ _ := rfl

lemma path_pullback (P : IsPullback i j r s)
    {f g : A ⟶ W} {fx gx : A ⟶ X} {fy gy : A ⟶ Y} {fz gz : A ⟶ Z}
    (fi : f ≫ i = fx) (gi : g ≫ i = gx) (fj : f ≫ j = fy) (gj : g ≫ j = gy)
    (fr : fx ≫ r = fz) (gr : gx ≫ r = gz) (fs : fy ≫ s = fz) (gs : gy ≫ s = gz) :
    IsPullback (postPaths i fi gi) (postPaths j fj gj)
      (postPaths r fr gr) (postPaths s fs gs) := by
  apply IsPullback.mk'
  · refine path_ext rfl ?_
    rw [leg_post,leg_post]
    change (hLeg (𝟙 (paths f g) ≫ postPaths i fi gi)) ≫ r =
      (hLeg (𝟙 (paths f g) ≫ postPaths j fj gj)) ≫ s
    rw [leg_post,leg_post,Category.assoc,Category.assoc,P.w]
  · intro T a b h k
    apply path_ext
    · have u := congrArg (· ≫ first _ _) h
      exact u
    · have l := congrArg hLeg h
      have m := congrArg hLeg k
      rw [leg_post,leg_post] at l m
      exact P.hom_ext l m
  · intro T a b h
    have e : a ≫ first _ _ = b ≫ first _ _ := congrArg (· ≫ first _ _) h
    have l := congrArg hLeg h
    rw [leg_post,leg_post] at l
    obtain ⟨u,ua,ub⟩ := P.exists_lift _ _ l
    have c : atEnd 0 T ≫ u = (a ≫ first _ _) ≫ f ∧ atEnd 1 T ≫ u = (a ≫ first _ _) ≫ g := by
      constructor
      · apply P.hom_ext
        · rw [Category.assoc,ua,Category.assoc _ f,fi]; exact (condition a).1
        · rw [Category.assoc,ub,Category.assoc _ f,fj,e]; exact (condition b).1
      · apply P.hom_ext
        · rw [Category.assoc,ua,Category.assoc _ g,gi]; exact (condition a).2
        · rw [Category.assoc,ub,Category.assoc _ g,gj,e]; exact (condition b).2
    let t := makePath (a ≫ first _ _) u c
    have ht : hLeg t = u := uncurry_curry _
    exact ⟨t,path_ext rfl (by rw [leg_post,ht,ua]),path_ext e (by rw [leg_post,ht,ub])⟩


lemma diag_pre (i : W ⟶ X) (C : SSet.{u}) :
    diagonal X C ≫ (pre i).app C = diagonal W C := by
  rw [diagonal,diagonal,curry_pre_app]; rfl

lemma fixed_pre (f : X ⟶ C) (i : W ⟶ X) {g : W ⟶ C} (h : i ≫ f = g) :
    fixedDiagram f ≫ (pre i).app C = fixedDiagram g := by
  subst g
  rw [fixedDiagram,fixedDiagram,Category.assoc,name,name,curry_pre_app]; rfl

def cutCo (f : X ⟶ C) (i : W ⟶ X) {g : W ⟶ C} (h : i ≫ f = g) :
    cocones f ⟶ cocones g :=
  postPaths _ (fixed_pre f i h) (diag_pre i C)

def cutCone (f : X ⟶ C) (i : W ⟶ X) {g : W ⟶ C} (h : i ≫ f = g) :
    cones f ⟶ cones g :=
  postPaths _ (diag_pre i C) (fixed_pre f i h)

lemma cocones_pullback (P : IsPushout i j r s) (f : Z ⟶ C) :
    IsPullback (cutCo f r rfl) (cutCo f s rfl)
      (cutCo (r ≫ f) i rfl) (cutCo (s ≫ f) j (by rw [← Category.assoc,← P.w,Category.assoc])) :=
  path_pullback (mapping_pullback P C) _ _ _ _ _ _ _ _

lemma cones_pullback (P : IsPushout i j r s) (f : Z ⟶ C) :
    IsPullback (cutCone f r rfl) (cutCone f s rfl)
      (cutCone (r ≫ f) i rfl) (cutCone (s ≫ f) j (by rw [← Category.assoc,← P.w,Category.assoc])) :=
  path_pullback (mapping_pullback P C) _ _ _ _ _ _ _ _

end GeoVolumeTwo.Mot.Based.Blocks.Binary.Reindex

namespace GeoVolumeTwo.Mot.Based.Blocks.Binary.Families
open GeoVolumeTwo.MotMappingCore MappingCore GeoVolumeTwo.MotYonedaFree
set_option backward.isDefEq.respectTransparency false
open MonoidalClosed
variable {A C D J : SSet.{u}}
lemma twice (a : A ⟶ Mapping J C) : flipMap (flipMap a) = a := by
  unfold flipMap
  rw [uncurry_curry,← Category.assoc,SymmetricCategory.symmetry,Category.id_comp,curry_uncurry]

lemma unname_named (f : J ⟶ C) : Transport.unname (Named f) = f := by
  rw [Transport.unname,constName,show toUnit (𝟙_ SSet.{u}) = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp,name,uncurry_curry]
  simp

lemma named_unname (x : Vertex (Mapping J C)) : Named (Transport.unname x) = x := by
  unfold Named name Transport.unname
  rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp,curry_uncurry]
  simp

lemma leg_end (a : J ⟶ Mapping Δ[1] C) (i : Fin 2) :
    (evalAt (Mapping J C) 1 i).app _ (Named (flipMap a)) = Named (a ≫ evalAt C 1 i) := by
  have e : SSet.const (X := 𝟙_ SSet) (Named (flipMap a)) ≫ evalAt (Mapping J C) 1 i =
      SSet.const (Named (a ≫ evalAt C 1 i)) := by
    rw [← end_uncurry,← prismEnd,constName,show toUnit (𝟙_ SSet.{u}) = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp,name,uncurry_curry,
      uncurry_natural_left,flipMap,uncurry_curry,← end_uncurry]
    rfl
  rw [SSet.const_comp] at e
  simpa using ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) PUnit.unit

lemma makeLine {f g : A ⟶ Mapping J C} (x : Vertex A) (a : J ⟶ Mapping Δ[1] C)
    (h : f.app _ x = Named (a ≫ evalAt C 1 0))
    (k : g.app _ x = Named (a ≫ evalAt C 1 1)) :
    ∃ c : Vertex (paths f g), c.val.1 = x ∧ Reindex.line c = a := by
  refine ⟨⟨(x,Named (flipMap a)),Prod.ext (h.trans (leg_end a 0).symm)
    (k.trans (leg_end a 1).symm)⟩,rfl,?_⟩
  change flipMap (Transport.unname (Named (flipMap a))) = a
  rw [unname_named,twice]


lemma line_ext {f g : A ⟶ Mapping J C} {a b : Vertex (paths f g)}
    (h : a.val.1 = b.val.1) (k : Reindex.line a = Reindex.line b) : a = b := by
  change flipMap (Transport.unname a.val.2) = flipMap (Transport.unname b.val.2) at k
  have e := congrArg flipMap k
  rw [twice,twice] at e
  exact Subtype.ext (Prod.ext h ((named_unname _).symm.trans ((congrArg Named e).trans (named_unname _))))

lemma line_map {E : SSet.{u}} {f g : E ⟶ Mapping J C} {r s : D ⟶ Mapping J A}
    (p : C ⟶ A) (c : Vertex (paths f g)) (d : Vertex (paths r s))
    (h : d.val.2 = ((ihom Δ[1]).map ((ihom J).map p)).app _ c.val.2) :
    Reindex.line d = Reindex.line c ≫ (ihom Δ[1]).map p := by
  unfold Reindex.line Transport.unname
  rw [h,← SSet.const_comp,uncurry_natural_right,← Category.assoc,uncurry_natural_right,
    ← curry_natural_right,Category.assoc]

lemma leg_map (p : C ⟶ D) (a : A ⟶ Mapping Δ[1] C) (i : Fin 2) :
    (a ≫ (ihom Δ[1]).map p) ≫ evalAt D 1 i = (a ≫ evalAt C 1 i) ≫ p := by
  rw [← end_uncurry,← end_uncurry,uncurry_natural_right,Category.assoc]

lemma buildCol (i : A ⟶ J) (p : J ⟶ C) (x : Vertex J) :
    ∃ c : Vertex (cocones ((Transport.objects i x ≫ i) ≫ p)),
      c.val.1 = p.app _ x ∧ legs _ c = Transport.arrows i x ≫ (ihom Δ[1]).map p := by
  have t := condition (𝟙 (Transport.elements i x))
  simp only [Category.id_comp,end_uncurry,SSet.comp_const] at t
  apply makeLine
  · rw [leg_map,t.1]; rfl
  · rw [leg_map,t.2,SSet.const_comp,diagonalNamed]

lemma buildLim (i : A ⟶ J) (p : J ⟶ C) (x : Vertex J) :
    ∃ c : Vertex (cones ((first (ends (SSet.const x) i)
      (ends (evalAt J 1 0) (evalAt J 1 1)) ≫ i) ≫ p)),
      c.val.1 = p.app _ x ∧ coneLegs _ c = second (ends (SSet.const x) i)
        (ends (evalAt J 1 0) (evalAt J 1 1)) ≫ (ihom Δ[1]).map p := by
  have t := condition (𝟙 (paths (SSet.const x) i))
  simp only [Category.id_comp,end_uncurry,SSet.comp_const] at t
  apply makeLine
  · rw [leg_map,t.1,SSet.const_comp,diagonalNamed]
  · rw [leg_map,t.2]; rfl


lemma eval_flipMap (b : A ⟶ Mapping J C) (x : Vertex A) :
    flipMap b ≫ evaluate C x = Transport.unname (b.app _ x) := by
  unfold Transport.unname evaluate
  rw [← SSet.const_comp,uncurry_natural_left]
  have e := uncurry_natural_left (flipMap b) (𝟙 (Mapping A C))
  rw [Category.comp_id] at e
  have l : flipMap b ≫ (λ_ _).inv ≫ (SSet.const x ▷ Mapping A C) =
      (λ_ _).inv ≫ (SSet.const x ▷ J) ≫ (A ◁ flipMap b) := rfl
  rw [← Category.assoc (λ_ (Mapping A C)).inv,← Category.assoc,l,Category.assoc,Category.assoc,
    ← e,flipMap,uncurry_curry]
  rfl

lemma flipMap_at (b : A ⟶ Mapping J C) (x : Vertex J) :
    (flipMap b).app _ x = Named (b ≫ evaluate C x) := by
  rw [← named_unname ((flipMap b).app _ x),← eval_flipMap,twice]

lemma flipMap_pre (b : A ⟶ Mapping J C) (i : D ⟶ J) :
    flipMap (b ≫ (pre i).app C) = i ≫ flipMap b := by
  apply uncurry_injective
  rw [uncurry_natural_left,flipMap,flipMap,uncurry_curry,uncurry_curry,uncurry_pre_app]
  rfl


lemma globalInputs {A C : SSet.{u+1}} (b : A ⟶ Mapping (K 2) C) (y : Vertex C)
    (h : b ≫ evaluate C (root 2) = SSet.const y)
    (s : A ⟶ Under y) (i : Δ[1] ⟶ K 2)
    (k : b ≫ (pre i).app C = s ≫ sectionMap y) :
    (flipMap b).app _ (root 2) = Named (SSet.const (X := A) y) ∧
    i ≫ flipMap b = flipMap (s ≫ sectionMap y) := by
  rw [flipMap_at,h,← flipMap_pre,k]
  exact ⟨rfl,rfl⟩


lemma evaluatedCol (i : D ⟶ J) (p : J ⟶ Mapping A C) (x : Vertex J)
    (c : Vertex (cocones ((Transport.objects i x ≫ i) ≫ p)))
    (h : c.val.1 = p.app _ x) (k : legs _ c = Transport.arrows i x ≫ (ihom Δ[1]).map p)
    (y : Vertex A) (hp : Transport.PointwiseExtension i (p ≫ evaluate C y))
    (d : Vertex (cocones (((Transport.objects i x ≫ i) ≫ p) ≫ evaluate C y)))
    (a : d.val.1 = (evaluate C y).app _ c.val.1)
    (b : d.val.2 = ((ihom Δ[1]).map ((ihom _).map (evaluate C y))).app _ c.val.2) :
    IsColimit _ d := by
  obtain ⟨e,he,ke,le⟩ := hp x
  have eq : d = e := by
    apply line_ext
    · rw [a,h,he]; rfl
    · rw [line_map _ c d b]
      change legs _ c ≫ _ = legs _ e
      rw [k,ke,Category.assoc,CategoryTheory.Functor.map_comp]
  rw [eq]; exact le

lemma evaluatedLim (i : D ⟶ J) (p : J ⟶ Mapping A C) (x : Vertex J)
    (c : Vertex (cones ((first (ends (SSet.const x) i)
      (ends (evalAt J 1 0) (evalAt J 1 1)) ≫ i) ≫ p)))
    (h : c.val.1 = p.app _ x) (k : coneLegs _ c = second (ends (SSet.const x) i)
      (ends (evalAt J 1 0) (evalAt J 1 1)) ≫ (ihom Δ[1]).map p)
    (y : Vertex A) (hp : RightExtension i (p ≫ evaluate C y))
    (d : Vertex (cones (((first (ends (SSet.const x) i)
      (ends (evalAt J 1 0) (evalAt J 1 1)) ≫ i) ≫ p) ≫ evaluate C y)))
    (a : d.val.1 = (evaluate C y).app _ c.val.1)
    (b : d.val.2 = ((ihom Δ[1]).map ((ihom _).map (evaluate C y))).app _ c.val.2) :
    IsLimit _ d := by
  obtain ⟨e,he,ke,le⟩ := hp x
  have eq : d = e := by
    apply line_ext
    · rw [a,h,he]; rfl
    · rw [line_map _ c d b]
      change coneLegs _ c ≫ _ = coneLegs _ e
      rw [k,ke,Category.assoc,CategoryTheory.Functor.map_comp]
  rw [eq]; exact le


open GeoVolumeTwo.MotMappingPointwise

lemma universal_of_family [C.Quasicategory] (i : Fin 2) (f : J ⟶ Mapping A C)
    (c : Vertex (Family.Cones i f))
    (h : ∀ (k : Vertex A) (d : Vertex (Span i (fixedDiagram (f ≫ evaluate C k)) (diagonal J C))),
      d.val.1 = (evaluate C k).app _ c.val.1 →
      d.val.2 = ((ihom Δ[1]).map ((ihom J).map (evaluate C k))).app _ c.val.2 →
      Universal i d) : Universal i c := by
  obtain ⟨b,hb⟩ := Family.rep c
  have hu (k : Vertex A) : Universal i (Frame.pin (b.app _ k)) := by
    have e : fixedDiagram (f ≫ evaluate C k) =
        SSet.const (X := C) (Frame.proj.app _ (b.app _ k)) := by
      have w := ConcreteCategory.congr_hom (NatTrans.congr_app hb.base _) k
      rw [fixedDiagram,← constName,← Family.turnAt]
      exact congrArg (SSet.const (X := C)) w.symm
    have t := h k
    rw [e] at t
    exact t _ (hb.point k).1 (hb.point k).2
  intro d
  obtain ⟨g,hg⟩ := Family.rep d
  fin_cases i
  · apply Family.transfer hb hg
    intro k l
    exact Frame.localOfUniversal _ _ (hu k)
  · apply Family.transfer hg hb
    intro k l
    exact Frame.localOfUniversal _ _ (hu l)

lemma lift_col [C.Quasicategory] (i : D ⟶ J) (p : J ⟶ Mapping A C)
    (h : ∀ x : Vertex A, Transport.PointwiseExtension i (p ≫ evaluate C x)) :
    Transport.PointwiseExtension i p := by
  intro x
  obtain ⟨c,a,b⟩ := buildCol i p x
  refine ⟨c,a,b,universal_of_family 0 _ c ?_⟩
  exact fun k => evaluatedCol i p x c a b k (h k)

lemma lift_lim [C.Quasicategory] (i : D ⟶ J) (p : J ⟶ Mapping A C)
    (h : ∀ x : Vertex A, RightExtension i (p ≫ evaluate C x)) :
    RightExtension i p := by
  intro x
  obtain ⟨c,a,b⟩ := buildLim i p x
  refine ⟨c,a,b,universal_of_family 1 _ c ?_⟩
  exact fun k => evaluatedLim i p x c a b k (h k)


theorem calculated_family {A C : SSet.{u+1}} [C.Quasicategory] {n : ℕ}
    (b : A ⟶ Mapping (K n) C)
    (h : ∀ x : Vertex A, Calculated n (Transport.unname (b.app _ x))) :
    Calculated n (flipMap b) := by
  constructor
  · apply lift_col
    intro x
    rw [eval_flipMap]
    exact (h x).1
  · apply lift_lim
    intro x
    rw [Category.assoc,eval_flipMap]
    exact (h x).2

end GeoVolumeTwo.Mot.Based.Blocks.Binary.Families

namespace GeoVolumeTwo.Mot.Based.Blocks.Binary.Pointed
open GeoVolumeTwo.MotMappingCore MappingCore GeoVolumeTwo.MotYonedaFree
set_option backward.isDefEq.respectTransparency false

open Prism Families MonoidalClosed

variable {A C : SSet.{u+1}} {y : Vertex C} (b : A ⟶ Mapping (K 2) C)
    (h : b ≫ evaluate C (root 2) = SSet.const y)

lemma forget_family :
    pointedFamily b h ≫ (ihom A).map (forget y) = plus.ι ≫ flipMap b := by
  apply uncurry_injective
  rw [uncurry_natural_right,pointedFamily,uncurry_curry,uncurry_natural_left]
  rfl


lemma section_at (T : Listing two.{u+1}) (t : Supported T) :
    Transport.unname ((pointedFamily b h).app _ (obj T t)) ≫ sectionMap y =
      b ≫ (pre (SSet.yonedaEquiv.symm (nerve.edgeMk (zero (nil two) T)).edge)).app C := by
  rw [← at_obj T t]
  unfold Transport.unname
  rw [← SSet.const_comp,uncurry_natural_left,pointedFamily,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_pre_app,Category.assoc,Category.assoc,uncurry_natural_left,
    uncurry_natural_left]
  change _ ≫ _ ≫ uncurry (curry (sectionFamily b)) = _
  rw [uncurry_curry,sectionFamily,flipMap,uncurry_curry]
  rfl

lemma sections_ext {f g : A ⟶ Under y} (e : f ≫ sectionMap y = g ≫ sectionMap y) :
    f = g := by
  apply over_ext _ e
  have l := (condition f).2
  have r := (condition g).2
  rw [Category.comp_id] at l r
  exact l.symm.trans ((congrArg (fun q => atEnd 1 A ≫ uncurry q) e).trans r)

lemma single_at (a : two.{u+1} ⟶ (⟨1⟩ : PointedArity.{u+2})) (t : Supported (single a))
    (s : A ⟶ Under y) (e : b ≫ (pre (base a)).app C = s ≫ sectionMap y) :
    (pointedFamily b h).app _ (obj (single a) t) = Named s := by
  have k := sections_ext ((section_at b h (single a) t).trans e)
  exact (named_unname _).symm.trans (congrArg Named k)


open SSet.HomotopyCategory
variable {T U V' : Listing two.{u+1}}
variable {D : SSet.{u+1}} (q : domain ⟶ D)

lemma arrow_id (a : Supported T) : arrow q a a (𝟙 T) = 𝟙 _ := by
  have e : edge a a (𝟙 T) = SSet.Edge.id _ :=
    SSet.Edge.ext (Subtype.ext (congrArg SSet.Edge.edge (nerve.edgeMk_id T)))
  unfold arrow
  rw [e]
  simp
  exact homMk_id _

lemma arrow_comp (a : Supported T) (b : Supported U) (c : Supported V')
    (f : T ⟶ U) (g : U ⟶ V') :
    arrow q a b f ≫ arrow q b c g = arrow q a c (f ≫ g) := by
  let e : SSet.Edge.CompStruct (edge a b f) (edge b c g) (edge a c (f ≫ g)) :=
    SSet.Edge.CompStruct.mk ⟨ComposableArrows.mk₂ f g,by
      intro i
      change Supported ((ComposableArrows.mk₂ f g).obj (i.unop.toOrderHom 0))
      generalize i.unop.toOrderHom 0 = j
      fin_cases j
      · exact a
      · exact b
      · exact c⟩
      (Subtype.ext (nerve.δ₂_mk₂_eq f g))
      (Subtype.ext (nerve.δ₀_mk₂_eq f g))
      (Subtype.ext (nerve.δ₁_mk₂_eq f g))
  exact homMk_comp_homMk (e.map q)

lemma diagonal_entry (i : Fin 2) :
    inclusion q i ≫ projection q i = 𝟙 _ := by
  unfold inclusion projection
  rw [arrow_comp,axis_project,arrow_id]

lemma cross_entry (i j : Fin 2) (e : i ≠ j) :
    inclusion q i ≫ projection q j = toZero q i ≫ fromZero q j := by
  unfold inclusion projection toZero fromZero
  rw [arrow_comp,arrow_comp,axis_zero i j e,comp_zero]

lemma input_eq (i : Fin 2) (s : A ⟶ Under y)
    (e : b ≫ (pre (input i)).app C = s ≫ sectionMap y) :
    inputValue (pointedFamily b h) i = Named s :=
  single_at b h _ _ s e

lemma total_eq (s : A ⟶ Under y)
    (e : b ≫ (pre (base (n := two.{u+1}) (fun _ => some 0))).app C = s ≫ sectionMap y) :
    totalValue (pointedFamily b h) = Named s :=
  single_at b h _ _ s e


lemma nil_edge :
    SSet.yonedaEquiv.symm (nerve.edgeMk (zero (nil two.{u+1}) (nil two))).edge =
      SSet.const (root 2) := by
  apply SSet.yonedaEquiv.injective
  refine (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans ?_
  rw [← to_nil (𝟙 (nil two)),nerve.edgeMk_id]
  exact ComposableArrows.ext₁ rfl rfl (by rfl)

lemma zero_eq : zeroValue (pointedFamily b h) = Named (SSet.const (unitPoint y)) := by
  suffices e : Transport.unname (zeroValue (pointedFamily b h)) = SSet.const (unitPoint y) by
    exact (named_unname _).symm.trans (congrArg Named e)
  apply sections_ext
  rw [section_at, nil_edge,SSet.const_comp]
  change b ≫ (pre (SSet.const (root 2))).app C = SSet.const ((diagonal Δ[1] C).app _ y)
  rw [← SSet.const_comp,← h]
  apply uncurry_injective
  rw [uncurry_pre_app,diagonal,uncurry_natural_left,uncurry_curry]
  have k := uncurry_natural_left b (𝟙 (Mapping (K 2) C))
  rw [Category.comp_id] at k
  rw [k]
  rfl



open Motivic

theorem quotientDiagram (hp : HasProduct q) (w : WedgePushout q) :
    QuotientDiagram (inputValue q 0) (inputValue q 1) (zeroValue q) (totalValue q) := by
  refine ⟨w.w,productValue q,w.includeInput 0,w.includeInput 1,projection q 0,projection q 1,
    w.universal,hp,w.a,w.b,w.span,w.cone,?_,?_,⟨fromZero q 0,fromZero q 1,?_,?_⟩,
    w.left,w.right,w.colimit,w.totalIso⟩
  · rw [← Category.assoc,w.toProduct,diagonal_entry]
  · rw [← Category.assoc,w.toProduct,diagonal_entry]
  · rw [← Category.assoc,← Category.assoc,w.toProduct,w.toPoint,cross_entry _ _ _ (by decide)]
  · rw [← Category.assoc,← Category.assoc,w.toProduct,w.toPoint,cross_entry _ _ _ (by decide)]

theorem smash_of_pushout {C : SSet.{u+1}} {y : Vertex C}
    (b : Under y ⊗ Under y ⟶ Mapping (K 2) C)
    (h : b ≫ evaluate C (root 2) = SSet.const y)
    (s : Under y ⊗ Under y ⟶ Under y)
    (l : b ≫ (pre (input 0)).app C = fst _ _ ≫ sectionMap y)
    (r : b ≫ (pre (input 1)).app C = snd _ _ ≫ sectionMap y)
    (e : b ≫ (pre (base (n := two.{u+1}) (fun _ => some 0))).app C = s ≫ sectionMap y)
    (hi : Initial (unitPoint y)) (ht : Terminal (unitPoint y))
    (hp : HasProduct (pointedFamily b h)) (w : WedgePushout (pointedFamily b h)) :
    Smash s := by
  have k := quotientDiagram _ hp w
  rw [input_eq b h 0 _ l,input_eq b h 1 _ r,zero_eq,total_eq b h _ e] at k
  exact ⟨unitPoint y,hi,ht,k⟩

end GeoVolumeTwo.Mot.Based.Blocks.Binary.Pointed

namespace GeoVolumeTwo.Mot.Based.Blocks.Binary.Pointed
open GeoVolumeTwo.MotMappingCore MappingCore GeoVolumeTwo.MotYonedaFree
set_option backward.isDefEq.respectTransparency false

open Prism Families MonoidalClosed GeoVolumeTwo.MotMappingPointwise
variable {A C D : SSet.{u+1}} {y : Vertex C} (b : A ⟶ Mapping (K 2) C)
  (h : b ≫ evaluate C (root 2) = SSet.const y)
  {T : Listing two.{u+1}}

lemma overEnds (T : Listing two.{u+1}) :
    atEnd 0 _ ≫ prism T = forgetB T ≫ (Basic 2).ι ∧
    atEnd 1 _ ≫ prism T = SSet.const (nerveEquiv.symm T) := by
  have e := condition (compare T)
  rw [compare_arrows,compare_objects,SSet.comp_const] at e
  exact e

def overPrism (a : Supported T) : Δ[1] ⊗ overB T ⟶ domain :=
  SSet.Subcomplex.lift (prism T) (by
    rintro m _ ⟨⟨t,x,f⟩,rfl⟩ i
    let j := i.unop.toOrderHom 0
    change Supported (pick ((seqB x).obj j) T (SSet.stdSimplex.asOrderHom t j))
    unfold pick
    split
    · exact elementary_supported _ (x.property i)
    · exact a)

lemma overPrism_ends (a : Supported T) :
    atEnd 0 _ ≫ overPrism a = forgetB T ≫ basicIn ∧
    atEnd 1 _ ≫ overPrism a = SSet.const (obj T a) := by
  constructor <;> apply (cancel_mono plus.ι).mp
  · exact (overEnds T).1
  · rw [SSet.const_comp]; exact (overEnds T).2

abbrev basicObj (z : Vertex B.{u}) : Vertex domain.{u} := basicIn.app _ z

lemma underPrism_ends (z : Vertex B.{u}) :
    atEnd 0 _ ≫ backBasic z ≫ basicIn = SSet.const (basicObj z) ∧
    atEnd 1 _ ≫ backBasic z ≫ basicIn = forgetS _ ≫ toBasic 2 ≫ basicIn := by
  constructor <;> apply (cancel_mono plus.ι).mp
  · rw [SSet.const_comp]; exact (back_ends z).1
  · exact (back_ends z).2

variable (q : domain ⟶ D)
lemma overCocone (a : Supported T) :
    ∃ c : Vertex (cocones ((forgetB T ≫ basicIn) ≫ q)),
      c.val.1 = value q a ∧ legs _ c = curry (overPrism a ≫ q) := by
  apply makeLine
  · rw [← end_uncurry,uncurry_curry,← Category.assoc,(overPrism_ends a).1]; rfl
  · rw [← end_uncurry,uncurry_curry,← Category.assoc,(overPrism_ends a).2,SSet.const_comp,
      diagonalNamed]

lemma underCone (z : Vertex B.{u}) :
    ∃ c : Vertex (cones ((forgetS (sourceOf z) ≫ toBasic 2 ≫ basicIn) ≫ q)),
      c.val.1 = q.app _ (basicObj z) ∧ coneLegs _ c = curry ((backBasic z ≫ basicIn) ≫ q) := by
  apply makeLine
  · rw [← end_uncurry,uncurry_curry,← Category.assoc,(underPrism_ends z).1,SSet.const_comp,
      diagonalNamed]
  · rw [← end_uncurry,uncurry_curry,← Category.assoc (atEnd 1 _),(underPrism_ends z).2]; rfl

lemma overUniversal (p : K 2 ⟶ C) (hp : Calculated 2 p)
    (f : overB T ⟶ C) (hf : f = (forgetB T ≫ (Basic 2).ι) ≫ p)
    (c : Vertex (cocones f)) (hc : c.val.1 = p.app (op ⦋0⦌) (nerveEquiv.symm T))
    (lc : legs _ c = curry (prism T ≫ p)) : IsColimit _ c := by
  subst f
  obtain ⟨d,hd,ld,ud⟩ := Reindex.over_colimit p hp T
  exact (show c = d from line_ext (hc.trans hd.symm) (lc.trans ld.symm)).symm ▸ ud

lemma underUniversal (z : Vertex B.{u}) (p : K 2 ⟶ C) (hp : Calculated 2 p)
    (f : underS (sourceOf z) ⟶ C) (hf : f = (forgetS _ ≫ (smallObjects 2).ι) ≫ p)
    (c : Vertex (cones f)) (hc : c.val.1 = p.app _ z.val)
    (lc : coneLegs _ c = curry (backward (sourceOf z) ≫ p)) : IsLimit _ c := by
  subst f
  obtain ⟨d,hd,ld,ud⟩ := Reindex.under_limit p hp z
  exact (show c = d from line_ext (hc.trans hd.symm) (lc.trans ld.symm)).symm ▸ ud

lemma overPreserved (a : Supported T) (p : K 2 ⟶ C) (hp : Calculated 2 p)
    (F : D ⟶ C) (hq : q ≫ F = plus.ι ≫ p) :
    ∃ c : Vertex (cocones ((forgetB T ≫ basicIn) ≫ q)),
      c.val.1 = value q a ∧ legs _ c = curry (overPrism a ≫ q) ∧
      IsColimit _ ((mapCocone _ F).app _ c) := by
  obtain ⟨c,x,l⟩ := overCocone q a
  refine ⟨c,x,l,overUniversal (T := T) p hp _ ?_ _ ?_ ?_⟩
  · rw [Category.assoc _ q,hq]; rfl
  · change F.app _ c.val.1 = _
    rw [x]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hq _) (obj T a)
  · change Reindex.line _ = _
    rw [line_map F c _ rfl]
    change legs _ c ≫ _ = _
    rw [l,← curry_natural_right,Category.assoc,hq]; rfl


lemma underPreserved (z : Vertex B.{u}) (p : K 2 ⟶ C) (hp : Calculated 2 p)
    (F : D ⟶ C) (hq : q ≫ F = plus.ι ≫ p) :
    ∃ c : Vertex (cones ((forgetS (sourceOf z) ≫ toBasic 2 ≫ basicIn) ≫ q)),
      c.val.1 = q.app _ (basicObj z) ∧ coneLegs _ c = curry ((backBasic z ≫ basicIn) ≫ q) ∧
      IsLimit _ ((mapCone _ F).app _ c) := by
  obtain ⟨c,x,l⟩ := underCone q z
  refine ⟨c,x,l,underUniversal z p hp _ ?_ _ ?_ ?_⟩
  · rw [Category.assoc _ q,hq]; rfl
  · change F.app _ c.val.1 = _
    rw [x]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hq _) (basicObj z)
  · change Reindex.line _ = _
    rw [line_map F c _ rfl]
    change coneLegs _ c ≫ _ = _
    rw [l,← curry_natural_right,Category.assoc _ q,hq]; rfl

def prodVertex : Vertex B.{u} :=
  ⟨nerveEquiv.symm prod,fun _ => .inr (.inr rfl)⟩

lemma familyDiagram [C.Quasicategory]
    (hc : ∀ x : Vertex A, Calculated 2 (Transport.unname (b.app _ x))) :
    let q := pointedFamily b h
    let F := (ihom A).map (forget y)
    (∃ c : Vertex (cones ((forgetS prod ≫ toBasic 2 ≫ basicIn) ≫ q)),
      c.val.1 = productValue q ∧ coneLegs _ c = curry ((backBasic prodVertex ≫ basicIn) ≫ q) ∧
      IsLimit _ ((mapCone _ F).app _ c)) ∧
    (∃ c : Vertex (cocones ((forgetB total ≫ basicIn) ≫ q)),
      c.val.1 = totalValue q ∧ legs _ c = curry (overPrism supported_total ≫ q) ∧
      IsColimit _ ((mapCocone _ F).app _ c)) := by
  have e := calculated_family b hc
  exact ⟨underPreserved _ prodVertex _ e _ (forget_family b h),
    overPreserved _ supported_total _ e _ (forget_family b h)⟩



lemma leg_at_vertex {J : SSet.{u+1}} (x : Vertex J) (p : Δ[1] ⊗ J ⟶ D) :
    SSet.yonedaEquiv (Transport.unname ((curry p).app _ x)) =
      p.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),J.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) := by
  rw [Transport.unname,← SSet.const_comp,uncurry_natural_left,uncurry_curry]
  rfl

def atomSmall (i : Fin 2) : Vertex S.{u} :=
  ⟨nerveEquiv.symm (atom i),by
    intro f
    refine ⟨some i,SSet.stdSimplex.obj₀Equiv.symm 1,?_⟩
    exact ComposableArrows.ext₀ rfl⟩

def projectionVertex (i : Fin 2) : Vertex (underS prod.{u+1}) :=
  mark (atomSmall i) (project i)

def collapseVertex : Vertex (overB total.{u+1}) := tag prodVertex collapse

lemma projection_leg (i : Fin 2) :
    SSet.yonedaEquiv (Transport.unname ((curry ((backBasic prodVertex ≫ basicIn) ≫ q)).app _
      (projectionVertex i))) = ((edge prod_ok (atom_ok i) (project i)).map q).edge := by
  rw [leg_at_vertex]
  apply congrArg (q.app (op ⦋1⦌) ·)
  apply Subtype.ext
  refine ComposableArrows.ext₁ rfl rfl ?_
  rfl

lemma collapse_leg :
    SSet.yonedaEquiv (Transport.unname ((curry (overPrism supported_total ≫ q)).app _
      collapseVertex)) = ((edge prod_ok supported_total collapse).map q).edge := by
  rw [leg_at_vertex]
  apply congrArg (q.app (op ⦋1⦌) ·)
  apply Subtype.ext
  refine ComposableArrows.ext₁ rfl rfl ?_
  rfl


end GeoVolumeTwo.Mot.Based.Blocks.Binary.Pointed

namespace GeoVolumeTwo.Mot.Based.Blocks.Binary.Size
variable {n : ℕ}

instance listing_small (n : PointedArity.{u+2}) : Small.{u} (Listing n) := by
  let f : Listing n → Σ k : ℕ, Fin n.size → Option (Fin k) := fun X => ⟨X.count,X.route⟩
  refine small_of_injective (f := f) ?_
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases h
  rfl

instance chain_small (n : PointedArity.{u+2}) (d : ℕ) :
    Small.{u} (ComposableArrows (Listing n) d) := by
  let f : ComposableArrows (Listing n) d →
      Σ g : Fin (d+1) → Listing n, ∀ i j, (i ⟶ j) → (g i ⟶ g j) :=
    fun X => ⟨X.obj,fun _ _ a => X.map a⟩
  apply small_of_injective (f := f)
  intro X Y h
  obtain ⟨a,b⟩ := Sigma.mk.inj h
  apply Functor.hext
  · exact congrFun a
  intro i j l
  cases X; cases Y; cases a
  exact heq_of_eq (congrFun (congrFun (congrFun (eq_of_heq b) i) j) l)

lemma small_N (X : SSet.{u+1}) (h : ∀ m, Small.{u} (X.obj m)) : Small.{u} X.N := by
  let f : X.N → Σ n : ℕ, X _⦋n⦌ := fun x => ⟨x.dim,x.simplex⟩
  apply small_of_injective (f := f)
  intro a b e
  cases a; cases b; rename_i x hx y hy; cases hx; cases hy; cases e; rfl

instance basic_level (m : SimplexCategoryᵒᵖ) : Small.{u} (B.{u}.obj m) :=
  small_of_injective (f := seqB) Subtype.val_injective
instance small_level (m : SimplexCategoryᵒᵖ) : Small.{u} (S.{u}.obj m) :=
  small_of_injective (f := seqS) Subtype.val_injective
instance over_small (T : Listing two.{u+1}) : Small.{u} (overB T).N := by
  apply small_N; intro m
  change Small.{u} (Σ x : B.obj m, lastB x ⟶ T)
  infer_instance
instance under_small (T : Listing two.{u+1}) : Small.{u} (underS T).N := by
  apply small_N; intro m
  change Small.{u} (Σ x : S.obj m, T ⟶ firstS x)
  infer_instance


instance rim_small : Small.{u} (rim.{u} : SSet).N := by
  apply small_N; intro m
  have : Small.{u} (P.{u}.obj m) := by
    change Small.{u} (Σ x : B.obj m, lastB x ⟶ prod)
    infer_instance
  exact small_of_injective (f := fun x : (rim.{u} : SSet).obj m => x.val) Subtype.val_injective

instance basic_small : Small.{u} B.{u}.N := small_N _ basic_level
instance small_small : Small.{u} S.{u}.N := small_N _ small_level
end GeoVolumeTwo.Mot.Based.Blocks.Binary.Size






namespace GeoVolumeTwo.Mot.Based.Blocks.Binary.Pointed
open GeoVolumeTwo.MotMappingCore MappingCore GeoVolumeTwo.MotYonedaFree
set_option backward.isDefEq.respectTransparency false

open MonoidalClosed GeoVolumeTwo.MotMappingPointwise Families
variable {A C D J : SSet.{u+1}} {y : Vertex C}

lemma composeCone (f : J ⟶ A) (p : A ⟶ C) (q : C ⟶ D) :
    mapCone f p ≫ mapCone (f ≫ p) q = mapCone f (p ≫ q) := by
  apply over_ext
  · rfl
  change (second _ _ ≫ (ihom Δ[1]).map ((ihom J).map p)) ≫
    (ihom Δ[1]).map ((ihom J).map q) =
    second _ _ ≫ (ihom Δ[1]).map ((ihom J).map (p ≫ q))
  rw [Category.assoc,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]

lemma eval_natural (p : C ⟶ D) (x : Vertex A) :
    (ihom A).map p ≫ evaluate D x = evaluate C x ≫ p := by
  have e := uncurry_natural_right (𝟙 (Mapping A C)) p
  rw [Category.id_comp] at e
  have k := uncurry_natural_left ((ihom A).map p) (𝟙 (Mapping A D))
  rw [Category.comp_id] at k
  rw [k] at e
  exact congrArg (fun t => ((λ_ _).inv ≫ (SSet.const x ▷ Mapping A C)) ≫ t) e

lemma reflectFamily [C.Quasicategory] (p : C ⟶ D)
    (h : ∀ (d : J ⟶ C) (a : Vertex (cones d)), IsLimit _ ((mapCone d p).app _ a) → IsLimit _ a)
    (f : J ⟶ Mapping A C) (c : Vertex (cones f))
    (hpoint : ∀ x : Vertex A, IsLimit _ ((mapCone (f ≫ evaluate C x) p).app _
      ((mapCone f (evaluate C x)).app _ c))) : IsLimit _ c := by
  refine universal_of_family 1 f c ?_
  intro k d l r
  have e : d = (mapCone f (evaluate C k)).app _ c := Subtype.ext (Prod.ext l r)
  rw [e]
  exact h _ _ (hpoint k)


lemma coneUnique {f : J ⟶ C} {c d : Vertex (cones f)}
    (h : c.val.1 = d.val.1) (k : coneLegs _ c = coneLegs _ d) : c = d :=
  line_ext h k

lemma pointedProductCone [C.Quasicategory] (b : A ⟶ Mapping (K 2) C)
    (h : b ≫ evaluate C (root 2) = SSet.const y)
    (hc : ∀ x : Vertex A, Calculated 2 (Transport.unname (b.app _ x)))
    (reflects : ∀ (d : underS prod ⟶ Under y) (a : Vertex (cones d)),
      IsLimit _ ((mapCone d (forget y)).app _ a) → IsLimit _ a) :
    let q := pointedFamily b h
    ∃ c : Vertex (cones ((Prism.forgetS prod ≫ toBasic 2 ≫ basicIn) ≫ q)),
      c.val.1 = productValue q ∧ coneLegs _ c = curry ((Prism.backBasic prodVertex ≫ basicIn) ≫ q) ∧
      IsLimit _ c := by
  let q := pointedFamily b h
  let f := (Prism.forgetS prod ≫ toBasic 2 ≫ basicIn) ≫ q
  have : (Under y).Quasicategory := Pointwise.pathsQuasi _ _
  obtain ⟨c,hx,hl⟩ := underCone q prodVertex
  refine ⟨c,hx,hl,reflectFamily (forget y) reflects f c ?_⟩
  intro x
  have w : q ≫ evaluate (Under y) x ≫ forget y =
      plus.ι ≫ Transport.unname (b.app _ x) := by
    unfold q
    rw [← eval_natural,← Category.assoc,forget_family,Category.assoc,eval_flipMap]
  obtain ⟨d,dx,dl,du⟩ := underPreserved q prodVertex _ (hc x) _ w
  have ed : d = c := coneUnique (dx.trans hx.symm) (dl.trans hl.symm)
  subst d
  have e := composeCone f (evaluate (Under y) x) (forget y)
  change IsLimit _ (((mapCone f (evaluate (Under y) x)) ≫ mapCone _ (forget y)).app _ c)
  rw [e]
  exact du



end GeoVolumeTwo.Mot.Based.Blocks.Binary.Pointed

namespace GeoVolumeTwo.Mot.Based.Blocks.Binary.Pieces
open MonoidalClosed
open GeoVolumeTwo.MotMappingCore MappingCore GeoVolumeTwo.MotYonedaFree
open Pointwise Comparison MappingUniversal GeoVolumeTwo.MotMappingPointwise Border
set_option backward.isDefEq.respectTransparency false

variable {J X T U C : SSet.{u}}

structure Start (J : SSet.{u}) where
  v : Vertex J
  η : J ⟶ Arr J
  s : η ≫ src _ = SSet.const v
  t : η ≫ tgt _ = 𝟙 _

abbrev insertAt (v : Vertex J) (T : SSet.{u}) : T ⟶ J ⊗ T :=
  lift (SSet.const v) (𝟙 _)

def motion (H : Start J) (T : SSet.{u}) : J ⊗ T ⟶ Arr (J ⊗ T) :=
  curry ((α_ _ _ _).inv ≫ (uncurry H.η ▷ T))

lemma motionStart (H : Start J) (T : SSet.{u}) :
    motion H T ≫ src _ = snd J T ≫ insertAt H.v T := by
  rw [src,← end_uncurry,motion,uncurry_curry]
  change (atEnd 0 J ▷ T) ≫ (uncurry H.η ▷ T) = _
  rw [← comp_whiskerRight,end_uncurry,show H.η ≫ evalAt J 1 0 = _ from H.s]; rfl

lemma motionStop (H : Start J) (T : SSet.{u}) : motion H T ≫ tgt _ = 𝟙 _ := by
  rw [tgt,← end_uncurry,motion,uncurry_curry]
  change (atEnd 1 J ▷ T) ≫ (uncurry H.η ▷ T) = _
  rw [← comp_whiskerRight,end_uncurry,show H.η ≫ evalAt J 1 1 = _ from H.t,id_whiskerRight]

lemma motionPre (H : Start J) (i : U ⟶ T) :
    (J ◁ i) ≫ motion H T = motion H U ≫ act (J ◁ i) := by
  apply uncurry_injective
  rw [act,uncurry_natural_left,uncurry_natural_right,motion,motion,uncurry_curry,uncurry_curry]
  rfl

lemma monoWhisker (J : SSet.{u}) (i : U ⟶ T) [Mono i] : Mono (J ◁ i) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro a b h
  have l := congrArg Prod.fst h
  exact Prod.ext l
    ((mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app i).mp inferInstance m)
      (congrArg Prod.snd h))

lemma extendLeg [C.Quasicategory] (H : Start J) (i : U ⟶ T) [Mono i]
    (x : Vertex C) (f : J ⟶ C) (a : J ⊗ U ⟶ Arr C) (b : T ⟶ Arr C)
    (ha : a ≫ src C = SSet.const x) (ka : a ≫ tgt C = fst _ _ ≫ f)
    (hb : b ≫ src C = SSet.const x) (kb : b ≫ tgt C = SSet.const (f.app _ H.v))
    (e : insertAt H.v U ≫ a = i ≫ b) :
    ∃ z : J ⊗ T ⟶ Arr C, z ≫ src C = SSet.const x ∧ z ≫ tgt C = fst _ _ ≫ f ∧
      (J ◁ i) ≫ z = a := by
  have := monoWhisker J i
  let d := motion H T
  have ms : d ≫ evalAt _ 1 0 = _ := motionStart H T
  have mt : d ≫ evalAt _ 1 1 = _ := motionStop H T
  obtain ⟨z,l,r,_,w⟩ := fillCol (J ◁ i) d x (fst J T ≫ f) (snd _ _ ≫ b)
    (motion H U ≫ act a)
    (by rw [src,ev,Category.assoc,hb,SSet.comp_const,SSet.comp_const])
    (by rw [src,ev,ms,Category.assoc,kb,Category.assoc,← Category.assoc (insertAt _ _),
      insertAt,lift_fst,SSet.const_comp])
    (by rw [src,ev,show motion H U ≫ evalAt _ 1 0 = _ from motionStart H U,
      Category.assoc,e]; rfl)
    (by rw [actComp,ha,← Category.assoc,show (J ◁ i) ≫ d = _ from motionPre H i,
      actComp,SSet.comp_const])
    (by rw [actComp,ka,← Category.assoc,show (J ◁ i) ≫ d = _ from motionPre H i,actComp]; rfl)
  refine ⟨z ≫ tgt _,?_,?_,?_⟩
  · rw [tgt,← ev,l,ev,SSet.comp_const]
  · rw [tgt,← ev,r,ev,mt,Category.id_comp]
  · rw [← Category.assoc,w,tgt,ev,show motion H U ≫ evalAt _ 1 1 = _ from motionStop H U,
      Category.id_comp]


abbrev Legs (x : Vertex C) (f : J ⟶ C) := mappingSpace (frozen J x) (Named f)

def view {x : Vertex C} {f : J ⟶ C} (a : T ⟶ Legs x f) : J ⊗ T ⟶ Arr C :=
  Border.swap (a ≫ forgetEndpoints _ _)

lemma viewSides {x : Vertex C} {f : J ⟶ C} (a : T ⟶ Legs x f) :
    view a ≫ src C = SSet.const x ∧ view a ≫ tgt C = fst J T ≫ f := by
  unfold view
  rw [src,tgt,swapEnd,swapEnd,show (a ≫ _) ≫ evalAt _ 1 0 = _ from (MappingUniversal.mem a).1,
    show (a ≫ _) ≫ evalAt _ 1 1 = _ from (MappingUniversal.mem a).2,frozenEq,constName,name,
    uncurry_natural_left,uncurry_curry]
  exact ⟨rfl,rfl⟩

lemma fromView (x : Vertex C) (f : J ⟶ C) (a : J ⊗ T ⟶ Arr C)
    (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = fst _ _ ≫ f) :
    ∃ z : T ⟶ Legs x f, view z = a := by
  obtain ⟨e,rfl⟩ := swapSurj a
  refine ⟨restrictTo e ((swappedEnd e 0 x).mp s) ?_,rfl⟩
  apply uncurry_injective
  rw [tgt,← swapEnd,constName,name,uncurry_natural_left,uncurry_curry]
  exact t

lemma viewExt {x : Vertex C} {f : J ⟶ C} {a b : T ⟶ Legs x f}
    (e : view a = view b) : a = b :=
  mapExt (swapInj e)

lemma viewPre {x : Vertex C} {f : J ⟶ C} (a : T ⟶ Legs x f) (i : U ⟶ T) :
    view (i ≫ a) = (J ◁ i) ≫ view a := by
  rw [view,Category.assoc,swapLeft]; rfl

open GeoVolumeTwo.MotKan SSet
variable {x : Vertex C} {f : J ⟶ C}

def atPoint (x : Vertex C) (f : J ⟶ C) (v : Vertex J) :
    Legs x f ⟶ mappingSpace x (f.app _ v) :=
  restrictTo (insertAt v _ ≫ view (𝟙 (Legs x f)))
    (by rw [Category.assoc,(viewSides _).1,comp_const])
    (by rw [Category.assoc,(viewSides _).2,← Category.assoc,insertAt,lift_fst,const_comp])

lemma atPoint_eq (v : Vertex J) (a : T ⟶ Legs x f) :
    (a ≫ atPoint x f v) ≫ forgetEndpoints _ _ = insertAt v _ ≫ view a := by
  have e := viewPre (𝟙 (Legs x f)) a
  rw [Category.comp_id] at e
  rw [e]; rfl

lemma extendAt [C.Quasicategory] (H : Start J) (i : U ⟶ T) [Mono i]
    (a : U ⟶ Legs x f) (b : T ⟶ mappingSpace x (f.app _ H.v))
    (e : a ≫ atPoint x f H.v = i ≫ b) :
    ∃ z : T ⟶ Legs x f, i ≫ z = a := by
  obtain ⟨z,s,t,w⟩ := extendLeg H i x f (view a) (b ≫ forgetEndpoints _ _)
    (viewSides a).1 (viewSides a).2 (MappingUniversal.mem b).1 (MappingUniversal.mem b).2
    (by rw [← atPoint_eq,e,Category.assoc])
  obtain ⟨d,rfl⟩ := fromView _ _ _ s t
  exact ⟨d,viewExt (by rw [viewPre,w])⟩

lemma overlap [C.Quasicategory] (H : Start J) (x : Vertex C) (f : J ⟶ C)
    (h : ∀ w : Vertex C, Contractible (mappingSpace w (f.app _ H.v))) :
    Contractible (Legs x f) := by
  intro n a
  obtain ⟨b,e⟩ := h x n (a ≫ atPoint _ _ _)
  exact extendAt H _ a b e.symm


lemma classPath {a b : Vertex X} [X.KanComplex] (h : π₀.mk a = π₀.mk b) :
    Nonempty (Edge a b) := by
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel _ _ r => exact r
  | refl a => exact ⟨Edge.id a⟩
  | symm a b _ ih =>
    let e := ih.some
    obtain ⟨t,l,r⟩ := outerTwo (kanGood X e.edge) ((Edge.id a).src_eq.trans e.src_eq.symm)
    exact ⟨⟨X.δ 0 t,by
      change X.δ 1 (X.δ 0 t) = _; erw [← δ_comp_δ_apply (i := 0) (j := 1) (by decide),l]; exact e.tgt_eq,
      by change X.δ 0 (X.δ 0 t) = _; erw [← δ_comp_δ_apply (i := 0) (j := 0) (by decide),r]; exact (Edge.id a).tgt_eq⟩⟩
  | trans a b c _ _ ih ik =>
    let e := ih.some
    let g := ik.some
    obtain ⟨t,l,r⟩ := composite (e.tgt_eq.trans g.src_eq.symm)
    exact ⟨⟨X.δ 1 t,by
      change X.δ 1 (X.δ 1 t) = _; erw [← δ_comp_δ_apply (i := 1) (j := 1) (by decide),l]; exact e.src_eq,
      by change X.δ 0 (X.δ 1 t) = _; erw [δ_comp_δ_apply (i := 0) (j := 0) (by decide),r]; exact g.tgt_eq⟩⟩

abbrev endsOfPair (a b : Vertex X) : (∂Δ[1] : SSet) ⟶ X :=
  (λ_ _).inv ≫ both (SSet.const (X := pt) a) (SSet.const b)

lemma endsMatch {a b : Vertex X} (e : Edge a b) :
    ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm e.edge = endsOfPair a b := by
  apply boundary.hom_ext
  intro j
  rw [boundary.ι_ι_assoc,stdSimplex.δ_comp_yonedaEquiv_symm]
  fin_cases j
  · erw [e.tgt_eq,yonedaEquiv_symm_zero]; rfl
  · erw [e.src_eq,yonedaEquiv_symm_zero]; apply SSet.yonedaEquiv.injective; rfl

lemma pairClass {a b : Vertex X} (z : Δ[1] ⟶ X)
    (h : ∂Δ[1].ι ≫ z = endsOfPair a b) : π₀.mk a = π₀.mk b := by
  apply π₀.sound
  exact ⟨SSet.yonedaEquiv z,by
    change X.map (SimplexCategory.δ 1).op _ = _
    erw [SSet.yonedaEquiv_naturality,← boundary.ι_ι_assoc,h]
    exact yonedaEquiv_const _,by
    change X.map (SimplexCategory.δ 0).op _ = _
    erw [SSet.yonedaEquiv_naturality,← boundary.ι_ι_assoc,h]
    exact yonedaEquiv_const _⟩

lemma endsPost (a b : Vertex X) (p : X ⟶ C) :
    endsOfPair a b ≫ p = endsOfPair (p.app _ a) (p.app _ b) := by
  apply (cancel_epi (λ_ _).hom).mp
  unfold endsOfPair
  rw [← Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc]
  apply both_ext
  · exact const_comp a p
  · exact const_comp b p

lemma center_inj [C.Quasicategory] (H : Start J) (x : Vertex C) (f : J ⟶ C) :
    Function.Injective (mapπ₀ (atPoint x f H.v)) := by
  intro a b e
  obtain ⟨a,rfl⟩ := π₀.mk_surjective a
  obtain ⟨b,rfl⟩ := π₀.mk_surjective b
  have := mappingKan x (f.app _ H.v)
  obtain ⟨g⟩ := classPath (a := (atPoint x f H.v).app _ a) (b := (atPoint x f H.v).app _ b) e
  obtain ⟨z,hz⟩ := extendAt H ∂Δ[1].ι (endsOfPair a b) (SSet.yonedaEquiv.symm g.edge)
    ((endsPost _ _ _).trans (endsMatch g).symm)
  exact pairClass z hz


open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

lemma terminalTrivial (h : Contractible X) :
    Kan.Trivial (Limits.terminal.from X) := by
  apply (GeoVolumeTwo.MotKan.boundary _).mp
  intro n
  exact ⟨fun {a b} _ => by
    obtain ⟨d,e⟩ := h n a
    exact ⟨d,e,Limits.terminal.hom_ext _ _⟩⟩

lemma adjust {Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] (h : Contractible Y)
    (D : T.Subcomplex) (a : T ⟶ X) (b : T ⟶ Y) (e : D.ι ≫ a ≫ p = D.ι ≫ b) :
    ∃ l : T ⟶ X, D.ι ≫ l = D.ι ≫ a ∧ l ≫ p = b ∧ mapπ₀ a = mapπ₀ l := by
  let t := Subcomplex.unionProd.pushoutObjObj D (∂Δ[1])
  have : HasLiftingProperty t.ι (Limits.terminal.from Y) :=
    terminalTrivial h _ (show Mono t.ι by unfold t; rw [Subcomplex.unionProd.pushoutObjObj_ι]; infer_instance)
  obtain ⟨H,s,r,w,_⟩ := relativePath D.ι (Limits.terminal.from Y) t (a ≫ p) b
    (D.ι ≫ b) (Limits.terminal.from _) e rfl (by subsingleton) (by subsingleton) (by subsingleton)
  obtain ⟨K,k,l,m⟩ := GeoVolumeTwo.MotKan.prism D p 0 a (fst _ _ ≫ D.ι ≫ a) H s.symm
    (by rw [Category.assoc,Category.assoc,e,w]) rfl
  refine ⟨ι₁ ≫ K,?_,by rw [Category.assoc,m,r],?_⟩
  · rw [← ι₁_comp_assoc,l]; rfl
  · funext z
    obtain ⟨x,rfl⟩ := π₀.mk_surjective z
    apply pathEq ((SSet.const x ▷ Δ[1]) ≫ K)
    · rw [ι₀_comp_assoc]; change SSet.const x ≫ endpoint T 0 ≫ K = _
      rw [k,const_comp]
    · rw [ι₁_comp_assoc,const_comp]


variable {Y Z W : SSet.{u}} {p : X ⟶ Z} {q : Y ⟶ Z} {r : W ⟶ X} {s : W ⟶ Y}

lemma pb_inj [X.KanComplex] [Y.KanComplex] [Fibration p] (h : Contractible Z)
    (P : IsPullback r s p q) {a b : π₀ W}
    (hr : mapπ₀ r a = mapπ₀ r b) (hs : mapπ₀ s a = mapπ₀ s b) : a = b := by
  obtain ⟨a,rfl⟩ := π₀.mk_surjective a
  obtain ⟨b,rfl⟩ := π₀.mk_surjective b
  let t := endsOfPair a b
  obtain ⟨i⟩ := classPath (a := r.app _ a) (b := r.app _ b) hr
  obtain ⟨j⟩ := classPath (a := s.app _ a) (b := s.app _ b) hs
  have li : ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm i.edge = t ≫ r :=
    (endsMatch i).trans (endsPost _ _ _).symm
  have lj : ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm j.edge = t ≫ s :=
    (endsMatch j).trans (endsPost _ _ _).symm
  obtain ⟨k,hk,l,_⟩ := adjust p h ∂Δ[1] _ (SSet.yonedaEquiv.symm j.edge ≫ q)
    (by rw [← Category.assoc,li,← Category.assoc _ _ q,lj,Category.assoc,P.w,Category.assoc]; rfl)
  obtain ⟨u,ur,us⟩ := P.exists_lift _ _ l
  exact pairClass u (P.hom_ext (by rw [Category.assoc,ur,hk,li]) (by rw [Category.assoc,us,lj]))


lemma pb_surj [Fibration p] (h : Contractible Z) (P : IsPullback r s p q)
    (a : π₀ X) (b : π₀ Y) : ∃ c : π₀ W, mapπ₀ r c = a ∧ mapπ₀ s c = b := by
  obtain ⟨a,rfl⟩ := π₀.mk_surjective a
  obtain ⟨b,rfl⟩ := π₀.mk_surjective b
  have he : (⊥ : pt.{u}.Subcomplex).ι ≫ SSet.const a ≫ p =
      (⊥ : pt.{u}.Subcomplex).ι ≫ SSet.const b ≫ q := Subcomplex.isInitialBot.hom_ext _ _
  obtain ⟨l,_,w,k⟩ := adjust p h _ _ _ he
  obtain ⟨m,e,d⟩ := P.exists_lift _ _ w
  refine ⟨π₀.mk (m.app _ PUnit.unit),?_,?_⟩
  · have u := congrFun k (π₀.mk PUnit.unit)
    rw [← e] at u
    change π₀.mk ((m ≫ r).app _ PUnit.unit) = _
    simpa only [mapπ₀_mk,constVertex] using u.symm
  · change π₀.mk ((m ≫ s).app _ PUnit.unit) = _
    rw [d,constVertex]


def cut (x : Vertex C) (f : J ⟶ C) (i : U ⟶ J) : Legs x f ⟶ Legs x (i ≫ f) :=
  Reindex.postPaths ((pre i).app C) ((const_comp _ _).trans (congrArg SSet.const (Transport.preDiagApp i x)))
    ((const_comp _ _).trans (congrArg SSet.const (namedPre i f)))

lemma cutLeg (x : Vertex C) (f : J ⟶ C) (i : U ⟶ J) :
    cut x f i ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act ((pre i).app C) :=
  Reindex.postLeg _ _ _

lemma cutView (i : U ⟶ J) (a : T ⟶ Legs x f) :
    view (a ≫ cut x f i) = (i ▷ T) ≫ view a := by
  unfold view
  rw [Category.assoc,cutLeg,← Category.assoc]
  exact swapPre _ _

lemma cutPoint (i : U ⟶ J) (v : Vertex U) :
    cut x f i ≫ atPoint x (i ≫ f) v = atPoint x f (i.app _ v) := by
  apply mapExt
  rw [atPoint_eq,← Category.id_comp (cut _ _ _),cutView]
  rw [← Category.assoc]
  change (insertAt v _ ≫ i ▷ _) ≫ view (𝟙 (Legs x f)) = _
  rw [insertAt,lift_whiskerRight,const_comp]
  rfl


lemma insertMono (v : Vertex J) (T : SSet.{u}) : Mono (insertAt v T) :=
  mono_of_mono_fac (show insertAt v T ≫ snd _ _ = 𝟙 T from rfl)

lemma center_section [C.Quasicategory] (H : Start J)
    (hv : SSet.const (X := pt) H.v ≫ H.η = still (SSet.const H.v))
    (x : Vertex C) (f : J ⟶ C) :
    ∃ d : mappingSpace x (f.app _ H.v) ⟶ Legs x f, d ≫ atPoint x f H.v = 𝟙 _ := by
  let T := mappingSpace x (f.app _ H.v)
  let e : T ⟶ Arr C := forgetEndpoints _ _
  have es : e ≫ src C = SSet.const x := (MappingUniversal.mem (𝟙 T)).1
  have et : e ≫ tgt C = SSet.const (f.app _ H.v) := (MappingUniversal.mem (𝟙 T)).2
  let a := snd J T ≫ e
  let b := fst J T ≫ H.η ≫ act f
  have bs : b ≫ src C = SSet.const (f.app _ H.v) := by
    unfold b
    rw [Category.assoc,src,ev,show H.η ≫ evalAt J 1 0 = _ from H.s,const_comp,comp_const]
  have bt : b ≫ tgt C = fst J T ≫ f := by
    unfold b
    rw [Category.assoc,tgt,ev,show H.η ≫ evalAt J 1 1 = _ from H.t,Category.id_comp]
  have hη : SSet.const (X := T) H.v ≫ H.η = still (SSet.const H.v) := by
    have w := congrArg (toUnit T ≫ ·) hv
    rwa [← Category.assoc,comp_const,stillPre,comp_const] at w
  have w : deg 1 e ≫ edgeRestriction C 0 = insertAt H.v T ≫ b := by
    rw [degConst 1 e (still (𝟙 T)) _ 0 et (.inr ⟨rfl,rfl⟩),stillPost,comp_const]
    unfold b
    rw [← Category.assoc,insertAt,lift_fst,← Category.assoc,hη,stillPost,const_comp]
  have := insertMono H.v T
  obtain ⟨z,l,r,k⟩ := liftSpine (insertAt H.v T) a b (deg 1 e)
    (by rw [bs]; unfold a; rw [Category.assoc,et,comp_const]) (degId 1 e 2 (.inr rfl)) w
  obtain ⟨d,hd⟩ := fromView x f (z ≫ edgeRestriction C 1)
    (by rw [(faceEnds z).1,l]; unfold a; rw [Category.assoc,es,comp_const])
    (by rw [(faceEnds z).2.1,r,bt])
  refine ⟨d,mapExt ?_⟩
  rw [atPoint_eq,hd,← Category.assoc,k,degId 1 e 1 (.inl rfl)]
  rfl


def cutAlong (x : Vertex C) (f : J ⟶ C) (i : U ⟶ J) {g : U ⟶ C}
    (h : i ≫ f = g) : Legs x f ⟶ Legs x g :=
  Reindex.postPaths ((pre i).app C) ((const_comp _ _).trans (congrArg SSet.const (Transport.preDiagApp i x)))
    ((const_comp _ _).trans (congrArg SSet.const ((namedPre i f).trans (congrArg Named h))))

lemma cutPB {i : W ⟶ X} {j : W ⟶ Y} {r : X ⟶ J} {s : Y ⟶ J} (P : IsPushout i j r s)
    (x : Vertex C) (f : J ⟶ C) :
    IsPullback (cut x f r) (cut x f s) (cut x (r ≫ f) i)
      (cutAlong x (s ≫ f) j (by rw [← Category.assoc,← P.w,Category.assoc])) :=
  Reindex.path_pullback (Reindex.mapping_pullback P C) _ _ _ _ _ _ _ _

lemma center_surj [C.Quasicategory] (H : Start J)
    (hv : SSet.const (X := pt) H.v ≫ H.η = still (SSet.const H.v))
    (x : Vertex C) (f : J ⟶ C) : Function.Surjective (mapπ₀ (atPoint x f H.v)) := by
  obtain ⟨d,e⟩ := center_section H hv x f
  intro a
  refine ⟨mapπ₀ d a,?_⟩
  change (mapπ₀ (atPoint x f H.v) ∘ mapπ₀ d) a = _
  rw [← compZero]
  rw [e,mapπ₀_id_apply]


lemma glued_bijective [C.Quasicategory]
    {i : W ⟶ X} {j : W ⟶ Y} {r : X ⟶ J} {s : Y ⟶ J} (P : IsPushout i j r s)
    (x : Vertex C) (f : J ⟶ C) [Fibration (cut x (r ≫ f) i)]
    (R : Start X) (S : Start Y)
    (hr : SSet.const (X := pt) R.v ≫ R.η = still (SSet.const R.v))
    (hs : SSet.const (X := pt) S.v ≫ S.η = still (SSet.const S.v))
    (h : Contractible (Legs x (i ≫ r ≫ f))) :
    Function.Bijective (fun a : π₀ (Legs x f) =>
      (mapπ₀ (atPoint x f (r.app _ R.v)) a,mapπ₀ (atPoint x f (s.app _ S.v)) a)) := by
  have Q := cutPB P x f
  have : (Legs x (r ≫ f)).KanComplex := mappingKan _ _
  have : (Legs x (s ≫ f)).KanComplex := mappingKan _ _
  rw [← cutPoint r R.v,← cutPoint s S.v,compZero,compZero]
  constructor
  · intro a b e
    exact pb_inj h Q (center_inj R x _ (congrArg Prod.fst e))
      (center_inj S x _ (congrArg Prod.snd e))
  · rintro ⟨a,b⟩
    obtain ⟨u,hu⟩ := center_surj R hr x (r ≫ f) a
    obtain ⟨v,hv⟩ := center_surj S hs x (s ≫ f) b
    obtain ⟨w,l,k⟩ := pb_surj h Q u v
    exact ⟨w,by simp only [Function.comp_apply,l,k,hu,hv]⟩


instance cut_fibration [C.Quasicategory] (x : Vertex C) (f : J ⟶ C) (i : U ⟶ J) [Mono i] :
    Fibration (cut x f i) := by
  let p := (pre i).app C
  have aux (a b : Vertex (Mapping U C))
      (e : p.app _ (frozen J x) = a) (g : p.app _ (Named f) = b)
      (w : Legs x f ⟶ mappingSpace a b)
      (h : w ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act p) : Fibration w := by
    subst a b
    rw [show w = Transport.onMaps p _ _ from mapExt h]
    exact Interchange.MappingFibration.fibration p _ _
  exact aux _ _ (Transport.preDiagApp i x) (namedPre i f) _ (cutLeg _ _ _)

open Prism
section StartIndex
variable {T : Listing two.{u+1}} (v : Vertex S.{u}) (hv : v.val = nerveEquiv.symm T)

def startLeg {U : Listing two.{u+1}} (f : T ⟶ U) (i : Fin 2) : T ⟶ pick T U i :=
  step (𝟙 T) (𝟙 U) f 0 i (Fin.zero_le _)

lemma startLeg_comp {U V : Listing two.{u+1}} (f : T ⟶ U) (g : U ⟶ V)
    (i j : Fin 2) (h : i ≤ j) :
    startLeg f i ≫ step (𝟙 T) g (f ≫ g) i j h = startLeg (f ≫ g) j := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)
  · rfl


abbrev IsSmall (T : Listing two.{u+1}) : Prop :=
  nerveEquiv.symm T ∈ (smallObjects.{u} 2).obj (op ⦋0⦌)

def firstObj (h : IsSmall T) : Vertex (underS T) :=
  mark ⟨nerveEquiv.symm T,h⟩ (𝟙 T)

def slideS (h : IsSmall T) : Δ[1] ⊗ underS T ⟶ S :=
  Subcomplex.lift (backward T) (by
    rintro m _ ⟨⟨t,x,f⟩,rfl⟩ i
    let j := i.unop.toOrderHom 0
    have e : (K 2).map i ((backward T).app _ (t,mark x f)) =
        nerveEquiv.symm (pick T ((seqS x).obj j) (stdSimplex.asOrderHom t j)) :=
      ComposableArrows.ext₀ rfl
    rw [e]
    unfold pick
    split
    · exact h (𝟙 _)
    · have a := x.property i
      rw [show (K 2).map i x.val = nerveEquiv.symm ((seqS x).obj j) from ComposableArrows.ext₀ rfl] at a
      exact a)

def slide (h : IsSmall T) : Δ[1] ⊗ underS T ⟶ underS T where
  app m := ↾fun z => mark ((slideS h).app m z) (startLeg z.2.2 (stdSimplex.asOrderHom z.1 0))
  naturality := by
    intro m l i
    apply ConcreteCategory.hom_ext
    rintro ⟨t,x,f⟩
    let j := i.unop.toOrderHom 0
    let r := stdSimplex.asOrderHom t
    have H : r 0 ≤ r j := r.monotone (Fin.zero_le _)
    have e : (slideS h).app l ((Δ[1] ⊗ underS T : SSet).map i (t,mark x f)) =
        Binary.S.map i ((slideS h).app m (t,mark x f)) := NatTrans.naturality_apply _ _ _
    apply Sigma.ext e
    exact heq_of_eq (startLeg_comp f (headMap i x) _ _ H).symm


lemma slide_start (h : IsSmall T) :
    atEnd 0 _ ≫ slide h = SSet.const (firstObj h) := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
  rintro ⟨x,f⟩
  refine Sigma.ext (Subtype.ext ?_) ?_
  · exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
  · rfl

lemma slide_stop (h : IsSmall T) :
    atEnd 1 _ ≫ slide h = 𝟙 _ := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
  rintro ⟨x,f⟩
  refine Sigma.ext (Subtype.ext ?_) ?_
  · exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
  · rfl

def start (h : IsSmall T) : Start (underS T) :=
  ⟨firstObj h,curry (slide h),
    by rw [src,← end_uncurry,uncurry_curry,slide_start],
    by rw [tgt,← end_uncurry,uncurry_curry,slide_stop]⟩

lemma start_fixed (h : IsSmall T) :
    SSet.const (X := pt) (start h).v ≫ (start h).η = still (SSet.const (start h).v) := by
  apply uncurry_injective
  change uncurry (SSet.const (firstObj h) ≫ curry (slide h)) = _
  rw [uncurry_natural_left,uncurry_curry,still,uncurry_curry]
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
  rintro ⟨t,z⟩
  refine Sigma.ext (Subtype.ext ?_) ?_
  · apply Functor.hext
    · intro i
      change pick T T (stdSimplex.asOrderHom t i) = T
      unfold pick; split <;> rfl
    intro i j g
    change HEq (step (𝟙 T) (𝟙 T) (𝟙 T ≫ 𝟙 T) _ _ ((stdSimplex.asOrderHom t).monotone (leOfHom g))) (𝟙 T)
    have aux (a b : Fin 2) (e : a ≤ b) : HEq (Prism.step (𝟙 T) (𝟙 T) (𝟙 T ≫ 𝟙 T) a b e) (𝟙 T) := by
      fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) e)
    exact aux _ _ _
  · change HEq (startLeg (𝟙 T ≫ 𝟙 T) (stdSimplex.asOrderHom t 0)) (𝟙 T ≫ 𝟙 T)
    generalize stdSimplex.asOrderHom t 0 = i
    fin_cases i <;> rfl


lemma small_nil : IsSmall (nil two.{u+1}) := by
  intro f
  exact ⟨none,stdSimplex.const 1 0 _,ComposableArrows.ext₀ rfl⟩

lemma small_atom (i : Fin 2) : IsSmall (atom (n := two.{u+1}) i) :=
  (Pointed.atomSmall i).property

end StartIndex

variable {D : SSet.{u+1}}
abbrev inputDiagram (q : Pointed.domain ⟶ D) :=
  (Prism.forgetS prod ≫ toBasic 2 ≫ Pointed.basicIn) ≫ q

theorem productLegs [D.Quasicategory] (q : Pointed.domain ⟶ D)
    (ht : Terminal (Pointed.zeroValue q)) (x : Vertex D) :
    Function.Bijective (fun a : π₀ (Legs x (inputDiagram q)) =>
      (mapπ₀ (atPoint x (inputDiagram q) (Pointed.projectionVertex 0)) a,
       mapπ₀ (atPoint x (inputDiagram q) (Pointed.projectionVertex 1)) a)) := by
  exact glued_bijective projections_pushout x (inputDiagram q)
    (start (small_atom 0)) (start (small_atom 1)) (start_fixed _) (start_fixed _)
    (overlap (start small_nil) x _ ht)

end GeoVolumeTwo.Mot.Based.Blocks.Binary.Pieces
namespace GeoVolumeTwo.Mot.Based.Blocks.Binary.Pieces
open MonoidalClosed
open GeoVolumeTwo.MotMappingCore MappingCore GeoVolumeTwo.MotYonedaFree
open Pointwise Comparison MappingUniversal GeoVolumeTwo.MotMappingPointwise Border
open SSet SSet.HomotopyCategory
set_option backward.isDefEq.respectTransparency false
variable {J C : SSet.{u}}

lemma evalAfter (v : Vertex J) {T : SSet.{u}} (p : T ⟶ Mapping J C) :
    p ≫ evaluate C v = lift (SSet.const v) (𝟙 T) ≫ uncurry p := by
  have e := uncurry_natural_left p (𝟙 (Mapping J C))
  rw [Category.comp_id] at e
  rw [e,← Category.assoc]
  rfl

lemma evalSwap (v : Vertex J) (a : pt ⟶ Arr (Mapping J C)) :
    (evaluate C v).app _ (readSimplex a) =
    readSimplex (lift (SSet.const v) (𝟙 pt) ≫ Border.swap a) := by
  rw [readSimplex,← yonedaEquiv_comp,Category.assoc,evalAfter,readSimplex,
    uncurry_natural_left,Border.swap,uncurry_curry]
  rfl

lemma evalCone (v : Vertex J) (f : J ⟶ C) (c : Vertex (cones f)) :
    (evaluate C v).app _ (readSimplex (SSet.const c.val.2)) =
      SSet.yonedaEquiv (Transport.unname ((coneLegs f c).app _ v)) := by
  rw [readSimplex,← yonedaEquiv_comp,Category.assoc,evalAfter,Transport.unname,
    ← SSet.const_comp,uncurry_natural_left,coneLegs,uncurry_curry,
    uncurry_natural_left]
  rfl

lemma evalDiagonal (v : Vertex J) (a : pt ⟶ Arr C) :
    (evaluate C v).app _ (readSimplex (a ≫ (ihom Δ[1]).map (diagonal J C))) =
    readSimplex a := by
  rw [readSimplex,← yonedaEquiv_comp,uncurry_natural_right,Category.assoc,
    Category.assoc,evalAfter,diagonal,uncurry_curry]
  rfl

abbrev readPath {x y : Vertex C} (a : Vertex (mappingSpace x y)) :=
  readSimplex (SSet.const (X := pt) a.val.2)

lemma universalComponents [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cones f))
    (hc : IsLimit f c) (x p : Vertex C) (hp : c.val.1 = p) :
    ∃ e : mappingSpace x p ⟶ Legs x f, Function.Bijective (mapπ₀ e) ∧
      ∀ (a : Vertex (mappingSpace x p)) (v : Vertex J), ∃ t : C _⦋2⦌,
        C.δ 2 t = readPath a ∧
        C.δ 0 t = SSet.yonedaEquiv (Transport.unname ((coneLegs f c).app _ v)) ∧
        C.δ 1 t = readPath ((atPoint x f v).app _ (e.app _ a)) := by
  subst p
  obtain ⟨e,h,he,h0,h2,h1⟩ := (MappingUniversal.universalMaps f x).2 c hc
  have : (mappingSpace x c.val.1).KanComplex := mappingKan _ _
  have : (Mapping J C).Quasicategory := GeoVolumeTwo.MotMappingCore.exponentials.2 _ _
  have : (mappingSpace ((diagonal J C).app _ x) (Named f)).KanComplex := mappingKan _ _
  refine ⟨e,(GeoVolumeTwo.MotKan.weakIso e).mp he |>.1,?_⟩
  intro a v
  let z := SSet.const (X := pt) a
  refine ⟨(evaluate C v).app _ (readSimplex (z ≫ h)),?_,?_,?_⟩
  · rw [← SSet.δ_naturality_apply,readFace,Category.assoc,h2,← Category.assoc,
      evalDiagonal]
    unfold z
    rw [SSet.const_comp]
    rfl
  · rw [← SSet.δ_naturality_apply,readFace,Category.assoc,h0,SSet.comp_const,evalCone]
  · rw [← SSet.δ_naturality_apply,readFace,Category.assoc,h1,← Category.assoc,evalSwap]
    change readSimplex (insertAt v _ ≫ view (z ≫ e)) = _
    rw [← atPoint_eq]
    unfold z
    rw [SSet.const_comp,SSet.const_comp,SSet.const_comp]
    rfl

variable {D : SSet.{u+1}}

lemma productOfCone [D.Quasicategory] (q : Pointed.domain ⟶ D)
    (ht : Terminal (Pointed.zeroValue q))
    (c : Vertex (cones (inputDiagram q)))
    (hp : c.val.1 = Pointed.productValue q)
    (hl : coneLegs _ c = curry ((Prism.backBasic Pointed.prodVertex ≫ Pointed.basicIn) ≫ q))
    (hc : IsLimit _ c)
    (cl : ∀ {x y : Vertex D}, π₀ (mappingSpace x y) → (mk x ⟶ mk y))
    (bij : ∀ {x y : Vertex D}, Function.Bijective (cl (x := x) (y := y)))
    (rep : ∀ {x y : Vertex D} (a : Vertex (mappingSpace x y)),
      ∃ l : Edge x y, l.edge = readPath a ∧ cl (π₀.mk a) = homMk l) :
    Pointed.HasProduct q := by
  intro x a b
  obtain ⟨e,he,H⟩ := universalComponents _ c hc x _ hp
  let proj (i : Fin 2) := atPoint x (inputDiagram q) (Pointed.projectionVertex i)
  have square (i : Fin 2) (z : π₀ (mappingSpace x (Pointed.productValue q))) :
      cl z ≫ Pointed.projection q i = cl (mapπ₀ (proj i) (mapπ₀ e z)) := by
    obtain ⟨z,rfl⟩ := π₀.mk_surjective z
    obtain ⟨l,hl',el⟩ := rep z
    obtain ⟨r,hr,er⟩ := rep ((proj i).app _ (e.app _ z))
    obtain ⟨t,h2,h0,h1⟩ := H z (Pointed.projectionVertex i)
    rw [hl] at h0
    have face := h0.trans (Pointed.projection_leg q i)
    rw [el]
    exact (homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := r)
      t (h2.trans hl'.symm) face (h1.trans hr.symm))).trans er.symm
  obtain ⟨a',ha⟩ := bij.surjective a
  obtain ⟨b',hb⟩ := bij.surjective b
  obtain ⟨w,hw⟩ := (productLegs q ht x).surjective (a',b')
  obtain ⟨z,rfl⟩ := he.surjective w
  have l : mapπ₀ (proj 0) (mapπ₀ e z) = a' := congrArg Prod.fst hw
  have r : mapπ₀ (proj 1) (mapπ₀ e z) = b' := congrArg Prod.snd hw
  refine ⟨cl z,⟨(square 0 z).trans ((congrArg cl l).trans ha),
    (square 1 z).trans ((congrArg cl r).trans hb)⟩,?_⟩
  intro g hg
  obtain ⟨y,rfl⟩ := bij.surjective g
  apply congrArg cl
  apply he.injective
  apply (productLegs q ht x).injective
  refine Prod.ext (bij.injective ?_) (bij.injective ?_)
  · exact (square 0 y).symm.trans (hg.1.trans (ha.symm.trans (congrArg cl l.symm)))
  · exact (square 1 y).symm.trans (hg.2.trans (hb.symm.trans (congrArg cl r.symm)))

end GeoVolumeTwo.Mot.Based.Blocks.Binary.Pieces

namespace GeoVolumeTwo.Mot.Based.Blocks.Binary
open GeoVolumeTwo.MotMappingCore Pointwise MappingCore
open GeoVolumeTwo.MotPointedSmash
set_option backward.isDefEq.respectTransparency false

theorem product : Expected.product.{u} := by
  intro k _ M t _ _ y hy L R _ _ _ _ F _ sm _ _ b h hc
  obtain ⟨_,hH,_⟩ := M.line.generated.1.1
  have : (Under y).Quasicategory := pathsQuasi _ _
  have hi : Initial (Pointed.unitPoint y) := originInitial y
  have ht : Terminal (Pointed.unitPoint y) := originTerminal hy
  refine ⟨hi,ht,?_⟩
  let A := Under y ⊗ Under y
  have : (Mapping A (Under y)).Quasicategory :=
    GeoVolumeTwo.MotMappingCore.exponentials.2 _ _
  have hz : Terminal (Pointed.zeroValue (Pointed.pointedFamily b h)) := by
    rw [Pointed.zero_eq]
    exact constantTerminal _ ht
  obtain ⟨c,hp,hl,hu⟩ := Pointed.pointedProductCone b h hc
    (fun d a hd => UnderLimits.reflects d a hd)
  exact Pieces.productOfCone _ hz c hp hl hu
    (fun {_ _} => GeoVolumeTwo.MotCompact.classOf)
    (fun {_ _} => ⟨GeoVolumeTwo.MotCompact.faithfulClass, GeoVolumeTwo.MotCompact.fullClass⟩)
    (fun a => ⟨GeoVolumeTwo.MotCompact.edge a,rfl,rfl⟩)

end GeoVolumeTwo.Mot.Based.Blocks.Binary
