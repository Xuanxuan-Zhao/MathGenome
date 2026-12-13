import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversionPrecomposition
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategories
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelations

/-!
# Precomposition along a reflection

The two transformations in Data give a homotopy inverse on the selected
functor cores. The comparison into the coherent nerve respects precomposition
strictly and identifies the selection predicates on vertices. We restrict
this comparison using the homotopy inverse on Kan complexes, then use
the triangles constructed on crossing flags to witness composition.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInversionDescent
open Mot Mot.Relations Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise
open MotMappingCore.Pointwise.Comparison MotRelations
open SSet
variable {E : SSet.{u}} [E.Quasicategory]
namespace Cores
open MotCategoriesConservative MotMappingCopowers Mot.MappingCore
open scoped SSet.modelCategoryQuillen
variable {A B T : SSet.{u}}

lemma fullKan [A.KanComplex] (W : Vertex A → Prop) : (fullPart W).toSSet.KanComplex := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨a,w⟩ := hf.exists_desc
  cases n with
  | zero =>
    refine ⟨stdSimplex.σ 0 ≫ f (1-i) (by fin_cases i <;> decide),?_⟩
    intro j hj
    have e : j = 1-i := by fin_cases i <;> fin_cases j <;> first | contradiction | decide
    subst j
    rw [← Category.assoc]
    have q : stdSimplex.δ (1-i) ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{u}) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.objEquiv.injective
      fin_cases i <;> decide
    rw [q,Category.id_comp]
  | succ n =>
    obtain ⟨b,h⟩ := KanComplex.hornFilling (a ≫ (fullPart W).ι)
    have k (x : Vertex Δ[n+2]) : W (b.app _ x) := by
      let y : Vertex (Λ[n+2,i] : SSet) := ⟨x,by rw [horn_obj_zero]; trivial⟩
      have e : (a.app _ y).val = b.app _ x :=
        by have hh := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) y; exact hh
      rw [← e]
      exact here _
    refine ⟨toFull W b k,fun j hj => ?_⟩
    apply (cancel_mono (fullPart W).ι).mp
    rw [Category.assoc,show toFull W b k ≫ (fullPart W).ι = b from rfl,
      ← horn.ι_ι i j hj,Category.assoc,← h,← Category.assoc,w]

lemma stepFull {W : Vertex A → Prop} {f g : T ⟶ (fullPart W).toSSet}
    (h : Step (f ≫ (fullPart W).ι) (g ≫ (fullPart W).ι)) : Step f g := by
  obtain ⟨p,s,t⟩ := h
  have k (x : Vertex (T ⊗ Δ[1])) : W (p.app _ x) := by
    obtain ⟨x,y⟩ := x
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    fin_cases i
    · change W ((ι₀ ≫ p).app _ x)
      rw [s]
      exact here _
    · change W ((ι₁ ≫ p).app _ x)
      rw [t]
      exact here _
  refine ⟨toFull W p k,?_,?_⟩
  · exact (cancel_mono (fullPart W).ι).mp s
  · exact (cancel_mono (fullPart W).ι).mp t

lemma coreStep [B.Quasicategory] (f g : T ⟶ (core B).toSSet) (a : T ⟶ Arr B)
    (s : a ≫ src B = f ≫ (core B).ι) (t : a ≫ tgt B = g ≫ (core B).ι)
    (k : ∀ x : Vertex T, Good (component a x)) : Step f g := by
  have v : Valid a := by
    apply validOf
    intro x
    rw [const_comp]
    exact k x
  have c := cleanUn a (s ▸ (show Clean (f ≫ (core B).ι) from fun e => coreEdge _))
    (t ▸ (show Clean (g ≫ (core B).ι) from fun e => coreEdge _)) v
  refine ⟨(β_ _ _).hom ≫ toCore (uncurry a) c,?_,?_⟩
  · apply (cancel_mono (core B).ι).mp
    change atEnd 0 T ≫ uncurry a = _
    rw [end_uncurry]
    exact s
  · apply (cancel_mono (core B).ι).mp
    change atEnd 1 T ≫ uncurry a = _
    rw [end_uncurry]
    exact t

end Cores

namespace Cores
open MotCategoriesConservative MotMappingCopowers Mot.MappingCore
open MotRelations.Transport
open scoped SSet.modelCategoryQuillen
variable {A B T : SSet.{u}}
abbrev functors (A B : SSet.{u}) := (core (Mapping A B)).toSSet

lemma represented (x : Vertex (Mapping A B)) : ∃ F : A ⟶ B, Named F = x := by
  let F := ((ρ_ _).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) x))
  have h : name F = SSet.const x := by
    unfold F
    rw [name,Iso.hom_inv_id_assoc,curry_uncurry]
  refine ⟨F,?_⟩
  rw [Named,h,constVertex]

def localFunctors (L : A ⟶ B) (E : SSet.{u}) :=
  fullPart (fun x : Vertex (functors A E) => ∃ F, Named F = x.val ∧ sends L F)

def pull (L : A ⟶ B) (E : SSet.{u}) :
    functors B E ⟶ (localFunctors L E).toSSet :=
  toFull _ (mapCore ((pre L).app E)) (by
    intro x
    obtain ⟨F,h⟩ := represented x.val
    refine ⟨L ≫ F,?_,fun a ha => good_map F ha⟩
    change Named (L ≫ F) = ((pre L).app E).app _ x.val
    rw [← h,pre_named])

def sectionMap (L : A ⟶ B) (r : B ⟶ A) (E : SSet.{u}) :
    (localFunctors L E).toSSet ⟶ functors B E :=
  (localFunctors L E).ι ≫ mapCore ((pre r).app E)

lemma unitStep (H : A ⟶ Arr A) (R : A ⟶ A)
    (s : H ≫ src A = 𝟙 A) (t : H ≫ tgt A = R)
    (f : T ⟶ functors A E)
    (k : ∀ x : Vertex T, ∃ F, Named F = (f.app _ x).val ∧
      ∀ y, Good (F.app _ (component H y))) :
    Step f (f ≫ mapCore ((pre R).app E)) := by
  let p := f ≫ (core (Mapping A E)).ι
  apply coreStep _ _ (p ≫ MotRelations.Transport.whisker H E)
  · rw [Category.assoc,src,whisker_end,show H ≫ evalAt _ 1 0 = _ from s,pre_id]
    exact Category.comp_id p
  · rw [Category.assoc,tgt,whisker_end,show H ≫ evalAt _ 1 1 = _ from t]
    rfl
  · intro x
    obtain ⟨F,h,hF⟩ := k x
    change Good (MotRelationsCells.Transport.rawEdge
      ((MotRelations.Transport.whisker H E).app _ (f.app _ x).val))
    rw [← h]
    exact good_whisker_edge H F hF

theorem weakPull [A.Quasicategory] [B.Quasicategory]
    (L : A ⟶ B) (r : B ⟶ A) (H : A ⟶ Arr A)
    (s : H ≫ src A = 𝟙 A) (t : H ≫ tgt A = L ≫ r)
    (h : ∀ x, Good (L.app _ (component H x)))
    (K : B ⟶ Arr B) (a : K ≫ src B = 𝟙 B) (b : K ≫ tgt B = r ≫ L)
    (k : ∀ x, Good (component K x)) :
    Mot.WeakEquivalence (pull L E) := by
  have : (functors B E).KanComplex := coreKan
  have : (functors A E).KanComplex := coreKan
  have : (localFunctors L E).toSSet.KanComplex := fullKan _
  apply isoOfInverse _ (sectionMap L r E)
  · refine .symm _ _ (.rel _ _ ?_)
    have q := unitStep K _ a b (𝟙 (functors B E)) (fun x => by
      obtain ⟨F,hF⟩ := represented x.val
      exact ⟨F,hF,fun y => good_map F (k y)⟩)
    rw [pre_map,NatTrans.comp_app] at q
    exact q
  · refine .symm _ _ (.rel _ _ (stepFull ?_))
    have q := unitStep H _ s t (localFunctors L E).ι (fun x => by
      obtain ⟨F,hF,hg⟩ := here x
      exact ⟨F,hF,fun y => hg _ (h y)⟩)
    rw [pre_map,NatTrans.comp_app] at q
    exact q

end Cores
open Cores
namespace Localization
open Mot.MappingCore
variable {A B C : SSet.{u}}
variable {p : A ⟶ B}

theorem Data.weak [A.Quasicategory] [B.Quasicategory] (d : Data p) :
    Mot.WeakEquivalence (pull p E) :=
  weakPull p d.right d.unit d.start d.finish d.inverted d.counit d.left d.rightEnd d.good
end Localization

namespace Pre
open Opposite MotCategories MotCategories.Panels MotMappingCore
open MotCategories.Post (Hom ordered panel_decode read_eq)
variable {A B D : InfinityCategory.{u}} {m n l : SimplexCategory} {T : SSet.{u+1}}

def restrictLabel (g : A.val ⟶ B.val) (f : Label true B D m) : Label true A D m :=
  ⟨(_ ◁ g) ≫ f.val,by
    intro _ a x
    change Good (f.val.app _ (stdSimplex.objEquiv.symm a,g.app _ (A.val.σ 0 x)))
    rw [SSet.σ_naturality_apply]
    exact f.property rfl a _⟩

lemma restrictLabel_pre (g : A.val ⟶ B.val) (f : Label true B D m) (α : l ⟶ m) :
    restrictLabel (A := A) g (reindex α f) = reindex α (restrictLabel g f) := by
  apply Subtype.ext
  rfl
def restrictRecord (g : A.val ⟶ B.val) (R : Record true B D T) : Record true A D T where
  read {_ _} p z {_ _ _} h e v := restrictLabel (A := A) g (R.read p z h e v)
  horiz {_ _ _} p z {_ _ _} α h e v := by rw [R.horiz]
  vert {_ _ _} p z {_ _ _} α h e v := by rw [R.vert,restrictLabel_pre]
  front {_ _} p z {_ _ _ _ _ _} h g w j e u v := by rw [R.front p z h g w j e u v]
  back {_ _} p z {_ _ _ _ _ _} h g w j e u v := by rw [R.back p z h g w j e u v]

def act (D : InfinityCategory.{u}) {A B : InfinityCategory.{u}} (g : A.val ⟶ B.val) :
    Hom B D ⟶ Hom A D :=
  (decode true A D _).symm (restrictRecord (A := A) g (decode true B D _ (𝟙 _)))

lemma read_act (g : A.val ⟶ B.val) (f : T ⟶ Hom B D) :
    decode true A D T (f ≫ act (A := A) D g) = restrictRecord (A := A) g (decode true B D T f) := by
  have h : decode true A D _ (act (B := B) (A := A) D g) =
      restrictRecord (A := A) g (decode true B D _ (𝟙 _)) := Equiv.apply_symm_apply _ _
  apply rec_ext
  funext n m p z a b s u e v
  rw [decode_pre,h]
  change restrictLabel (A := A) g ((decode true B D _ (𝟙 _)).read p (f.app _ z) u e v) =
    restrictLabel (A := A) g ((decode true B D T f).read p z u e v)
  rw [← decode_pre,Category.comp_id]

/- Collapse the first two vertices. A flag crossing from 0 to 2 reads
the input label after applying g. The front law identifies this label
with the one on the upper interval before precomposition. -/
open Arrows (objs flat)
abbrev collapse := SimplexCategory.σ (0 : Fin 2)
abbrev height (i : Fin 3) := collapse.toOrderHom i
abbrev Data (B D : InfinityCategory.{u}) (i j : Fin 3) (m : SimplexCategory) :=
  Input true B D (height i) (height j) m

variable (g : A.val ⟶ B.val) (R : Record true B D T)
def factor (g : A.val ⟶ B.val) (i j : Fin 3) (f : Data B D i j m) (h : i ≤ j) :
    Label true (objs A B D i) (objs A B D j) m :=
  match i,j with
  | 0,0 => flat (A := A) (B := A) (𝟙 _)
  | 1,1 => flat (A := B) (B := B) (𝟙 _)
  | 2,2 => flat (A := D) (B := D) (𝟙 _)
  | 0,1 => flat (A := A) (B := B) g
  | 0,2 => restrictLabel (A := A) g (f rfl rfl)
  | 1,2 => f rfl rfl
  | 1,0 | 2,0 | 2,1 => False.elim (by revert h; decide)

variable {i j k : Fin 3}
lemma factor_unit (f : Data B D i i m) (h : i ≤ i) :
    (factor (A := A) g i i f h).val = snd _ _ := by fin_cases i <;> rfl

lemma factor_nat (f : Data B D i j m) (q : Data B D i j l) (h : i ≤ j) (α : l ⟶ m)
    (w : ∀ e v, q e v = reindex α (f e v)) :
    factor (A := A) g i j q h = reindex α (factor (A := A) g i j f h) := by
  fin_cases i <;> fin_cases j <;> try first | contradiction | rfl
  · exact (congrArg (restrictLabel (A := A) g) (w rfl rfl)).trans (restrictLabel_pre _ _ _)
  exact w rfl rfl

lemma factor_comp (f : Data B D i j m) (q : Data B D j k m) (r : Data B D i k m)
    (h : i ≤ j) (u : j ≤ k) (w : i ≤ k)
    (fr : ∀ e b v, r e v = q b v) (bk : ∀ e b v, r e v = f e b) :
    ∀ x, run (factor (A := A) g i k r w).val x = run (factor (A := A) g j k q u).val
      (run (factor (A := A) g i j f h).val x) := by
  obtain rfl|l := eq_or_lt_of_le h
  · have eq : r = q := funext fun e => funext fun v => fr e e v
    subst r
    rw [factor_unit]; exact fun _ => rfl
  obtain rfl|a := eq_or_lt_of_le u
  · have eq : r = f := funext fun e => funext fun v => bk e v v
    subst r
    rw [factor_unit]; exact fun _ => rfl
  obtain ⟨rfl,rfl,rfl⟩ := (show ∀ i j k : Fin 3, i < j → j < k → i = 0 ∧ j = 1 ∧ k = 2 by decide)
    i j k l a
  intro x
  change run (r rfl rfl).val (g.app _ x) = run (q rfl rfl).val (g.app _ x)
  rw [fr rfl rfl rfl]

variable (p : n ⟶ ⦋2⦌) (z : T.obj (op n))

def triangle : CoherentSimplex Quasicategory true n where
  ob i := objs A B D (p.toOrderHom i)
  act _ _ _ _ h := (factor (A := A) g _ _ (R.read (p ≫ collapse) z h) (ordered p h)).val
  inv _ _ _ _ h := (factor (A := A) g _ _ (R.read (p ≫ collapse) z h) (ordered p h)).property
  natural _ _ _ _ h _ α _ := congrArg Subtype.val
    (factor_nat (A := A) g _ _ (ordered p h) α (R.vert (p ≫ collapse) z α h))
  unit _ _ _ _ _ _ := by erw [factor_unit]; rfl
  comp _ _ _ _ _ _ _ h u w v := factor_comp (A := A) g _ _ _ _ _ _
    (R.front (p ≫ collapse) z h u w v) (R.back (p ≫ collapse) z h u w v)

lemma triangle_nat (α : l ⟶ n) :
    triangle (A := A) g R (α ≫ p) (T.map α.op z) =
      CoherentSimplex.restrict α (triangle (A := A) g R p z) := by
  refine eqActs rfl ?_
  intro i j k t h
  apply heq_of_eq
  have e : R.read ((α ≫ p) ≫ collapse) (T.map α.op z) h =
      R.read (p ≫ collapse) z (admissible_image α h) :=
    funext fun a => funext fun b => R.horiz (p ≫ collapse) z α h a b
  exact congrArg (fun f => (factor (A := A) g _ _ f (ordered (α ≫ p) h)).val) e

def diagram : Δ[2] ⊗ T ⟶ Categories.{u} where
  app _ := ↾fun x => triangle (A := A) g R (stdSimplex.objEquiv x.1) x.2
  naturality := by
    intro n k α
    ext x
    exact triangle_nat g R _ _ α.unop

variable (q : n ⟶ ⦋1⦌)
lemma short : triangle (A := A) g R (q ≫ SimplexCategory.δ 0) z = build q z R := by
  apply eqActs
  · funext i
    change objs A B D ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (q.toOrderHom i)) =
      side B D (q.toOrderHom i)
    generalize q.toOrderHom i = j
    change Fin 2 at j
    fin_cases j <;> rfl
  intro i j k t h
  have e : (q ≫ SimplexCategory.δ 0) ≫ collapse = q := by
    rw [Category.assoc,show SimplexCategory.δ 0 ≫ collapse = 𝟙 _ by
      ext i : 3; fin_cases i <;> rfl,Category.comp_id]
  have u := ordered (q ≫ SimplexCategory.δ 0) h
  have v := MotMappingEnriched.ordered q h
  generalize_proofs
  dsimp only [triangle,build]
  have step : ∀ (a b : Fin 2) (f : Data B D
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom a) ((SimplexCategory.δ (0 : Fin 3)).toOrderHom b) k)
      (y : Input true B D a b k) (u v),
      (∀ l r s t, f l r = y s t) →
      HEq (factor (A := A) g _ _ f u).val (entry _ _ y v).val := by
    intro a b f y l r w
    fin_cases a <;> fin_cases b <;> try first | contradiction | rfl
    exact heq_of_eq (congrArg Subtype.val (w rfl rfl rfl rfl))
  exact step _ _ _ _ u v (read_eq R z e h)

lemma long : triangle (A := A) g R (q ≫ SimplexCategory.δ 1) z = build q z (restrictRecord (A := A) g R) := by
  apply eqActs
  · funext i
    change objs A B D ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (q.toOrderHom i)) =
      side A D (q.toOrderHom i)
    generalize q.toOrderHom i = j
    change Fin 2 at j
    fin_cases j <;> rfl
  intro i j k t h
  have e : (q ≫ SimplexCategory.δ 1) ≫ collapse = q := by
    rw [Category.assoc,show SimplexCategory.δ 1 ≫ collapse = 𝟙 _ by
      ext i : 3; fin_cases i <;> rfl,Category.comp_id]
  have u := ordered (q ≫ SimplexCategory.δ 1) h
  have v := MotMappingEnriched.ordered q h
  generalize_proofs
  dsimp only [triangle,build]
  have step : ∀ (a b : Fin 2) (f : Data B D
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom a) ((SimplexCategory.δ (1 : Fin 3)).toOrderHom b) k)
      (y : Input true A D a b k) (u v),
      (∀ l r s t, restrictLabel (A := A) g (f l r) = y s t) →
      HEq (factor (A := A) g _ _ f u).val (entry _ _ y v).val := by
    intro a b f y l r w
    fin_cases a <;> fin_cases b <;> try first | contradiction | rfl
    exact heq_of_eq (congrArg Subtype.val (w rfl rfl rfl rfl))
  exact step _ _ _ _ u v (fun l r s t => congrArg (restrictLabel (A := A) g) (read_eq R z e h l r s t))

lemma last : triangle (A := A) g R (q ≫ SimplexCategory.δ 2) z =
    CoherentSimplex.restrict q (Arrows.arrow (A := A) (B := B) g) := by
  apply eqActs
  · funext i
    change objs A B D ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (q.toOrderHom i)) =
      side A B (q.toOrderHom i)
    generalize q.toOrderHom i = j
    change Fin 2 at j
    fin_cases j <;> rfl
  intro i j k t h
  have step : ∀ (a b : Fin 2) (f : Data B D
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom a) ((SimplexCategory.δ (2 : Fin 3)).toOrderHom b) k)
      (u v), HEq (factor (A := A) g _ _ f u).val (entry a b
        (fun _ _ => flat (m := k) (A := A) (B := B) g) v).val := by
    intro a b f u v
    fin_cases a <;> fin_cases b <;> first | contradiction | rfl
  exact step _ _ _ (ordered (q ≫ SimplexCategory.δ 2) h) (MotMappingEnriched.ordered q h)

lemma short_face (f : T ⟶ Hom B D) :
    curry (diagram (A := A) g (decode true B D T f)) ≫ edgeRestriction _ 0 =
    f ≫ forgetEndpoints _ _ := by
  apply uncurry_injective
  erw [edgeRestriction,uncurry_pre_app,uncurry_curry,← panel_decode]
  ext m x
  exact short _ _ _ _

lemma long_face (f : T ⟶ Hom B D) :
    curry (diagram (A := A) g (decode true B D T f)) ≫ edgeRestriction _ 1 =
    (f ≫ act (A := A) D g) ≫ forgetEndpoints _ _ := by
  apply uncurry_injective
  erw [edgeRestriction,uncurry_pre_app,uncurry_curry,← panel_decode (f ≫ act (A := A) D g)]
  rw [read_act (A := A) g f]
  ext m x
  exact long _ _ _ _

lemma last_face (f : T ⟶ Hom B D) :
    curry (diagram (A := A) g (decode true B D T f)) ≫ edgeRestriction _ 2 =
    SSet.const (Named ((SSet.yonedaEquiv (X := Categories) (n := ⦋1⦌)).symm (Arrows.arrow (A := A) (B := B) g))) := by
  apply uncurry_injective
  rw [edgeRestriction,uncurry_pre_app,uncurry_curry,constName,uncurry_natural_left,name,uncurry_curry]
  ext m x
  exact last _ _ _ _

open Compare (into raw up)
open MotCategoriesConservative (mapCore)
open Mot.SmallCategories (core)

def onCore (g : A.val ⟶ B.val) (D : InfinityCategory.{u}) :
    homCore B D ⟶ homCore A D := mapCore ((pre g).app D.val)

lemma pre_raw (g : A.val ⟶ B.val) (x : (up (homCore B D)).obj (op n)) :
    raw A D ((SSet.uliftFunctor.map (onCore (A := A) g D)).app _ x) =
      restrictLabel (A := A) g (raw B D x) := by
  apply Subtype.ext
  change _ ≫ uncurry (SSet.yonedaEquiv.symm ((onCore (A := A) g D).app _ x.down) ≫ _) = _
  rw [← SSet.yonedaEquiv_symm_comp,Category.assoc]
  change _ ≫ uncurry (SSet.yonedaEquiv.symm x.down ≫ (core _).ι ≫ (pre g).app D.val) = _
  rw [← Category.assoc,uncurry_pre_app]
  rfl

/-- The comparison intertwines the two precomposition maps. -/
lemma square (g : A.val ⟶ B.val) (D : InfinityCategory.{u}) :
    SSet.uliftFunctor.map (onCore (B := B) (A := A) g D) ≫ into A D =
      into B D ≫ act (A := A) D g := by
  apply (decode true A D _).injective
  rw [read_act]
  apply rec_ext
  funext n m p z a b s h e v
  rw [decode_pre,into,Equiv.apply_symm_apply,into,Equiv.apply_symm_apply]
  dsimp only [Compare.canonical,restrictRecord]
  rw [pre_raw,restrictLabel_pre]

end Pre

namespace Selection
open MotCategoriesConservative MotMappingCopowers
open scoped SSet.modelCategoryQuillen
variable {X Y : SSet.{u}}

lemma stepAt {a b : X ⟶ Y} (h : Step a b) (x : Vertex X) :
    Nonempty (Edge (a.app _ x) (b.app _ x)) := by
  obtain ⟨H,rfl,rfl⟩ := h
  let e : Edge (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) (X := (Δ[1] : SSet.{u})) :=
    Edge.mk (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) (by apply stdSimplex.objEquiv.injective; decide) (by apply stdSimplex.objEquiv.injective; decide)
  let b := e.map (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫ H)
  refine ⟨Edge.mk b.edge (b.src_eq.trans ?_) (b.tgt_eq.trans ?_)⟩
  all_goals
    apply congrArg (H.app _)
    apply Prod.ext
    · exact constVertex (A := 𝟙_ SSet) x PUnit.unit
    · rfl

/-- An inverse up to homotopy restricts to the full preimage of any
collection of vertices closed under paths. -/
lemma selected [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (hf : Mot.WeakEquivalence f)
    (Q : Vertex X → Prop) (P : Vertex Y → Prop)
    (s : ∀ {a b}, Edge a b → P a → P b)
    (e : ∀ x, Q x ↔ P (f.app _ x)) :
    ∃ k : (fullPart Q).toSSet ⟶ (fullPart P).toSSet,
      Mot.WeakEquivalence k ∧ k ≫ (fullPart P).ι = (fullPart Q).ι ≫ f := by
  obtain ⟨r,h,t⟩ := inverse f hf
  let k := toFull P ((fullPart Q).ι ≫ f) fun x => (e _).mp (here x)
  let l := toFull Q ((fullPart P).ι ≫ r) fun y => (e _).mpr (s (stepAt h y.val).some (here y))
  have := fullKan Q
  have := fullKan P
  refine ⟨k,isoOfInverse k l (.symm _ _ (.rel _ _ (stepFull ?_)))
    (.symm _ _ (.rel _ _ (stepFull ?_))),rfl⟩
  · obtain ⟨H,u,v⟩ := t
    exact ⟨((fullPart Q).ι ▷ _) ≫ H,by rw [ι₀_comp_assoc,u]; rfl,
      by rw [ι₁_comp_assoc,v]; rfl⟩
  · obtain ⟨H,u,v⟩ := h
    exact ⟨((fullPart P).ι ▷ _) ≫ H,by rw [ι₀_comp_assoc,u]; rfl,
      by rw [ι₁_comp_assoc,v]; rfl⟩

open MotCategories.Compare (up)
def liftFull (Q : Vertex X → Prop) :
    up (fullPart Q).toSSet ≅ (fullPart (A := up X) fun x => Q x.down).toSSet where
  hom := {app _ := ↾fun x => ⟨⟨x.down.val⟩,x.down.property⟩
          naturality := by intros; rfl}
  inv := {app _ := ↾fun x => ⟨⟨x.val.down,x.property⟩⟩
          naturality := by intros; rfl}
  hom_inv_id := by rfl
  inv_hom_id := by rfl

lemma higher [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (hf : Mot.WeakEquivalence f) :
    Mot.WeakEquivalence (SSet.uliftFunctor.{u+1,u}.map f) := by
  have := MotMappingEnriched.liftKan X
  have := MotMappingEnriched.liftKan Y
  obtain ⟨r,⟨H,s,t⟩,⟨K,u,v⟩⟩ := inverse f hf
  apply isoOfInverse _ (SSet.uliftFunctor.map r)
  · refine .symm _ _ (.rel _ _ ⟨addInterval K,?_,?_⟩)
    · exact congrArg SSet.uliftFunctor.map u
    · exact congrArg SSet.uliftFunctor.map v
  · refine .symm _ _ (.rel _ _ ⟨addInterval H,?_,?_⟩)
    · exact congrArg SSet.uliftFunctor.map s
    · exact congrArg SSet.uliftFunctor.map t

end Selection
namespace Vertices
open Opposite MotCategories MotCategories.Panels MotCategories.Compare MotCategories.Arrows
open MotMappingCore Mot.SmallCategories
variable {A B D : InfinityCategory.{u}}

lemma flat_raw (x : Vertex (up (homCore A D))) (F : A.val ⟶ D.val) (h : Named F = x.down.val) :
    raw A D ((up (homCore A D)).map (⦋1⦌.const ⦋0⦌ 0).op x) = flat (A := A) (B := D) F := by
  apply Subtype.ext
  change (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm ((homCore A D).map (⦋1⦌.const ⦋0⦌ 0).op x.down) ≫ (core _).ι) = _
  have e : SSet.yonedaEquiv.symm ((homCore A D).map (⦋1⦌.const ⦋0⦌ 0).op x.down) ≫ (core _).ι =
      SSet.const (Named F) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,h]
    rfl
  rw [e,constName,name,uncurry_natural_left,uncurry_curry]
  rfl

/-- The record of a degenerate parameter yields exactly the edge of F. -/
lemma build_const (x : Vertex (up (homCore A D))) (F : A.val ⟶ D.val) (h : Named F = x.down.val) :
    build (𝟙 ⦋1⦌) ((up (homCore A D)).map (⦋1⦌.const ⦋0⦌ 0).op x) (Compare.canonical A D) =
      Arrows.arrow (A := A) (B := D) F := by
  refine eqActs rfl ?_
  intro a b m s u
  apply heq_of_eq
  dsimp only [build,Arrows.arrow]
  have e : (Compare.canonical A D).read (𝟙 ⦋1⦌) ((up (homCore A D)).map (⦋1⦌.const ⦋0⦌ 0).op x) u =
      fun _ _ => flat (m := m) (A := A) (B := D) F := by
    funext i j
    dsimp only [Compare.canonical]
    rw [flat_raw x F h]
    rfl
  rw [e]
  rfl

lemma into_edge (x : Vertex (up (homCore A D))) (F : A.val ⟶ D.val) (h : Named F = x.down.val) :
    Interface.rawEdge (((into A D).app _ x).val.2) = Arrows.arrow (A := A) (B := D) F := by
  let t := into A D ≫ forgetEndpoints _ _
  have w : uncurry t = (panel (Compare.canonical A D)).H := by
    unfold t
    rw [← Post.panel_decode,into,Equiv.apply_symm_apply]
  change SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) (t.app _ x))) = _
  rw [← const_comp (X := 𝟙_ SSet) x t,uncurry_natural_left,w]
  exact build_const x F h

end Vertices
namespace Selection
open MotCategoriesConservative MotMappingCopowers
open scoped SSet.modelCategoryQuillen
variable {X Y Z : SSet.{u}}

/-- Descend a factorization through a full subspace along a weak equivalence. -/
lemma descend [X.KanComplex] [Y.KanComplex] [Z.KanComplex]
    (P : Vertex Z → Prop) (s : ∀ {a b}, Edge a b → (P a ↔ P b))
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ (fullPart P).toSSet)
    (hf : Mot.WeakEquivalence f) (hk : Mot.WeakEquivalence k)
    (e : f ≫ g = k ≫ (fullPart P).ι) :
    ∃ w : Y ⟶ (fullPart P).toSSet, Mot.WeakEquivalence w ∧ w ≫ (fullPart P).ι = g := by
  obtain ⟨r,⟨H,l,t⟩,_⟩ := inverse f hf
  have h : Step g (r ≫ k ≫ (fullPart P).ι) := by
    refine ⟨H ≫ g,by rw [← Category.assoc,l,Category.id_comp],?_⟩
    rw [← Category.assoc,t,Category.assoc,e]
  let w := toFull P g fun y => (s (stepAt h y).some).mpr (here (k.app _ (r.app _ y)))
  have eq : f ≫ w = k := (cancel_mono (fullPart P).ι).mp e
  have := fullKan P
  exact ⟨w,MotYoneda.Points.weakPreCancel hf (eq.symm ▸ hk),rfl⟩
end Selection

namespace PreStable
variable {P : SSet.{u}}
open SSet.HomotopyCategory MotMappingPointwise
open MotRelationsCells.Classes (encode encode_end read_encode)
variable {D : SSet.{u}}
open MotRelationsCells.Classes (read_square)
open MotRelationsCells.Transport (rawEdge raw_src raw_tgt raw_named)
open MotRelations.Transport (pre_named)

set_option maxHeartbeats 320000 in
lemma goodTransfer {x y : Vertex (Arr D)} (e : Edge x y) (he : Good e.edge)
    (hx : Good (rawEdge x)) : Good (rawEdge y) := by
  let a : Edge ((src D).app _ x) ((tgt D).app _ x) := ⟨rawEdge x,raw_src x,raw_tgt x⟩
  let b : Edge ((src D).app _ y) ((tgt D).app _ y) := ⟨rawEdge y,raw_src y,raw_tgt y⟩
  have h := read_square (encode e.edge) a (e.map (tgt D)) (e.map (src D)) b
    (by rw [(encode_end e).1]; rfl)
    (by
      change readSimplex (encode e.edge ≫ act (tgt D)) = _
      rw [readAct]
      exact congrArg ((tgt D).app _) (read_encode e.edge))
    (by
      change readSimplex (encode e.edge ≫ act (src D)) = _
      rw [readAct]
      exact congrArg ((src D).app _) (read_encode e.edge))
    (by rw [(encode_end e).2]; rfl)
  have := (good_iff a).mp hx
  have := (good_iff (e.map (src D))).mp (good_map (src D) he)
  have := (good_iff (e.map (tgt D))).mp (good_map (tgt D) he)
  apply (good_iff b).mpr
  apply (isIso_comp_left_iff (homMk (e.map (src D))) _).mp
  rw [← h]
  infer_instance

lemma goodCongr [D.Quasicategory] {F G : P ⟶ D} (h : NaturallyEquivalent F G)
    (a : Relations.Arrow P) (hf : Good (F.app _ a)) : Good (G.app _ a) := by
  obtain ⟨i⟩ := h
  obtain ⟨e,k⟩ := representative i.hom
  have he : Good e.edge := (good_iff e).mpr (by rw [k]; exact ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩)
  let r := (pre (SSet.yonedaEquiv.symm a)).app D
  have hr (U : P ⟶ D) : rawEdge (r.app _ (Named U)) = U.app _ a := by
    rw [show r.app _ (Named U) = _ from pre_named _ U,
      SSet.yonedaEquiv_symm_comp,raw_named]
  rw [← hr F] at hf
  rw [← hr G]
  exact goodTransfer (e.map r) (good_map r he) hf
open MotCategories.Arrows Components
open MotRelationsCells.Classes (asEdge asEdge_rel)
variable {A B : Vertex Categories.{u}}
lemma edgeEq {f g : Edge A B} (h : homMk f = homMk g) :
    NaturallyEquivalent (edgeMap f) (edgeMap g) := by
  have : Categories.{u}.Quasicategory := MotCategoriesQuasi.quasi
  obtain ⟨s⟩ := triangle f (Edge.id B) g (by rw [homMk_id,Category.comp_id,h])
  have k := edgeMap_comp s
  rwa [edgeMap_id,Category.comp_id] at k

lemma stable (p : Edge A B) (D : Vertex Categories.{u}) :
    ∀ {a b : Vertex (mappingSpace A D)}, Edge a b → (Eligible p D a.val.2 ↔ Eligible p D b.val.2) := by
  intro a b e
  have : (underlying D).Quasicategory := (D.ob 0).property
  have eq (x : Vertex (mappingSpace A D)) : (asEdge x).edge = rawEdge x.val.2 := by
    change MotRelationsCells.Classes.readSimplex (SSet.const x ≫ forgetEndpoints _ _) = _
    rw [const_comp]
    rfl
  have k := edgeEq (asEdge_rel e)
  constructor
  · intro ha f hf w hw
    have r : f = asEdge b := Edge.ext (hf.trans (eq b).symm)
    subst f
    exact goodCongr k w (ha _ (eq a) w hw)
  · intro hb f hf w hw
    have r : f = asEdge a := Edge.ext (hf.trans (eq a).symm)
    subst f
    exact goodCongr ⟨k.some.symm⟩ w (hb _ (eq b) w hw)
end PreStable

namespace Vertices
open MotCategories MotCategories.Panels MotCategories.Compare MotCategories.Arrows
open MotCategoriesConservative (fullPart)
open Components
variable {A B D : InfinityCategory.{u}}

def chosen (p : Edge (point A) (point B)) (D : InfinityCategory.{u}) (x : Vertex (Post.Hom A D)) :=
  Eligible p (point D) x.val.2

def allowed (p : Edge (point A) (point B)) (D : InfinityCategory.{u})
    (x : Vertex (homCore A D)) := ∃ F, Named F = x.val ∧ sends (edgeMap p) F

/-- Test the predicate on the actual arrow of the coherent nerve. -/
lemma criterion (p : Edge (point A) (point B)) (D : InfinityCategory.{u})
    (x : Vertex (up (homCore A D))) :
    allowed p D x.down ↔ chosen p D ((into A D).app _ x) := by
  constructor
  · rintro ⟨F,h,hF⟩ f hf
    have k : f = Arrows.edge (A := A) (B := D) F := Edge.ext (hf.trans (into_edge x F h))
    subst f
    exact hF
  · intro h
    obtain ⟨F,hF⟩ := represented x.down.val
    exact ⟨F,hF,h (Arrows.edge (A := A) (B := D) F) (into_edge x F hF).symm⟩

open scoped SSet.modelCategoryQuillen
lemma restricted (p : Edge (point A) (point B)) (D : InfinityCategory.{u}) :
    ∃ k : up (localFunctors (edgeMap p) D.val).toSSet ⟶ (fullPart (chosen p D)).toSSet,
      Mot.WeakEquivalence k ∧
      k ≫ (fullPart (chosen p D)).ι =
        SSet.uliftFunctor.map (localFunctors (edgeMap p) D.val).ι ≫ into A D := by
  have : (homCore A D).KanComplex := (homObj A D).property
  have := MotMappingEnriched.liftKan (homCore A D)
  have := Post.kan A D
  obtain ⟨k,hk,ek⟩ := Selection.selected (into A D) (intoWeak A D)
    (fun x => allowed p D x.down) (chosen p D)
    (fun e => (PreStable.stable p (point D) e).mp) (criterion p D)
  refine ⟨_,weakPre (Selection.liftFull (allowed p D)) hk,?_⟩
  erw [Category.assoc,ek]
  rfl

open GeoVolumeTwo.MotInversionDescent.Localization (Data)
lemma weakAct (p : Edge (point A) (point B)) (D : InfinityCategory.{u}) (d : Data (edgeMap p)) :
    ∃ w : Post.Hom B D ⟶ (fullPart (chosen p D)).toSSet,
      Mot.WeakEquivalence w ∧ w ≫ (fullPart (chosen p D)).ι =
        Pre.act (A := A) (B := B) D (edgeMap p) := by
  have : A.val.Quasicategory := A.property
  have : B.val.Quasicategory := B.property
  have : D.val.Quasicategory := D.property
  have : (homCore A D).KanComplex := (homObj A D).property
  have : (homCore B D).KanComplex := (homObj B D).property
  have := MotMappingEnriched.liftKan (homCore B D)
  have := Post.kan A D
  have := Post.kan B D
  have : (localFunctors (edgeMap p) D.val).toSSet.KanComplex :=
    fullKan (allowed p D)
  obtain ⟨k,hk,ek⟩ := restricted p D
  have h : Mot.WeakEquivalence (pull (edgeMap p) D.val) :=
    GeoVolumeTwo.MotInversionDescent.Localization.Data.weak (A := A.val) (B := B.val) d
  apply Selection.descend (chosen p D) (PreStable.stable p (point D)) (into B D) _
    (SSet.uliftFunctor.map (pull (edgeMap p) D.val) ≫ k) (intoWeak B D)
  · have := MotMappingEnriched.liftKan (localFunctors (edgeMap p) D.val).toSSet
    have := fullKan (chosen p D)
    exact MotYoneda.Points.weakComp (Selection.higher (X := homCore B D) _ h) hk
  erw [← Pre.square,Category.assoc,ek]
  rfl

lemma forPoints (p : Edge (point A) (point B)) (d : Data (edgeMap p)) (D : InfinityCategory.{u}) :
    Relative.Classifies (point A) (point B) (point D)
      (Named (SSet.yonedaEquiv.symm p.edge)) (Eligible p (point D)) := by
  obtain ⟨w,hw,ew⟩ := weakAct p D d
  have eq : Arrows.arrow (A := A) (B := B) (edgeMap p) = p.edge := by
    have a : p.edge.ob 0 = A := congrArg (fun x : Vertex Categories => x.ob 0) p.src_eq
    have b : p.edge.ob 1 = B := congrArg (fun x : Vertex Categories => x.ob 0) p.tgt_eq
    obtain ⟨e,es,et⟩ := p
    change (e : Simplex 1).ob 0 = A at a
    change (e : Simplex 1).ob 1 = B at b
    subst A B
    exact (Arrows.normal e).symm
  refine ⟨w,curry (Pre.diagram (A := A) (edgeMap p) (decode true B D _ (𝟙 _))),hw,?_,?_,?_⟩
  · erw [Pre.last_face,eq]
  · erw [Pre.short_face,Category.id_comp]
    rfl
  · erw [Pre.long_face,Category.id_comp,← ew,Category.assoc]
end Vertices

namespace Components
open MotCategories.Arrows MotCategories.Panels
theorem precomposition : Precomposition.{u} := by
  intro A B
  rw [vertex A,vertex B]
  intro p d D
  rw [vertex D]
  exact Vertices.forPoints p d _
end Components
end GeoVolumeTwo.MotInversionDescent
