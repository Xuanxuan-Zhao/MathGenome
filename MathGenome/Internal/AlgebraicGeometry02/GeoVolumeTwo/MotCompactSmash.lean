import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactSmash
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashRetraction
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashTerminal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompact
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSite
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSmashRetraction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSmashTerminal
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotCompactSmash
open Mot Mot.CompactSmash Mot.CompactGeneration Mot.Motivic Mot.Pointed MotCompact
variable {A C : SSet.{u+1}}

lemma quasi (h : Presentable.{u+1,u} C) : C.Quasicategory := by
  obtain ⟨⟨_,hc,_⟩,_⟩ := h
  exact hc

lemma finiteClosed (h : Presentable.{u+1,u} C) : FiniteClosed C := by
  have := quasi h
  exact MotFiltered.compactClosure.{u+1,u} _ Cardinal.isRegular_aleph0 C h.2

lemma byPieces (h : Presentable.{u+1,u} C) (j : A ⟶ C) (g : Generates j)
    (x : Vertex C) : Presentation {y | FiniteColimitOf j y} x := by
  have := quasi h
  obtain ⟨K,hK,f,hf,c,hc,rfl⟩ := g x
  have existsCol (i : Pieces K) : ∃ d, IsColimit (i.val.ι ≫ f) d := by
    have := i.property
    exact h.2 _ (by infer_instance) _
  choose d hd using existsCol
  obtain ⟨r,z,hz,hr,he⟩ := MotCompactAssembly.Assembly.optimal f d hd
  obtain ⟨t,ht,et⟩ := MotCompactAssembly.Compose.assembled f c hc r z hz hr
  refine ⟨_,nerveSmall (piecesSmall hK),piecesFiltered K,r,?_,t,ht,et⟩
  intro i
  rw [he]
  let a : Pieces K := nerveEquiv i
  exact ⟨_,(finiteBelow _).mpr a.property,a.val.ι ≫ f,
    fun v => hf (a.val.ι.app _ v),d a,hd a,rfl⟩

lemma retractFinite (h : Presentable.{u+1,u} C) (j : A ⟶ C) (g : Generates j)
    (x : Vertex C) (hx : Compact.{u+1,u} x) :
    ∃ y, FiniteColimitOf j y ∧ RetractsFrom x y := by
  have := quasi h
  obtain ⟨J,s,k,f,hf,c,hc,rfl⟩ := byPieces h j g x
  obtain ⟨i,hi⟩ := retractAt f c (hx _ s k f c hc)
  exact ⟨_,hf i,hi⟩

lemma leftCompact [A.Quasicategory] [C.Quasicategory] {L : A ⟶ C} {R : C ⟶ A}
    (ha : Adj L R) (hf : PreservesFiltered R) (x : Vertex A) (hx : Compact.{u+1,u} x) :
    Compact.{u+1,u} (L.app _ x) := by
  obtain ⟨η,_,_,h⟩ := ha
  obtain ⟨c,hc,he,hi⟩ := h x
  have hu := (MotYoneda.initial_iff_pointAction x R c).mp hi
  rw [hc,he] at hu
  exact compactOfUniversal R _ x (η.app _ x) hu hf hx

open MotMappingCore MonoidalClosed

lemma voidUnique {T : SSet.{u+1}} (a b : T ⟶ Mapping Motivic.Void C) : a = b := by
  apply uncurry_injective
  ext n x
  have z := x.1.property
  generalize x.1.val = t at z
  rw [SSet.boundary_zero] at z
  exact False.elim z

def emptyDiagram (C : SSet.{u+1}) : Motivic.Void ⟶ C :=
  (show Limits.IsInitial Motivic.Void from by unfold Motivic.Void; rw [SSet.boundary_zero]; exact
    SSet.Subcomplex.isInitialBot).to C

def emptyIso (C : SSet.{u+1}) : C ≅ cocones (emptyDiagram C) where
  hom := makePath (𝟙 _) (snd _ _ ≫ fixedDiagram (emptyDiagram C))
    ⟨voidUnique _ _,voidUnique _ _⟩
  inv := first _ _
  hom_inv_id := rfl
  inv_hom_id := by
    apply over_ext
    · rfl
    · apply uncurry_injective
      apply voidUnique

lemma spanVertices (v : Vertex Span.{u}) :
    v = Span.δ 1 (SSet.yonedaEquiv (branch 2 (by decide))) ∨
    v = Span.δ 0 (SSet.yonedaEquiv (branch 2 (by decide))) ∨
    v = Span.δ 0 (SSet.yonedaEquiv (branch 1 (by decide))) := by
  have h : ∀ a b : Vertex Span.{u}, SSet.stdSimplex.obj₀Equiv a.val =
      SSet.stdSimplex.obj₀Equiv b.val → a = b :=
    fun _ _ e => Subtype.ext (SSet.stdSimplex.obj₀Equiv.injective e)
  generalize he : SSet.stdSimplex.obj₀Equiv v.val = i
  fin_cases i
  · exact .inl (h _ _ he)
  · exact .inr (.inl (h _ _ he))
  · exact .inr (.inr (h _ _ he))

lemma atBranch (f : Span ⟶ C) (i : Fin 3) (h : i ≠ 0) (j : Fin 2) :
    f.app _ (Span.δ j (SSet.yonedaEquiv (branch i h))) =
      C.δ j (SSet.yonedaEquiv (branch i h ≫ f)) := by
  rw [SSet.δ_naturality_apply]
  apply congrArg
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

lemma cofiberExists (h : Presentable.{u+1,u} C) (a : C _⦋1⦌)
    (z : Vertex C) (hz : Initial z) (b : SSet.Edge (C.δ 1 a) z) :
    ∃ t, Cofiber a t := by
  obtain ⟨f,l,r⟩ := SSet.horn₂₀.isPushout.exists_desc (SSet.yonedaEquiv.symm a)
    (SSet.yonedaEquiv.symm b.edge) (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm,b.src_eq])
  obtain ⟨c,hc⟩ := h.2 _ (by infer_instance) f
  refine ⟨_,f,?_,?_,c,hc,rfl⟩
  · exact (congrArg SSet.yonedaEquiv l).trans (Equiv.apply_symm_apply _ _)
  · have e : SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = b.edge :=
      (congrArg SSet.yonedaEquiv r).trans (Equiv.apply_symm_apply _ _)
    rw [e,b.tgt_eq]
    exact hz
lemma compactInitial (h : FiniteClosed C) (z : Vertex C) (hz : Initial z)
    (hv : Filtered.Below Cardinal.aleph0.{u} Motivic.Void.{u}) : Compact.{u+1,u} z := by
  apply h _ hv (emptyDiagram C) _ ((emptyIso C).hom.app _ z)
  · exact initialIso (emptyIso C) z hz
  · intro v
    have a := v.property
    generalize v.val = t at a
    rw [SSet.boundary_zero] at a
    exact False.elim a

lemma cofiberCompact (h : FiniteClosed C)
    (hv : Filtered.Below Cardinal.aleph0.{u} Motivic.Void.{u})
    (hs : Filtered.Below Cardinal.aleph0.{u} Span.{u})
    (a : C _⦋1⦌) (l : Compact.{u+1,u} (C.δ 1 a)) (r : Compact.{u+1,u} (C.δ 0 a))
    (t : Vertex C) (ht : Cofiber a t) : Compact.{u+1,u} t := by
  obtain ⟨f,e,hz,c,hc,rfl⟩ := ht
  refine h _ hs f ?_ c hc
  intro i
  rcases spanVertices i with rfl|rfl|rfl
  · rw [atBranch,e]; exact l
  · rw [atBranch,e]; exact r
  · rw [atBranch]; exact compactInitial h _ hz hv
open SSet.HomotopyCategory
lemma retractIso {x y z : Vertex C} (i : mk x ⟶ mk z) (r : mk z ⟶ mk x)
    (j : mk y ⟶ mk z) (s : mk z ⟶ mk y) (a : i ≫ r = 𝟙 _) (b : j ≫ s = 𝟙 _)
    (h : r ≫ i = s ≫ j) : Nonempty (mk x ≅ mk y) := by
  refine ⟨⟨i ≫ s,j ≫ r,?_,?_⟩⟩
  · rw [Category.assoc,← Category.assoc s,← h,← Category.assoc,← Category.assoc,a,
      Category.id_comp,a]
  · rw [Category.assoc,← Category.assoc r,h,← Category.assoc,← Category.assoc,b,
      Category.id_comp,b]

lemma representatives (G : Set (Vertex C)) (hs : Small.{u} G)
    (hm : ∀ z ∈ G, Small.{u} (mk z ⟶ mk z))
    (hr : ∀ x, Compact.{u+1,u} x → ∃ z ∈ G, RetractsFrom x z) :
    ∃ H : Set (Vertex C), Small.{u} H ∧ (∀ x ∈ H, Compact.{u+1,u} x) ∧
      ∀ x, Compact.{u+1,u} x → ∃ y ∈ H, Nonempty (mk x ≅ mk y) := by
  classical
  let D := Σ z : G, mk z.val ⟶ mk z.val
  have : ∀ z : G, Small.{u} (mk z.val ⟶ mk z.val) := fun z => hm _ z.property
  have : Small.{u} D := by unfold D; infer_instance
  let Splits (d : D) (x : Vertex C) := Compact.{u+1,u} x ∧
    ∃ (i : mk x ⟶ mk d.1.val) (r : mk d.1.val ⟶ mk x), i ≫ r = 𝟙 _ ∧ r ≫ i = d.2
  let E := {d : D // ∃ x, Splits d x}
  let pick (e : E) := e.property.choose
  refine ⟨Set.range pick, inferInstance, ?_, ?_⟩
  · rintro _ ⟨e,rfl⟩
    exact e.property.choose_spec.1
  intro x hx
  obtain ⟨z,hz,i,r,h⟩ := hr x hx
  let e : E := ⟨⟨⟨z,hz⟩,r ≫ i⟩,x,hx,i,r,h,rfl⟩
  obtain ⟨j,s,a,b⟩ := e.property.choose_spec.2
  exact ⟨pick e,⟨e,rfl⟩,retractIso i r j s h a b.symm⟩

lemma mapRetract (F : A ⟶ C) {x y : Vertex A} (h : RetractsFrom x y) :
    RetractsFrom (F.app _ x) (F.app _ y) := by
  obtain ⟨i,r,a⟩ := h
  let f := SSet.mapHomotopyCategory F
  exact ⟨f.map i,f.map r,(f.map_comp i r).symm.trans ((congrArg f.map a).trans (f.map_id _))⟩

def RetractClosed (C : SSet.{u+1}) : Prop :=
  ∀ x y : Vertex C, RetractsFrom x y → Compact.{u+1,u} y → Compact.{u+1,u} x

lemma compactImage (hf : FiniteClosed C) (hr : RetractClosed C) (j : A ⟶ C)
    (h : ∀ x, Compact.{u+1,u} x → ∃ y, FiniteColimitOf j y ∧ RetractsFrom x y)
    (F : C ⟶ C) (hp : Relations.Preserves.{u+1,u} F)
    (hg : ∀ a : Vertex A, Compact.{u+1,u} (F.app _ (j.app _ a))) :
    ∀ x, Compact.{u+1,u} x → Compact.{u+1,u} (F.app _ x) := by
  intro x hx
  obtain ⟨y,⟨K,hK,f,hf',c,hc,rfl⟩,r⟩ := h x hx
  have := (finiteBelow K).mp hK
  obtain ⟨d,hd,hl⟩ := hp K (by infer_instance) f c hc
  apply hr _ _ (mapRetract F r)
  have e : apex _ d = F.app _ (apex _ c) := hd.1
  rw [← e]
  apply hf K hK _ _ d hl
  intro i
  obtain ⟨a,ha⟩ := hf' i
  change Compact.{u+1,u} (F.app _ (f.app _ i))
  rw [ha]
  exact hg a

namespace Precomposition
open MotMappingCore Pointwise Comparison Mot.MappingUniversal MotMappingCopowers
open MonoidalClosed SSet SSet.HomotopyCategory
variable {D J T : SSet.{u+1}} {x y : Vertex D}

abbrev Family (x : Vertex D) (g : J ⟶ D) := paths (SSet.const x) g

def constant {n : ℕ} (e : D _⦋n⦌) (T : SSet.{u+1}) : T ⟶ Mapping Δ[n] D :=
  curry (fst _ _ ≫ SSet.yonedaEquiv.symm e)

lemma constPre {U : SSet.{u+1}} {n : ℕ} (e : D _⦋n⦌) (a : U ⟶ T) :
    a ≫ constant e T = constant e U := by
  apply uncurry_injective
  rw [constant,constant,uncurry_natural_left,uncurry_curry,uncurry_curry]
  rfl

lemma face (e : D _⦋2⦌) (i : Fin 3) :
    constant e T ≫ edgeRestriction D i = constant (D.δ i e) T := by
  apply uncurry_injective
  rw [constant,constant,edgeRestriction,uncurry_pre_app,uncurry_curry,uncurry_curry,
    ← stdSimplex.δ_comp_yonedaEquiv_symm]
  rfl

lemma endpoint (e : D _⦋1⦌) (i : Fin 2) :
    constant e T ≫ evalAt D 1 i.rev = SSet.const (D.δ i e) := by
  rw [← end_uncurry,constant,uncurry_curry,← Category.assoc]
  have h : Mot.MappingCore.atEnd i.rev T ≫ fst _ _ =
      SSet.const (X := T) (stdSimplex.obj₀Equiv.symm i.rev) := rfl
  rw [h,const_comp]
  congr 1
  have t := congrArg SSet.yonedaEquiv
    (stdSimplex.δ_comp_yonedaEquiv_symm e i)
  rw [Equiv.apply_symm_apply] at t
  rw [← t]
  apply SSet.yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp,Equiv.symm_apply_apply]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  fin_cases i <;> decide

lemma constId (x : Vertex D) :
    constant (D.σ 0 x) T = curry (SSet.const x) := by
  apply uncurry_injective
  rw [constant,uncurry_curry,uncurry_curry,← stdSimplex.σ_comp_yonedaEquiv_symm,
    yonedaEquiv_symm_zero,comp_const,comp_const]

structure Action (g : J ⟶ D) (e : Edge x y) where
  map : Family y g ⟶ Family x g
  over : map ≫ base _ _ = base _ _
  tri : Family y g ⟶ Tri D
  left : tri ≫ edgeRestriction D 2 = constant e.edge _
  right : tri ≫ edgeRestriction D 0 = leg _ _
  diag : tri ≫ edgeRestriction D 1 = map ≫ leg _ _

lemma action [D.Quasicategory] (g : J ⟶ D) (e : Edge x y) : Nonempty (Action g e) := by
  let a := 𝟙 (Family y g)
  have hs : leg (SSet.const y) g ≫ src D = SSet.const y := by
    simpa only [a,Category.id_comp,comp_const] using (endsOf a).1
  obtain ⟨t,l,r⟩ := Comparison.compose (constant e.edge _) (leg (SSet.const y) g)
    (by rw [hs,show tgt D = evalAt D 1 (0 : Fin 2).rev from rfl,endpoint,e.tgt_eq])
  refine ⟨⟨pack (base (SSet.const y) g) (t ≫ edgeRestriction D 1) ?_ ?_,rfl,t,l,r,rfl⟩⟩
  · rw [(faceEnds t).1,l,comp_const,show src D = evalAt D 1 (1 : Fin 2).rev from rfl,
      endpoint,e.src_eq]
  · rw [(faceEnds t).2.1,r]
    exact (endsOf a).2

lemma compare [D.Quasicategory] (g : J ⟶ D) {a b : T ⟶ Family x g}
    (p : a ≫ base _ _ = b ≫ base _ _) (t v : T ⟶ Tri D)
    (l : t ≫ edgeRestriction D 2 = v ≫ edgeRestriction D 2)
    (r : t ≫ edgeRestriction D 0 = v ≫ edgeRestriction D 0)
    (h : t ≫ edgeRestriction D 1 = a ≫ leg _ _)
    (k : v ≫ edgeRestriction D 1 = b ≫ leg _ _) : Step a b := by
  have := rimMono T
  obtain ⟨z,zl,zr,hz⟩ := liftSpine (T ◁ ∂Δ[1].ι)
    (fst _ _ ≫ t ≫ edgeRestriction D 2) (fst _ _ ≫ t ≫ edgeRestriction D 0)
    (MotKan.both t v) (by rw [Category.assoc,Category.assoc (fst _ _) (t ≫ edgeRestriction _ 0),(faceEnds t).2.2])
    (MotKan.both_ext rfl l.symm) (MotKan.both_ext rfl r.symm)
  have a₀ : ι₀ ≫ z = t := congrArg (MotKan.ins T 0 ≫ ·) hz
  have a₁ : ι₁ ≫ z = v := congrArg (MotKan.ins T 1 ≫ ·) hz
  let m := fst T Δ[1] ≫ a ≫ base _ _
  refine ⟨pack m (z ≫ edgeRestriction D 1) ?_ ?_,over_ext rfl ?_,over_ext p ?_⟩
  · rw [(faceEnds z).1,zl,Category.assoc,← (faceEnds t).1,h,
      (endsOf a).1,← Category.assoc]
  · rw [(faceEnds z).2.1,zr,Category.assoc,← (faceEnds t).2.1,h,
      (endsOf a).2,← Category.assoc]
  · exact (Category.assoc _ z _).symm.trans ((congrArg (· ≫ edgeRestriction D 1) a₀).trans h)
  · exact (Category.assoc _ z _).symm.trans ((congrArg (· ≫ edgeRestriction D 1) a₁).trans k)

lemma applyFace {B : SSet.{u+1}} (t : T ⟶ Tri D) (p : D ⟶ B) (i : Fin 3) :
    (t ≫ (ihom Δ[2]).map p) ≫ edgeRestriction B i = (t ≫ edgeRestriction D i) ≫ act p := by
  rw [Category.assoc,Category.assoc,edgeRestriction,edgeRestriction,act,
    ← NatTrans.naturality]

lemma natural [C.Quasicategory] {g : J ⟶ D} {k : T ⟶ C} {e : Edge x y}
    (F : D ⟶ C) (p : J ⟶ T)
    (a : Family y g ⟶ Family (F.app _ y) k) (b : Family x g ⟶ Family (F.app _ x) k)
    (ap : a ≫ base _ _ = base _ _ ≫ p) (bp : b ≫ base _ _ = base _ _ ≫ p)
    (al : a ≫ leg _ _ = leg _ _ ≫ act F) (bl : b ≫ leg _ _ = leg _ _ ≫ act F)
    (u : Action g e) (v : Action k (e.map F)) :
    Step (u.map ≫ b) (a ≫ v.map) := by
  apply compare k _ (u.tri ≫ (ihom Δ[2]).map F) (a ≫ v.tri)
  · rw [applyFace,u.left,Category.assoc,v.left,constPre]
    apply uncurry_injective
    rw [constant,constant,act,uncurry_natural_right,uncurry_curry,uncurry_curry,
      Category.assoc,yonedaEquiv_symm_comp]; rfl
  · rw [applyFace,u.right,Category.assoc,v.right,al]
  · rw [applyFace,u.diag,Category.assoc,Category.assoc u.map b,bl]
  · rw [Category.assoc,v.diag,Category.assoc]
  · rw [Category.assoc,bp,← Category.assoc,u.over,Category.assoc,v.over,ap]

lemma split [D.Quasicategory] (g : J ⟶ D) {i : Edge x y} {r : Edge y x}
    (eq : homMk i ≫ homMk r = 𝟙 _) (u : Action g i) (v : Action g r) :
    Step (v.map ≫ u.map) (𝟙 _) := by
  obtain ⟨d⟩ := Pointwise.triangle i r (.id _) (eq.trans (homMk_id _).symm)
  obtain ⟨t,l,k,h⟩ := MotYonedaFree.Interchange.paste v.tri (v.map ≫ u.tri)
    (constant d.simplex _) (by rw [v.diag,Category.assoc,u.right])
    (by rw [v.left,face,d.d₀]) (by rw [Category.assoc,u.left,constPre,face,d.d₂])
  let a := leg (SSet.const x) g
  have ha : a ≫ src D = SSet.const x :=
    (endsOf (𝟙 (Family x g))).1.trans (comp_const _ _)
  refine compare g ?_ t (deg 0 a) ?_ ?_ ?_ ?_
  · rw [Category.assoc,u.over,v.over,Category.id_comp]
  · rw [l,face,d.d₁,degConst _ a a x 2 ha (.inl ⟨rfl,rfl⟩)]
    change constant (D.σ 0 x) _ = _
    rw [constId]
    apply uncurry_injective
    rw [uncurry_curry,act,uncurry_natural_right,comp_const]
  · rw [k,v.right,degId 0 a 0 (.inl rfl)]
  · rw [h,Category.assoc,u.diag,Category.assoc]
  · rw [degId 0 a 1 (.inr rfl),Category.id_comp]

lemma edges [D.Quasicategory] (r : RetractsFrom x y) :
    ∃ (a : Edge x y) (b : Edge y x), homMk a ≫ homMk b = 𝟙 _ := by
  obtain ⟨i,r,h⟩ := r
  obtain ⟨a,ha⟩ := representative i
  obtain ⟨b,hb⟩ := representative r
  exact ⟨a,b,by erw [ha,hb]; exact h⟩

lemma small [D.Quasicategory] (r : RetractsFrom x y) (z : Vertex D)
    (h : SmallMapping.{u+1,u} y z) : SmallMapping.{u+1,u} x z := by
  obtain ⟨i,r,e⟩ := edges r
  let g : 𝟙_ SSet ⟶ D := SSet.const z
  obtain ⟨u⟩ := action g i
  obtain ⟨v⟩ := action g r
  have : (Family x g).KanComplex := mappingKan x z
  have w := (moveIso (.rel _ _ (split g e u v))).mpr
    (MotKan.anodyneIso _ (anodyneExtensions.of_isIso _))
  constructor
  · have inj := w.1.1
    rw [MotKan.compZero] at inj
    have hs : Small.{u} (π₀ (Family y g)) := h.1
    exact small_of_injective (Function.Injective.of_comp inj)
  · intro n p
    change Vertex (Family x g) at p
    have inj := (w.2 n p).1
    erw [MotKan.groupComp v.map u.map (n+1) p] at inj
    have hs : Small.{u} (homotopyGroup (n+1) (v.map.app _ p)) := h.2 n _
    exact small_of_injective (Function.Injective.of_comp inj)

open MotYonedaFree.Restriction (pull pullComp testsWeak)
lemma pullStep {a b : D ⟶ C} (s : Step a b) (K : SSet.{u+1}) :
    pull a K = pull b K := by
  funext z
  induction z using Quot.inductionOn with
  | _ f => exact Quot.eq.mpr (post (.rel _ _ s) f)

lemma pullSplit {a : D ⟶ C} {b : C ⟶ D} (s : Step (a ≫ b) (𝟙 _)) (K : SSet.{u+1}) :
    Function.LeftInverse (pull a K) (pull b K) := by
  intro z
  change (pull a K ∘ pull b K) z = z
  rw [← pullComp,pullStep s]
  induction z using Quot.inductionOn with
  | _ f => exact congrArg (Quot.mk _) (Category.id_comp f)

lemma weak [D.Quasicategory] [C.Quasicategory] {g : J ⟶ D} {k : T ⟶ C}
    (F : D ⟶ C) (p : J ⟶ T)
    (a : Family y g ⟶ Family (F.app _ y) k) (b : Family x g ⟶ Family (F.app _ x) k)
    (ap : a ≫ base _ _ = base _ _ ≫ p) (bp : b ≫ base _ _ = base _ _ ≫ p)
    (al : a ≫ leg _ _ = leg _ _ ≫ act F) (bl : b ≫ leg _ _ = leg _ _ ≫ act F)
    (h : RetractsFrom x y) (w : Mot.WeakEquivalence a) : Mot.WeakEquivalence b := by
  obtain ⟨i,r,e⟩ := edges h
  obtain ⟨u⟩ := action g i
  obtain ⟨v⟩ := action g r
  obtain ⟨u'⟩ := action k (i.map F)
  obtain ⟨v'⟩ := action k (r.map F)
  have ee : homMk (i.map F) ≫ homMk (r.map F) = 𝟙 _ := by
    let L := SSet.mapHomotopyCategory F
    exact (L.map_comp (homMk i) (homMk r)).symm.trans
      ((congrArg L.map e).trans (L.map_id _))
  apply (testsWeak _).mp
  intro K _
  have wc := (testsWeak a).mpr w K
  have l := pullSplit (split g e u v) K
  have m := pullSplit (split k ee u' v') K
  have q := pullStep (natural F p a b ap bp al bl u u') K
  have s := pullStep (natural F p b a bp ap bl al v v') K
  rw [pullComp,pullComp] at q s
  constructor
  · intro t z eq
    apply m.injective
    apply wc.1
    exact (congrFun q t).symm.trans ((congrArg (pull u.map K) eq).trans (congrFun q z))
  · intro t
    obtain ⟨z,hz⟩ := wc.2 (pull u.map K t)
    exact ⟨pull v'.map K z,(congrFun s z).symm.trans
      ((congrArg (pull v.map K) hz).trans (l t))⟩

open MotFilteredCompactClosure.Slices

lemma project [C.Quasicategory] {f : J ⟶ C} (c : Vertex (cocones f))
    (a b : Vertex (Arr C)) (h : RetractsFrom a b)
    {s t : Vertex C} (hs : (tgt C).app _ a = s) (ht : (tgt C).app _ b = t)
    (p : Family b (legs f c) ⟶ mappingSpace t (apex f c))
    (q : Family a (legs f c) ⟶ mappingSpace s (apex f c))
    (hp : p ≫ forgetEndpoints _ _ = leg _ _ ≫ act (tgt C))
    (hq : q ≫ forgetEndpoints _ _ = leg _ _ ≫ act (tgt C))
    (w : Mot.WeakEquivalence p) : Mot.WeakEquivalence q := by
  subst s t
  exact weak (tgt C) (toUnit _) p q
    (SemiCartesianMonoidalCategory.toUnit_unique _ _)
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) hp hq h w

lemma retractClosed [C.Quasicategory] : RetractClosed C := by
  intro x y h hy J s k f c hc
  apply (squareCriterion x f c).mpr
  have ep (z : Vertex C) : (tgt C).app _ (identityAt z) = z := by
    change ((diagonal Δ[1] C ≫ evalAt C 1 1).app _) z = z
    rw [MotCompactTransport.idEnd]; rfl
  exact project c (identityAt x) (identityAt y)
    (mapRetract (diagonal Δ[1] C) h) (ep x) (ep y)
    (image y f c) (image x f c) rfl rfl
    ((squareCriterion y f c).mp (hy J s k f c hc))
end Precomposition

lemma size (h : Presentable.{u+1,u} C) : EssentiallySmallCompacts C := by
  obtain ⟨⟨κ,hC,hκ,_,G,hs,hm,_,hp⟩,_⟩ := h
  have filt {J : SSet.{u+1}} (k : FilteredAt κ J) : FilteredAt Cardinal.aleph0.{u} J :=
    ⟨k.1,fun K hK => k.2 K (lt_of_lt_of_le hK (Cardinal.lift_le.mpr hκ.aleph0_le))⟩
  have hr (x : Vertex C) (hx : Compact.{u+1,u} x) : ∃ z ∈ G, RetractsFrom x z := by
    obtain ⟨J,s,k,f,hf,c,hc,rfl⟩ := hp x
    obtain ⟨i,hi⟩ := retractAt f c (hx _ s (filt k) _ _ hc)
    exact ⟨_,hf i,hi⟩
  constructor
  · apply representatives G hs _ hr
    intro z hz
    have := (hm z hz z hz).1
    exact small_of_surjective (fullClass (x := z) (y := z))
  · intro x hx y _
    obtain ⟨z,hz,r⟩ := hr x hx
    obtain ⟨J,s,k,f,hf,c,hc,rfl⟩ := hp y
    exact MotCompactSize.smallMapping s (filt k) x hx f c hc
      (fun i => Precomposition.small r _ (hm _ hz _ (hf i)))

variable {k : Type u} [Field k] {M : Model k}

lemma smash (p : Construction M)
    (hg : ∀ b : Vertex (B k), Compact.{u+1,u} ((generators p).app _ b)) :
    ∀ x, Compact.{u+1,u} x → ∀ y, Compact.{u+1,u} y →
      Compact.{u+1,u} (p.sm.app _ (x,y)) := by
  have := quasi p.presentable
  have hr := Precomposition.retractClosed (C := category p)
  have extend := compactImage (finiteClosed p.presentable) hr (generators p)
    (retractFinite p.presentable _ p.generated)
  intro x hx y hy
  rw [← Mot.MappingUniversal.constVertex y x]
  refine extend _ (p.preserves y).2 ?_ x hx
  intro a
  change Compact.{u+1,u} (p.sm.app _ ((generators p).app _ a,
    (SSet.const (X := category p) y).app _ ((generators p).app _ a)))
  rw [Mot.MappingUniversal.constVertex]
  rw [← Mot.MappingUniversal.constVertex ((generators p).app _ a) y]
  refine extend _ (p.preserves ((generators p).app _ a)).1 ?_ y hy
  intro b
  obtain ⟨X,rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨Y,rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨Z,_,⟨e⟩⟩ := p.formula X Y
  change Compact.{u+1,u} (p.sm.app _
    ((SSet.const (X := category p) ((generators p).app _ (nerveEquiv.symm X))).app _
      ((generators p).app _ (nerveEquiv.symm Y)),(generators p).app _ (nerveEquiv.symm Y)))
  rw [Mot.MappingUniversal.constVertex]
  exact hr _ _ ⟨e.hom,e.inv,e.hom_inv_id⟩ (hg (nerveEquiv.symm Z))

lemma pointed (p : Construction M)
    (hg : ∀ b : Vertex (B k), Compact.{u+1,u} ((generators p).app _ b))
    (X Y : MotSite.Site k) (a : X ⟶ Y) :
    let b := (generators p).app _ (nerve.edgeMk a).edge
    (∃ t, Cofiber b t) ∧ ∀ t, Cofiber b t → Compact.{u+1,u} t := by
  let e := (nerve.edgeMk a).map (generators p)
  change (∃ t, Cofiber e.edge t) ∧ ∀ t, Cofiber e.edge t → Compact.{u+1,u} t
  constructor
  · obtain ⟨z,hi,ht,_⟩ := p.smash
    obtain ⟨m,_⟩ := MotMappingPointwise.obtainArrow (ht ((category p).δ 1 e.edge))
    exact cofiberExists p.presentable e.edge z hi (edge (m.app _ PUnit.unit))
  · apply cofiberCompact (finiteClosed p.presentable) ((finiteBelow _).mpr (by infer_instance))
      ((finiteBelow _).mpr (by infer_instance))
    · rw [e.src_eq]; exact hg _
    · rw [e.tgt_eq]; exact hg _
section FilteredShape

open MotFilteredCompactClosure MotFilteredCompactClosure.Localization Mot.MappingUniversal
open MotMappingCore.Pointwise.Comparison SSet MonoidalClosed
open scoped SSet.modelCategoryQuillen

lemma filteredWeak {J : SSet.{u+1}} (fil : FilteredAt Cardinal.aleph0.{u} J) :
    Mot.WeakEquivalence (toUnit J) := by
  classical
  have := MotMappingCore.Pointwise.unitKan.{u+1}
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (HomotopicalAlgebra.fibrations SSet.{u+1}) := MotKan.factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions
    (HomotopicalAlgebra.fibrations SSet.{u+1})
  apply MotFilteredCompactClosure.Localization.byPieces (unionColimit (region J) (regionMono J) (𝟙 J) (regionCover J)) (toUnit J) F
  intro i
  let R := region J i
  have : R.toSSet.Finite := regionFinite J i
  obtain ⟨d⟩ := fil.2 R.toSSet
    (hasCardinalLT_of_finite _ _ Cardinal.isRegular_aleph0.aleph0_le) R.ι
  let U := R.preimage (𝟙 J)
  let j := apex R.ι d
  let a : (U : SSet) ⟶ (R : SSet) :=
    { app := fun _ => ↾fun z => ⟨z.val,z.property⟩
      naturality := fun _ _ _ => rfl }
  let b := a ≫ legs R.ι d
  refine ⟨⟨𝟙_ SSet,inferInstance⟩,SSet.const j,toUnit _,(β_ _ _).hom ≫ uncurry b,?_,?_,?_⟩
  · change Mot.MappingCore.atEnd 0 _ ≫ uncurry b = _
    rw [MotMappingCore.end_uncurry]
    exact (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (legEnds _ _).1)
  · change Mot.MappingCore.atEnd 1 _ ≫ uncurry b = _
    erw [MotMappingCore.end_uncurry,comp_const]
    exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (legEnds _ _).2).trans (comp_const _ _))
  · intro n t v _
    let z := F.factorizationData (toUnit J)
    refine ⟨SSet.const j ≫ z.i,?_,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
    change ∂Δ[n].ι ≫ SSet.const j ≫ z.i = (show (∂Δ[n] : SSet) ⟶ 𝟙_ SSet from t) ≫ SSet.const j ≫ z.i
    rw [← Category.assoc,← Category.assoc,comp_const,comp_const]

open MotMappingCore MotMappingExistence MotYonedaFree.Restriction
open CategoryTheory.Limits HomotopicalAlgebra

lemma restrictionTrivial {X Y : SSet.{u+1}} (i : X ⟶ Y) (hi : anodyneExtensions i)
    (V : SSet.{u+1}) [V.KanComplex] : Mot.Kan.Trivial ((pre i).app V) := by
  apply (MotKan.boundary _).mp
  intro n
  let q := CategoryTheory.Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom i
    (terminal.from V) terminalIsTerminal
  let t := CategoryTheory.Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i (SSet.boundary n).ι
  change HasLiftingProperty _ q.π
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff t]
  exact anodyneExtensions_pushoutObjObjι' t hi _
    ((HomotopicalAlgebra.fibration_iff _).mp (inferInstanceAs V.KanComplex))

lemma pointDiagonal (V : SSet.{u+1}) : IsIso (diagonal (𝟙_ SSet) V) := by
  let e := diagonal (𝟙_ SSet) V
  let r := (λ_ _).inv ≫ uncurry (𝟙 (Mapping (𝟙_ SSet) V))
  refine ⟨r,?_,?_⟩
  · have h := uncurry_natural_left e (𝟙 _)
    rw [Category.comp_id] at h
    change e ≫ r = _
    unfold r
    rw [leftUnitor_inv_naturality_assoc,← h]
    unfold e diagonal
    rw [uncurry_curry]; rfl
  · apply uncurry_injective
    rw [diagonal,uncurry_natural_left,uncurry_curry]
    change (λ_ _).hom ≫ r = _
    unfold r
    rw [Iso.hom_inv_id_assoc]

lemma diagWeak {J : SSet.{u+1}} (fil : FilteredAt Cardinal.aleph0.{u} J)
    (V : SSet.{u+1}) [V.KanComplex] : Mot.WeakEquivalence (diagonal J V) := by
  have := Pointwise.unitKan.{u+1}
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (HomotopicalAlgebra.fibrations SSet.{u+1}) := MotKan.factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions
    (HomotopicalAlgebra.fibrations SSet.{u+1})
  let z := F.factorizationData (toUnit J)
  have : Fibration z.p := (HomotopicalAlgebra.fibration_iff _).mpr z.hp
  have : z.Z.KanComplex := isFibrant_of_fibration z.p
  have ht := (MotKan.equivalence z.p).mpr ⟨inferInstance,
    (weakPre _ z.hi _).mp (by rw [z.fac]; exact filteredWeak fil)⟩
  obtain ⟨s,hs⟩ := splitTrivial z.p ht
  have h := sectionAnodyne z.p ht s hs
  have h₀ := pointDiagonal V
  have wp : Tests (diagonal (𝟙_ SSet) V) :=
    fun _ _ => pullAnodyne _ (anodyneExtensions.of_isIso _)
  have wz : Tests (diagonal z.Z V) :=
    Tests.cancel (testsTrivial (restrictionTrivial s h V))
      (by rw [MotCompactPushout.diagPre]; exact wp)
  rw [← MotCompactPushout.diagPre z.i]
  exact (testsWeak _).mp (wz.comp (testsTrivial (restrictionTrivial z.i z.hi V)))

lemma diagonalFull {J : SSet.{u+1}} (fil : FilteredAt Cardinal.aleph0.{u} J)
    (D : SSet.{u+1}) [D.Quasicategory] : Mot.Yoneda.fullyFaithful (diagonal J D) := by
  intro x y
  rw [diagonalNamed,diagonalNamed]
  have := MotMappingCore.Pointwise.mappingKan x y
  let V := mappingSpace x y
  let G := forgetEndpoints x y ≫ (ihom Δ[1]).map (diagonal J D)
  have ends (i : Fin 2) (z : Vertex D) (hz : forgetEndpoints x y ≫ evalAt D 1 i = SSet.const z) :
      G ≫ evalAt _ 1 i = SSet.const (Named (SSet.const (X := J) z)) := by
    unfold G
    rw [ev,hz,const_comp,diagonalNamed]
  have m := Mot.MappingUniversal.mem (𝟙 V)
  rw [Category.id_comp] at m
  let g := restrictTo G (ends 0 x m.1) (ends 1 y m.2)
  refine ⟨g,rfl,?_⟩
  let e := constantMaps J x y
  have eq : g ≫ e.hom = diagonal J V := by
    apply uncurry_injective
    rw [uncurry_natural_left,diagonal,uncurry_curry]
    let W := mappingSpace (Named (SSet.const (X := J) x)) (Named (SSet.const (X := J) y))
    let a := 𝟙 W ≫ forgetEndpoints _ _
    change J ◁ g ≫ uncurry (curry ((constantPrism J W x y)
      ((prismEquiv W (SSet.const x) (SSet.const y)) (𝟙 _)))) = _
    rw [uncurry_curry]
    apply mapExt
    rw [Category.assoc]
    change J ◁ g ≫ curry (MotMappingCore.swap J W ≫ uncurry (uncurry a)) =
      snd J V ≫ forgetEndpoints x y
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left]
    change MotMappingCore.swap J V ≫ J ◁ Δ[1] ◁ g ≫ uncurry (uncurry a) = _
    rw [← uncurry_natural_left,← uncurry_natural_left]
    unfold a
    rw [Category.id_comp]
    change MotMappingCore.swap J V ≫ uncurry (uncurry G) = _
    unfold G
    rw [uncurry_natural_right,diagonal,uncurry_natural_left,uncurry_curry]
    rfl
  have w := weakPostIso (diagWeak fil V) e.symm
  rw [← eq,Iso.symm_hom,Category.assoc,Iso.hom_inv_id,Category.comp_id] at w
  exact w

open MotMappingPointwise.Border
lemma constantColimit {J : SSet.{u+1}} (fil : FilteredAt Cardinal.aleph0.{u} J)
    {D : SSet.{u+1}} [D.Quasicategory] (x : Vertex D) :
    ∃ c, IsColimit (SSet.const (X := J) x) c ∧ apex _ c = x ∧
      c.val.2 = frozen Δ[1] ((diagonal J D).app _ x) := by
  let j := diagonal J D
  let y := j.app _ x
  let s : 𝟙_ SSet ⟶ D := SSet.const x
  let b : 𝟙_ SSet ⟶ Mapping J D := SSet.const y
  have l : b = s ≫ fixedDiagram (SSet.const (X := J) x) := by
    rw [show fixedDiagram (SSet.const (X := J) x) = _ from
      (constName D (SSet.const (X := J) x)).symm,comp_const,← diagonalNamed]
  let c : 𝟙_ SSet ⟶ Mot.cocones (SSet.const (X := J) x) :=
    pack s (still b) ((stillEnd b 0).trans l)
      ((stillEnd b 1).trans (const_comp x j).symm)
  let z : Vertex (Mot.cocones (SSet.const (X := J) x)) := c.app _ PUnit.unit
  have a : apex _ z = x := Mot.MappingUniversal.constVertex (A := 𝟙_ SSet) x PUnit.unit
  have d : z.val.2 = frozen Δ[1] y := (stillVertex b PUnit.unit).trans
      (congrArg (frozen Δ[1]) (Mot.MappingUniversal.constVertex (A := 𝟙_ SSet) y PUnit.unit))
  refine ⟨z,(MotMappingExistence.isColimit_iff _ _).mpr ?_,a,d⟩
  intro w
  rw [a,← diagonalNamed,d]
  obtain ⟨e,he,h⟩ := diagonalFull fil D x w
  let q := e ≫ forgetEndpoints _ _
  refine ⟨e,deg 0 q,h,?_,(degId 0 q 0 (.inl rfl)).trans he,degId 0 q 1 (.inr rfl)⟩
  rw [degOther 0 q 2 (.inl ⟨rfl,rfl⟩)]
  apply uncurry_injective
  rw [uncurry_curry,frozenEq]
  change snd _ _ ≫ (e ≫ forgetEndpoints _ _) ≫ src _ = _
  rw [(Mot.MappingUniversal.mem e).1,comp_const]
end FilteredShape

lemma freeCompact (p : Construction M)
    (hf : PreservesFiltered (forget ((localization M).app _ p.pt)))
    (b : Vertex (B k)) : Compact.{u+1,u} ((generators p).app _ b) := by
  have hH : (H M).Quasicategory := quasi M.line.generated.1
  have hC := quasi p.presentable
  have hs : Small.{u} (MotSite.Site k) := (MotSite.smallSite k).2.1
  have hB : Small.{u} (B k).N := by
    apply MotYoneda.smallN
    intro n
    change Small.{u} (Fin (n.unop.len + 1) ⥤ MotSite.Site k)
    infer_instance
  have hb := compactByEvaluation Mot.CompactPoint.compactPoint hB M.j M.yoneda b
  exact leftCompact p.pointing hf _ (M.line.compact _ (M.nis.compact _ hb))

lemma assemble (p : Construction M)
    (hf : PreservesFiltered (forget ((localization M).app _ p.pt)))
    (hu : ∃ e, UnitObject p.sm e ∧ Compact.{u+1,u} e) : Result p := by
  have hg := freeCompact p hf
  exact ⟨hf,hg,byPieces p.presentable _ p.generated,
    retractFinite p.presentable _ p.generated,size p.presentable,finiteClosed p.presentable,
    smash p hg,hu,pointed p hg⟩

end GeoVolumeTwo.MotCompactSmash
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
namespace GeoVolumeTwo.MotCompactSmash.UnderColimits
open Mot Mot.Pointed Mot.MappingUniversal MotMappingCore Pointwise Comparison
open MotMappingPointwise Border Family SSet
variable {C J T : SSet.{u+1}} {t : Vertex C}

lemma source (t : Vertex C) : sectionMap t ≫ src _ = SSet.const t :=
  (endsOf (𝟙 (Pointed.Under t))).1.trans (comp_const _ _)
lemma target (t : Vertex C) : sectionMap t ≫ tgt _ = forget t :=
  (endsOf (𝟙 (Pointed.Under t))).2.trans (Category.comp_id _)

lemma sectionMono (t : Vertex C) : Mono (sectionMap t) where
  right_cancellation {Z} a b h := by
    apply over_ext _ h
    change a ≫ forget t = b ≫ forget t
    rw [← target,← Category.assoc,h,Category.assoc]

lemma liftArrow (a : T ⟶ Arr C) (s : a ≫ src C = SSet.const t) :
    ∃ b : T ⟶ Pointed.Under t, b ≫ sectionMap t = a :=
  ⟨pack (a ≫ tgt C) a (s.trans (comp_const _ _).symm) (Category.comp_id _).symm,rfl⟩

lemma liftExponential (a : T ⟶ Arr (Mapping J (Arr C)))
    (s : a ≫ act ((ihom J).map (src C)) =
      SSet.const (frozen Δ[1] (frozen J t))) :
    ∃ b : T ⟶ Arr (Mapping J (Pointed.Under t)),
      b ≫ act ((ihom J).map (sectionMap t)) = a := by
  have h := congrArg (fun z => uncurry (uncurry z)) s
  dsimp only [act] at h
  rw [uncurry_natural_right,uncurry_natural_right,frozenEq,frozenEq] at h
  obtain ⟨b,hb⟩ := liftArrow _ h
  refine ⟨curry (curry b),uncurry_injective (uncurry_injective ?_)⟩
  rw [act,uncurry_natural_right,uncurry_curry,uncurry_natural_right,uncurry_curry,hb]

variable (f : J ⟶ Pointed.Under t)
abbrev diagram := f ≫ sectionMap t
abbrev forgetCone := mapCocone f (sectionMap t)
abbrev startCone := mapCocone (diagram f) (src C)

lemma underLift (a : T ⟶ cocones (diagram f))
    (s : (a ≫ base _ _) ≫ src C = SSet.const t)
    (l : (a ≫ leg _ _) ≫ act ((ihom J).map (src C)) =
      SSet.const (frozen Δ[1] (frozen J t))) :
    ∃ b : T ⟶ cocones f, b ≫ forgetCone f = a := by
  have := sectionMono t
  obtain ⟨x,hx⟩ := liftArrow _ s
  obtain ⟨b,hb⟩ := liftExponential _ l
  have aux (i : Fin 2) :
      (b ≫ evalAt _ 1 i) ≫ (ihom J).map (sectionMap t) =
        (a ≫ leg _ _) ≫ evalAt _ 1 i := by rw [← ev,hb]
  refine ⟨pack x b ?_ ?_,over_ext hx hb⟩
  · apply (cancel_mono ((ihom J).map (sectionMap t))).mp
    rw [src,aux,Category.assoc,← fixedNat,← Category.assoc,hx]
    exact (endsOf a).1
  · apply (cancel_mono ((ihom J).map (sectionMap t))).mp
    rw [tgt,aux,Category.assoc,← diagNat,← Category.assoc,hx]
    exact (endsOf a).2

lemma sectionCoconeMono : Mono (forgetCone f) := by
  have := sectionMono t
  constructor
  intro Z a b h
  apply over_ext
  · apply (cancel_mono (sectionMap t)).mp
    exact congrArg (· ≫ base _ _) h
  · apply (cancel_mono ((ihom Δ[1]).map ((ihom J).map (sectionMap t)))).mp
    exact congrArg (· ≫ leg _ _) h

abbrev pt := (𝟙_ SSet.{u+1})
def zero : Vertex (Δ[1] : SSet.{u+1}) := stdSimplex.obj₀Equiv.symm 0
def one : Vertex (Δ[1] : SSet.{u+1}) := stdSimplex.obj₀Equiv.symm 1

abbrev Fam (J C : SSet.{u+1}) := Total 0 J C

lemma fixedSource (c : Vertex (cocones f)) {d : Δ[1] ⟶ Fam J C}
    (h : Represents (i := 0) (f := diagram f) ((forgetCone f).app _ c) d) :
    Frame.tip.app _ (d.app _ zero) = t ∧
    Frame.line.app _ (d.app _ zero) = frozen Δ[1] (frozen J t) := by
  obtain ⟨a,b⟩ := h.point zero
  refine ⟨a.trans ?_,b.trans ?_⟩
  · change (sectionMap t ≫ src C).app _ c.val.1 = _
    rw [source,constVertex]
  · let l := SSet.const (X := pt) c.val.2
    have e : (l ≫ act ((ihom J).map (sectionMap t))) ≫ act ((ihom J).map (src C)) =
        SSet.const (frozen Δ[1] (frozen J t)) := by
      apply uncurry_injective
      rw [act,act,uncurry_natural_right,uncurry_natural_right,frozenEq]
      apply uncurry_injective
      rw [uncurry_natural_right,uncurry_natural_right,Category.assoc,source,comp_const,frozenEq]
    unfold l at e
    rw [const_comp,const_comp] at e
    have v := ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) PUnit.unit
    rw [constVertex,constVertex] at v
    exact v

lemma initialSource [C.Quasicategory] (fil : FilteredAt Cardinal.aleph0.{u} J)
    (c : Vertex (cocones f)) {d : Δ[1] ⟶ Fam J C}
    (h : Represents (i := 0) (f := diagram f) ((forgetCone f).app _ c) d) :
    Universal 0 (Frame.pin (d.app _ zero)) := by
  obtain ⟨e,l⟩ := fixedSource f c h
  have w : Frame.proj.app _ (d.app _ zero) = Named (SSet.const (X := J) t) := by
    change (d ≫ Frame.proj).app _ zero = _
    rw [h.base,turnAt]
    apply congrArg Named
    change (f ≫ sectionMap t) ≫ src C = _
    rw [Category.assoc,source,comp_const]
  obtain ⟨a,ha,ea,la⟩ := constantColimit fil t
  have q : fixedDiagram (SSet.const (X := J) t) =
      SSet.const (X := C) (Frame.proj.app _ (d.app _ zero)) := by
    rw [w]; exact (constName _ _).symm
  revert a
  unfold IsColimit apex Mot.cocones
  rw [q]
  intro a h₁ h₂ h₃
  have eq : a = Frame.pin (d.app _ zero) :=
    Subtype.ext (Prod.ext (h₂.trans e.symm) (h₃.trans l.symm))
  rw [← eq]
  exact h₁

lemma improve [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (s : Small.{u} J.N) (fil : FilteredAt Cardinal.aleph0.{u} J)
    (c : Vertex (cocones f)) {d : Δ[1] ⟶ Fam J C}
    (h : Represents (i := 0) (f := diagram f) ((forgetCone f).app _ c) d) :
    ∃ b : Δ[1] ⟶ Fam J C, b ≫ Frame.proj = turn (diagram f) ∧
      (∀ k : Vertex Δ[1], Universal 0 (Frame.pin (b.app _ k))) ∧
      b.app _ zero = d.app _ zero := by
  classical
  have : InnerFibration (Frame.proj (i := 0) (g := diagonal J C)) := Frame.inner _ _
  have choose (k : Vertex Δ[1]) : ∃ v : Vertex (Fam J C),
      Frame.proj.app _ v = (turn (diagram f)).app _ k ∧
      Universal 0 (Frame.pin v) ∧ (k = zero → v = d.app _ zero) := by
    by_cases e : k = zero
    · subst k
      exact ⟨d.app _ zero,ConcreteCategory.congr_hom (NatTrans.congr_app h.base (Opposite.op ⦋0⦌)) zero,
        initialSource f fil c h,fun _ => rfl⟩
    have q : ∃ v : Vertex (MotMappingPointwise.Span 0
        (SSet.const ((turn (diagram f)).app _ k)) (diagonal J C)), Universal 0 v := by
      rw [turnAt,constName]
      exact hc J s _
    obtain ⟨v,a,b⟩ := Frame.chooseVertex _ _ _ q
    exact ⟨v,a,b,fun x => (e x).elim⟩
  choose v hv hu hz using choose
  obtain ⟨b,a,w⟩ := sectionOfLocal Frame.proj (turn (diagram f)) v hv
    (fun x y => Frame.localOfUniversal _ _ (hu x))
  exact ⟨b,a,fun k => by rw [w]; exact hu k,(w _).trans (hz _ rfl)⟩

lemma connectOver [C.Quasicategory] {d b : Δ[1] ⟶ Fam J C}
    (hb : b ≫ Frame.proj = turn (diagram f)) (hd : d ≫ Frame.proj = turn (diagram f))
    (hu : ∀ k : Vertex Δ[1], Universal 0 (Frame.pin (b.app _ k)))
    (he : b.app _ zero = d.app _ zero) :
    ∃ w : Δ[1] ⟶ Arr (Fam J C), w ≫ src _ = b ∧ w ≫ tgt _ = d ∧
      w ≫ act Frame.proj = still (turn (diagram f)) ∧
      SSet.const (X := pt) zero ≫ w = still (SSet.const (d.app _ zero)) := by
  have : InnerFibration (Frame.proj (i := 0) (g := diagonal J C)) := Frame.inner _ _
  let j := SSet.const (X := pt) zero
  have : Mono j := ⟨fun _ _ h => SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  obtain ⟨w,s,t,k,l⟩ := relArrow Frame.proj b d (hb.trans hd.symm)
    (fun x y => Frame.localOfUniversal _ _ (hu x)) j (still (SSet.const (d.app _ zero)))
    (by rw [src,stillEnd]; unfold j; rw [const_comp,he])
    (by rw [tgt,stillEnd]; exact (const_comp zero d).symm)
    (by rw [stillPost,stillPre,← Category.assoc j b]; unfold j; rw [const_comp zero b,he])
  rw [hb] at k
  exact ⟨w,s,t,k,l⟩

lemma liftComparison {d b : Δ[1] ⟶ Fam J C} (c : Vertex (cocones f))
    (h : Represents (i := 0) (f := diagram f) ((forgetCone f).app _ c) d)
    (w : Δ[1] ⟶ Arr (Fam J C)) (l : w ≫ src _ = b) (r : w ≫ tgt _ = d)
    (k : w ≫ act Frame.proj = still (turn (diagram f)))
    (e : SSet.const (X := pt) zero ≫ w = still (SSet.const (d.app _ zero))) :
    ∃ a : Δ[1] ⟶ cocones f, a.app _ one = c ∧
      Represents (i := 0) (f := diagram f) ((forgetCone f).app _ (a.app _ zero)) b := by
  let W := (β_ _ _).hom ≫ uncurry w
  have wk : W ≫ Frame.proj = fst _ _ ≫ turn (diagram f) := by
    have q := congrArg uncurry k
    rw [act,uncurry_natural_right,still,uncurry_curry] at q
    unfold W
    rw [Category.assoc,q]; rfl
  obtain ⟨m,hm⟩ := Family.realize (i := 0) (f := diagram f) W wk
  have hs : Family.insert zero Δ[1] ≫ W = SSet.const (d.app _ zero) := by
    have q := congrArg uncurry e
    rw [uncurry_natural_left,still,uncurry_curry,comp_const] at q
    have h' := congrArg ((ρ_ _).inv ≫ ·) q
    rw [comp_const] at h'
    exact h'
  obtain ⟨u,v⟩ := fixedSource f c h
  obtain ⟨a,ha⟩ := underLift f m
    (by
      have q := congrArg (Family.insert zero Δ[1] ≫ ·) hm.obj
      rw [atK,← Category.assoc,hs,const_comp,u] at q
      exact q.symm)
    (by
      have q := congrArg (Family.insert zero Δ[1] ≫ ·) hm.line
      rw [atLeg,← Category.assoc,hs,const_comp,v] at q
      exact q.symm)
  have h₀ := hm.pre (SSet.const (X := pt) zero)
  have h₁ := hm.pre (SSet.const (X := pt) one)
  have ll : (Δ[1] : SSet) ◁ SSet.const (X := pt) zero ≫ W = fst _ _ ≫ b :=
    (Category.assoc _ _ _).symm.trans
      (show _ = _ from (congrArg (fst _ _ ≫ ·) ((end_uncurry w 0).trans l)))
  have rr : (Δ[1] : SSet) ◁ SSet.const (X := pt) one ≫ W = fst _ _ ≫ d := by
    exact congrArg (fst _ _ ≫ ·) ((end_uncurry w 1).trans r)
  erw [ll,← ha,← Category.assoc,const_comp,const_comp] at h₀
  erw [rr,← ha,← Category.assoc,const_comp] at h₁
  refine ⟨a,?_,⟨h₀⟩⟩
  have := sectionCoconeMono f
  have q := h₁.left h.witness
  erw [← const_comp (X := pt) c (forgetCone f)] at q
  have z := (cancel_mono (forgetCone f)).mp q
  have o := ConcreteCategory.congr_hom (NatTrans.congr_app z (Opposite.op ⦋0⦌)) PUnit.unit
  rw [constVertex,constVertex] at o
  exact o

lemma endColimit (c : Vertex (cocones f)) {d : Δ[1] ⟶ Fam J C}
    (h : Represents (i := 0) (f := diagram f) ((forgetCone f).app _ c) d)
    (hu : Universal 0 (Frame.pin (d.app _ one))) :
    IsColimit _ ((mapCocone f (forget t)).app _ c) := by
  have q : fixedDiagram (f ≫ forget t) =
      SSet.const (X := C) (Frame.proj.app _ (d.app _ one)) := by
    change _ = SSet.const ((d ≫ Frame.proj).app _ one)
    rw [h.base,turnAt]
    change _ = SSet.const (Named ((f ≫ sectionMap t) ≫ tgt C))
    rw [Category.assoc,target,constName]; rfl
  obtain ⟨a,b⟩ := h.point one
  change _ = (sectionMap t ≫ tgt C).app _ c.val.1 at a
  rw [target] at a
  have r : Frame.line.app _ (d.app _ one) = (act ((ihom J).map (forget t))).app _ c.val.2 := by
    change _ = (act ((ihom J).map (sectionMap t)) ≫ act ((ihom J).map (tgt C))).app _ c.val.2 at b
    rw [act,act,← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,target] at b
    exact b
  suffices ∀ z : Vertex (cocones (f ≫ forget t)),
      z.val.1 = (forget t).app _ c.val.1 →
      z.val.2 = (act ((ihom J).map (forget t))).app _ c.val.2 → IsColimit _ z from
    this _ rfl rfl
  unfold Mot.IsColimit Mot.cocones
  rw [q]
  intro z u v
  have e : z = Frame.pin (d.app _ one) := Subtype.ext (Prod.ext (u.trans a.symm) (v.trans r.symm))
  rw [e]
  exact hu

open SSet.HomotopyCategory
lemma transferInitial {X Y : SSet.{u+1}} [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (a : Δ[1] ⟶ X) (h : Initial (a.app _ one))
    (k : Initial (p.app _ (a.app _ zero))) : Initial (p.app _ (a.app _ one)) := by
  let x := a.app _ zero
  let y := a.app _ one
  obtain ⟨m,_⟩ := obtainArrow (h x)
  let r := m ≫ forgetEndpoints y x
  let b := curry ((ρ_ _).hom ≫ a)
  have s : b ≫ src X = SSet.const x := by
    rw [src,← end_uncurry]; unfold b x
    rw [uncurry_curry,← Category.assoc,← const_comp]; rfl
  have t : b ≫ tgt X = SSet.const y := by
    rw [tgt,← end_uncurry]; unfold b y
    rw [uncurry_curry,← Category.assoc,← const_comp]; rfl
  have l : (b ≫ act p) ≫ src Y = SSet.const (p.app _ x) := by rw [src,ev,s,const_comp]
  have u : (b ≫ act p) ≫ tgt Y = SSet.const (p.app _ y) := by rw [tgt,ev,t,const_comp]
  have v : (r ≫ act p) ≫ src Y = SSet.const (p.app _ y) := by
    rw [src,ev]; unfold r; rw [(Mot.MappingUniversal.mem m).1,const_comp]
  have w : (r ≫ act p) ≫ tgt Y = SSet.const (p.app _ x) := by
    rw [tgt,ev]; unfold r; rw [(Mot.MappingUniversal.mem m).2,const_comp]
  refine moveInitial _ l u ((good_iff (edgeOf _ l u)).mpr ?_) k
  refine ⟨homMk (edgeOf _ v w),compId (k _) _ _ l u v w,?_⟩
  let L := mapHomotopyCategory p
  have eq := compId (h _) r b (Mot.MappingUniversal.mem m).1 (Mot.MappingUniversal.mem m).2 s t
  have q := (L.map_comp _ _).symm.trans ((congrArg L.map eq).trans (L.map_id _))
  unfold L at q
  rw [mapHomotopyCategory_map_homMk,mapHomotopyCategory_map_homMk] at q
  have a₀ : edgeOf _ l u = (edgeOf b s t).map p := by ext; exact readAct b p
  have a₁ : edgeOf _ v w = (edgeOf r (Mot.MappingUniversal.mem m).1
      (Mot.MappingUniversal.mem m).2).map p := by ext; exact readAct r p
  rw [a₀,a₁]
  exact q

theorem filtered [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C) (t : Vertex C) :
    CompactGeneration.PreservesFiltered (forget t) := by
  intro J s fil f c h
  have : (Pointed.Under t).Quasicategory := pathsQuasi _ _
  have : (cocones f).Quasicategory := pathsQuasi _ _
  have : (cocones (f ≫ forget t)).Quasicategory := pathsQuasi _ _
  obtain ⟨d,hd⟩ := rep (i := 0) (f := diagram f) ((forgetCone f).app _ c)
  obtain ⟨b,hb,hu,he⟩ := improve f hc s fil c hd
  obtain ⟨w,l,r,k,e⟩ := connectOver f hb hd.base hu he
  obtain ⟨a,ha,hm⟩ := liftComparison f c hd w l r k e
  apply (imageCocone_iff _ _ _).mpr
  rw [← ha] at h ⊢
  exact transferInitial (mapCocone f (forget t)) a h (endColimit f _ hm (hu one))
end GeoVolumeTwo.MotCompactSmash.UnderColimits
namespace GeoVolumeTwo.MotCompactSmash
open Mot Mot.Motivic Mot.Pointed Mot.CompactSmash
variable {k : Type u} [Field k] {M : Model k}

/-- The only remaining input is the compact smash unit. -/
lemma ofUnit (p : Construction M)
    (hu : ∃ e, UnitObject p.sm e ∧ Compact.{u+1,u} e) : Result p := by
  have := quasi M.line.generated.1
  exact assemble p (UnderColimits.filtered M.line.generated.1.2 _) hu

end GeoVolumeTwo.MotCompactSmash

open Opposite
namespace GeoVolumeTwo.MotCompactSmash.Unitors
open Mot Mot.CompactSmash Mot.Pointed MotMappingCore Mot.MappingCore SSet SSet.HomotopyCategory
open MotMappingEnriched (edgeFlag)
variable {X Y Z : SSet.{u}}
open Pointwise Pointwise.Comparison
lemma pathIso [Y.Quasicategory] (H : Δ[1] ⊗ X ⟶ Y) (h : CoreFamily H) :
    NaturallyEquivalent (atEnd 0 X ≫ H) (atEnd 1 X ≫ H) := by
  let d := (Pointwise.flip X Y 1).symm (curry H)
  have hd (i : Fin 2) : (Mapping X Y).δ i d = Named (atEnd i.rev X ≫ H) := by
    apply (Pointwise.flip X Y 0).injective
    unfold d
    rw [flip_ends,flip_def,yonedaEquiv_symm_zero,constName,uncurry_natural_left,name,
      uncurry_curry,← Category.assoc,← end_uncurry,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_curry,uncurry_natural_left,diagonal,uncurry_curry]
    rfl
  let e : Edge (Named (atEnd 0 X ≫ H)) (Named (atEnd 1 X ≫ H)) := Edge.mk d (hd 1) (hd 0)
  have : IsIso (homMk e) := by
    apply (MotMappingCore.pointwiseIso _).mpr
    intro x
    apply (good_iff (e.map (evaluate Y x))).mp
    change Good ((evaluate Y x).app _ ((Pointwise.flip X Y 1).symm (curry H)))
    rw [eval_flip,← SSet.const_comp,uncurry_natural_left,uncurry_curry]
    have w : SSet.yonedaEquiv ((ρ_ Δ[1]).inv ≫ Δ[1] ◁ (SSet.const (X := 𝟙_ SSet) x) ≫ H) = H.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), X.σ 0 x) := by
      rw [SSet.yonedaEquiv_comp]
      apply congrArg (H.app (op ⦋1⦌))
      apply Prod.ext
      · rfl
      · have eq : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by decide
        exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => X.map f.op x) eq
    rw [w]
    exact h (𝟙 _) x
  exact ⟨asIso (homMk e)⟩

abbrev Triangle := CoherentSimplex Quasicategory.{u} true ⦋2⦌
def via : Mot.Flag ⦋2⦌ ⦋1⦌ := fun t => {z | z ≠ 1 ∨ t = 1}
lemma via_ok : Admissible 0 2 via := by
  constructor
  · intro i j h z hz
    exact hz.imp_right fun e => by change i = 1 at e; change j = 1; subst i; exact le_antisymm (Fin.le_last j) h
  · exact fun _ => ⟨.inl (by decide),.inl (by decide), fun z _ => ⟨Fin.zero_le _, Fin.le_last _⟩⟩

lemma along (T : CoherentSimplex Quasicategory.{u} true ⦋1⦌)
    (m : SimplexCategory) (x : (T.ob 0).val.obj (op m)) :
    (edgeFunctor T).app _ x = run (T.act _ _ _ _ (edgeFlag m)) x := by
  have eq := T.natural 0 1 _ _ (edgeFlag ⦋0⦌) m (m.const ⦋0⦌ 0) (edgeFlag m)
  exact congrArg (fun H => run H x) eq.symm

lemma faces (T : Triangle.{u}) :
    NaturallyEquivalent (edgeFunctor (T.restrict (SimplexCategory.δ 1)))
      (edgeFunctor (T.restrict (SimplexCategory.δ 2)) ≫
        edgeFunctor (T.restrict (SimplexCategory.δ 0))) := by
  have : (T.ob 2).val.Quasicategory := (T.ob 2).property
  have h := pathIso _ (T.inv _ _ _ _ via_ok rfl)
  have calcEnd (i : Fin 2) (m : SimplexCategory) (x : (T.ob 0).val.obj (op m))
      {s : Mot.Flag ⦋2⦌ m} (hs : Admissible 0 2 s)
      (he : ∀ t, s t = via i) :
      (atEnd i _ ≫ T.act _ _ _ _ via_ok).app _ x = run (T.act _ _ _ _ hs) x := by
    have a : s = via ∘ (m.const ⦋1⦌ i).toOrderHom := funext he
    subst s
    rw [T.natural _ _ _ _ via_ok _ (m.const ⦋1⦌ i) hs]
    rfl
  have l : atEnd 0 _ ≫ T.act _ _ _ _ via_ok = edgeFunctor (T.restrict (SimplexCategory.δ 1)) := by
    ext m x
    refine (calcEnd 0 m.unop x (admissible_image (SimplexCategory.δ 1) (edgeFlag _)) ?_).trans
      (along (T.restrict (SimplexCategory.δ 1)) m.unop x).symm
    intro t
    ext z
    simp only [imageFlag,via,Set.mem_ofPred_eq,Set.mem_image,Set.mem_univ,true_and]
    revert z
    decide
  have r : atEnd 1 _ ≫ T.act _ _ _ _ via_ok = edgeFunctor (T.restrict (SimplexCategory.δ 2)) ≫
      edgeFunctor (T.restrict (SimplexCategory.δ 0)) := by
    ext m x
    have u : Admissible (n := ⦋2⦌) 0 2 (fun _ : Index m.unop => Set.univ) :=
      ⟨monotone_const,fun _ => ⟨trivial,trivial,fun z _ => ⟨Fin.zero_le _,Fin.le_last z⟩⟩⟩
    refine (calcEnd 1 m.unop x u (fun _ => Set.ext fun _ => iff_of_true trivial (.inr rfl))).trans ?_
    rw [T.comp 0 1 2 _ _ _ _ (admissible_image (SimplexCategory.δ 2) (edgeFlag m.unop))
      (admissible_image (SimplexCategory.δ 0) (edgeFlag m.unop)) u ?_]
    · exact ((congrArg ((edgeFunctor (T.restrict (SimplexCategory.δ 0))).app m)
        (along (T.restrict (SimplexCategory.δ 2)) m.unop x)).trans
        (along (T.restrict (SimplexCategory.δ 0)) m.unop _)).symm
    · intro t
      ext z
      simp only [imageFlag,Set.mem_union,Set.mem_image,Set.mem_univ,true_and,true_iff]
      revert z
      decide
  rwa [l,r] at h

def act {a b : Vertex Categories.{u}} (e : Edge a b) : underlying a ⟶ underlying b :=
  eqToHom (congrArg underlying e.src_eq).symm ≫ edgeFunctor e.edge ≫
    eqToHom (congrArg underlying e.tgt_eq)

lemma act_cast {a b : Vertex Categories.{u}} (e : Edge a b)
    (E : CoherentSimplex Quasicategory.{u} true ⦋1⦌) (h : E = e.edge)
    (l : (E.ob 0).val = underlying a) (r : (E.ob 1).val = underlying b) :
    act e = eqToHom l.symm ≫ edgeFunctor E ≫ eqToHom r := by subst E; rfl

lemma cast_comp {A B C : SSet.{u}} (l : X = A) (m : Y = B) (r : Z = C)
    (p : X ⟶ Y) (q : Y ⟶ Z) (s : X ⟶ Z) (h : NaturallyEquivalent s (p ≫ q)) :
    NaturallyEquivalent (eqToHom l.symm ≫ s ≫ eqToHom r)
      ((eqToHom l.symm ≫ p ≫ eqToHom m) ≫ eqToHom m.symm ≫ q ≫ eqToHom r) := by
  subst A B C
  simpa using h

lemma act_comp {a b c : Vertex Categories.{u}} {p : Edge a b} {q : Edge b c} {s : Edge a c}
    (t : Edge.CompStruct p q s) : NaturallyEquivalent (act s) (act p ≫ act q) := by
  let T : Triangle := t.simplex
  have l : (T.ob 0).val = underlying a :=
    congrArg underlying ((congrArg (Categories.δ 1) t.d₂).trans p.src_eq)
  have m : (T.ob 1).val = underlying b :=
    congrArg underlying ((congrArg (Categories.δ 0) t.d₂).trans p.tgt_eq)
  have r : (T.ob 2).val = underlying c :=
    congrArg underlying ((congrArg (Categories.δ 0) t.d₀).trans q.tgt_eq)
  rw [act_cast s _ t.d₁ l r,act_cast p _ t.d₂ l m,act_cast q _ t.d₀ m r]
  exact cast_comp l m r _ _ _ (faces T)

abbrev ar (n : ℕ) : PointedArity.{u+1} := ⟨n⟩
variable (F : MonoidalDiagram.{u}) {l m n : ℕ}
def opMap (a : ar m ⟶ ar n) : value F m ⟶ value F n := act ((nerve.edgeMk a).map F)

lemma compose (a : ar l ⟶ ar m) (b : ar m ⟶ ar n) :
    NaturallyEquivalent (opMap F (a ≫ b)) (opMap F a ≫ opMap F b) :=
  act_comp (((nerve.nonempty_compStruct_iff a b _).mpr rfl).some.map F)

lemma identity (n : ℕ) : opMap F (𝟙 (ar n)) = 𝟙 _ := by
  unfold opMap
  erw [nerve.edgeMk_id,Edge.map_id]
  let x : Vertex Categories.{u} := F.app (op ⦋0⦌) (nerveEquiv.symm (ar n))
  let E : CoherentSimplex Quasicategory.{u} true ⦋1⦌ := Categories.σ 0 x
  have h : edgeFunctor E = 𝟙 (underlying x) := by
    ext m y
    refine (along E m.unop y).trans ?_
    apply x.unit 0 _ _ (admissible_image (SimplexCategory.σ (0 : Fin 1)) (edgeFlag m.unop))
    intro t
    ext z
    simp only [imageFlag,Set.mem_image,Set.mem_univ,true_and,Set.mem_singleton_iff]
    revert z
    decide
  erw [act_cast _ E rfl rfl rfl,h,eqToHom_refl,Category.id_comp,Category.id_comp]
  rfl

lemma chain {f g h : X ⟶ Y} (a : NaturallyEquivalent f g) (b : NaturallyEquivalent g h) :
    NaturallyEquivalent f h := ⟨a.some ≪≫ b.some⟩
lemma rev {f g : X ⟶ Y} (a : NaturallyEquivalent f g) : NaturallyEquivalent g f :=
  ⟨a.some.symm⟩
lemma same (f : X ⟶ Y) : NaturallyEquivalent f f := ⟨Iso.refl _⟩

lemma vary (p : X ⊗ Mapping X Y ⟶ Z) {f g : X ⟶ Y} (h : NaturallyEquivalent f g) :
    NaturallyEquivalent (lift (𝟙 X) (SSet.const (Named f)) ≫ p)
      (lift (𝟙 X) (SSet.const (Named g)) ≫ p) := by
  have w (x : Vertex (Mapping X Y)) :
      Named (lift (𝟙 X) (SSet.const x) ≫ p) = (curry p).app _ x := by
    have t : name (lift (𝟙 X) (SSet.const x) ≫ p) = SSet.const x ≫ curry p := by
      apply uncurry_injective
      rw [name,uncurry_curry,uncurry_natural_left,uncurry_curry]
      rfl
    unfold Named
    rw [t, NatTrans.comp_app,ConcreteCategory.comp_apply]
    apply congrArg ((curry p).app (op ⦋0⦌))
    have eq : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by decide
    change (Mapping X Y).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
    rw [eq,op_id,CategoryTheory.Functor.map_id]; rfl
  unfold NaturallyEquivalent
  rw [w,w]
  exact ⟨(mapHomotopyCategory (curry p)).mapIso h.some⟩

lemma evalName (f : X ⟶ Y) :
    lift (𝟙 X) (SSet.const (Named f)) ≫ uncurry (𝟙 (Mapping X Y)) = f := by
  rw [constName]
  have h := uncurry_natural_left (name f) (𝟙 (Mapping X Y))
  rw [Category.comp_id,name,uncurry_curry] at h
  have e := congrArg (fun t => (ρ_ X).inv ≫ t) h.symm
  change (ρ_ X).inv ≫ _ = (ρ_ X).inv ≫ (ρ_ X).hom ≫ f at e
  rw [Iso.inv_hom_id_assoc] at e
  exact e

lemma pair {f g a b : X ⟶ Y} (h : NaturallyEquivalent f g) (k : NaturallyEquivalent a b) :
    NaturallyEquivalent (lift f a) (lift g b) := by
  have l := vary (lift (uncurry (𝟙 (Mapping X Y))) (fst _ _ ≫ a)) h
  have r := vary (lift (fst _ _ ≫ g) (uncurry (𝟙 (Mapping X Y)))) k
  simp only [comp_lift,evalName,lift_fst_assoc,Category.id_comp] at l r
  exact chain l r

open MotYonedaFree (whisker)
lemma post {f g : X ⟶ Y} (h : NaturallyEquivalent f g) (b : Y ⟶ Z) :
    NaturallyEquivalent (f ≫ b) (g ≫ b) := by
  simpa using whisker h (𝟙 X) b
lemma pre {f g : Y ⟶ Z} (h : NaturallyEquivalent f g) (a : X ⟶ Y) :
    NaturallyEquivalent (a ≫ f) (a ≫ g) := by
  simpa using whisker h a (𝟙 Z)

def singleton : ar 1 ⟶ ar 0 := fun _ => none
def nullary : ar 0 ⟶ ar 1 := fun i => Fin.elim0 i
def input (i : Fin 2) : ar 1 ⟶ ar 2 := fun _ => some i
def fold : ar 2 ⟶ ar 1 := fun _ => some 0
lemma through (a : ar 2 ⟶ ar 1) (i : Fin 2) (h : input i ≫ a = 𝟙 _) :
    NaturallyEquivalent (opMap F (input i) ≫ opMap F a) (𝟙 _) := by
  have t := compose F (input i) a
  rw [h,identity] at t
  exact rev t

lemma emptyArity (h : CategoricalEquivalence (segalMap F 0)) :
    ∃ z : Vertex (value F 1),
      NaturallyEquivalent (opMap F (singleton ≫ nullary)) (SSet.const z) := by
  obtain ⟨g,hg,_⟩ := h
  let e : Vertex (power (value F 1) 0) := fun i => Fin.elim0 i
  have he : segalMap F 0 = SSet.const e := by
    ext m x
    funext i
    exact Fin.elim0 i
  rw [he,SSet.const_comp] at hg
  have h' := whisker (rev hg) (opMap F singleton) (opMap F nullary)
  rw [Category.id_comp,SSet.const_comp,SSet.comp_const] at h'
  exact ⟨_,chain (compose F singleton nullary) h'⟩

lemma unitLaws (h : CategoricalEquivalence (segalMap F 0)) :
    ∃ z : Vertex (value F 1), ∀ i : Fin 2,
      NaturallyEquivalent (opMap F (input i) ≫ opMap F fold) (𝟙 _) ∧
      NaturallyEquivalent (opMap F (input i) ≫ Mot.projection F 2 i) (𝟙 _) ∧
      NaturallyEquivalent (opMap F (input i) ≫ Mot.projection F 2 i.rev) (SSet.const z) := by
  obtain ⟨z,hz⟩ := emptyArity F h
  refine ⟨z,fun i => ⟨through F fold i ?_,through F (inert 2 i) i ?_,?_⟩⟩
  · funext x
    fin_cases x
    rfl
  · funext x
    fin_cases x
    fin_cases i <;> rfl
  · have he : input i ≫ inert 2 i.rev = singleton ≫ nullary := by
      funext x
      fin_cases i <;> rfl
    have t := compose F (input i) (inert 2 i.rev)
    rw [he] at t
    exact chain (rev t) hz

theorem existsUnit {C : SSet.{u+1}} {sm : C ⊗ C ⟶ C} (h : Mot.Pointed.Monoidal sm) :
    ∃ z, UnitObject sm z := by
  obtain ⟨F,e,⟨g,_,hg⟩,hf⟩ := h
  obtain ⟨z,hz⟩ := unitLaws F.val (F.property 0)
  let d (i : Fin 2) := g ≫ opMap F.val (input i)
  have w (i : Fin 2) (f : value F.val 2 ⟶ value F.val 1)
      (k : NaturallyEquivalent (opMap F.val (input i) ≫ f) (𝟙 _)) :
      NaturallyEquivalent (d i ≫ f ≫ e) (𝟙 C) := by
    have a := whisker k g e
    rw [Category.id_comp,Category.assoc] at a
    unfold d
    rw [Category.assoc]
    exact chain a hg
  have other (i : Fin 2) :
      NaturallyEquivalent (d i ≫ Mot.projection F.val 2 i.rev ≫ e)
        (SSet.const (e.app _ z)) := by
    have a := whisker (hz i).2.2 g e
    rw [SSet.const_comp,SSet.comp_const,Category.assoc] at a
    unfold d
    rw [Category.assoc]
    exact a
  have both (i : Fin 2) :
      NaturallyEquivalent (lift (d i ≫ Mot.projection F.val 2 0 ≫ e)
        (d i ≫ Mot.projection F.val 2 1 ≫ e) ≫ sm) (𝟙 C) := by
    have a := pre hf (d i)
    rw [← Category.assoc (d i) (lift _ _),comp_lift] at a
    exact chain (rev a) (w i _ (hz i).1)
  have one (i : Fin 2) := w i _ (hz i).2.1
  exact ⟨e.app _ z,chain (rev (post (pair (other 1) (one 1)) sm)) (both 1),
    chain (rev (post (pair (one 0) (other 0)) sm)) (both 0)⟩
end GeoVolumeTwo.MotCompactSmash.Unitors

namespace GeoVolumeTwo.MotCompactSmash
open Mot Mot.CompactSmash Mot.CompactGeneration Mot.Motivic Mot.Pointed SSet.HomotopyCategory

lemma compactGenerator {k : Type u} [Field k] {M : Model k} (p : Construction M) :
    ∀ b : Vertex (B k), Compact.{u+1,u} ((generators p).app _ b) := by
  have hH : (H M).Quasicategory := quasi M.line.generated.1
  exact freeCompact p (UnderColimits.filtered M.line.generated.1.2 _)

/-- The finite presentations characterize all compact pointed objects up to retract. -/
theorem compact_iff_retract {k : Type u} [Field k] {M : Model k} (p : Construction M)
    (x : Vertex (category p)) :
    Compact.{u+1,u} x ↔ ∃ y, FiniteColimitOf (generators p) y ∧ RetractsFrom x y := by
  refine ⟨retractFinite p.presentable _ p.generated x, ?_⟩
  rintro ⟨y, hy, r⟩
  have hC := quasi p.presentable
  exact Precomposition.retractClosed x y r
    (MotCompact.finiteCompact MotFiltered.compactClosure p.presentable.2 (generators p)
      (compactGenerator p) y hy)

/-- Evaluating the left unitor makes the smash with the unit a retract of
the second factor. This only uses the homotopy category of the functor category. -/
lemma leftUnitRetract {C : SSet.{u+1}} {sm : C ⊗ C ⟶ C} {x : Vertex C}
    (hx : UnitObject sm x) (y : Vertex C) : RetractsFrom (sm.app _ (x,y)) y := by
  obtain ⟨e⟩ := hx.1
  have r : RetractsFrom (Named (lift (SSet.const x) (𝟙 C) ≫ sm)) (Named (𝟙 C)) :=
    ⟨e.hom, e.inv, e.hom_inv_id⟩
  have h := mapRetract (MappingCore.evaluate C y) r
  rw [MotCompact.evaluateNamed, MotCompact.evaluateNamed] at h
  change RetractsFrom (sm.app _ ((SSet.const (X := C) x).app _ y, y)) y at h
  rwa [Mot.MappingUniversal.constVertex] at h

/-- The free pointing of the terminal object is compact by representability.
The retraction into the smash with this object and the left unitor then
give compactness of the unit selected by the monoidal structure. -/
lemma compactUnit {k : Type u} [Field k] {M : Model k} (p : Construction M)
    (represented : Mot.SmashTerminal.Expected.represented.{u})
    (retract : MotSmashRetraction.Expected.retract.{u}) :
    ∃ x, UnitObject p.sm x ∧ Compact.{u+1,u} x := by
  have hC := quasi p.presentable
  let t := (localization M).app _ p.pt
  let y := p.free.app _ t
  obtain ⟨b, ⟨i⟩⟩ := represented k M p
  have hr := Precomposition.retractClosed (C := category p)
  have ht : RetractsFrom t ((M.j ≫ localization M).app _ b) :=
    ⟨i.inv, i.hom, i.inv_hom_id⟩
  have hy : Compact.{u+1,u} y :=
    hr y _ (mapRetract p.free ht) (compactGenerator p b)
  obtain ⟨x, hx⟩ := Unitors.existsUnit p.coherent
  exact ⟨x, hx, hr x _ (retract p x) (hr _ y (leftUnitRetract hx y) hy)⟩

section ProjectiveLine
open AlgebraicGeometry
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)

/-- The section [1:0] is the zero section in the chart where the first
homogeneous coordinate is invertible. -/
def infinitySection {S : Scheme.{u}} (D : StandardCharts S 1) :
    Over.mk (𝟙 S) ⟶ projectiveSpace S 1 := by
  let e := (D.affineCoordinates 0).choose
  refine Over.homMk (AffineSpace.homOfVector (𝟙 S) (fun _ => 0) ≫ e.inv ≫
    (D.affineIso 0).inv ≫ (D.opens 0).ι) ?_
  have he := (D.affineCoordinates 0).choose_spec.1
  rw [Category.assoc, Category.assoc, Category.assoc, ← D.over, Iso.inv_hom_id_assoc,
    ← he, Iso.inv_hom_id_assoc, AffineSpace.homOfVector_over]
  rfl

/-- Specialize the general cofiber calculation to the actual section at infinity.
The two isomorphisms exhibit its representatives in the small smooth site. -/
theorem infinityCofiber {k : Type u} [Field k] {M : Model k} (p : Construction M) :
    let S := Spec (CommRingCat.of k)
    ∃ (D : StandardCharts S 1) (X Y : MotSite.Site k)
      (i : MotSite.obj X ≅ Over.mk (𝟙 S)) (j : MotSite.obj Y ≅ projectiveSpace S 1)
      (a : X ⟶ Y), (MotSite.forgetSite k).map a ≫ j.hom = i.hom ≫ infinitySection D ∧
      let b := (generators p).app _ (nerve.edgeMk a).edge
      (∃ t, Cofiber b t) ∧ ∀ t, Cofiber b t → Compact.{u+1,u} t := by
  intro S
  obtain ⟨D⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts S 1
  let L := projectiveSpace S 1
  have hp : IsProper L.hom := SchemeFoundations.ProperProjectiveSpace.isProper S 1
  have hs : Smooth L.hom := by
    have : IsZariskiLocalAtSource (@Smooth.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
    apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) D.opens D.cover
    intro m
    obtain ⟨e, he, _⟩ := D.affineCoordinates m
    rw [← D.over m, ← he, ← Category.assoc]
    infer_instance
  let s := infinitySection D
  have hi : IsClosedImmersion s.left := isClosedImmersion_of_comp_eq_id L.hom s.left (Over.w s)
  let X : MotSite.Sm k := ⟨Over.mk (𝟙 S),
    ⟨inferInstanceAs (Smooth (𝟙 S)), inferInstanceAs (LocallyOfFiniteType (𝟙 S)),
      inferInstanceAs (QuasiCompact (𝟙 S)), 1, s, inferInstance⟩⟩
  let Y : MotSite.Sm k := ⟨L, hs, inferInstance, inferInstance, 1, 𝟙 L, by
    change IsImmersion (𝟙 L.left)
    infer_instance⟩
  let i : MotSite.obj (toSkeleton X) ≅ Over.mk (𝟙 S) :=
    (MotSite.smProperty k).ι.mapIso (fromSkeletonToSkeletonIso X)
  let j : MotSite.obj (toSkeleton Y) ≅ L :=
    (MotSite.smProperty k).ι.mapIso (fromSkeletonToSkeletonIso Y)
  let a := (MotSite.forgetSite k).preimage (i.hom ≫ s ≫ j.inv)
  refine ⟨D, toSkeleton X, toSkeleton Y, i, j, a, ?_, pointed p (compactGenerator p) _ _ a⟩
  unfold a
  rw [CategoryTheory.Functor.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

end ProjectiveLine

theorem compacts_conditional
    (construction : Mot.Pointed.Expected.construction.{u})
    (represented : Mot.SmashTerminal.Expected.represented.{u})
    (retract : MotSmashRetraction.Expected.retract.{u}) :
    Mot.CompactSmash.Expected.compacts.{u} := by
  intro k _
  obtain ⟨M, ⟨p⟩⟩ := construction k
  exact ⟨M, p, ofUnit p (compactUnit p represented retract)⟩

end GeoVolumeTwo.MotCompactSmash

universe v8_closure_ca7f6173c77aa5a9_u0
theorem _root_.«GeoVolumeTwo».«MotCompactSmash».«compacts» : _root_.«GeoVolumeTwo».«Mot».«CompactSmash».«Expected».«compacts».{v8_closure_ca7f6173c77aa5a9_u0} :=
  @_root_.«GeoVolumeTwo».«MotCompactSmash».«compacts_conditional».{v8_closure_ca7f6173c77aa5a9_u0} (@_root_.«GeoVolumeTwo».«MotPointed».«construction».{v8_closure_ca7f6173c77aa5a9_u0}) (@_root_.«GeoVolumeTwo».«MotSmashTerminal».«represented».{v8_closure_ca7f6173c77aa5a9_u0}) (@_root_.«GeoVolumeTwo».«MotSmashRetraction».«retract».{v8_closure_ca7f6173c77aa5a9_u0})
