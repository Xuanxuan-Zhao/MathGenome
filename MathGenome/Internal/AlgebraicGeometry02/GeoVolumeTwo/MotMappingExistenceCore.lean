import Mathlib.CategoryTheory.ShrinkYoneda
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingExistenceCore
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingEnriched
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotMappingExistence
open GeoVolumeTwo.Mot Mot.Kan Mot.MappingUniversal MotMappingCore MotKan
open Pointwise Comparison SSet
variable {A B C Q T J : SSet.{u}}

open HomotopicalAlgebra in
lemma sectionAnodyne (p : B ⟶ A) (hp : Trivial p) (s : A ⟶ B) (hs : s ≫ p = 𝟙 _) :
    anodyneExtensions s := by
  have : Mono s := mono_of_mono_fac hs
  have : Fibration p := trivialFib p hp
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) s ∂Δ[1].ι
  let q := Functor.PullbackObjObj.ofHasPullback internalHom s p
  have : HasLiftingProperty t.ι p := by
    rw [internalHomAdjunction₂.hasLiftingProperty_iff _ q]
    exact (MotKan.boundary _).mpr ((restriction s p q).2 (.inr hp)) 1
  obtain ⟨H,h,k,e,_⟩ := relativePath s p t (𝟙 _) (p ≫ s) s (fst _ _ ≫ p)
    (by simp) (by rw [← Category.assoc,hs,Category.id_comp])
    (by simp) (by simp [hs]) (by rfl)
  intro X Y f hf
  have : Fibration f := (HomotopicalAlgebra.fibration_iff _).mpr hf
  constructor
  intro a b sq
  let r := asIso (Subcomplex.toRange s)
  obtain ⟨L,_,w,v⟩ := MotKan.prism (Subcomplex.range s) f 1 (p ≫ a)
    ((r.inv ▷ _) ≫ fst _ _ ≫ a) (H ≫ b)
    (by change _ = ι₁ ≫ _; rw [← Category.assoc ι₁,k,Category.assoc,Category.assoc,sq.w])
    (by
      apply (cancel_epi (r.hom ▷ Δ[1])).mp
      rw [← Category.assoc,← Category.assoc,← comp_whiskerRight,r.hom_inv_id,
        id_whiskerRight,Category.id_comp,Category.assoc,sq.w]
      change _ = (s ▷ _) ≫ H ≫ b
      rw [← Category.assoc (s ▷ _),e,Category.assoc])
    (by
      change ι₁ ≫ _ = _
      rw [ι₁_comp_assoc,ι₁_fst_assoc]
      apply (cancel_epi r.hom).mp
      rw [r.hom_inv_id_assoc,← Category.assoc,← Category.assoc,show
        r.hom ≫ (Subcomplex.range s).ι = s from rfl,hs,Category.id_comp])
  have eq : (s ▷ _) ≫ L = fst _ _ ≫ a := by
    change ((r.hom ≫ (Subcomplex.range s).ι) ▷ _) ≫ L = _
    rw [comp_whiskerRight,Category.assoc,w,← Category.assoc,← comp_whiskerRight,
      r.hom_inv_id,id_whiskerRight,Category.id_comp]
  exact ⟨⟨ι₀ ≫ L,by rw [← ι₀_comp_assoc,eq,ι₀_fst_assoc],
    by rw [Category.assoc,v,← Category.assoc,h,Category.id_comp]⟩⟩

lemma cancelSection [A.KanComplex] [Q.KanComplex] (p : B ⟶ A) (hp : Trivial p)
    (s : A ⟶ B) (hs : s ≫ p = 𝟙 _) (g : B ⟶ Q) (hg : Mot.WeakEquivalence (s ≫ g)) :
    Mot.WeakEquivalence g := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (HomotopicalAlgebra.fibrations SSet.{u}) := factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions
    (HomotopicalAlgebra.fibrations SSet.{u})
  let z := F.factorizationData g
  have : HomotopicalAlgebra.Fibration z.p := (HomotopicalAlgebra.fibration_iff _).mpr z.hp
  have := trivialFib p hp
  have : B.KanComplex := HomotopicalAlgebra.isFibrant_of_fibration p
  have ht := liftComposite (s ≫ z.i) z.p
    (anodyneExtensions.comp_mem _ _ (sectionAnodyne p hp s hs) z.hi)
    (by rw [Category.assoc,z.fac]; exact (weakIso _).mp hg)
  rw [← z.fac,weakIso]
  have : z.Z.KanComplex := HomotopicalAlgebra.isFibrant_of_fibration z.p
  exact (anodyneIso _ z.hi).comp (trivialIso _ ht)

lemma straighten [Q.KanComplex] [A.KanComplex] (p : A ⟶ Q)
    (hp : Mot.WeakEquivalence p) {n : ℕ} (a : (∂Δ[n] : SSet) ⟶ A)
    (b : Δ[n] ⟶ Q) (h : a ≫ p = ∂Δ[n].ι ≫ b) :
    ∃ (d : Δ[n] ⟶ A) (k : Δ[n] ⟶ Arr Q), ∂Δ[n].ι ≫ d = a ∧
      k ≫ src Q = d ≫ p ∧ k ≫ tgt Q = b ∧
      ∂Δ[n].ι ≫ k = curry (snd _ _ ≫ a ≫ p) := by
  obtain ⟨d,H,l,s,t,r⟩ := (homotopyTest p).mpr hp n a b (fst _ _ ≫ a ≫ p)
    (by rw [ι₀_fst_assoc]) (by rw [ι₁_fst_assoc,h])
  refine ⟨d,curry ((β_ _ _).hom ≫ H),l,?_,?_,?_⟩
  · rw [src,← end_uncurry,uncurry_curry]; exact s
  · rw [tgt,← end_uncurry,uncurry_curry]; exact t
  · apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_curry]
    change ((β_ _ _).hom ≫ (∂Δ[n].ι ▷ Δ[1])) ≫ H = _
    rw [Category.assoc,r]; rfl

lemma degOther (i : Fin 2) (e : T ⟶ Arr C) (j : Fin 3)
    (hj : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0)) :
    deg i e ≫ edgeRestriction C j = curry (snd _ _ ≫ e ≫ atI i C) := by
  have w : stdSimplex.δ j ≫ stdSimplex.σ.{u} i =
      SSet.const (stdSimplex.const 1 i _) := by
    rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      apply SSet.yonedaEquiv.injective <;> apply stdSimplex.objEquiv.injective <;> decide
  apply uncurry_injective
  rw [degFace,w,uncurry_curry]
  change (snd Δ[1] T ≫ MappingCore.atEnd i T) ≫ uncurry e = _
  rw [Category.assoc,end_uncurry]

lemma colTrivial [C.Quasicategory] [Q.KanComplex] (b : Q ⟶ C) (c : Vertex C)
    [(paths (SSet.const c) b).KanComplex]
    (h : Mot.WeakEquivalence (base (SSet.const c) b)) : Trivial (base (SSet.const c) b) := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a z} sq => ?_⟩
  obtain ⟨d,k,l,s,t,r⟩ := straighten _ h a z sq.w
  let e := a ≫ leg (SSet.const c) b
  have w : deg 1 e ≫ edgeRestriction C 0 = ∂Δ[n].ι ≫ k ≫ act b := by
    rw [degOther 1 e 0 (.inr ⟨rfl,rfl⟩),← Category.assoc ∂Δ[n].ι,r]
    change curry (snd _ _ ≫ (a ≫ leg _ _) ≫ tgt C) = _
    rw [(endsOf a).2]
    apply uncurry_injective
    rw [uncurry_curry,act,uncurry_natural_right,uncurry_curry,Category.assoc,Category.assoc,Category.assoc]
  obtain ⟨y,u,v,m⟩ := liftSpine ∂Δ[n].ι (d ≫ leg (SSet.const c) b) (k ≫ act b)
    (deg 1 e) (by rw [(endsOf d).2,src,ev,s])
    (by rw [← Category.assoc,l]; exact degId 1 e 2 (.inr rfl)) w
  let g := y ≫ edgeRestriction C 1
  have gs : g ≫ src C = z ≫ SSet.const c := by
    unfold g; rw [(faceEnds y).1,u,(endsOf d).1,comp_const,comp_const]
  have gt : g ≫ tgt C = z ≫ b := by unfold g; rw [(faceEnds y).2.1,v,tgt,ev,t]
  have ge : ∂Δ[n].ι ≫ g = e := by
    unfold g; rw [← Category.assoc,m]; exact degId 1 e 1 (.inl rfl)
  exact ⟨⟨pack z g gs gt,over_ext sq.w.symm ge,rfl⟩⟩

lemma limTrivial [C.Quasicategory] [Q.KanComplex] (b : Q ⟶ C) (c : Vertex C)
    [(paths b (SSet.const c)).KanComplex]
    (h : Mot.WeakEquivalence (base b (SSet.const c))) : Trivial (base b (SSet.const c)) := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a z} sq => ?_⟩
  obtain ⟨d,k,l,s,t,r⟩ := straighten _ h a z sq.w
  let e := a ≫ leg b (SSet.const c)
  have w : deg 0 e ≫ edgeRestriction C 2 = ∂Δ[n].ι ≫ k ≫ act b := by
    rw [degOther 0 e 2 (.inl ⟨rfl,rfl⟩),← Category.assoc ∂Δ[n].ι,r]
    change curry (snd _ _ ≫ (a ≫ leg _ _) ≫ src C) = _
    rw [(endsOf a).1]
    apply uncurry_injective
    rw [uncurry_curry,act,uncurry_natural_right,uncurry_curry,Category.assoc,Category.assoc,Category.assoc]
  obtain ⟨y,u,v,m⟩ := liftLeft ∂Δ[n].ι (k ≫ act b) (d ≫ leg b (SSet.const c))
    (deg 0 e) (by rw [(endsOf d).1,src,ev,s]) (goodAct k b) w
    (by rw [← Category.assoc,l]; exact degId 0 e 1 (.inr rfl))
  let g := y ≫ edgeRestriction C 0
  have gs : g ≫ src C = z ≫ b := by unfold g; rw [← (faceEnds y).2.2,u,tgt,ev,t]
  have gt : g ≫ tgt C = z ≫ SSet.const c := by
    unfold g; rw [← (faceEnds y).2.1,v,(endsOf d).2,comp_const,comp_const]
  have ge : ∂Δ[n].ι ≫ g = e := by
    unfold g; rw [← Category.assoc,m]; exact degId 0 e 0 (.inl rfl)
  exact ⟨⟨pack z g gs gt,over_ext sq.w.symm ge,rfl⟩⟩

variable {f g : A ⟶ C}

lemma contractOfTrivial (i : Fin 2) (c d : Vertex (paths f g))
    (h : Trivial (q i c (foot d))) : Contractible (between i c d) := by
  intro n a
  obtain ⟨s,t⟩ := endPair i c d a
  obtain ⟨b,hb⟩ := fromArrow i c (foot d) _ s (by rw [t,const_comp]; rfl)
  obtain ⟨z,hz⟩ := factorAt (foot d) (SSet.const (X := Δ[n]) d) (by rw [const_comp]; rfl)
  have w : CommSq b ∂Δ[n].ι (q i c (foot d)) z := by
    constructor
    apply intoInj (foot d)
    rw [Category.assoc,Category.assoc,hz,comp_const,← (arrowEnds _ _ _).2,
      ← Category.assoc,hb,t]
  have := (MotKan.boundary _).mpr h n
  obtain ⟨u,hu⟩ := intoPair i c d (w.lift ≫ arrow i c (foot d))
    (by rw [Category.assoc,(arrowEnds _ _ _).1,comp_const])
    (by rw [Category.assoc,(arrowEnds _ _ _).2,← Category.assoc,w.fac_right,hz])
  refine ⟨u,mapExt ?_⟩
  change (_ ≫ u) ≫ incl i c d = _
  rw [Category.assoc,hu,← Category.assoc,w.fac_left,hb]

lemma comparisonWeak [A.Quasicategory] [C.Quasicategory]
    (i : Fin 2) (c : Vertex (paths f g)) (x : Vertex A) (hf : Fill i c x)
    (z : between i (foot c) x ⟶ Arr (Arr C))
    (l : z ≫ act (src C) = incl i (foot c) x ≫ act f)
    (r : z ≫ act (tgt C) = incl i (foot c) x ≫ act g)
    (s : z ≫ atI i _ = SSet.const (bar c))
    (e : between i (foot c) x ⟶ fiberAt f g x)
    (t : z ≫ atI i.rev _ = e ≫ inc f g x) (he : Mot.WeakEquivalence e) :
    (R i c x).KanComplex ∧ Mot.WeakEquivalence (q i c x) := by
  obtain ⟨p,h⟩ := projection i c x
  have hp : Projects p := h
  obtain ⟨a,u,v⟩ := realize hp (𝟙 _) z (by rw [Category.id_comp,l]) (by rw [Category.id_comp,r]) s
  have : (between i (foot c) x).KanComplex := mappingKan _ _
  have : (fiberAt f g x).KanComplex := mappingKan _ _
  have ht := pTrivial hp hf
  have := trivialFib p ht
  refine ⟨HomotopicalAlgebra.isFibrant_of_fibration p, cancelSection p ht a u _ ?_⟩
  have eq : a ≫ q i c x = e := by
    apply mapExt
    change (a ≫ q i c x) ≫ inc f g x = _
    rw [Category.assoc,← (wEnds _ _ _).2,← Category.assoc,v,t]
  rw [eq]
  exact he

open Mot.MappingUniversal.Square

lemma initialOfComparison [A.Quasicategory] [C.Quasicategory] (y : Vertex C) (g : A ⟶ C)
    (c : Vertex (paths (SSet.const y) g))
    (h : ∀ x : Vertex A, ∃ (e : mappingSpace (foot c) x ⟶ fiberAt (SSet.const y) g x)
      (t : mappingSpace (foot c) x ⟶ Tri C),
      Mot.WeakEquivalence e ∧ t ≫ edgeRestriction C 2 = SSet.const (bar c) ∧
      t ≫ edgeRestriction C 0 = forgetEndpoints _ _ ≫ act g ∧
      t ≫ edgeRestriction C 1 = e ≫ inc (SSet.const y) g x) :
    ∀ d, Contractible (mappingSpace c d) := by
  intro d
  apply contractOfTrivial 0 c d
  let x := foot d
  have : (paths (SSet.const y) g).Quasicategory := pathsQuasi _ _
  have : (fiberAt (SSet.const y) g x).KanComplex := mappingKan _ _
  obtain ⟨e,a,he,k,m,j⟩ := h x
  have hf : Fill 0 c x := by
    intro U T i _ v w s l r
    exact fillCol i (v ≫ incl 0 (foot c) x) y g _ w
      (barPair 0 c x v).1 (barPair 0 c x v).2 s l r
  let b := a ≫ edgeRestriction C 1
  have ds : b ≫ atI 0 C = SSet.const y := by
    change (a ≫ edgeRestriction C 1) ≫ src C = _
    rw [(faceEnds a).1,k,(barEnds c _).1,comp_const]
  obtain ⟨z,u,v⟩ := Square.glue a (deg 0 b) (degId 0 b 1 (.inr rfl)).symm
  obtain ⟨hr,hq⟩ := comparisonWeak 0 c x hf z
    (by erw [← left,v]; exact degConst 0 b _ y 2 ds (.inl ⟨rfl,rfl⟩))
    (by erw [← right,u,m]; rfl) (by erw [atI,← bottom,u,k]; rfl) e
    (by change z ≫ tgt _ = _; rw [← top,v,degId 0 b 0 (.inl rfl)]; exact j) he
  have : (paths (SSet.const c) (intoPaths (SSet.const y) g x)).KanComplex := hr
  exact colTrivial (intoPaths (SSet.const y) g x) c hq

lemma terminalOfComparison [A.Quasicategory] [C.Quasicategory] (y : Vertex C) (f : A ⟶ C)
    (c : Vertex (paths f (SSet.const y)))
    (h : ∀ x : Vertex A, ∃ (e : mappingSpace x (foot c) ⟶ fiberAt f (SSet.const y) x)
      (t : mappingSpace x (foot c) ⟶ Tri C),
      Mot.WeakEquivalence e ∧ t ≫ edgeRestriction C 0 = SSet.const (bar c) ∧
      t ≫ edgeRestriction C 2 = forgetEndpoints _ _ ≫ act f ∧
      t ≫ edgeRestriction C 1 = e ≫ inc f (SSet.const y) x) :
    ∀ d, Contractible (mappingSpace d c) := by
  intro d
  apply contractOfTrivial 1 c d
  let x := foot d
  have : (paths f (SSet.const y)).Quasicategory := pathsQuasi _ _
  have : (fiberAt f (SSet.const y) x).KanComplex := mappingKan _ _
  obtain ⟨e,a,he,m,k,j⟩ := h x
  have hf : Fill 1 c x := by
    intro U T i _ v w s l r
    exact fillLim i (v ≫ incl 1 (foot c) x) y f _ w
      (barPair 1 c x v).1 (barPair 1 c x v).2 s l r
  let b := a ≫ edgeRestriction C 1
  have dt : b ≫ atI 1 C = SSet.const y := by
    change (a ≫ edgeRestriction C 1) ≫ tgt C = _
    rw [(faceEnds a).2.1,m,(barEnds c _).2,comp_const]
  obtain ⟨z,u,v⟩ := Square.glue (deg 1 b) a (degId 1 b 1 (.inl rfl))
  obtain ⟨hr,hq⟩ := comparisonWeak 1 c x hf z
    (by erw [← left,v,k]; rfl)
    (by erw [← right,u]; exact degConst 1 b _ y 0 dt (.inr ⟨rfl,rfl⟩))
    (by erw [atI,← top,v,m]; rfl) e
    (by change z ≫ src _ = _; rw [← bottom,u,degId 1 b 2 (.inr rfl)]; exact j) he
  have : (paths (intoPaths f (SSet.const y) x) (SSet.const c)).KanComplex := hr
  exact limTrivial (intoPaths f (SSet.const y) x) c hq

def RepresentsCocones (F : J ⟶ C) (c : Vertex (cocones F)) : Prop :=
  ∀ x : Vertex C,
    ∃ (e : mappingSpace (apex F c) x ⟶ mappingSpace (Named F) ((diagonal J C).app _ x))
      (h : mappingSpace (apex F c) x ⟶ Mapping Δ[2] (Mapping J C)),
      Mot.WeakEquivalence e ∧ h ≫ edgeRestriction _ 2 = SSet.const c.val.2 ∧
      h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act (diagonal J C) ∧
      h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _

def RepresentsCones (F : J ⟶ C) (c : Vertex (cones F)) : Prop :=
  ∀ x : Vertex C,
    ∃ (e : mappingSpace x c.val.1 ⟶ mappingSpace ((diagonal J C).app _ x) (Named F))
      (h : mappingSpace x c.val.1 ⟶ Mapping Δ[2] (Mapping J C)),
      Mot.WeakEquivalence e ∧ h ≫ edgeRestriction _ 0 = SSet.const c.val.2 ∧
      h ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ≫ act (diagonal J C) ∧
      h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _

theorem isColimit_iff {J C : SSet.{u}} [C.Quasicategory] (F : J ⟶ C) :
    ∀ c, IsColimit F c ↔ RepresentsCocones F c := by
  refine fun c => ⟨fun h x => (universalMaps F x).1 c h, ?_⟩
  revert c
  unfold RepresentsCocones IsColimit apex Mot.cocones
  rw [show fixedDiagram F = SSet.const (Named F) from (constName C F).symm]
  intro c h
  apply initialOfComparison (Named F) (diagonal J C) c
  intro x
  unfold MappingUniversal.inc fiberAt
  rw [constVertex]
  exact h x

theorem isLimit_iff {J C : SSet.{u}} [C.Quasicategory] (F : J ⟶ C) :
    ∀ c, IsLimit F c ↔ RepresentsCones F c := by
  refine fun c => ⟨fun h x => (universalMaps F x).2 c h, ?_⟩
  revert c
  unfold RepresentsCones IsLimit Mot.cones
  rw [show fixedDiagram F = SSet.const (Named F) from (constName C F).symm]
  intro c h
  apply terminalOfComparison (Named F) (diagonal J C) c
  intro x
  unfold MappingUniversal.inc fiberAt
  rw [constVertex]
  exact h x

/-- The two existence assertions to which the mapping criteria apply. -/
def SmallDiagramCompleteness : Prop :=
  (∀ J : SSet.{u+1}, Small.{u} J.N → ∀ f : J ⟶ Spaces.{u}, ∃ c, IsLimit f c) ∧
  HasSmallColimits.{u+1,u} Spaces.{u}

theorem completeness_iff : SmallDiagramCompleteness.{u} ↔
    ∀ J : SSet.{u+1}, Small.{u} J.N → ∀ F : J ⟶ Spaces.{u},
      (∃ c, RepresentsCones F c) ∧ (∃ c, RepresentsCocones F c) := by
  have : Spaces.{u}.Quasicategory := spaces.1
  unfold SmallDiagramCompleteness HasSmallColimits
  simp only [isLimit_iff,isColimit_iff,forall_and]


section Size
open Opposite
variable {K : SSet.{u+1}}

lemma smallLevels (h : Small.{u} K.N) : FunctorToTypes.Small.{u} K := by
  intro m
  let get : (Σ z : K.N, m.unop ⟶ ⦋z.dim⦌) → K.obj m :=
    fun z => K.map z.2.op z.1.simplex
  apply small_of_surjective (f := get)
  intro x
  obtain ⟨n,a,_,y,e⟩ := K.exists_nonDegenerate (n := m.unop.len) x
  exact ⟨⟨SSet.N.mk _ y.property,a⟩,e.symm⟩

abbrev Actions {n : SimplexCategory} (o : Index n → Space.{u}) :=
  ∀ (i j : Index n) (m : SimplexCategory) (s : Flag n m), Admissible i j s →
    Family m (o i).val (o j).val

lemma smallFixed {n : SimplexCategory} (o : Index n → Space.{u}) :
    Small.{u} {z : Spaces.{u}.obj (op n) // z.ob = o} := by
  let encode : {z : Spaces.{u}.obj (op n) // z.ob = o} → Actions o :=
    fun z => cast (congrArg Actions z.property) z.val.act
  apply small_of_injective (f := encode)
  rintro ⟨a,ha⟩ ⟨b,hb⟩ e
  dsimp only at ha hb
  subst o
  apply Subtype.ext
  apply CoherentSimplex.ext_act hb.symm
  change a.act = cast (congrArg Actions hb) b.act at e
  exact HEq.trans (heq_of_eq e) (by apply cast_heq)

lemma smallMaps (h : FunctorToTypes.Small.{u} K) (x : Vertex K → Space.{u}) :
    Small.{u} {p : K ⟶ Spaces.{u} // ∀ v : Vertex K, (p.app _ v).ob 0 = x v} := by
  let ob (n : SimplexCategoryᵒᵖ) (t : K.obj n) (i : Index n.unop) :=
    x (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op t)
  have eq (p : K ⟶ Spaces.{u}) (hp : ∀ v : Vertex K, (p.app _ v).ob 0 = x v)
      (n : SimplexCategoryᵒᵖ) (t : K.obj n) : (p.app n t).ob = ob n t := by
    funext i
    unfold ob
    rw [← hp,NatTrans.naturality_apply]; rfl
  have (n : SimplexCategoryᵒᵖ) (t : K.obj n) :
      Small.{u} {z : Spaces.{u}.obj n // z.ob = ob n t} := smallFixed (ob n t)
  let encode : {p : K ⟶ Spaces.{u} // ∀ v : Vertex K, (p.app _ v).ob 0 = x v} →
      ∀ n, ∀ t : K.obj n, {z : Spaces.{u}.obj n // z.ob = ob n t} :=
    fun p n t => ⟨p.val.app n t,eq p.val p.property n t⟩
  apply small_of_injective (f := encode)
  intro a b e
  apply Subtype.ext
  ext n t
  exact congrArg Subtype.val (congrFun (congrFun e n) t)

lemma smallPrism (h : Small.{u} K.N) (F G : K ⟶ Spaces.{u}) (n : SimplexCategory) :
    Small.{u} (MappingCore.Prism (stdSimplex.obj n) F G) := by
  let D := K ⊗ (Δ[1] ⊗ stdSimplex.obj n)
  have hs : FunctorToTypes.Small.{u} D := by
    intro m
    have := smallLevels h m
    change Small.{u} (K.obj m × ((Δ[1] : SSet.{u+1}).obj m ×
      (stdSimplex.{u+1}.obj n).obj m))
    have aux (k : SimplexCategory) : Small.{u} ((stdSimplex.{u+1}.obj k).obj m) :=
      small_of_injective stdSimplex.objEquiv.injective
    infer_instance
  let x : Vertex D → Space.{u} := fun v =>
    if stdSimplex.obj₀Equiv v.2.1 = 0 then (F.app _ v.1).ob 0 else (G.app _ v.1).ob 0
  have hx (p : MappingCore.Prism (stdSimplex.obj n) F G) (v : Vertex D) :
      (p.val.app _ v).ob 0 = x v := by
    obtain ⟨a,b,t⟩ := v
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    fin_cases i
    · have e := ConcreteCategory.congr_hom (NatTrans.congr_app p.property.1 (op ⦋0⦌)) (show Vertex (K ⊗ stdSimplex.obj n) from (a,t))
      exact congrArg (fun z : Vertex Spaces.{u} => z.ob 0) e
    · have e := ConcreteCategory.congr_hom (NatTrans.congr_app p.property.2 (op ⦋0⦌)) (show Vertex (K ⊗ stdSimplex.obj n) from (a,t))
      exact congrArg (fun z : Vertex Spaces.{u} => z.ob 0) e
  have := smallMaps hs x
  exact small_of_injective (f := fun p : MappingCore.Prism (stdSimplex.obj n) F G =>
    (⟨p.val,hx p⟩ : {p : D ⟶ Spaces.{u} // ∀ v : Vertex D, (p.app _ v).ob 0 = x v}))
    (fun _ _ e => Subtype.ext (congrArg (fun p : {p : D ⟶ Spaces.{u} // ∀ v : Vertex D, (p.app _ v).ob 0 = x v} => p.val) e))

lemma smallTransformations (h : Small.{u} K.N) (F G : K ⟶ Spaces.{u}) :
    FunctorToTypes.Small.{u} (mappingSpace (Named F) (Named G)) := by
  intro m
  obtain ⟨e,_⟩ := diagramMaps F G
  have := smallPrism h F G m.unop
  exact small_of_injective ((SSet.yonedaEquiv.symm.trans (e (stdSimplex.obj m.unop))).injective)

def shrinkIso (h : FunctorToTypes.Small.{u} K) :
    SSet.uliftFunctor.{u+1,u}.obj (FunctorToTypes.shrink.{u} K) ≅ K :=
  NatIso.ofComponents (fun m => Equiv.toIso
    (Equiv.ulift.trans (equivShrink.{u} (K.obj m)).symm)) (by
      intro m n a
      ext t
      change (equivShrink.{u} (K.obj n)).symm ((equivShrink.{u} (K.obj n)) _) = _
      rw [Equiv.symm_apply_apply]; rfl)

open HomotopicalAlgebra in
lemma kanOfLiftIso [K.KanComplex] (A : SSet.{u})
    (e : SSet.uliftFunctor.{u+1,u}.obj A ≅ K) : A.KanComplex := by
  apply (isFibrant_iff _).mpr
  constructor
  rw [modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {p _} _ => ?_⟩
  let q : (horn _ i : SSet.{u+1}) ⟶ SSet.uliftFunctor.{u+1,u}.obj A :=
    { app m := ↾fun z => ⟨p.app m ⟨⟨z.val.down⟩,z.property⟩⟩
      naturality := by
        intro m l f
        ext z
        exact congrArg ULift.up (NatTrans.naturality_apply p f ⟨⟨z.val.down⟩,z.property⟩) }
  obtain ⟨r,w⟩ := extendKan _ (anodyneExtensions.horn_ι i) (q ≫ e.hom)
  let s := r ≫ e.inv
  have hs : (horn _ i).ι ≫ s = q := by rw [← Category.assoc,w,Category.assoc,e.hom_inv_id,Category.comp_id]
  let R : Δ[_] ⟶ A :=
    { app m := ↾fun z => (s.app m ⟨z.down⟩).down
      naturality := by
        intro m l f
        ext z
        exact congrArg ULift.down (NatTrans.naturality_apply s f ⟨z.down⟩) }
  refine ⟨⟨R,?_,by subsingleton⟩⟩
  ext m z
  exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hs m)
    ⟨⟨z.val.down⟩,z.property⟩)

/-- Small Kan model for the full space of coherent transformations. -/
theorem transformationObject (h : Small.{u} K.N) (F G : K ⟶ Spaces.{u}) :
    ∃ L : Vertex Spaces.{u}, Nonempty (SSet.uliftFunctor.{u+1,u}.obj (L.ob 0).val ≅
      mappingSpace (Named F) (Named G)) := by
  have : Spaces.{u}.Quasicategory := spaces.1
  have := mappingKan (Named F) (Named G)
  let H := mappingSpace (Named F) (Named G)
  have hs : FunctorToTypes.Small.{u} H := smallTransformations h F G
  let e := shrinkIso hs
  let X : Space.{u} := ⟨FunctorToTypes.shrink.{u} H,kanOfLiftIso _ e⟩
  obtain ⟨L,hL⟩ := spaces.2 X
  refine ⟨L,?_⟩
  change L.ob 0 = X at hL
  rw [hL]
  exact ⟨e⟩

/-- The space of cones with point apex is the candidate limit. This comparison
at the point makes no assertion yet about composition with a universal cone. -/
theorem pointComparison (h : Small.{u} K.N) (F : K ⟶ Spaces.{u})
    (pt : Vertex Spaces.{u}) (hp : (pt.ob 0).val = 𝟙_ SSet.{u}) :
    ∃ L : Vertex Spaces.{u},
      Nonempty (SSet.uliftFunctor.{u+1,u}.obj (L.ob 0).val ≅
        mappingSpace ((diagonal K Spaces).app _ pt) (Named F)) ∧
      ∃ e : mappingSpace pt L ⟶ mappingSpace ((diagonal K Spaces).app _ pt) (Named F),
        Mot.WeakEquivalence e := by
  rw [diagonalNamed]
  obtain ⟨L,⟨i⟩⟩ := transformationObject h (SSet.const pt) F
  obtain ⟨a,ha⟩ := (MotMappingEnriched.homSpaces pt L).2
  have j : Mapping (pt.ob 0).val (L.ob 0).val ≅ (L.ob 0).val := by
    rw [hp]
    exact (unitNatIso (C := SSet.{u})).symm.app (L.ob 0).val
  exact ⟨L,⟨i⟩,_,weakPostIso ha ((SSet.uliftFunctor.mapIso j) ≪≫ i)⟩

lemma pointExists : ∃ pt : Vertex Spaces.{u}, (pt.ob 0).val = 𝟙_ SSet.{u} := by
  have h : (𝟙_ SSet.{u}).KanComplex := by
    apply kanOfExtensions
    intro A B i _ p
    exact ⟨toUnit B,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  obtain ⟨pt,w⟩ := spaces.2 ⟨𝟙_ SSet.{u},h⟩
  exact ⟨pt,congrArg Subtype.val w⟩

end Size

section Enriched
open MotMappingEnriched
variable {D : SSet.{u+1}} [D.Quasicategory] {x y : Vertex Spaces.{u}} {a b : Vertex D}

/-- Vertex surjectivity permits cancellation on all pointed groups directly. -/
lemma cancelReverse (e : mappingSpace x y ⟶ mappingSpace a b)
    (he : Mot.WeakEquivalence (reverse x y ≫ e)) : Mot.WeakEquivalence e := by
  have := (homSpaces x y).1
  have := liftedKan (x.ob 0) (y.ob 0)
  have := mappingKan a b
  have hr := (weakIso _).mp (weak_of_boundary _ (Resolution.reverse_test x y))
  have k := (weakIso _).mp he
  apply (weakIso _).mpr
  constructor
  · have h := k.1
    rw [compZero] at h
    exact (Function.Bijective.of_comp_iff _ hr.1).mp h
  intro n v
  obtain ⟨w,rfl⟩ := (reverse_vertices x y).2 v
  have h := k.2 n w
  rw [groupComp] at h
  exact (Function.Bijective.of_comp_iff _ (hr.2 n w)).mp h

/-- Extend triangles supplied on the enriched exponential across the entire
endpoint fiber. Only the prescribed comparison on the exponential is tested. -/
lemma extendComparison (l r : mappingSpace x y ⟶ Arr D)
    (s : l ≫ src D = SSet.const a) (m : l ≫ tgt D = r ≫ src D)
    (t : r ≫ tgt D = SSet.const b)
    (e : lifted (x.ob 0) (y.ob 0) ⟶ mappingSpace a b)
    (u : lifted (x.ob 0) (y.ob 0) ⟶ Tri D)
    (hl : u ≫ edgeRestriction D 2 = reverse x y ≫ l)
    (hr : u ≫ edgeRestriction D 0 = reverse x y ≫ r)
    (hd : u ≫ edgeRestriction D 1 = e ≫ forgetEndpoints a b)
    (he : Mot.WeakEquivalence e) :
    ∃ (f : mappingSpace x y ⟶ mappingSpace a b) (v : mappingSpace x y ⟶ Tri D),
      Mot.WeakEquivalence f ∧ v ≫ edgeRestriction D 2 = l ∧ v ≫ edgeRestriction D 0 = r ∧
      v ≫ edgeRestriction D 1 = f ≫ forgetEndpoints a b := by
  have := reverse_mono x y
  obtain ⟨v,h,k,j⟩ := liftSpine (reverse x y) l r u m hl hr
  let f := restrictTo (v ≫ edgeRestriction D 1)
    (by rw [(faceEnds v).1,h,s] : (v ≫ edgeRestriction D 1) ≫ src D = SSet.const a)
    (by rw [(faceEnds v).2.1,k,t] : (v ≫ edgeRestriction D 1) ≫ tgt D = SSet.const b)
  refine ⟨f,v,cancelReverse f ?_,h,k,rfl⟩
  have eq : reverse x y ≫ f = e := by
    apply mapExt
    rw [Category.assoc]
    change reverse x y ≫ v ≫ edgeRestriction D 1 = _
    rw [← Category.assoc,j,hd]
  rw [eq]
  exact he

variable {K : SSet.{u+1}}

lemma diagonalEnds (K : SSet.{u+1}) (x y : Vertex Spaces.{u}) :
    (forgetEndpoints x y ≫ act (diagonal K Spaces)) ≫ src _ =
      SSet.const ((diagonal K Spaces).app _ x) ∧
    (forgetEndpoints x y ≫ act (diagonal K Spaces)) ≫ tgt _ =
      SSet.const ((diagonal K Spaces).app _ y) := by
  have h := MappingUniversal.mem (𝟙 (mappingSpace x y))
  rw [Category.id_comp] at h
  rw [src,tgt,ev,ev,h.1,h.2,const_comp,const_comp]
  exact ⟨rfl,rfl⟩

theorem limitOfPrisms (F : K ⟶ Spaces.{u}) (c : Vertex (Mot.cones F))
    (h : ∀ x : Vertex Spaces.{u},
      ∃ (e : lifted (x.ob 0) (c.val.1.ob 0) ⟶ mappingSpace ((diagonal K Spaces).app _ x) (Named F))
        (t : lifted (x.ob 0) (c.val.1.ob 0) ⟶ Tri (Mapping K Spaces)),
        WeakTest e ∧ t ≫ edgeRestriction _ 2 =
          reverse x c.val.1 ≫ forgetEndpoints _ _ ≫ act (diagonal K Spaces) ∧
        t ≫ edgeRestriction _ 0 = SSet.const c.val.2 ∧
        t ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _) :
    IsLimit F c := by
  have : Spaces.{u}.Quasicategory := spaces.1
  apply (isLimit_iff F c).mpr
  intro x
  obtain ⟨e,t,w,l,r,d⟩ := h x
  have := liftedKan (x.ob 0) (c.val.1.ob 0)
  have := mappingKan ((diagonal K Spaces).app _ x) (Named F)
  obtain ⟨s,k⟩ := diagonalEnds K x c.val.1
  obtain ⟨v,z⟩ := barEnds c (mappingSpace x c.val.1)
  replace z := z.trans ((congrArg (SSet.const (X := mappingSpace x c.val.1) (foot c) ≫ ·) (show fixedDiagram F = SSet.const (Named F) from (constName _ _).symm)).trans (comp_const _ _))
  obtain ⟨f,u,hf,hl,hr,hd⟩ := extendComparison _ _ s (k.trans (by
    rw [v,const_comp])) z e t l (r.trans (comp_const _ _).symm) d (weak_of_boundary e w)
  exact ⟨f,u,hf,hr,hl,hd⟩

theorem colimitOfPrisms (F : K ⟶ Spaces.{u}) (c : Vertex (Mot.cocones F))
    (h : ∀ x : Vertex Spaces.{u},
      ∃ (e : lifted (c.val.1.ob 0) (x.ob 0) ⟶ mappingSpace (Named F) ((diagonal K Spaces).app _ x))
        (t : lifted (c.val.1.ob 0) (x.ob 0) ⟶ Tri (Mapping K Spaces)),
        WeakTest e ∧ t ≫ edgeRestriction _ 2 = SSet.const c.val.2 ∧
        t ≫ edgeRestriction _ 0 =
          reverse c.val.1 x ≫ forgetEndpoints _ _ ≫ act (diagonal K Spaces) ∧
        t ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _) :
    IsColimit F c := by
  have : Spaces.{u}.Quasicategory := spaces.1
  apply (isColimit_iff F c).mpr
  intro x
  obtain ⟨e,t,w,l,r,d⟩ := h x
  have := liftedKan (c.val.1.ob 0) (x.ob 0)
  have := mappingKan (Named F) ((diagonal K Spaces).app _ x)
  obtain ⟨s,k⟩ := diagonalEnds K c.val.1 x
  obtain ⟨v,z⟩ := barEnds c (mappingSpace c.val.1 x)
  replace v := v.trans ((congrArg (SSet.const (X := mappingSpace c.val.1 x) (foot c) ≫ ·) (show fixedDiagram F = SSet.const (Named F) from (constName _ _).symm)).trans (comp_const _ _))
  exact extendComparison _ _ v (z.trans ((const_comp _ _).trans s.symm)) k e t
    (l.trans (comp_const _ _).symm) r d (weak_of_boundary e w)

end Enriched

/-! Encoding prisms by actions of the flags that cross the interval.
The parameter is kept separate from the diagram and can be arbitrary. -/
namespace Crossing
open Opposite MotMappingCore.LongHom
variable {K P : SSet.{u+1}} {n m l : SimplexCategory}
  {a b c : Index n} {s t r : Flag n m}

abbrev Cell (K P : SSet.{u+1}) := K ⊗ (Δ[1] ⊗ P)
abbrev At (K P : SSet.{u+1}) (n : SimplexCategory) := (Cell K P).obj (op n)
abbrev label (z : At K P n) := stdSimplex.objEquiv z.2.1
abbrev time (z : At K P n) (a : Index n) : Fin 2 := (label z).toOrderHom a
abbrev obj (F : K ⟶ Spaces.{u}) (z : At K P n) := (F.app _ z.1).ob
abbrev along (F : K ⟶ Spaces.{u}) (z : At K P n) (h : Admissible a b s) :=
  row (F.app _ z.1) h
abbrev pull (z : At K P n) (f : l ⟶ n) : At K P l := (Cell K P).map f.op z
abbrev preFlag (h : Admissible a b s) (f : l ⟶ m) : Admissible a b (s ∘ f.toOrderHom) :=
  ⟨h.1.comp f.toOrderHom.monotone,fun _ => h.2 _⟩

structure Bridge (F G : K ⟶ Spaces.{u}) (P : SSet.{u+1}) where
  send : ∀ {n} (z : At K P n) {a b : Index n} {m} {s : Flag n m},
    Admissible a b s → time z a = 0 → time z b = 1 → Row (obj F z a) (obj G z b) m
  nat : ∀ {n} (z : At K P n) {a b : Index n} {m} {s : Flag n m}
    (h : Admissible a b s) i j {l} (f : l ⟶ m) x,
    send z (preFlag h f) i j ((obj F z a).val.map f.op x) =
      (obj G z b).val.map f.op (send z h i j x)
  reindex : ∀ {n} (z : At K P n) {l} (f : l ⟶ n) {a b : Index l} {m} {s : Flag l m}
    (h : Admissible a b s) i j, HEq (send (pull z f) h i j)
      (send z (admissible_image f h) i j)
  before : ∀ {n} (z : At K P n) {a b c : Index n} {m} {s t r : Flag n m}
    (h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r),
    (∀ k, r k = s k ∪ t k) → ∀ i (j : time z b = 0) k x,
      send z d i k x = send z g j k (along F z h x)
  after : ∀ {n} (z : At K P n) {a b c : Index n} {m} {s t r : Flag n m}
    (h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r),
    (∀ k, r k = s k ∪ t k) → ∀ i (j : time z b = 1) k x,
      send z d i k x = along G z g (send z h i j x)

variable {F G : K ⟶ Spaces.{u}}

lemma obj_pull (F : K ⟶ Spaces.{u}) (z : At K P n) (f : l ⟶ n) (i : Index l) :
    obj F (pull z f) i = obj F z (f.toOrderHom i) :=
  congrArg (fun X : Spaces.obj (op l) => X.ob i) (NatTrans.naturality_apply F f.op z.1)

lemma along_pull (F : K ⟶ Spaces.{u}) (z : At K P n) (f : l ⟶ n)
    {i j : Index l} {w : Flag l m} (h : Admissible i j w) :
    HEq (along F (pull z f) h) (along F z (admissible_image f h)) :=
  row_congr h h (NatTrans.naturality_apply F f.op z.1) rfl rfl rfl

abbrev choose := MotMappingEnriched.side

def combine {X Y U V : Space.{u}} (i j : Fin 2) (e : i ≤ j)
    (p : Row X U m) (q : Row Y V m) (w : i = 0 → j = 1 → Row X V m) :
    Row (choose X Y i) (choose U V j) m :=
  match i,j with
  | 0,0 => p
  | 0,1 => w rfl rfl
  | 1,0 => False.elim (by revert e; decide)
  | 1,1 => q

abbrev objects (F G : K ⟶ Spaces.{u}) (z : At K P n) (a : Index n) :=
  choose (obj F z a) (obj G z a) (time z a)

def action (B : Bridge F G P) (z : At K P n) (h : Admissible a b s) :
    Row (objects F G z a) (objects F G z b) m :=
  combine _ _ (MotMappingEnriched.ordered (label z) h) (along F z h) (along G z h) (B.send z h)

section
variable {X Y U V : Space.{u}} {i j : Fin 2} {e : i ≤ j}
  {p : Row X U m} {q' : Row Y V m} {w : i = 0 → j = 1 → Row X V m}

lemma combineZero (h : i = 0) (k : j = 0) : HEq (combine i j e p q' w) p := by
  subst i; subst j; rfl
lemma combineOne (h : i = 1) (k : j = 1) : HEq (combine i j e p q' w) q' := by
  subst i; subst j; rfl
lemma combineCross (h : i = 0) (k : j = 1) : HEq (combine i j e p q' w) (w h k) := by
  subst i; subst j; rfl
end

variable (B : Bridge F G P) (z : At K P n)

lemma lowObj (i : time z a = 0) : objects F G z a = obj F z a := by
  unfold objects; rw [i]; rfl
lemma highObj (i : time z a = 1) : objects F G z a = obj G z a := by
  unfold objects; rw [i]; rfl
lemma low (h : Admissible a b s) (i : time z a = 0) (j : time z b = 0) :
    HEq (action B z h) (along F z h) := by unfold action; exact combineZero i j
lemma high (h : Admissible a b s) (i : time z a = 1) (j : time z b = 1) :
    HEq (action B z h) (along G z h) := by unfold action; exact combineOne i j
lemma cross (h : Admissible a b s) (i : time z a = 0) (j : time z b = 1) :
    HEq (action B z h) (B.send z h i j) := by unfold action; exact combineCross i j

lemma cuts (h : Admissible a b s) :
    time z a = 0 ∧ time z b = 0 ∨ time z a = 0 ∧ time z b = 1 ∨
    time z a = 1 ∧ time z b = 1 := by
  have : time z a ≤ time z b := MotMappingEnriched.ordered _ h
  exact (show ∀ i j : Fin 2, i ≤ j → i = 0 ∧ j = 0 ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 1 by decide) _ _ this

lemma actionNat (h : Admissible a b s) (f : l ⟶ m) :
    ∀ x, action B z (preFlag h f) ((objects F G z a).val.map f.op x) =
      (objects F G z b).val.map f.op (action B z h x) := by
  rcases cuts z h with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
  · exact moveNat f (lowObj z i) (lowObj z j) (low B z h i j)
      (low B z _ i j) (row_nat _ h f _)
  · exact moveNat f (lowObj z i) (highObj z j) (cross B z h i j)
      (cross B z _ i j) (B.nat z h i j f)
  · exact moveNat f (highObj z i) (highObj z j) (high B z h i j)
      (high B z _ i j) (row_nat _ h f _)

lemma actionComp (h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r)
    (u : ∀ k, r k = s k ∪ t k) :
    ∀ x, action B z d x = action B z g (action B z h x) := by
  have hab : time z a ≤ time z b := MotMappingEnriched.ordered _ h
  have hbc : time z b ≤ time z c := MotMappingEnriched.ordered _ g
  rcases cuts z d with ⟨i,k⟩ | ⟨i,k⟩ | ⟨i,k⟩
  · have j : time z b = 0 := by omega
    exact moveComp (lowObj z i) (lowObj z j) (lowObj z k) (low B z h i j)
      (low B z g j k) (low B z d i k) ((F.app _ z.1).comp _ _ _ _ _ _ _ h g d u)
  · by_cases j : time z b = 0
    · exact moveComp (lowObj z i) (lowObj z j) (highObj z k) (low B z h i j)
        (cross B z g j k) (cross B z d i k) (B.before z h g d u i j k)
    · have j' : time z b = 1 := (show ∀ t : Fin 2, t ≠ 0 → t = 1 by decide) _ j
      exact moveComp (lowObj z i) (highObj z j') (highObj z k) (cross B z h i j')
        (high B z g j' k) (cross B z d i k) (B.after z h g d u i j' k)
  · have j : time z b = 1 := by omega
    exact moveComp (highObj z i) (highObj z j) (highObj z k) (high B z h i j)
      (high B z g j k) (high B z d i k) ((G.app _ z.1).comp _ _ _ _ _ _ _ h g d u)

def onCube (a b : Index n) :
    cube a b ⊗ (objects F G z a).val ⟶ (objects F G z b).val where
  app _ := ↾fun v => action B z v.1.down.property v.2
  naturality := by
    intro m l f
    ext v
    exact actionNat B z v.1.down.property f.unop v.2

def cell (B : Bridge F G P) (z : At K P n) : CoherentSimplex KanComplex false n where
  ob := objects F G z
  act i j m s h :=
    (SSet.yonedaEquiv.symm (show (cube.{u} i j).obj (op m) from ⟨⟨s,h⟩⟩) ▷ _) ≫ onCube B z i j
  inv _ _ _ _ _ h := by contradiction
  natural _ _ _ _ _ _ _ _ := rfl
  unit i m s h e := by
    change ∀ x, action B z h x = x
    by_cases k : time z i = 0
    · exact moveUnit (lowObj z k) (low B z h k k) ((F.app _ z.1).unit _ _ _ h e)
    · have k' : time z i = 1 := (show ∀ t : Fin 2, t ≠ 0 → t = 1 by decide) _ k
      exact moveUnit (highObj z k') (high B z h k' k') ((G.app _ z.1).unit _ _ _ h e)
  comp _ _ _ _ _ _ _ h g d u := actionComp B z h g d u

lemma cell_pull (f : l ⟶ n) : cell B (pull z f) = (cell B z).restrict f := by
  apply row_ext
  · funext i
    change objects F G (pull z f) i = objects F G z (f.toOrderHom i)
    unfold objects
    rw [obj_pull,obj_pull]; rfl
  intro i j m w h
  change HEq (action B (pull z f) h) (action B z (admissible_image f h))
  rcases cuts (pull z f) h with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
  · exact (low B _ h p q).trans ((along_pull F z f h).trans
      (low B z (admissible_image f h) p q).symm)
  · exact (cross B _ h p q).trans ((B.reindex z f h p q).trans
      (cross B z (admissible_image f h) p q).symm)
  · exact (high B _ h p q).trans ((along_pull G z f h).trans
      (high B z (admissible_image f h) p q).symm)

def encode (B : Bridge F G P) : MappingCore.Prism P F G := by
  let H : Cell K P ⟶ Spaces.{u} :=
    { app _ := ↾fun v => cell B v
      naturality := by intro i j f; ext v; exact cell_pull B v f.unop }
  refine ⟨H,?_,?_⟩
  · ext i v
    let z : At K P i.unop := (v.1, stdSimplex.const 1 0 _,v.2)
    change cell B z = F.app _ z.1
    exact row_ext _ _ (funext fun _ => lowObj (G := G) z rfl) (fun _ _ _ _ h => low B z h rfl rfl)
  · ext i v
    let z : At K P i.unop := (v.1, stdSimplex.const 1 1 _,v.2)
    change cell B z = G.app _ z.1
    exact row_ext _ _ (funext fun _ => highObj (F := F) z rfl) (fun _ _ _ _ h => high B z h rfl rfl)

variable (H : MappingCore.Prism P F G)

abbrev readRow (z : At K P n) (h : Admissible a b s) := row (H.val.app _ z) h

lemma atLow (e : ∀ i, time z i = 0) : H.val.app _ z = F.app _ z.1 := by
  obtain ⟨x,p,y⟩ := z
  have w : p = stdSimplex.const 1 0 _ := by apply stdSimplex.ext; intro i; exact e i
  subst p
  exact ConcreteCategory.congr_hom (NatTrans.congr_app H.property.1 (op n))
    (show (K ⊗ P).obj (op n) from (x,y))

lemma atHigh (e : ∀ i, time z i = 1) : H.val.app _ z = G.app _ z.1 := by
  obtain ⟨x,p,y⟩ := z
  have w : p = stdSimplex.const 1 1 _ := by apply stdSimplex.ext; intro i; exact e i
  subst p
  exact ConcreteCategory.congr_hom (NatTrans.congr_app H.property.2 (op n))
    (show (K ⊗ P).obj (op n) from (x,y))

lemma lowEndpoint (i : time z a = 0) : (H.val.app _ z).ob a = obj F z a := by
  let f := SimplexCategory.const n n a
  have e := NatTrans.naturality_apply H.val f.op z
  exact (congrArg (fun X : Spaces.obj (op n) => X.ob a) (e.symm.trans
    (atLow (pull z f) H (fun _ => i)))).trans (obj_pull F z f a)

lemma highEndpoint (i : time z a = 1) : (H.val.app _ z).ob a = obj G z a := by
  let f := SimplexCategory.const n n a
  have e := NatTrans.naturality_apply H.val f.op z
  exact (congrArg (fun X : Spaces.obj (op n) => X.ob a) (e.symm.trans
    (atHigh (pull z f) H (fun _ => i)))).trans (obj_pull G z f a)

lemma localRow (D : K ⟶ Spaces.{u}) (h : Admissible a b s)
    (e : ∀ f : n ⟶ n, (∀ i, ∃ j, f.toOrderHom i ∈ s j) →
      H.val.app _ (pull z f) = D.app _ (pull z f).1) :
    HEq (readRow H z h) (along D z h) := by
  obtain ⟨f,w,k⟩ := retractFlag h
  have t : (H.val.app _ z).restrict f = (D.app _ z.1).restrict f :=
    (NatTrans.naturality_apply H.val f.op z).symm.trans
      ((e f k).trans (NatTrans.naturality_apply D f.op z.1))
  have i := w 0 _ (h.2 0).1
  have j := w 0 _ (h.2 0).2.1
  exact (row_congr (admissible_image f h) h (X := H.val.app _ z) rfl i j (fix_image w)).symm.trans
    ((row_congr h h t rfl rfl rfl).trans
      (row_congr (admissible_image f h) h (X := D.app _ z.1) rfl i j (fix_image w)))

lemma readLow (h : Admissible a b s) (j : time z b = 0) :
    HEq (readRow H z h) (along F z h) := by
  apply localRow z H F h
  intro f hf
  apply atLow
  intro i
  obtain ⟨k,hk⟩ := hf i
  exact le_antisymm (((label z).toOrderHom.monotone ((h.2 k).2.2 hk).2).trans_eq j) (Fin.zero_le _)

lemma readHigh (h : Admissible a b s) (i : time z a = 1) :
    HEq (readRow H z h) (along G z h) := by
  apply localRow z H G h
  intro f hf
  apply atHigh
  intro j
  obtain ⟨k,hk⟩ := hf j
  exact le_antisymm (Fin.le_last _) (i.symm.trans_le ((label z).toOrderHom.monotone ((h.2 k).2.2 hk).1))

def readCross (h : Admissible a b s) (i : time z a = 0) (j : time z b = 1) :=
  (moveRow (lowEndpoint z H i).symm (highEndpoint z H j).symm (readRow H z h)).choose

lemma readCross_heq (h : Admissible a b s) (i : time z a = 0) (j : time z b = 1) :
    HEq (readCross z H h i j) (readRow H z h) :=
  (moveRow (lowEndpoint z H i).symm (highEndpoint z H j).symm (readRow H z h)).choose_spec

def decode (H : MappingCore.Prism P F G) : Bridge F G P where
  send z _ _ _ _ h i j := readCross z H h i j
  nat z _ _ _ _ h i j _ f := moveNat f (lowEndpoint z H i).symm (highEndpoint z H j).symm
    (readCross_heq z H h i j) (readCross_heq z H (preFlag h f) i j) (row_nat _ h f _)
  reindex z _ f _ _ _ _ h i j := (readCross_heq _ H h i j).trans
    ((row_congr h h (NatTrans.naturality_apply H.val f.op z) rfl rfl rfl).trans
      (readCross_heq _ H (admissible_image f h) i j).symm)
  before z _ _ _ _ _ _ _ h g d u i j k := moveComp (lowEndpoint z H i).symm (lowEndpoint z H j).symm
    (highEndpoint z H k).symm (readLow z H h j).symm (readCross_heq z H g j k)
    (readCross_heq z H d i k) ((H.val.app _ z).comp _ _ _ _ _ _ _ h g d u)
  after z _ _ _ _ _ _ _ h g d u i j k := moveComp (lowEndpoint z H i).symm (highEndpoint z H j).symm
    (highEndpoint z H k).symm (readCross_heq z H h i j) (readHigh z H g j).symm
    (readCross_heq z H d i k) ((H.val.app _ z).comp _ _ _ _ _ _ _ h g d u)

theorem encode_decode : encode (decode H) = H := by
  apply Subtype.ext
  ext n z
  change cell (decode H) z = H.val.app _ z
  apply row_ext
  · funext i
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (time z i) with h | h
    · exact (lowObj (F := F) (G := G) z h).trans (lowEndpoint z H h).symm
    · exact (highObj (F := F) (G := G) z h).trans (highEndpoint z H h).symm
  intro a b m s h
  rcases cuts z h with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
  · exact (low (decode H) z h i j).trans (readLow z H h j).symm
  · exact (cross (decode H) z h i j).trans (readCross_heq z H h i j)
  · exact (high (decode H) z h i j).trans (readHigh z H h i).symm

@[ext] lemma Bridge.ext {U V : Bridge F G P}
    (h : ∀ {n} (z : At K P n) {a b : Index n} {m} {s : Flag n m}
      (w : Admissible a b s) i j x, U.send z w i j x = V.send z w i j x) : U = V := by
  cases U; cases V; congr 1; funext n z a b m s w i j x; exact h z w i j x

theorem decode_encode : decode (encode B) = B := by
  apply Bridge.ext
  intro n z a b m s h i j x
  exact congrFun (eq_of_heq ((readCross_heq z (encode B) h i j).trans
    (cross B z h i j))) x

def equivalence (F G : K ⟶ Spaces.{u}) (P : SSet.{u+1}) :
    Bridge F G P ≃ MappingCore.Prism P F G where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

abbrev vertex (X : Space.{u}) : Vertex Spaces.{u} := spaceSimplex X ⦋0⦌
abbrev fixed (K : SSet.{u+1}) (X : Space.{u}) : K ⟶ Spaces.{u} := SSet.const (vertex X)
abbrev up (X : SSet.{u}) := SSet.uliftFunctor.{u+1,u}.obj X

namespace Coend

variable (F : K ⟶ Spaces.{u}) (P : SSet.{u+1})

/-- Generators consist of a crossing flag together with an input at its source. -/
abbrev Raw (m : SimplexCategory) :=
  Σ n : SimplexCategory, Σ z : At K P n, Σ a : Index n, Σ b : Index n,
    Σ s : Flag n m, {_x : (obj F z a).val.obj (op m) //
      Admissible a b s ∧ time z a = 0 ∧ time z b = 1}

abbrev Test := Σ X : Space.{u}, Bridge F (fixed K X) P
abbrev ProductAt (m : SimplexCategory) := ∀ q : Test F P, q.1.val.obj (op m)

variable {F P}

def symbol (z : At K P n) (h : Admissible a b s) (i : time z a = 0) (j : time z b = 1)
    (x : (obj F z a).val.obj (op m)) : ProductAt F P m :=
  fun q => q.2.send z h i j x

def interpret (v : Raw F P m) : ProductAt F P m :=
  match v with
  | ⟨_,z,_,_,_,x,h,i,j⟩ => symbol z h i j x

variable (F P)

/-- Identify precisely the relations satisfied by all Kan-valued cocones. -/
abbrev Level (m : SimplexCategory) := Set.range (@interpret K m F P)

variable {F P}

def gen (z : At K P n) (h : Admissible a b s) (i : time z a = 0) (j : time z b = 1)
    (x : (obj F z a).val.obj (op m)) : Level F P m :=
  ⟨symbol z h i j x,⟨⟨n,z,a,b,s,x,h,i,j⟩,rfl⟩⟩

lemma generated (v : Level F P m) :
    ∃ (n : SimplexCategory) (z : At K P n) (a b : Index n) (s : Flag n m)
      (h : Admissible a b s) (i : time z a = 0) (j : time z b = 1)
      (x : (obj F z a).val.obj (op m)), v = gen z h i j x := by
  obtain ⟨_,⟨n,z,a,b,s,x,h,i,j⟩,rfl⟩ := v
  exact ⟨n,z,a,b,s,h,i,j,x,rfl⟩

def mapLevel (f : l ⟶ m) (v : Level F P m) : Level F P l := by
  refine ⟨fun q => q.1.val.map f.op (v.val q),?_⟩
  obtain ⟨n,z,a,b,s,h,i,j,x,rfl⟩ := generated v
  refine ⟨⟨n,z,a,b,_,(obj F z a).val.map f.op x,preFlag h f,i,j⟩,?_⟩
  funext q
  exact q.2.nat z h i j f x

variable (F P)

def weight : SSet.{u+1} where
  obj m := Level F P m.unop
  map f := ↾mapLevel f.unop
  map_id := by
    intro m
    ext v q
    exact ConcreteCategory.congr_hom (q.1.val.map_id m) (v.val q)
  map_comp := by
    intro m l n f g
    ext v q
    exact ConcreteCategory.congr_hom (q.1.val.map_comp f g) (v.val q)

lemma smallWeight (h : Small.{u} K.N) (hp : FunctorToTypes.Small.{u} P) :
    FunctorToTypes.Small.{u} (weight F P) := by
  intro m
  have hK := smallLevels h
  have hs (n : SimplexCategory) : Small.{u} (At K P n) := by
    change Small.{u} (K.obj (op n) × ((Δ[1] : SSet.{u+1}).obj (op n) × P.obj (op n)))
    have : Small.{u} ((Δ[1] : SSet.{u+1}).obj (op n)) :=
      small_of_injective stdSimplex.objEquiv.injective
    infer_instance
  have : Small.{u} (Raw F P m.unop) := by unfold Raw; infer_instance
  exact small_of_surjective (f := Set.rangeFactorization (@interpret K m.unop F P))
    Set.rangeFactorization_surjective

variable {F P} {X : Space.{u}}

def eval (B : Bridge F (fixed K X) P) : weight F P ⟶ up X.val where
  app _ := ↾fun v => ⟨v.val ⟨X,B⟩⟩
  naturality := by intros; rfl

lemma gen_nat (z : At K P n) (h : Admissible a b s) (i : time z a = 0) (j : time z b = 1)
    (x : (obj F z a).val.obj (op m)) (f : l ⟶ m) :
    (weight F P).map f.op (gen (F := F) z h i j x) =
      gen (F := F) z (preFlag h f) i j ((obj F z a).val.map f.op x) := by
  apply Subtype.ext
  funext q
  exact (q.2.nat z h i j f x).symm

lemma gen_pre (z : At K P n) (f : l ⟶ n) {i j : Index l} {w : Flag l m}
    (h : Admissible i j w) (u : time (pull z f) i = 0) (v : time (pull z f) j = 1) :
    HEq (gen (F := F) (pull z f) h u v) (gen (F := F) z (admissible_image f h) u v) := by
  suffices ∀ {A B : Type u} (a : A → Level F P m) (b : B → Level F P m),
      A = B → (∀ q : Test F P, HEq (fun x => (a x).val q) (fun x => (b x).val q)) →
      HEq a b by
    apply this
    · exact congrArg (fun X : Space.{u} => X.val.obj (op m)) (obj_pull F z f i)
    · intro q
      exact q.2.reindex z f h u v
  intro A B a b e k
  subst B
  apply heq_of_eq
  funext x
  apply Subtype.ext
  funext q
  exact congrFun (eq_of_heq (k q)) x

def read (p : weight F P ⟶ up X.val) : Bridge F (fixed K X) P where
  send z _ _ _ _ h i j x := (p.app _ (gen (F := F) z h i j x)).down
  nat z _ _ _ _ h i j _ f x := by
    dsimp only
    rw [← gen_nat z h i j x f]
    exact congrArg ULift.down (NatTrans.naturality_apply p f.op (gen (F := F) z h i j x))
  reindex z _ f _ _ _ _ h i j := by
    have aux {A B : Type u} {m : SimplexCategory} (u : A → Level F P m) (v : B → Level F P m)
        (e : HEq u v) (w : A = B) :
        HEq (fun x => (p.app _ (u x)).down) (fun y => (p.app _ (v y)).down) := by
      subst B; cases e; rfl
    exact aux _ _ (gen_pre (F := F) z f h i j)
      (congrArg (fun X : Space.{u} => X.val.obj _) (obj_pull F z f _))
  before z _ _ _ _ _ _ _ h g d u i j k x := by
    apply congrArg (fun t => (p.app _ t).down)
    apply Subtype.ext
    funext q
    exact q.2.before z h g d u i j k x
  after z _ _ _ _ _ _ _ h g d u i j k x := by
    apply congrArg (fun t => (p.app _ t).down)
    apply Subtype.ext
    funext q
    exact q.2.after z h g d u i j k x

def represent (F : K ⟶ Spaces.{u}) (P : SSet.{u+1}) (X : Space.{u}) :
    (weight F P ⟶ up X.val) ≃ Bridge F (fixed K X) P where
  toFun := read
  invFun := eval
  left_inv p := by
    ext n v
    obtain ⟨l,z,a,b,s,h,i,j,x,rfl⟩ := generated v
    rfl
  right_inv B := by apply Bridge.ext; intros; rfl

def prismRep (F : K ⟶ Spaces.{u}) (P : SSet.{u+1}) (X : Space.{u}) :
    (weight F P ⟶ up X.val) ≃ (P ⟶ mappingSpace (Named F) (Named (fixed K X))) :=
  ((represent F P X).trans (equivalence F (fixed K X) P)).trans
    (prismEquiv P F (fixed K X)).symm

def lowerMap {A D : SSet.{u}} (p : up A ⟶ up D) : A ⟶ D where
  app m := ↾fun x => (p.app m ⟨x⟩).down
  naturality := by
    intro m l f
    ext x
    exact congrArg ULift.down (NatTrans.naturality_apply p f ⟨x⟩)

def shrinkRep (h : FunctorToTypes.Small.{u} (weight F P)) (X : Space.{u}) :
    (FunctorToTypes.shrink.{u} (weight F P) ⟶ X.val) ≃
      (P ⟶ mappingSpace (Named F) (Named (fixed K X))) :=
  Equiv.trans
    { toFun := fun p => (shrinkIso h).inv ≫ SSet.uliftFunctor.map p
      invFun := fun p => lowerMap ((shrinkIso h).hom ≫ p)
      left_inv := by
        intro p
        dsimp only
        rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp]
        rfl
      right_inv := by
        intro p
        change (shrinkIso h).inv ≫ (shrinkIso h).hom ≫ p = _
        rw [Iso.inv_hom_id_assoc] }
    (prismRep F P X)

lemma unitSmall : FunctorToTypes.Small.{u} (𝟙_ SSet.{u+1}) := by
  intro n
  change Small.{u} PUnit.{u+2}
  infer_instance

abbrev pt := 𝟙_ SSet.{u+1}

def rawColimit (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) : SSet.{u} :=
  have := smallWeight F pt h unitSmall
  FunctorToTypes.shrink.{u} (weight F pt)

def legsEquiv (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) (X : Space.{u}) :
    (rawColimit F h ⟶ X.val) ≃ (pt ⟶ mappingSpace (Named F) (Named (fixed K X))) :=
  shrinkRep (smallWeight F pt h unitSmall) X

lemma coconeWith (F : K ⟶ Spaces.{u}) (X : Space.{u})
    (p : pt ⟶ mappingSpace (Named F) (Named (fixed K X))) :
    ∃ c : Vertex (Mot.cocones F), c.val.1 = vertex X ∧
      c.val.2 = (p ≫ forgetEndpoints _ _).app _ PUnit.unit := by
  let d := p ≫ forgetEndpoints _ _
  have s : d ≫ src _ = SSet.const (vertex X) ≫ fixedDiagram F := by
    rw [show fixedDiagram F = SSet.const (Named F) from (constName _ _).symm,comp_const]
    exact (MappingUniversal.mem p).1
  have t : d ≫ tgt _ = SSet.const (vertex X) ≫ diagonal K Spaces := by
    rw [const_comp,diagonalNamed]
    exact (MappingUniversal.mem p).2
  exact ⟨(pack _ _ s t).app _ PUnit.unit, constVertex _ _,rfl⟩

theorem candidate (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) :
    ∃ (X : Space.{u}) (i : rawColimit F h ⟶ X.val) (c : Vertex (Mot.cocones F)),
      anodyneExtensions i ∧ c.val.1 = vertex X ∧
      c.val.2 = (legsEquiv F h X i ≫ forgetEndpoints _ _).app _ PUnit.unit := by
  obtain ⟨R,e,k⟩ := replacement.{u}
  let A := rawColimit F h
  let X : Space.{u} := ⟨R.obj A,(k A).2.1⟩
  obtain ⟨c,a,b⟩ := coconeWith F X (legsEquiv F h X (e.app A))
  exact ⟨X,e.app A,c,(k A).1,a,b⟩

end Coend

open MotMappingEnriched
variable {X Y : Space.{u}} {R : SSet.{u+1}}

abbrev baseChange (p : R ⟶ P) (z : At K R n) : At K P n :=
  (z.1,z.2.1,p.app _ z.2.2)

def Bridge.change (B : Bridge F G P) (p : R ⟶ P) : Bridge F G R where
  send z _ _ _ _ h i j := B.send (baseChange p z) h i j
  nat z _ _ _ _ h i j _ f := B.nat (baseChange p z) h i j f
  reindex z _ f _ _ _ _ h i j := by
    have e : baseChange p (pull z f) = pull (baseChange p z) f := by
      refine Prod.ext rfl ?_
      refine Prod.ext rfl ?_
      exact NatTrans.naturality_apply p f.op _
    refine HEq.trans ?_ (B.reindex (baseChange p z) f h i j)
    exact (show ∀ (u v : At K P _) (e : u = v) i j i' j',
      HEq (B.send u h i j) (B.send v h i' j') from by rintro _ _ rfl; intros; rfl) _ _ e _ _ _ _
  before z _ _ _ _ _ _ _ h g d u i j k := B.before (baseChange p z) h g d u i j k
  after z _ _ _ _ _ _ _ h g d u i j k := B.after (baseChange p z) h g d u i j k

lemma encode_change (p : R ⟶ P) :
    (encode (B.change p)).val = (K ◁ (Δ[1] ◁ p)) ≫ (encode B).val := by
  ext m z
  apply row_ext
  · rfl
  intro a b l s h
  change HEq (action (B.change p) z h) (action B (baseChange p z) h)
  rfl

def stamp (z : At K P n) (h : Admissible a b s) (i : time z a = 0) : P.obj (op m) :=
  P.map (lastLower (label z) h i).op z.2.2

lemma stamp_nat (h : Admissible a b s) (i : time z a = 0) (f : l ⟶ m) :
    stamp z (preFlag h f) i = P.map f.op (stamp z h i) := by
  have e : lastLower (label z) (preFlag h f) i = f ≫ lastLower (label z) h i := by
    ext k : 3
    exact (last_spec _ _ _ k).unique (last_spec _ h i _)
  unfold stamp
  rw [e,op_comp,P.map_comp]; rfl

lemma stamp_pre (f : l ⟶ n) {i j : Index l} {w : Flag l m}
    (h : Admissible i j w) (u : time (pull z f) i = 0) :
    stamp (pull z f) h u = stamp z (admissible_image f h) u := by
  unfold stamp
  rw [last_image (label z) f h u,op_comp,P.map_comp]; rfl

abbrev applyAt (p : P ⊗ up X.val ⟶ up Y.val) (t : P.obj (op m))
    (x : X.val.obj (op m)) : Y.val.obj (op m) := (p.app _ (t,⟨x⟩)).down

def Bridge.post (D : Bridge F (fixed K X) P) (p : P ⊗ up X.val ⟶ up Y.val) :
    Bridge F (fixed K Y) P where
  send z _ _ _ _ h i j x := applyAt (X := X) (Y := Y) p (stamp z h i) (D.send z h i j x)
  nat z _ _ m _ h i j _ f x := by
    rw [stamp_nat z h i f,D.nat z h i j f]
    let t : (P ⊗ up X.val).obj (op m) := (stamp z h i,ULift.up (D.send z h i j x))
    have E := NatTrans.naturality_apply p f.op t
    exact congrArg ULift.down E
  reindex z _ f _ _ _ _ h i j := by
    have aux {A A' : Type u} {m : SimplexCategory} (u : A → X.val.obj (op m))
        (v : A' → X.val.obj (op m)) (t t' : P.obj (op m)) (e : HEq u v) (w : A = A') (r : t = t') :
        HEq (fun x => applyAt (X := X) (Y := Y) p t (u x))
          (fun y => applyAt (X := X) (Y := Y) p t' (v y)) := by
      subst A'; cases e; subst t'; rfl
    exact aux _ _ _ _ (D.reindex z f h i j)
      (congrArg (fun X : Space.{u} => X.val.obj _) (obj_pull F z f _)) (stamp_pre z f h i)
  before z _ _ _ _ _ _ _ h g d u i j k x := by
    rw [D.before z h g d u i j k,stamp,(last_union _ h g d u i).1 j]; rfl
  after z _ _ _ _ _ _ _ h g d u i j k x := by
    rw [D.after z h g d u i j k,stamp,(last_union _ h g d u i).2 j]; rfl

lemma runRestricted {A B : SSet.{u}} (f : l ⟶ m) (v : Family m A B) (x : A.obj (op m)) :
    run ((stdSimplex.map f ▷ _) ≫ v) (A.map f.op x) = B.map f.op (run v x) := by
  have e := NatTrans.naturality_apply v f.op
    (show (stdSimplex.obj m ⊗ A).obj (op m) from (stdSimplex.objEquiv.symm (𝟙 m),x))
  change v.app _ (stdSimplex.objEquiv.symm (𝟙 l ≫ f), A.map f.op x) = _
  change v.app _ (stdSimplex.objEquiv.symm (f ≫ 𝟙 m), A.map f.op x) = _ at e
  rw [Category.comp_id] at e
  rw [Category.id_comp]
  exact e

lemma runFamilyNat (X Y : Space.{u}) (f : l ⟶ m) (v : (Mapping X.val Y.val).obj (op m))
    (x : X.val.obj (op m)) :
    run (family X Y ((Mapping X.val Y.val).map f.op v)) (X.val.map f.op x) =
      Y.val.map f.op (run (family X Y v) x) := by
  rw [family_natural]
  exact runRestricted f _ _

def evaluateFamily (X Y : Space.{u}) : lifted X Y ⊗ up X.val ⟶ up Y.val where
  app n := ↾fun z => ⟨run (family X Y z.1.down) z.2.down⟩
  naturality := by
    intro m l f
    ext z
    exact congrArg ULift.up (runFamilyNat X Y f.unop z.1.down z.2.down)

def postcompose (D : Bridge F (fixed K X) Coend.pt) (Y : Space.{u}) :
    Bridge F (fixed K Y) (lifted X Y) :=
  (D.change (toUnit _)).post (evaluateFamily X Y)

def comparison (D : Bridge F (fixed K X) Coend.pt) (Y : Space.{u}) :
    lifted X Y ⟶ mappingSpace (Named F) (Named (fixed K Y)) :=
  (prismEquiv _ _ _).symm (encode (postcompose D Y))

lemma post_run (D : Bridge F (fixed K X) Coend.pt) (Y : Space.{u})
    (z : At K (lifted X Y) n) (h : Admissible a b s) (i : time z a = 0)
    (j : time z b = 1) x :
    (postcompose D Y).send z h i j x =
      run ((stdSimplex.map (lastLower (label z) h i) ▷ _) ≫ family X Y z.2.2.down)
        (D.send (baseChange (toUnit _) z) h i j x) := by
  rw [← family_natural]
  rfl

section Post
variable {K' : SSet.{u+1}} {F' : K' ⟶ Spaces.{u}}
    (D : Bridge F (fixed K X) Coend.pt) (D' : Bridge F' (fixed K' X) Coend.pt)
    (Y : Space.{u})

abbrev origin (z : At K (lifted X Y) n) : At K Coend.pt n := baseChange (toUnit _) z

lemma send_read (z : At K Coend.pt n) (h : Admissible a b s) (i : time z a = 0)
    (j : time z b = 1) :
    HEq (D.send z h i j) (readRow (encode D) z h) :=
  (cross D z h i j).symm

lemma composeRows {A B : Type u} {m : SimplexCategory} (v : Family m X.val Y.val)
    {p : A → X.val.obj (op m)} {q : B → X.val.obj (op m)} (w : A = B) (e : HEq p q) :
    HEq (fun x => run v (p x)) (fun y => run v (q y)) := by
  subst B; cases e; rfl

/-- Postcomposition on each flag depends only on the original simplex and
the two parameter coordinates. -/
lemma post_congr (z : At K (lifted X Y) n) (w : At K' (lifted X Y) n) (p : z.2 = w.2)
    (e : (encode D).val.app _ (origin Y z) = (encode D').val.app _ (origin Y w)) :
    cell (postcompose D Y) z = cell (postcompose D' Y) w := by
  obtain ⟨a₀,l⟩ := z
  obtain ⟨b₀,r⟩ := w
  change l = r at p
  subst r
  let z : At K (lifted X Y) n := (a₀,l)
  let w : At K' (lifted X Y) n := (b₀,l)
  have lo {a : Index n} (i : time z a = 0) : obj F z a = obj F' w a :=
    (lowEndpoint (origin Y z) (encode D) i).symm.trans
      ((congrArg (fun U : Spaces.obj (op n) => U.ob a) e).trans
        (lowEndpoint (origin Y w) (encode D') i))
  apply row_ext
  · funext a
    change objects F (fixed K Y) z a = objects F' (fixed K' Y) w a
    unfold objects
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (time z a) with i | i
    · rw [lo i]; rfl
    · change choose _ _ (time z a) = choose _ _ (time z a)
      rw [i]; rfl
  intro a b m s h
  have er := row_congr h h e rfl rfl rfl
  rcases cuts z h with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
  · exact (low (postcompose D Y) z h i j).trans
      ((readLow (origin Y z) (encode D) h j).symm.trans
        (er.trans ((readLow (origin Y w) (encode D') h j).trans
          (low (postcompose D' Y) w h i j).symm)))
  · refine (cross (postcompose D Y) z h i j).trans (HEq.trans ?_
      (cross (postcompose D' Y) w h i j).symm)
    rw [funext (post_run D Y z h i j),funext (post_run D' Y w h i j)]
    exact composeRows Y (X := X) _ (congrArg (fun U : Space => U.val.obj (op m)) (lo i))
      ((send_read D _ h i j).trans (er.trans (send_read D' _ h i j).symm))
  · exact (high (postcompose D Y) z h i j).trans (high (postcompose D' Y) w h i j).symm

def identBridge (K : SSet.{u+1}) (X : Space.{u}) :
    Bridge (fixed K X) (fixed K X) Coend.pt where
  send _ _ _ _ _ _ _ _ := id
  nat := by intros; rfl
  reindex := by intros; rfl
  before := by intros; rfl
  after := by intros; rfl

lemma identCell (z : At K Coend.pt n) :
    cell (identBridge K X) z = spaceSimplex X n := by
  apply row_ext
  · funext a
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (time z a) with i | i
    · exact lowObj (F := fixed K X) (G := fixed K X) z i
    · exact highObj (F := fixed K X) (G := fixed K X) z i
  intro a b m s h
  rcases cuts z h with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
  · exact low (identBridge K X) z h i j
  · exact cross (identBridge K X) z h i j
  · exact high (identBridge K X) z h i j

lemma combine_select (X Y : Space.{u}) (i j : Fin 2) (e : i ≤ j)
    (p : Cross X Y i j m) (w : i = 0 → j = 1 → Row X Y m)
    (h : ∀ a b x, w a b x = run (p a b) x) :
    combine (X := X) (Y := Y) (U := X) (V := Y) i j e id id w =
      run (select X Y i j e p) := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact funext (h rfl rfl)
  · contradiction
  · rfl

lemma post_ident (z : At K (lifted X Y) n) :
    cell (postcompose (identBridge K X) Y) z = (MotMappingEnriched.prism X Y).app _ z.2 := by
  apply row_ext
  · rfl
  intro a b m s h
  apply heq_of_eq
  exact combine_select X Y _ _ (MotMappingEnriched.ordered (label z) h)
    (fun i _ => (stdSimplex.map (lastLower (label z) h i) ▷ _) ≫ family X Y z.2.2.down)
    ((postcompose (identBridge K X) Y).send z h)
    (fun i j => post_run (identBridge K X) Y z h i j)

abbrev Interval := (Δ[1] : SSet.{u+1})

def joinTime (s t : Interval.obj (op n)) : Interval.obj (op n) :=
  stdSimplex.objMk ⟨fun i => max (stdSimplex.asOrderHom s i) (stdSimplex.asOrderHom t i),
    fun _ _ h => max_le_max ((stdSimplex.asOrderHom s).monotone h)
      ((stdSimplex.asOrderHom t).monotone h)⟩

lemma join_zero (s : Interval.obj (op n)) : joinTime s (stdSimplex.const 1 0 _) = s := by
  apply stdSimplex.ext
  intro i
  exact max_eq_left (Fin.zero_le _)

lemma join_one (s : Interval.obj (op n)) :
    joinTime s (stdSimplex.const 1 1 _) = stdSimplex.const 1 1 _ := by
  apply stdSimplex.ext
  intro i
  exact max_eq_right (Fin.le_last _)

lemma one_join (s : Interval.obj (op n)) :
    joinTime (stdSimplex.const 1 1 _) s = stdSimplex.const 1 1 _ := by
  apply stdSimplex.ext
  intro i
  exact max_eq_left (Fin.le_last _)

lemma join_self (s : Interval.obj (op n)) : joinTime s s = s := by
  apply stdSimplex.ext
  intro i
  exact max_self _

def legMap : K ⊗ Interval ⟶ Spaces.{u} :=
  (K ◁ (ρ_ Interval).inv) ≫ (encode D).val

def stretchMap (K : SSet.{u+1}) : Cell (K ⊗ Interval) Coend.pt ⟶ Cell K Coend.pt where
  app _ := ↾fun z => (z.1.1,joinTime z.1.2 z.2.1,z.2.2)
  naturality := by intros; rfl

def stretch : MappingCore.Prism Coend.pt (legMap D) (fixed (K ⊗ Interval) X) := by
  refine ⟨stretchMap K ≫ (encode D).val,?_,?_⟩
  · ext m z
    change (encode D).val.app m (z.1.1,joinTime z.1.2 (stdSimplex.const 1 0 _),z.2) = _
    rw [join_zero]; rfl
  · ext m z
    change (encode D).val.app m (z.1.1,joinTime z.1.2 (stdSimplex.const 1 1 _),z.2) = _
    rw [join_one]
    exact atHigh (z.1.1,stdSimplex.const 1 1 _,z.2) (encode D) (fun _ => rfl)

def square : Cell (K ⊗ Interval) (lifted X Y) ⟶ Spaces.{u} :=
  (encode (postcompose (decode (stretch D)) Y)).val

lemma square_bottom (x : K.obj (op n)) (s : Interval.obj (op n)) (t : (lifted X Y).obj (op n)) :
    (square D Y).app _ ((x,s),stdSimplex.const 1 0 _,t) =
    (encode D).val.app _ (x,s,PUnit.unit) :=
  atLow (K := K ⊗ Interval) ((x,s),stdSimplex.const 1 0 _,t) (encode (postcompose (decode (stretch D)) Y))
    (fun _ => rfl)

lemma square_diag (z : At K (lifted X Y) n) :
    (square D Y).app _ ((z.1,z.2.1),z.2) = (encode (postcompose D Y)).val.app _ z := by
  apply post_congr (decode (stretch D)) D Y (n := n) ((z.1,z.2.1),z.2) z rfl
  rw [encode_decode]
  change (encode D).val.app _ (z.1,joinTime z.2.1 z.2.1,PUnit.unit) = _
  rw [join_self]; rfl

lemma square_right (z : At K (lifted X Y) n) :
    (square D Y).app _ ((z.1,stdSimplex.const 1 1 _),z.2) =
      (MotMappingEnriched.prism X Y).app _ z.2 := by
  refine Eq.trans ?_ (post_ident Y z)
  apply post_congr (decode (stretch D)) (identBridge K X) Y
    ((z.1,stdSimplex.const 1 1 _),z.2) z rfl
  rw [encode_decode]
  change (encode D).val.app _ (z.1,joinTime (stdSimplex.const 1 1 _) z.2.1,PUnit.unit) =
    cell (identBridge K X) _
  rw [one_join,identCell]
  exact atHigh (z.1,stdSimplex.const 1 1 _,PUnit.unit) (encode D) (fun _ => rfl)

def triangleMap (K T : SSet.{u+1}) : K ⊗ (Δ[2] ⊗ T) ⟶ Cell (K ⊗ Interval) T where
  app m := ↾fun z => ((z.1,(stdSimplex.σ 1).app m z.2.1),(stdSimplex.σ 0).app m z.2.1,z.2.2)
  naturality := by intros; rfl

def triangle : lifted X Y ⟶ Tri (Mapping K Spaces) :=
  curry (curry (triangleMap K (lifted X Y) ≫ square D Y))

lemma triangleFace (i : Fin 3) :
    uncurry (uncurry (triangle D Y ≫ edgeRestriction _ i)) =
      (K ◁ (stdSimplex.δ i ▷ lifted X Y)) ≫ triangleMap K (lifted X Y) ≫ square D Y := by
  rw [triangle,edgeRestriction,uncurry_pre_app,uncurry_curry,uncurry_natural_left,uncurry_curry]
  rfl

lemma triangleValue (i : Fin 3) (z : At K (lifted X Y) n) :
    (uncurry (uncurry (triangle D Y ≫ edgeRestriction _ i))).app _ z =
      (square D Y).app _
        ((z.1,(stdSimplex.δ i ≫ stdSimplex.σ 1).app _ z.2.1),
          (stdSimplex.δ i ≫ stdSimplex.σ 0).app _ z.2.1,z.2.2) := by
  rw [triangleFace]; rfl

def leg : Coend.pt ⟶ Arr (Mapping K Spaces) := curry (curry (encode D).val)

lemma triangle_bottom : triangle D Y ≫ edgeRestriction _ 2 = toUnit _ ≫ leg D := by
  have h : stdSimplex.δ 2 ≫ stdSimplex.σ.{u+1} 1 = 𝟙 Δ[1] := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; decide
  have k : stdSimplex.δ 2 ≫ stdSimplex.σ.{u+1} 0 =
      SSet.const (stdSimplex.const 1 0 _) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; decide
  apply uncurry_injective
  apply uncurry_injective
  conv_rhs => rw [leg,uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_curry]
  ext n z
  refine (triangleValue D Y 2 z).trans ?_
  rw [h,k]
  exact square_bottom D Y z.1 z.2.1 z.2.2

lemma triangle_diag : triangle D Y ≫ edgeRestriction _ 1 =
    comparison D Y ≫ forgetEndpoints _ _ := by
  have h (i : Fin 2) : stdSimplex.δ 1 ≫ stdSimplex.σ.{u+1} i = 𝟙 Δ[1] := by
    fin_cases i <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.objEquiv.injective <;> decide
  apply uncurry_injective
  apply uncurry_injective
  change _ = uncurry (uncurry (curry (curry (encode (postcompose D Y)).val)))
  rw [uncurry_curry,uncurry_curry]
  ext n z
  refine (triangleValue D Y 1 z).trans ?_
  rw [h,h]
  exact square_diag D Y z

lemma triangle_right : triangle D Y ≫ edgeRestriction _ 0 =
    reverse (vertex X) (vertex Y) ≫ forgetEndpoints _ _ ≫ act (diagonal K Spaces) := by
  have h : stdSimplex.δ 0 ≫ stdSimplex.σ.{u+1} 1 =
      SSet.const (stdSimplex.const 1 1 _) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; decide
  have k : stdSimplex.δ 0 ≫ stdSimplex.σ.{u+1} 0 = 𝟙 Δ[1] := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; decide
  apply uncurry_injective
  apply uncurry_injective
  rw [← Category.assoc]
  change _ = uncurry (uncurry (curry (MotMappingEnriched.prism X Y) ≫ act (diagonal K Spaces)))
  conv_rhs => rw [act,uncurry_natural_right,uncurry_curry,diagonal,uncurry_natural_left,uncurry_curry]
  ext n z
  refine (triangleValue D Y 0 z).trans ?_
  rw [h,k]
  exact square_right D Y z

end Post

lemma isColimitOfComparison (D : Bridge F (fixed K X) Coend.pt)
    (h : ∀ Y : Space.{u}, WeakTest (comparison D Y))
    (c : Vertex (Mot.cocones F)) (a : c.val.1 = vertex X)
    (b : c.val.2 = (leg D).app _ PUnit.unit) :
    IsColimit F c := by
  apply colimitOfPrisms
  intro x
  rw [a,b,diagonalNamed,vertex_eq x]
  generalize x.ob 0 = Y
  refine ⟨comparison D Y,triangle D Y,h Y,?_,triangle_right D Y,triangle_diag D Y⟩
  refine (triangle_bottom D Y).trans ?_
  rw [show toUnit (lifted X Y) =
    SSet.const (X := lifted X Y) (Y := Coend.pt) PUnit.unit from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,const_comp]; rfl

theorem colimitReduction (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N)
    (test : ∀ (X : Space.{u}) (i : Coend.rawColimit F h ⟶ X.val),
      anodyneExtensions i → ∀ Y : Space.{u}, WeakTest (comparison
        (decode (prismEquiv _ _ _ (Coend.legsEquiv F h X i))) Y)) :
    ∃ c, IsColimit F c := by
  obtain ⟨X,i,c,hi,a,b⟩ := Coend.candidate F h
  refine ⟨c,isColimitOfComparison _ (test X i hi) c a ?_⟩
  rw [leg,encode_decode,b]
  change _ = (curry (curry (uncurry (uncurry
    (Coend.legsEquiv F h X i ≫ forgetEndpoints _ _))))).app _ PUnit.unit
  rw [curry_uncurry,curry_uncurry]


namespace Limit

/-- Precompose a coherent cone with a simplicial family. -/
def precompose (D : Bridge (fixed K X) F Coend.pt) (Y : Space.{u}) :
    Bridge (fixed K Y) F (lifted Y X) where
  send z _ _ _ _ h i j x := D.send (baseChange (toUnit _) z) h i j
    (applyAt (X := Y) (Y := X) (evaluateFamily Y X) (stamp z h i) x)
  nat z _ _ m _ h i j _ f x := by
    rw [stamp_nat z h i f]
    exact (congrArg (D.send (baseChange (toUnit _) z) (preFlag h f) i j)
      (runFamilyNat Y X f (stamp z h i).down x)).trans (D.nat _ h i j f _)
  reindex z _ f _ _ _ _ h i j := by
    have aux {A B : Type u} {m : SimplexCategory} (u : X.val.obj (op m) → A)
        (v : X.val.obj (op m) → B) (t t' : (lifted Y X).obj (op m))
        (e : HEq u v) (w : A = B) (r : t = t') :
        HEq (fun x => u (run (family Y X t.down) x))
          (fun y => v (run (family Y X t'.down) y)) := by
      subst B; cases e; subst t'; rfl
    exact aux _ _ _ _ ((D.change (toUnit (lifted Y X))).reindex z f h i j)
      (congrArg (fun X : Space.{u} => X.val.obj _) (obj_pull F z f _)) (stamp_pre z f h i)
  before z _ _ _ _ _ _ _ h g d u i j k x := by
    rw [stamp,(last_union _ h g d u i).1 j]
    exact D.before (baseChange (toUnit _) z) h g d u i j k _
  after z _ _ _ _ _ _ _ h g d u i j k x := by
    rw [stamp,(last_union _ h g d u i).2 j]
    exact D.after (baseChange (toUnit _) z) h g d u i j k _

def compare (D : Bridge (fixed K X) F Coend.pt) (Y : Space.{u}) :
    lifted Y X ⟶ mappingSpace (Named (fixed K Y)) (Named F) :=
  (prismEquiv _ _ _).symm (encode (precompose D Y))

lemma pre_run (D : Bridge (fixed K X) F Coend.pt) (Y : Space.{u})
    (z : At K (lifted Y X) n) (h : Admissible a b s) (i : time z a = 0)
    (j : time z b = 1) x :
    (precompose D Y).send z h i j x =
      D.send (baseChange (toUnit _) z) h i j
        (run ((stdSimplex.map (lastLower (label z) h i) ▷ _) ≫ family Y X z.2.2.down) x) := by
  erw [← family_natural Y X z.2.2.down (lastLower (label z) h i)]
  rfl

section Pre
variable {K' : SSet.{u+1}} {F' : K' ⟶ Spaces.{u}}
    (D : Bridge (fixed K X) F Coend.pt) (D' : Bridge (fixed K' X) F' Coend.pt)
    (Y : Space.{u})

abbrev srcOrigin (z : At K (lifted Y X) n) : At K Coend.pt n := baseChange (toUnit _) z

lemma send_read (z : At K Coend.pt n) (h : Admissible a b s) (i : time z a = 0)
    (j : time z b = 1) :
    HEq (D.send z h i j) (readRow (encode D) z h) :=
  (cross D z h i j).symm

lemma composeRows {A B : Type u} {m : SimplexCategory} (v : Family m Y.val X.val)
    {p : X.val.obj (op m) → A} {q : X.val.obj (op m) → B} (w : A = B) (e : HEq p q) :
    HEq (fun x => p (run v x)) (fun y => q (run v y)) := by
  subst B; cases e; rfl

lemma pre_congr (z : At K (lifted Y X) n) (w : At K' (lifted Y X) n) (p : z.2 = w.2)
    (e : (encode D).val.app _ (srcOrigin Y z) = (encode D').val.app _ (srcOrigin Y w)) :
    cell (precompose D Y) z = cell (precompose D' Y) w := by
  obtain ⟨a₀,l⟩ := z
  obtain ⟨b₀,r⟩ := w
  change l = r at p
  subst r
  let z : At K (lifted Y X) n := (a₀,l)
  let w : At K' (lifted Y X) n := (b₀,l)
  have hi {a : Index n} (i : time z a = 1) : obj F z a = obj F' w a :=
    (highEndpoint (srcOrigin Y z) (encode D) i).symm.trans
      ((congrArg (fun U : Spaces.obj (op n) => U.ob a) e).trans
        (highEndpoint (srcOrigin Y w) (encode D') i))
  apply row_ext
  · funext a
    change objects (fixed K Y) F z a = objects (fixed K' Y) F' w a
    unfold objects
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (time z a) with i | i
    · change choose _ _ (time z a) = choose _ _ (time z a)
      rw [i]; rfl
    · rw [hi i]; rfl
  intro a b m s h
  have er := row_congr h h e rfl rfl rfl
  rcases cuts z h with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
  · exact (low (precompose D Y) z h i j).trans (low (precompose D' Y) w h i j).symm
  · refine (cross (precompose D Y) z h i j).trans (HEq.trans ?_
      (cross (precompose D' Y) w h i j).symm)
    rw [funext (pre_run D Y z h i j),funext (pre_run D' Y w h i j)]
    exact composeRows Y (X := X) _ (congrArg (fun U : Space => U.val.obj (op m)) (hi j))
      ((send_read D _ h i j).trans (er.trans (send_read D' _ h i j).symm))
  · exact (high (precompose D Y) z h i j).trans
      ((readHigh (srcOrigin Y z) (encode D) h i).symm.trans
        (er.trans ((readHigh (srcOrigin Y w) (encode D') h i).trans
          (high (precompose D' Y) w h i j).symm)))

lemma pre_ident (z : At K (lifted Y X) n) :
    cell (precompose (identBridge K X) Y) z = (MotMappingEnriched.prism Y X).app _ z.2 := by
  apply row_ext
  · rfl
  intro a b m s h
  apply heq_of_eq
  exact combine_select Y X _ _ (MotMappingEnriched.ordered (label z) h)
    (fun i _ => (stdSimplex.map (lastLower (label z) h i) ▷ _) ≫ family Y X z.2.2.down)
    ((precompose (identBridge K X) Y).send z h)
    (fun i j => pre_run (identBridge K X) Y z h i j)

def meetTime (s t : Interval.obj (op n)) : Interval.obj (op n) :=
  stdSimplex.objMk ⟨fun i => min (stdSimplex.asOrderHom s i) (stdSimplex.asOrderHom t i),
    fun _ _ h => min_le_min ((stdSimplex.asOrderHom s).monotone h)
      ((stdSimplex.asOrderHom t).monotone h)⟩

lemma meet_one (s : Interval.obj (op n)) : meetTime s (stdSimplex.const 1 1 _) = s := by
  apply stdSimplex.ext
  intro i
  exact min_eq_left (Fin.le_last _)

lemma meet_zero (s : Interval.obj (op n)) :
    meetTime s (stdSimplex.const 1 0 _) = stdSimplex.const 1 0 _ := by
  apply stdSimplex.ext
  intro i
  exact min_eq_right (Fin.zero_le _)

lemma zero_meet (s : Interval.obj (op n)) :
    meetTime (stdSimplex.const 1 0 _) s = stdSimplex.const 1 0 _ := by
  apply stdSimplex.ext
  intro i
  exact min_eq_left (Fin.zero_le _)

lemma meet_self (s : Interval.obj (op n)) : meetTime s s = s := by
  apply stdSimplex.ext
  intro i
  exact min_self _

def legMap : K ⊗ Interval ⟶ Spaces.{u} :=
  (K ◁ (ρ_ Interval).inv) ≫ (encode D).val

def stretchMap (K : SSet.{u+1}) : Cell (K ⊗ Interval) Coend.pt ⟶ Cell K Coend.pt where
  app _ := ↾fun z => (z.1.1,meetTime z.1.2 z.2.1,z.2.2)
  naturality := by intros; rfl


def stretch : MappingCore.Prism Coend.pt (fixed (K ⊗ Interval) X) (legMap D) := by
  refine ⟨stretchMap K ≫ (encode D).val,?_,?_⟩
  · ext m z
    change (encode D).val.app m (z.1.1,meetTime z.1.2 (stdSimplex.const 1 0 _),z.2) = _
    rw [meet_zero]
    exact atLow (z.1.1,stdSimplex.const 1 0 _,z.2) (encode D) (fun _ => rfl)
  · ext m z
    change (encode D).val.app m (z.1.1,meetTime z.1.2 (stdSimplex.const 1 1 _),z.2) = _
    rw [meet_one]; rfl

def square : Cell (K ⊗ Interval) (lifted Y X) ⟶ Spaces.{u} :=
  (encode (precompose (decode (stretch D)) Y)).val

lemma square_top (x : K.obj (op n)) (s : Interval.obj (op n)) (t : (lifted Y X).obj (op n)) :
    (square D Y).app _ ((x,s),stdSimplex.const 1 1 _,t) =
    (encode D).val.app _ (x,s,PUnit.unit) :=
  atHigh (K := K ⊗ Interval) ((x,s),stdSimplex.const 1 1 _,t) (encode (precompose (decode (stretch D)) Y))
    (fun _ => rfl)

lemma square_diag (z : At K (lifted Y X) n) :
    (square D Y).app _ ((z.1,z.2.1),z.2) = (encode (precompose D Y)).val.app _ z := by
  apply pre_congr (decode (stretch D)) D Y (n := n) ((z.1,z.2.1),z.2) z rfl
  rw [encode_decode]
  change (encode D).val.app _ (z.1,meetTime z.2.1 z.2.1,PUnit.unit) = _
  rw [meet_self]; rfl

lemma square_left (z : At K (lifted Y X) n) :
    (square D Y).app _ ((z.1,stdSimplex.const 1 0 _),z.2) =
      (MotMappingEnriched.prism Y X).app _ z.2 := by
  refine Eq.trans ?_ (pre_ident Y z)
  apply pre_congr (decode (stretch D)) (identBridge K X) Y
    ((z.1,stdSimplex.const 1 0 _),z.2) z rfl
  rw [encode_decode]
  change (encode D).val.app _ (z.1,meetTime (stdSimplex.const 1 0 _) z.2.1,PUnit.unit) =
    cell (identBridge K X) _
  rw [zero_meet,identCell]
  exact atLow (z.1,stdSimplex.const 1 0 _,PUnit.unit) (encode D) (fun _ => rfl)

def triangleMap (K T : SSet.{u+1}) : K ⊗ (Δ[2] ⊗ T) ⟶ Cell (K ⊗ Interval) T where
  app m := ↾fun z => ((z.1,(stdSimplex.σ 0).app m z.2.1),(stdSimplex.σ 1).app m z.2.1,z.2.2)
  naturality := by intros; rfl

def triangle : lifted Y X ⟶ Tri (Mapping K Spaces) :=
  curry (curry (triangleMap K (lifted Y X) ≫ square D Y))

lemma triangleFace (i : Fin 3) :
    uncurry (uncurry (triangle D Y ≫ edgeRestriction _ i)) =
      (K ◁ (stdSimplex.δ i ▷ lifted Y X)) ≫ triangleMap K (lifted Y X) ≫ square D Y := by
  rw [triangle,edgeRestriction,uncurry_pre_app,uncurry_curry,uncurry_natural_left,uncurry_curry]
  rfl

lemma triangleValue (i : Fin 3) (z : At K (lifted Y X) n) :
    (uncurry (uncurry (triangle D Y ≫ edgeRestriction _ i))).app _ z =
      (square D Y).app _
        ((z.1,(stdSimplex.δ i ≫ stdSimplex.σ 0).app _ z.2.1),
          (stdSimplex.δ i ≫ stdSimplex.σ 1).app _ z.2.1,z.2.2) := by
  rw [triangleFace]; rfl

def leg : Coend.pt ⟶ Arr (Mapping K Spaces) := curry (curry (encode D).val)

lemma triangle_top : triangle D Y ≫ edgeRestriction _ 0 = toUnit _ ≫ leg D := by
  have h : stdSimplex.δ 0 ≫ stdSimplex.σ.{u+1} 0 = 𝟙 Δ[1] := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; decide
  have k : stdSimplex.δ 0 ≫ stdSimplex.σ.{u+1} 1 =
      SSet.const (stdSimplex.const 1 1 _) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; decide
  apply uncurry_injective
  apply uncurry_injective
  conv_rhs => rw [leg,uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_curry]
  ext n z
  refine (triangleValue D Y 0 z).trans ?_
  rw [h,k]
  exact square_top D Y z.1 z.2.1 z.2.2

lemma triangle_diag : triangle D Y ≫ edgeRestriction _ 1 =
    compare D Y ≫ forgetEndpoints _ _ := by
  have h (i : Fin 2) : stdSimplex.δ 1 ≫ stdSimplex.σ.{u+1} i = 𝟙 Δ[1] := by
    fin_cases i <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.objEquiv.injective <;> decide
  apply uncurry_injective
  apply uncurry_injective
  change _ = uncurry (uncurry (curry (curry (encode (precompose D Y)).val)))
  rw [uncurry_curry,uncurry_curry]
  ext n z
  refine (triangleValue D Y 1 z).trans ?_
  rw [h,h]
  exact square_diag D Y z

lemma triangle_left : triangle D Y ≫ edgeRestriction _ 2 =
    reverse (vertex Y) (vertex X) ≫ forgetEndpoints _ _ ≫ act (diagonal K Spaces) := by
  have h : stdSimplex.δ 2 ≫ stdSimplex.σ.{u+1} 0 =
      SSet.const (stdSimplex.const 1 0 _) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; decide
  have k : stdSimplex.δ 2 ≫ stdSimplex.σ.{u+1} 1 = 𝟙 Δ[1] := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; decide
  apply uncurry_injective
  apply uncurry_injective
  rw [← Category.assoc]
  change _ = uncurry (uncurry (curry (MotMappingEnriched.prism Y X) ≫ act (diagonal K Spaces)))
  conv_rhs => rw [act,uncurry_natural_right,uncurry_curry,diagonal,uncurry_natural_left,uncurry_curry]
  ext n z
  refine (triangleValue D Y 2 z).trans ?_
  rw [h,k]
  exact square_left D Y z

end Pre

lemma isLimitOfComparison (D : Bridge (fixed K X) F Coend.pt)
    (h : ∀ Y : Space.{u}, WeakTest (compare D Y))
    (c : Vertex (Mot.cones F)) (a : c.val.1 = vertex X)
    (b : c.val.2 = (leg D).app _ PUnit.unit) :
    IsLimit F c := by
  apply limitOfPrisms
  intro x
  rw [a,b,diagonalNamed,vertex_eq x]
  generalize x.ob 0 = Y
  refine ⟨compare D Y,triangle D Y,h Y,triangle_left D Y,?_,triangle_diag D Y⟩
  refine (triangle_top D Y).trans ?_
  rw [show toUnit (lifted Y X) =
    SSet.const (X := lifted Y X) (Y := Coend.pt) PUnit.unit from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,const_comp]; rfl


/-- Strict enriched cone data with arbitrary simplicial source. This generalizes the
source of a bridge to allow representable simplices before checking fibrancy. -/
structure Sections (F : K ⟶ Spaces.{u}) (P : SSet.{u+1}) (A : SSet.{u}) where
  send : ∀ {n} (z : At K P n) {a b : Index n} {m} {s : Flag n m},
    Admissible a b s → time z a = 0 → time z b = 1 →
      A.obj (op m) → (obj F z b).val.obj (op m)
  nat : ∀ {n} (z : At K P n) {a b : Index n} {m} {s : Flag n m}
    (h : Admissible a b s) i j {l} (f : l ⟶ m) x,
    send z (preFlag h f) i j (A.map f.op x) =
      (obj F z b).val.map f.op (send z h i j x)
  reindex : ∀ {n} (z : At K P n) {l} (f : l ⟶ n) {a b : Index l} {m} {s : Flag l m}
    (h : Admissible a b s) i j, HEq (send (pull z f) h i j)
      (send z (admissible_image f h) i j)
  before : ∀ {n} (z : At K P n) {a b c : Index n} {m} {s t r : Flag n m}
    (_h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r),
    (∀ k, r k = s k ∪ t k) → ∀ i (j : time z b = 0) k x,
      send z d i k x = send z g j k x
  after : ∀ {n} (z : At K P n) {a b c : Index n} {m} {s t r : Flag n m}
    (h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r),
    (∀ k, r k = s k ∪ t k) → ∀ i (j : time z b = 1) k x,
      send z d i k x = along F z g (send z h i j x)

def Sections.bridge (S : Sections F P X.val) : Bridge (fixed K X) F P :=
  ⟨S.send,S.nat,S.reindex,S.before,S.after⟩

def Sections.pre {A B : SSet.{u}} (S : Sections F P B) (p : A ⟶ B) : Sections F P A where
  send z _ _ _ _ h i j x := S.send z h i j (p.app _ x)
  nat z _ _ _ _ h i j _ f x := by rw [NatTrans.naturality_apply]; exact S.nat _ h i j f _
  reindex z _ f _ _ _ _ h i j := by
    have aux {m : SimplexCategory} {U V : Type u} (a : B.obj (op m) → U) (b : B.obj (op m) → V)
        (e : HEq a b) (w : U = V) : HEq (fun x => a (p.app _ x)) (fun y => b (p.app _ y)) := by
      subst V; cases e; rfl
    exact aux _ _ (S.reindex z f h i j) (congrArg (fun X : Space.{u} => X.val.obj _) (obj_pull F z f _))
  before z _ _ _ _ _ _ _ h g d u i j k x := S.before z h g d u i j k _
  after z _ _ _ _ _ _ _ h g d u i j k x := S.after z h g d u i j k _

@[ext] lemma Sections.ext {A : SSet.{u}} {S T : Sections F P A}
    (h : ∀ {n} (z : At K P n) {a b : Index n} {m} {s : Flag n m}
      (w : Admissible a b s) i j x, S.send z w i j x = T.send z w i j x) : S = T := by
  cases S; cases T; congr 1; funext n z a b m s w i j x; exact h z w i j x

def sectionSpace (F : K ⟶ Spaces.{u}) (P : SSet.{u+1}) : SSet.{u+1} where
  obj m := Sections F P (stdSimplex.obj m.unop)
  map f := ↾fun S => S.pre (stdSimplex.map f.unop)
  map_id := by
    intro m
    ext S
    rw [unop_id,CategoryTheory.Functor.map_id]
    rfl
  map_comp := by
    intro m l n f g
    ext S
    rw [unop_comp,Functor.map_comp]
    rfl

lemma smallSections (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) (P : SSet.{u+1})
    (hp : FunctorToTypes.Small.{u} P) (A : SSet.{u}) : Small.{u} (Sections F P A) := by
  have hK := smallLevels h
  have hs (n : SimplexCategory) : Small.{u} (At K P n) := by
    change Small.{u} (K.obj (op n) × ((Δ[1] : SSet.{u+1}).obj (op n) × P.obj (op n)))
    have : Small.{u} ((Δ[1] : SSet.{u+1}).obj (op n)) :=
      small_of_injective stdSimplex.objEquiv.injective
    infer_instance
  let W := ∀ (n : SimplexCategory) (z : At K P n) (a b : Index n) (m : SimplexCategory)
    (s : Flag n m), Admissible a b s → time z a = 0 → time z b = 1 →
      A.obj (op m) → (obj F z b).val.obj (op m)
  let data : Sections F P A → W := fun S => @S.send
  have : Small.{u} W := by unfold W; infer_instance
  apply small_of_injective (f := data)
  intro S T e
  apply Sections.ext
  intro n z a b m s g i j x
  exact congrArg (fun p : W => p n z a b m s g i j x) e

def toSpace {A : SSet.{u}} (S : Sections F P A) : up A ⟶ sectionSpace F P where
  app m := ↾fun x => S.pre (SSet.yonedaEquiv.symm x.down)
  naturality := by
    intro m n f
    ext x
    change S.pre (SSet.yonedaEquiv.symm (A.map f x.down)) =
      (S.pre (SSet.yonedaEquiv.symm x.down)).pre (stdSimplex.map f.unop)
    erw [← yonedaEquiv_symm_naturality_left f.unop x.down]
    rfl

def universal {A : SSet.{u}} (p : up A ⟶ sectionSpace F P) : Sections F P A where
  send z _ _ m _ h i j x :=
    (p.app _ ⟨x⟩).send z h i j (stdSimplex.objEquiv.symm (𝟙 m))
  nat z _ _ m _ h i j l f x := by
    have e : p.app _ ⟨A.map f.op x⟩ = (p.app _ ⟨x⟩).pre (stdSimplex.map f) :=
      NatTrans.naturality_apply p f.op ⟨x⟩
    rw [e]
    have k := (p.app _ ⟨x⟩).nat z h i j f (stdSimplex.objEquiv.symm (𝟙 m))
    change (p.app _ ⟨x⟩).send z (preFlag h f) i j (stdSimplex.objEquiv.symm (𝟙 l ≫ f)) = _
    change (p.app _ ⟨x⟩).send z (preFlag h f) i j (stdSimplex.objEquiv.symm (f ≫ 𝟙 m)) = _ at k
    rw [Category.id_comp]
    rw [Category.comp_id] at k
    exact k
  reindex z _ f _ _ m _ h i j := by
    have aux {U V : Type u} (a : A.obj (op m) → U) (b : A.obj (op m) → V)
        (e : ∀ x, HEq (a x) (b x)) (w : U = V) : HEq a b := by
      subst V; exact heq_of_eq (funext fun x => eq_of_heq (e x))
    apply aux _ _ _ (congrArg (fun X : Space.{u} => X.val.obj _) (obj_pull F z f _))
    intro x
    have app {U V W : Type u} {a : W → U} {b : W → V} (e : HEq a b) (w : U = V) (t : W) :
        HEq (a t) (b t) := by subst V; cases e; rfl
    exact app ((p.app _ ⟨x⟩).reindex z f h i j)
      (congrArg (fun X : Space.{u} => X.val.obj _) (obj_pull F z f _)) _
  before z _ _ _ _ _ _ _ h g d u i j k x := (p.app _ ⟨x⟩).before z h g d u i j k _
  after z _ _ _ _ _ _ _ h g d u i j k x := (p.app _ ⟨x⟩).after z h g d u i j k _

lemma universal_toSpace {A : SSet.{u}} (S : Sections F P A) : universal (toSpace S) = S := by
  apply Sections.ext
  intro n z a b m s h i j x
  exact congrArg (S.send z h i j) (SSet.yonedaEquiv.apply_symm_apply x)

lemma toSpace_universal {A : SSet.{u}} (p : up A ⟶ sectionSpace F P) : toSpace (universal p) = p := by
  ext n x
  apply Sections.ext
  intro l z a b m s h i j t
  let f := stdSimplex.objEquiv t
  have e : p.app (op m) ⟨A.map f.op x.down⟩ =
      (p.app n x).pre (stdSimplex.map f) := NatTrans.naturality_apply p f.op x
  have k := congrArg (fun S : Sections F P (stdSimplex.obj m) =>
    S.send z h i j (stdSimplex.objEquiv.symm (𝟙 m))) e
  change _ = (p.app n x).send z h i j (stdSimplex.objEquiv.symm (𝟙 m ≫ f)) at k
  rw [Category.id_comp,show stdSimplex.objEquiv.{u}.symm f = t from
    stdSimplex.objEquiv.symm_apply_apply t] at k
  exact k

def sectionRep (F : K ⟶ Spaces.{u}) (P : SSet.{u+1}) (A : SSet.{u}) :
    (up A ⟶ sectionSpace F P) ≃ Sections F P A :=
  ⟨universal,toSpace,toSpace_universal,universal_toSpace⟩

lemma sectionSmall (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) :
    FunctorToTypes.Small.{u} (sectionSpace F Coend.pt) :=
  fun _ => smallSections F h Coend.pt Coend.unitSmall _

def rawLimit (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) : SSet.{u} :=
  have := sectionSmall F h
  FunctorToTypes.shrink.{u} (sectionSpace F Coend.pt)

def limitLeg (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) :
    Sections F Coend.pt (rawLimit F h) :=
  universal (shrinkIso (sectionSmall F h)).hom

lemma coneWith (D : Bridge (fixed K X) F Coend.pt) :
    ∃ c : Vertex (Mot.cones F), c.val.1 = vertex X ∧ c.val.2 = (leg D).app _ PUnit.unit := by
  let p := (prismEquiv _ _ _).symm (encode D)
  have s : leg D ≫ src _ = SSet.const (vertex X) ≫ diagonal K Spaces := by
    rw [const_comp,diagonalNamed]
    exact (MappingUniversal.mem p).1
  have t : leg D ≫ tgt _ = SSet.const (vertex X) ≫ fixedDiagram F := by
    rw [show fixedDiagram F = SSet.const (Named F) from (constName _ _).symm,comp_const]
    exact (MappingUniversal.mem p).2
  exact ⟨(pack _ _ s t).app _ PUnit.unit, constVertex _ _,rfl⟩

theorem limitReduction (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N)
    (kan : (rawLimit F h).KanComplex)
    (test : ∀ Y : Space.{u}, WeakTest (compare
      (Sections.bridge (X := ⟨_,kan⟩) (limitLeg F h)) Y)) : ∃ c, IsLimit F c := by
  let D := Sections.bridge (X := ⟨_,kan⟩) (limitLeg F h)
  obtain ⟨c,a,b⟩ := coneWith D
  exact ⟨c,isLimitOfComparison D test c a b⟩


variable (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N)

def sectionEquiv (A : SSet.{u}) : (A ⟶ rawLimit F h) ≃ Sections F Coend.pt A where
  toFun p := universal (SSet.uliftFunctor.map p ≫ (shrinkIso (sectionSmall F h)).hom)
  invFun S := Coend.lowerMap (toSpace S ≫ (shrinkIso (sectionSmall F h)).inv)
  left_inv p := by
    dsimp only
    erw [toSpace_universal,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    rfl
  right_inv S := by
    change universal ((toSpace S ≫ (shrinkIso (sectionSmall F h)).inv) ≫
      (shrinkIso (sectionSmall F h)).hom) = S
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,universal_toSpace]

lemma sectionEquiv_pre {A B : SSet.{u}} (i : A ⟶ B) (p : B ⟶ rawLimit F h) :
    sectionEquiv F h A (i ≫ p) = (sectionEquiv F h B p).pre i := rfl

lemma sectionEquiv_id : sectionEquiv F h _ (𝟙 _) = limitLeg F h := rfl

def Extension (F : K ⟶ Spaces.{u}) : Prop :=
  ∀ {A B : SSet.{u}} (i : A ⟶ B), anodyneExtensions i →
    ∀ S : Sections F Coend.pt A, ∃ R : Sections F Coend.pt B, R.pre i = S

theorem kan_iff : (rawLimit F h).KanComplex ↔ Extension F := by
  constructor
  · intro hk A B i hi S
    obtain ⟨p,e⟩ := (sectionEquiv F h A).surjective S
    obtain ⟨q,w⟩ := extendKan i hi p
    exact ⟨sectionEquiv F h B q,by rw [← sectionEquiv_pre,w,e]⟩
  · intro he
    apply kanOfExtensions
    intro A B i hi p
    obtain ⟨R,w⟩ := he i hi (sectionEquiv F h A p)
    obtain ⟨q,rfl⟩ := (sectionEquiv F h B).surjective R
    exact ⟨q,(sectionEquiv F h A).injective ((sectionEquiv_pre F h i q).trans w)⟩

def coneEquiv (X : Space.{u}) :
    (X.val ⟶ rawLimit F h) ≃ Bridge (fixed K X) F Coend.pt :=
  (sectionEquiv F h X.val).trans
    { toFun := fun S => S.bridge
      invFun := fun B => ⟨B.send,B.nat,B.reindex,B.before,B.after⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma coneEquiv_eval (X : Space.{u}) (p : X.val ⟶ rawLimit F h)
    (z : At K Coend.pt n) (w : Admissible a b s) (i : time z a = 0)
    (j : time z b = 1) (x : X.val.obj (op m)) :
    (coneEquiv F h X p).send z w i j x =
      (limitLeg F h).send z w i j (p.app _ x) := rfl

end Limit

namespace Coend

variable (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N)

def coconeEquiv (X : Space.{u}) :
    (rawColimit F h ⟶ X.val) ≃ Bridge F (fixed K X) pt :=
  (legsEquiv F h X).trans ((prismEquiv _ _ _).trans (equivalence F (fixed K X) pt).symm)

lemma coconeEquiv_eq (X : Space.{u}) (p : rawColimit F h ⟶ X.val) :
    coconeEquiv F h X p = read ((shrinkIso (smallWeight F pt h unitSmall)).inv ≫
      SSet.uliftFunctor.map p) := by
  change decode (prismEquiv _ _ _ ((prismEquiv _ _ _).symm
    (encode (read (X := X) ((shrinkIso (smallWeight F pt h unitSmall)).inv ≫
      SSet.uliftFunctor.map p))))) = _
  rw [Equiv.apply_symm_apply,decode_encode]

lemma coconeEquiv_post (X Y : Space.{u}) (p : rawColimit F h ⟶ X.val) (q : X.val ⟶ Y.val)
    (z : At K pt n) (w : Admissible a b s) (i : time z a = 0)
    (j : time z b = 1) (x : (obj F z a).val.obj (op m)) :
    (coconeEquiv F h Y (p ≫ q)).send z w i j x =
      q.app _ ((coconeEquiv F h X p).send z w i j x) := by
  rw [coconeEquiv_eq,coconeEquiv_eq]
  rfl

theorem extendCocone (X Y : Space.{u}) (i : rawColimit F h ⟶ X.val)
    (hi : anodyneExtensions i) (B : Bridge F (fixed K Y) pt) :
    ∃ q : X.val ⟶ Y.val, ∀ {n} (z : At K pt n) {a b : Index n} {m} {s : Flag n m}
      (w : Admissible a b s) (l : time z a = 0) (r : time z b = 1) x,
      B.send z w l r x = q.app _ ((coconeEquiv F h X i).send z w l r x) := by
  have : Y.val.KanComplex := Y.property
  obtain ⟨p,rfl⟩ := (coconeEquiv F h Y).surjective B
  obtain ⟨q,rfl⟩ := extendKan i hi p
  exact ⟨q,fun z _ _ _ _ w l r x => coconeEquiv_post F h X Y i q z w l r x⟩

end Coend

lemma familyPoint (X Y : Space.{u}) (p : X.val ⟶ Y.val) :
    ∃ v : Vertex (lifted X Y), ∀ (m : SimplexCategory) (t : Coend.pt.obj (op m))
        (x : X.val.obj (op m)),
      run (family X Y (((SSet.const (X := Coend.pt) v).app _ t).down)) x = p.app _ x := by
  obtain ⟨v,h⟩ := family_surj X Y (snd Δ[0] _ ≫ p)
  refine ⟨⟨v⟩,fun m t x => ?_⟩
  change run (family X Y ((Mapping X.val Y.val).map (SimplexCategory.const m ⦋0⦌ 0).op v)) x = _
  rw [family_natural,h]
  rfl

def maps (F G : K ⟶ Spaces.{u}) (P : SSet.{u+1}) :
    Bridge F G P ≃ (P ⟶ mappingSpace (Named F) (Named G)) :=
  (equivalence F G P).trans (prismEquiv _ _ _).symm

lemma maps_change (p : R ⟶ P) : maps F G R (B.change p) = p ≫ maps F G P B := by
  apply (prismEquiv _ _ _).injective
  apply Subtype.ext
  change (prismEquiv _ _ _ ((prismEquiv _ _ _).symm (encode (B.change p)))).val =
    uncurry (uncurry ((p ≫ maps F G P B) ≫ forgetEndpoints _ _))
  rw [Equiv.apply_symm_apply,encode_change,Category.assoc,uncurry_natural_left,uncurry_natural_left]
  exact congrArg (fun H : MappingCore.Prism P F G => (K ◁ (Δ[1] ◁ p)) ≫ H.val)
    ((prismEquiv _ _ _).apply_symm_apply (encode B)).symm

lemma pointSurj {A C : SSet.{u+1}} (e : A ⟶ C)
    (h : ∀ p : Coend.pt ⟶ C, ∃ v : Vertex A, SSet.const v ≫ e = p) :
    Function.Surjective (e.app (op ⦋0⦌)) := by
  intro y
  obtain ⟨v,r⟩ := h (SSet.const y)
  refine ⟨v,?_⟩
  rw [const_comp] at r
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app r (op ⦋0⦌)) PUnit.unit
  exact (constVertex _ _).symm.trans (eq.trans (constVertex _ _))

lemma stampedPoint (X Y : Space.{u}) (v : Vertex (lifted X Y)) (z : At K Coend.pt n)
    (h : Admissible a b s) (i : time z a = 0) :
    stamp (baseChange (SSet.const v) z) h i =
      (SSet.const (X := Coend.pt) v).app (op m) PUnit.unit :=
  (NatTrans.naturality_apply (SSet.const (X := Coend.pt) v)
    (lastLower (label z) h i).op z.2.2).symm

theorem comparison_surjective (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N)
    (X Y : Space.{u}) (i : Coend.rawColimit F h ⟶ X.val) (hi : anodyneExtensions i) :
    Function.Surjective ((comparison (Coend.coconeEquiv F h X i) Y).app (op ⦋0⦌)) := by
  apply pointSurj
  intro p
  obtain ⟨D,rfl⟩ := (maps F (fixed K Y) Coend.pt).surjective p
  obtain ⟨q,w⟩ := Coend.extendCocone F h X Y i hi D
  obtain ⟨v,hv⟩ := familyPoint X Y q
  let B := Coend.coconeEquiv F h X i
  refine ⟨v,?_⟩
  change SSet.const v ≫ maps _ _ _ (postcompose B Y) = _
  rw [← maps_change]
  apply congrArg (maps _ _ _)
  apply Bridge.ext
  intro n z a b m s g l r x
  rw [w z g l r x]
  change run (family X Y (stamp (baseChange (SSet.const v) z) g l).down) (B.send z g l r x) = _
  rw [stampedPoint X Y v z g l]
  exact hv m _ _

theorem Limit.compare_surjective (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N)
    (hk : (Limit.rawLimit F h).KanComplex) (Y : Space.{u}) :
    Function.Surjective ((Limit.compare
      (Limit.Sections.bridge (X := ⟨_,hk⟩) (Limit.limitLeg F h)) Y).app (op ⦋0⦌)) := by
  let X : Space.{u} := ⟨_,hk⟩
  let B := Limit.Sections.bridge (X := X) (Limit.limitLeg F h)
  apply pointSurj
  intro p
  obtain ⟨D,rfl⟩ := (maps (fixed K Y) F Coend.pt).surjective p
  obtain ⟨q,rfl⟩ := (Limit.coneEquiv F h Y).surjective D
  obtain ⟨v,hv⟩ := familyPoint Y X q
  refine ⟨v,?_⟩
  change SSet.const v ≫ maps _ _ _ (Limit.precompose B Y) = _
  rw [← maps_change]
  apply congrArg (maps _ _ _)
  apply Bridge.ext
  intro n z a b m s g l r x
  change B.send z g l r (run (family Y X (stamp (baseChange (SSet.const v) z) g l).down) x) = _
  rw [stampedPoint Y X v z g l]
  exact congrArg (B.send z g l r) (hv m _ x)


/-- Positive-dimensional relative lifting property. The vertex case for both
comparison maps follows from the strict universal properties above. -/
def PositiveTest {A B : SSet.{u}} (p : A ⟶ B) : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n+1] : SSet) ⟶ A) (b : Δ[n+1] ⟶ B),
    a ≫ p = ∂Δ[n+1].ι ≫ b →
    ∃ (d : Δ[n+1] ⟶ A) (H : Δ[n+1] ⊗ Δ[1] ⟶ B),
      ∂Δ[n+1].ι ≫ d = a ∧ SSet.ι₀ ≫ H = d ≫ p ∧ SSet.ι₁ ≫ H = b ∧
      (∂Δ[n+1].ι ▷ Δ[1]) ≫ H = fst _ _ ≫ a ≫ p

lemma weakOfPositive {A B : SSet.{u}} (p : A ⟶ B)
    (s : Function.Surjective (p.app (op ⦋0⦌))) (h : PositiveTest p) : WeakTest p := by
  intro n
  cases n with
  | succ n => exact h n
  | zero =>
    intro a b w
    obtain ⟨x,e⟩ := s (SSet.yonedaEquiv b)
    have k : SSet.const (X := Δ[0]) x ≫ p = b := by
      rw [const_comp,e,← zeroSimplex]
    refine ⟨SSet.const x,fst _ _ ≫ b,?_,by rw [ι₀_fst_assoc,k],
      by rw [ι₁_fst_assoc],?_⟩
    · ext
    · rw [w]; rfl

theorem completeOfTests
    (ext : ∀ (K : SSet.{u+1}), Small.{u} K.N → ∀ F : K ⟶ Spaces.{u}, Limit.Extension F)
    (limTest : ∀ (K : SSet.{u+1}) (h : Small.{u} K.N) (F : K ⟶ Spaces.{u})
      (hk : (Limit.rawLimit F h).KanComplex) (Y : Space.{u}),
      PositiveTest (Limit.compare (Limit.Sections.bridge (X := ⟨_,hk⟩) (Limit.limitLeg F h)) Y))
    (colTest : ∀ (K : SSet.{u+1}) (h : Small.{u} K.N) (F : K ⟶ Spaces.{u})
      (X : Space.{u}) (i : Coend.rawColimit F h ⟶ X.val), anodyneExtensions i →
        ∀ Y : Space.{u}, PositiveTest (comparison (Coend.coconeEquiv F h X i) Y)) :
    SmallDiagramCompleteness.{u} := by
  constructor
  · intro K h F
    have hk := (Limit.kan_iff F h).mpr (ext K h F)
    exact Limit.limitReduction F h hk fun Y => weakOfPositive _
      (Limit.compare_surjective F h hk Y) (limTest K h F hk Y)
  · intro K h F
    apply colimitReduction F h
    intro X i hi Y
    exact weakOfPositive _ (comparison_surjective F h X Y i hi) (colTest K h F X i hi Y)

end Crossing
end GeoVolumeTwo.MotMappingExistence
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
namespace GeoVolumeTwo.MotMappingExistence.Crossing.Limit
open GeoVolumeTwo.Mot Mot.Kan MotMappingCore MotKan SSet Opposite
open MotMappingCore.LongHom

namespace Decoration

variable {A B C : SSet.{u}} {n m l : SimplexCategory}
  {a b c : Index n} {s t r : Flag n m}

abbrev Shape := Spaces.{u} ⊗ (Δ[1] : SSet.{u+1})
abbrev Frame (n : SimplexCategory) := Shape.{u}.obj (op n)
abbrev tick (z : Frame.{u} n) (i : Index n) : Fin 2 := (stdSimplex.objEquiv z.2).toOrderHom i
abbrev face (z : Frame.{u} n) (f : l ⟶ n) : Frame l := Shape.map f.op z
abbrev Entry (A : SSet.{u}) (z : Frame.{u} n) (b : Index n) (m : SimplexCategory) :=
  A.obj (op m) → (z.1.ob b).val.obj (op m)

def All {n m : SimplexCategory} (_ : Flag n m) : Prop := True

structure Rows (A : SSet.{u}) (z : Frame.{u} n) (D : ∀ {m : SimplexCategory}, Flag n m → Prop) where
  get : ∀ {a b : Index n} {m} {s : Flag n m},
    Admissible a b s → tick z a = 0 → tick z b = 1 → D s → Entry A z b m
  nat : ∀ {a b : Index n} {m} {s : Flag n m}
    (h : Admissible a b s) i j v {l} (f : l ⟶ m) v' x,
    get (preFlag h f) i j v' (A.map f.op x) = (z.1.ob b).val.map f.op (get h i j v x)
  before : ∀ {a b c : Index n} {m} {s t r : Flag n m}
    (_h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r),
    (∀ k, r k = s k ∪ t k) → ∀ i (j : tick z b = 0) k v w x, get d i k v x = get g j k w x
  after : ∀ {a b c : Index n} {m} {s t r : Flag n m}
    (h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r),
    (∀ k, r k = s k ∪ t k) → ∀ i (j : tick z b = 1) k v w x,
      get d i k v x = row z.1 g (get h i j w x)

variable {z : Frame.{u} n} {D : ∀ {m}, Flag n m → Prop}

@[ext] lemma Rows.ext {U V : Rows A z D}
    (e : ∀ {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s) i j v,
      U.get h i j v = V.get h i j v) : U = V := by
  cases U; cases V; congr 1; funext a b m s h i j v; exact e h i j v

def Rows.pre (R : Rows B z D) (p : A ⟶ B) : Rows A z D where
  get h i j v x := R.get h i j v (p.app _ x)
  nat h i j v _ f v' x := by rw [NatTrans.naturality_apply]; exact R.nat h i j v f v' _
  before h g d u i j k v w x := R.before h g d u i j k v w _
  after h g d u i j k v w x := R.after h g d u i j k v w _

abbrev Full (A : SSet.{u}) (z : Frame.{u} n) := Rows A z All

def restrict (R : Full A z) (f : l ⟶ n) : Full A (face z f) where
  get h i j _ := R.get (admissible_image f h) i j trivial
  nat h i j _ _ g _ := R.nat (admissible_image f h) i j trivial g trivial
  before h g d e i j k _ _ := R.before (admissible_image f h) (admissible_image f g)
    (admissible_image f d) (fun x => by simp [imageFlag,e x,Set.image_union]) i j k trivial trivial
  after h g d e i j k _ _ := R.after (admissible_image f h) (admissible_image f g)
    (admissible_image f d) (fun x => by simp [imageFlag,e x,Set.image_union]) i j k trivial trivial

abbrev Piece (A : SSet.{u}) (n : SimplexCategory) := Σ z : Frame.{u} n, Full A z
def res (V : Piece A n) (f : l ⟶ n) : Piece A l := ⟨face V.1 f,restrict V.2 f⟩

lemma piece_ext {U V : Piece A n} (e : U.1 = V.1)
    (w : ∀ {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s) i j i' j',
      HEq (U.2.get h i j trivial) (V.2.get h i' j' trivial)) : U = V := by
  obtain ⟨x,u⟩ := U
  obtain ⟨y,v⟩ := V
  change x = y at e
  subst y
  exact congrArg (Sigma.mk x) (Rows.ext fun h i j _ => eq_of_heq (w h i j i j))

lemma piece_get {U V : Piece A n} (e : U = V)
    {a' b' : Index n} {s' : Flag n m} (h : Admissible a b s) (k : Admissible a' b' s')
    (ea : a = a') (eb : b = b') (es : s = s') i j i' j' :
    HEq (U.2.get h i j trivial) (V.2.get k i' j' trivial) := by subst_vars; rfl

def total (A : SSet.{u}) : SSet.{u+1} where
  obj n := Piece A n.unop
  map f := ↾fun V => res V f.unop
  map_id := by
    intro m
    apply ConcreteCategory.hom_ext
    intro V
    apply piece_ext
    · exact ConcreteCategory.congr_hom (Shape.map_id m) V.1
    intro a b l s h i j i' j'
    exact piece_get (U := V) rfl (admissible_image (𝟙 m.unop) h) h rfl rfl
      (funext fun _ => Set.image_id _) i j i' j'
  map_comp := by
    intro m l n f g
    apply ConcreteCategory.hom_ext
    intro V
    apply piece_ext
    · exact ConcreteCategory.congr_hom (Shape.map_comp f g) V.1
    intro a b k s h i j i' j'
    exact piece_get (U := V) rfl (admissible_image (g.unop ≫ f.unop) h)
      (admissible_image f.unop (admissible_image g.unop h)) rfl rfl
      (funext fun _ => (Set.image_image f.unop.toOrderHom g.unop.toOrderHom _).symm) i j i' j'

def project (p : A ⟶ B) : total B ⟶ total A where
  app _ := ↾fun V => ⟨V.1,V.2.pre p⟩
  naturality := by intros; rfl

def Sparse (s : Flag n m) := ∃ j, ∀ k, j ∉ s k

def Fixed (s : Flag n m) := ∃ j, ∀ k, j ∈ s k ∧
  (∃ l ∈ s k, l < j) ∧ ∃ r ∈ s k, j < r

def Known (s : Flag n m) := Sparse s ∨ Fixed s

lemma sparse_short (h : Admissible a b s) (e : a ≠ 0 ∨ b ≠ Fin.last n.len) : Sparse s := by
  rcases e with e|e
  · exact ⟨0,fun i hi => e (le_antisymm ((h.2 i).2.2 hi).1 (Fin.zero_le _))⟩
  · exact ⟨_,fun i hi => e (le_antisymm (Fin.le_last _) ((h.2 i).2.2 hi).2)⟩

lemma sparse_part (e : Sparse s) (i j : Index n) : Sparse (part s i j) := by
  obtain ⟨p,h⟩ := e
  exact ⟨p,fun k v => h k v.1⟩

lemma sparse_pre (e : Sparse s) (f : l ⟶ m) : Sparse (s ∘ f.toOrderHom) := by
  obtain ⟨p,h⟩ := e
  exact ⟨p,fun _ => h _⟩

lemma known_pre (e : Known s) (f : l ⟶ m) : Known (s ∘ f.toOrderHom) := by
  rcases e with e|⟨p,h⟩
  · exact .inl (sparse_pre e f)
  · exact .inr ⟨p,fun _ => h _⟩

structure Split (a b : Index n) (s : Flag n m) where
  atIdx : Index n
  mem : ∀ i, atIdx ∈ s i
  left : Sparse (part s a atIdx)
  right : Sparse (part s atIdx b)

lemma splitExists (h : Admissible a b s) (e : Known s) : Nonempty (Split a b s) := by
  rcases e with e|⟨p,d⟩
  · exact ⟨⟨a,fun t => (h.2 t).1,sparse_part e _ _,sparse_part e _ _⟩⟩
  obtain ⟨_,⟨i,hi,l⟩,⟨j,hj,r⟩⟩ := d 0
  exact ⟨⟨p,fun t => (d t).1,⟨j,fun _ h => r.not_ge h.2.2⟩,
    ⟨i,fun _ h => l.not_ge h.2.1⟩⟩⟩

lemma Split.leftOk (p : Split a b s) (h : Admissible a b s) :
    Admissible a p.atIdx (part s a p.atIdx) :=
  part_ok h.1 (fun t => (h.2 t).1) p.mem ((h.2 0).2.2 (p.mem 0)).1
lemma Split.rightOk (p : Split a b s) (h : Admissible a b s) :
    Admissible p.atIdx b (part s p.atIdx b) :=
  part_ok h.1 p.mem (fun t => (h.2 t).2.1) ((h.2 0).2.2 (p.mem 0)).2
lemma Split.join (p : Split a b s) (h : Admissible a b s) (t : Index m) :
    s t = part s a p.atIdx t ∪ part s p.atIdx b t := by
  rw [← part_join s ((h.2 0).2.2 (p.mem 0)).1 ((h.2 0).2.2 (p.mem 0)).2]
  exact (Set.inter_eq_self_of_subset_left (h.2 t).2.2).symm

variable (W : Rows B z Sparse)

def splitRow (h : Admissible a b s) (i : tick z a = 0) (j : tick z b = 1)
    (p : Split a b s) : Entry B z b m :=
  if e : tick z p.atIdx = 0 then W.get (p.rightOk h) e j p.right
  else fun x => row z.1 (p.rightOk h)
    (W.get (p.leftOk h) i ((show ∀ t : Fin 2, t ≠ 0 → t = 1 by decide) _ e) p.left x)

lemma split_sparse (h : Admissible a b s) i j (p : Split a b s) (v : Sparse s) x :
    splitRow W h i j p x = W.get h i j v x := by
  unfold splitRow
  split
  · exact (W.before (p.leftOk h) (p.rightOk h) h (p.join h) i _ j v p.right x).symm
  · exact (W.after (p.leftOk h) (p.rightOk h) h (p.join h) i _ j v p.left x).symm

lemma split_order (h : Admissible a b s) i j (p q : Split a b s) (l : p.atIdx ≤ q.atIdx) x :
    splitRow W h i j p x = splitRow W h i j q x := by
  have v : Sparse (part s p.atIdx q.atIdx) := by
    obtain ⟨y,w⟩ := q.left
    exact ⟨y,fun t d => w t ⟨d.1,((h.2 0).2.2 (p.mem 0)).1.trans d.2.1,d.2.2⟩⟩
  have mid := part_ok h.1 p.mem q.mem l
  have l₁ := part_join s ((h.2 0).2.2 (p.mem 0)).1 l
  have l₂ := part_join s l ((h.2 0).2.2 (q.mem 0)).2
  have ord : tick z p.atIdx ≤ tick z q.atIdx := (stdSimplex.objEquiv z.2).toOrderHom.monotone l
  unfold splitRow
  split_ifs with u w w
  · exact W.before mid (q.rightOk h) (p.rightOk h) l₂ u w j p.right q.right x
  · have k : tick z q.atIdx = 1 := (show ∀ t : Fin 2, t ≠ 0 → t = 1 by decide) _ w
    dsimp only
    rw [W.after mid (q.rightOk h) (p.rightOk h) l₂ u k j p.right v,
        W.before (p.leftOk h) mid (q.leftOk h) l₁ i u k q.left v]
  · exact False.elim (u (le_antisymm (ord.trans_eq w) (Fin.zero_le _)))
  · have u' := (show ∀ t : Fin 2, t ≠ 0 → t = 1 by decide) _ u
    have w' := (show ∀ t : Fin 2, t ≠ 0 → t = 1 by decide) _ w
    dsimp only
    rw [W.after (p.leftOk h) mid (q.leftOk h) l₁ i u' w' q.left p.left]
    exact z.1.comp _ _ _ _ _ _ _ mid (q.rightOk h) (p.rightOk h) l₂ _

lemma split_unique (h : Admissible a b s) i j (p q : Split a b s) x :
    splitRow W h i j p x = splitRow W h i j q x :=
  (le_total p.atIdx q.atIdx).elim (fun l => split_order W h i j p q l x)
    (fun l => (split_order W h i j q p l x).symm)

def Split.pre (p : Split a b s) (f : l ⟶ m) : Split a b (s ∘ f.toOrderHom) :=
  ⟨p.atIdx,fun _ => p.mem _,sparse_pre p.left f,sparse_pre p.right f⟩

lemma split_nat (h : Admissible a b s) i j (p : Split a b s) (f : l ⟶ m)
    (q : Split a b (s ∘ f.toOrderHom)) x :
    splitRow W (preFlag h f) i j q (B.map f.op x) =
      (z.1.ob b).val.map f.op (splitRow W h i j p x) := by
  rw [split_unique W _ i j q (p.pre f)]
  unfold splitRow
  by_cases e : tick z p.atIdx = 0
  · rw [dite_eq_left (show tick z (p.pre f).atIdx = 0 from e),dite_eq_left e]
    exact W.nat (p.rightOk h) e j p.right f (p.pre f).right _
  · rw [dite_eq_right (show tick z (p.pre f).atIdx ≠ 0 from e),dite_eq_right e]
    have k := (show ∀ t : Fin 2, t ≠ 0 → t = 1 by decide) _ e
    have u := W.nat (p.leftOk h) i k p.left f (p.pre f).left x
    exact (congrArg (row z.1 ((p.pre f).rightOk (preFlag h f))) u).trans
      (row_nat _ (p.rightOk h) f _ _)

lemma factorSplit (h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r)
    (u : ∀ k, r k = s k ∪ t k) (l : a < b) (w : b < c) :
    Sparse s ∧ Sparse t ∧ Known r := by
  refine ⟨sparse_short h (.inr (w.trans_le (Fin.le_last _)).ne),
    sparse_short g (.inl (lt_of_le_of_lt (Fin.zero_le _) l).ne'),.inr ⟨b,fun k => ?_⟩⟩
  exact ⟨by rw [u]; exact Or.inl (h.2 k).2.1,⟨a,(d.2 k).1,l⟩,⟨c,(d.2 k).2.1,w⟩⟩

lemma split_before (h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r)
    (u : ∀ k, r k = s k ∪ t k) (i : tick z a = 0) (j : tick z b = 0) (k : tick z c = 1)
    (v : Split a c r) (w : Split b c t) x :
    splitRow W d i k v x = splitRow W g j k w x := by
  obtain ⟨e,f⟩ := parts_of_union h g u
  subst s t
  by_cases l : a = b
  · subst b
    have er : part r a c = r := funext fun t => Set.inter_eq_self_of_subset_left (d.2 t).2.2
    generalize part r a c = y at er g w ⊢
    have : y = r := by assumption
    subst y
    exact split_unique W _ _ _ _ _ _
  have ab := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 l
  have bc := lt_of_le_of_ne ((g.2 0).2.2 (g.2 0).1).2 (by intro e; subst c; simp [j] at k)
  obtain ⟨vs,vt,_⟩ := factorSplit h g d u ab bc
  let p : Split a c r := ⟨b,fun i => ((h.2 i).2.1).1,vs,vt⟩
  rw [split_unique W d i k v p,split_sparse W g j k w vt]
  unfold splitRow
  rw [dite_eq_left j]

lemma split_after (h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r)
    (u : ∀ k, r k = s k ∪ t k) (i : tick z a = 0) (j : tick z b = 1) (k : tick z c = 1)
    (v : Split a c r) (w : Split a b s) x :
    splitRow W d i k v x = row z.1 g (splitRow W h i j w x) := by
  by_cases l : b = c
  · subst c
    have er : r = s := by
      funext t
      rw [u,singletonFlag g t,Set.union_eq_self_of_subset_right
        (Set.singleton_subset_iff.mpr (h.2 t).2.1)]
    subst r
    exact (split_unique W h i j v w x).trans (z.1.unit _ _ _ g (singletonFlag g) _).symm
  obtain ⟨e,f⟩ := parts_of_union h g u
  subst s t
  have ab := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 (by intro e; subst b; simp [i] at j)
  have bc := lt_of_le_of_ne ((g.2 0).2.2 (g.2 0).1).2 l
  obtain ⟨vs,vt,_⟩ := factorSplit h g d u ab bc
  let p : Split a c r := ⟨b,fun i => ((h.2 i).2.1).1,vs,vt⟩
  rw [split_unique W d i k v p,split_sparse W h i j w vs]
  unfold splitRow
  have hn : tick z p.atIdx ≠ 0 := by change tick z b ≠ 0; simp [j]
  rw [dite_eq_right hn]

def close : Rows B z Known where
  get h i j v := splitRow W h i j (splitExists h v).some
  nat h i j _ _ f _ := split_nat W h i j _ f _
  before h g d u i j k _ _ := split_before W h g d u i j k _ _
  after h g d u i j k _ _ := split_after W h g d u i j k _ _

lemma close_pre (p : A ⟶ B) (U : Full A z)
    (agree : ∀ {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s) i j v x,
      W.get h i j v (p.app _ x) = U.get h i j trivial x)
    (h : Admissible a b s) i j v x :
    (close W).get h i j v (p.app _ x) = U.get h i j trivial x := by
  let d := (splitExists h v).some
  change splitRow W h i j d (p.app _ x) = _
  unfold splitRow
  split
  · rw [agree]
    exact (U.before (d.leftOk h) (d.rightOk h) h (d.join h) i _ j trivial trivial x).symm
  · dsimp only
    rw [agree]
    exact (U.after (d.leftOk h) (d.rightOk h) h (d.join h) i _ j trivial trivial x).symm

def wall (a b : Index n) : (cube.{u} a b).Subcomplex where
  obj _ := {v | Known v.down.val}
  map f := by intro v hv; exact known_pre hv f.unop

def fullMap (U : Full A z) (i : tick z a = 0) (j : tick z b = 1) :
    cube a b ⊗ A ⟶ (z.1.ob b).val where
  app _ := ↾fun v => U.get v.1.down.property i j trivial v.2
  naturality := by
    intro m l f
    ext v
    exact U.nat v.1.down.property i j trivial f.unop trivial v.2

def wallMap (V : Rows B z Known) (i : tick z a = 0) (j : tick z b = 1) :
    (wall a b : SSet) ⊗ B ⟶ (z.1.ob b).val where
  app _ := ↾fun v => V.get v.1.val.down.property i j v.1.property v.2
  naturality := by
    intro m l f
    ext v
    exact V.nat v.1.val.down.property i j v.1.property f.unop
      (known_pre v.1.property f.unop) v.2

lemma extendPair {X Y : SSet.{u}} [C.KanComplex] (p : A ⟶ B) (hp : anodyneExtensions p)
    (i : X ⟶ Y) [Mono i] (f : Y ⊗ A ⟶ C) (g : X ⊗ B ⟶ C)
    (h : (i ▷ A) ≫ f = (X ◁ p) ≫ g) :
    ∃ t : Y ⊗ B ⟶ C, (Y ◁ p) ≫ t = f ∧ (i ▷ B) ≫ t = g := by
  let r := (pre i).app C
  have : HasLiftingProperty p r :=
    hp _ ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
  have sq : CommSq (curry f) p r (curry g) := by
    constructor
    apply uncurry_injective
    unfold r
    rw [uncurry_pre_app,uncurry_curry,uncurry_natural_left,uncurry_curry,h]
  refine ⟨uncurry sq.lift,?_,?_⟩
  · rw [← uncurry_natural_left,sq.fac_left,uncurry_curry]
  · rw [← uncurry_pre_app,show (pre i).app C = r from rfl,sq.fac_right,uncurry_curry]

lemma fill (p : A ⟶ B) (hp : anodyneExtensions p) (U : Full A z)
    (agree : ∀ {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s) i j v x,
      W.get h i j v (p.app _ x) = U.get h i j trivial x) :
    ∃ R : Full B z, R.pre p = U ∧
      ∀ {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s) i j v,
        R.get h i j trivial = W.get h i j v := by
  have aux (a b : Index n) (i : tick z a = 0) (j : tick z b = 1) :
      ∃ t : cube a b ⊗ B ⟶ (z.1.ob b).val,
        (cube a b ◁ p) ≫ t = fullMap U i j ∧
        ((wall a b).ι ▷ B) ≫ t = wallMap (close W) i j := by
    have : (z.1.ob b).val.KanComplex := (z.1.ob b).property
    apply extendPair p hp
    ext m v
    exact (close_pre W p U agree v.1.val.down.property i j v.1.property v.2).symm
  choose t base side using aux
  let act {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s)
      (i : tick z a = 0) (j : tick z b = 1) : Entry B z b m :=
    fun x => (t a b i j).app (op m) (⟨⟨s,h⟩⟩,x)
  have known {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s)
      i j (v : Known s) x : act h i j x = (close W).get h i j v x := by
    let y : (wall.{u} a b : SSet).obj (op m) := ⟨⟨⟨s,h⟩⟩,v⟩
    have E := ConcreteCategory.congr_hom (NatTrans.congr_app (side a b i j) (op m)) (show ((wall.{u} a b : SSet) ⊗ B).obj (op m) from (y,x))
    exact E
  refine ⟨⟨fun h i j _ => act h i j,?_,?_,?_⟩,?_,?_⟩
  · intro a b m s h i j v l f w x
    exact NatTrans.naturality_apply (t a b i j) f.op
      (show (cube a b ⊗ B).obj (op m) from (⟨⟨s,h⟩⟩,x))
  · intro a b c m s t r h g d u i j k v w x
    by_cases e : a = b
    · subst b
      have er : r = t := by
        funext l
        rw [u,singletonFlag h l,Set.union_eq_self_of_subset_left
          (Set.singleton_subset_iff.mpr (g.2 l).1)]
      subst r
      rfl
    have ab := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 e
    have bc := lt_of_le_of_ne ((g.2 0).2.2 (g.2 0).1).2 (by intro e; subst c; simp [j] at k)
    obtain ⟨_,vt,vr⟩ := factorSplit h g d u ab bc
    exact (known d i k vr x).trans (((close W).before h g d u i j k vr (.inl vt) x).trans
      (known g j k (.inl vt) x).symm)
  · intro a b c m s t r h g d u i j k v w x
    by_cases e : b = c
    · subst c
      have er : r = s := by
        funext l
        rw [u,singletonFlag g l,Set.union_eq_self_of_subset_right
          (Set.singleton_subset_iff.mpr (h.2 l).2.1)]
      subst r
      exact (z.1.unit _ _ _ g (singletonFlag g) _).symm
    have ab := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 (by intro e; subst b; simp [i] at j)
    have bc := lt_of_le_of_ne ((g.2 0).2.2 (g.2 0).1).2 e
    obtain ⟨vs,_,vr⟩ := factorSplit h g d u ab bc
    exact (known d i k vr x).trans (((close W).after h g d u i j k vr (.inl vs) x).trans
      (congrArg (row z.1 g) (known h i j (.inl vs) x).symm))
  · apply Rows.ext
    intro a b m s h i j v
    funext x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (base a b i j) (op m))
      (show (cube a b ⊗ A).obj (op m) from (⟨⟨s,h⟩⟩,x))
  · intro a b m s h i j v
    funext x
    exact (known h i j (.inl v) x).trans (split_sparse W h i j _ v x)

def Miss (f : l ⟶ n) := ∃ j, ∀ t, f.toOrderHom t ≠ j
def inBd (f : l ⟶ n) (h : Miss f) : (∂Δ[n.len] : SSet.{u+1}).obj (op l) := by
  refine ⟨stdSimplex.objEquiv.symm f, (mem_boundary_iff_notMem_range _).mpr ?_⟩
  obtain ⟨j,e⟩ := h
  exact ⟨j,by rintro ⟨x,hx⟩; exact e x hx⟩

lemma stable (f : l ⟶ n) (h : Miss f) (g : m ⟶ l) : Miss (g ≫ f) := by
  obtain ⟨j,e⟩ := h
  exact ⟨j,fun _ => e _⟩

variable (H : (∂Δ[n.len] : SSet) ⟶ total B)

def value (f : l ⟶ n) (h : Miss f) : Piece B l :=
  H.app _ (inBd f h)

lemma value_pre (f : l ⟶ n) (h : Miss f) (g : m ⟶ l) :
    value H (g ≫ f) (stable f h g) = res (value H f h) g :=
  NatTrans.naturality_apply H g.op (inBd f h)

lemma adapt (h : Admissible a b s) (v : Sparse s) :
    ∃ p : n ⟶ n, Miss p ∧ Fixes p s ∧ ∀ r : n ⟶ n, Fixes r s → p ≫ r = p := by
  obtain ⟨p,f,k⟩ := retractFlag h
  obtain ⟨j,l⟩ := v
  refine ⟨p,⟨j,?_⟩,f,?_⟩
  · intro x hx
    obtain ⟨t,ht⟩ := k x
    exact l t (hx ▸ ht)
  · intro r g
    ext : 2
    funext x
    obtain ⟨t,ht⟩ := k x
    exact g t _ ht

structure Boundary (B : SSet.{u}) (z : Frame.{u} n) where
  atFace : ∀ {l} (f : l ⟶ n), Miss f → Full B (face z f)
  compat : ∀ {l} (f : l ⟶ n) (v : Miss f) {m} (g : m ⟶ l),
    (⟨_,atFace (g ≫ f) (stable f v g)⟩ : Piece B m) =
      res ⟨_,atFace f v⟩ g

lemma place {z : Frame.{u} n} (V : Piece B n) (e : V.1 = z) :
    ∃ U : Full B z, (⟨z,U⟩ : Piece B n) = V := by
  subst z
  exact ⟨V.2,rfl⟩

lemma boundary_of_square (p : A ⟶ B) (U : Full A z)
    (sq : CommSq H ∂Δ[n.len].ι (project p)
      (SSet.yonedaEquiv.symm (show (total A).obj (op n) from ⟨z,U⟩))) :
    ∃ D : Boundary B z, ∀ {l} (f : l ⟶ n) (v : Miss f),
      (⟨_,D.atFace f v⟩ : Piece B l) = value H f v ∧
      (D.atFace f v).pre p = restrict U f := by
  have atF {l} (f : l ⟶ n) (v : Miss f) :
      (⟨_,(value H f v).2.pre p⟩ : Piece A l) = ⟨_,restrict U f⟩ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op l)) (inBd f v)
  have aux {l} (f : l ⟶ n) (v : Miss f) := place (value H f v) (congrArg (fun V : Piece A l => V.1) (atF f v))
  let R := fun {l} (f : l ⟶ n) (v : Miss f) => (aux f v).choose
  have hr {l} (f : l ⟶ n) (v : Miss f) : (⟨_,R f v⟩ : Piece B l) = value H f v :=
    (aux f v).choose_spec
  refine ⟨⟨R,?_⟩,?_⟩
  · intro l f v m g
    rw [hr,hr,value_pre]
  · intro l f v
    refine ⟨hr f v,?_⟩
    have e := atF f v
    rw [← hr] at e
    exact (Sigma.mk.inj e).2.eq

variable (D₀ : Boundary B z)

lemma sameTick {f : n ⟶ n} (u : Fixes f s) (h : Admissible a b s)
    (i : tick z a = 0) (j : tick z b = 1) :
    tick (face z f) a = 0 ∧ tick (face z f) b = 1 := by
  change tick z (f.toOrderHom a) = 0 ∧ tick z (f.toOrderHom b) = 1
  rw [u 0 a (h.2 0).1,u 0 b (h.2 0).2.1]
  exact ⟨i,j⟩

def atRow (h : Admissible a b s) i j (f : n ⟶ n) (v : Miss f) (u : Fixes f s) :=
  (D₀.atFace f v).get h (sameTick u h i j).1 (sameTick u h i j).2 trivial

lemma at_eq (h : Admissible a b s) i j {f g : n ⟶ n} (v : Miss f) (w : Miss g)
    (u : Fixes f s) (k : Fixes g s) (e : f ≫ g = f) :
    HEq (atRow D₀ h i j f v u) (atRow D₀ h i j g w k) := by
  have e' : (⟨_,D₀.atFace f v⟩ : Piece B n) = res ⟨_,D₀.atFace g w⟩ f := by
    refine Eq.trans ?_ (D₀.compat g w f)
    exact (show ∀ (a b : n ⟶ n) (ha : Miss a) (hb : Miss b), a = b →
      (⟨_,D₀.atFace a ha⟩ : Piece B n) = ⟨_,D₀.atFace b hb⟩ by
        rintro _ _ _ _ rfl; rfl) _ _ _ _ e.symm
  obtain ⟨r,t⟩ := sameTick u h i j
  have r' : tick (face (face z g) f) a = 0 := by
    change tick (face z g) (f.toOrderHom a) = 0
    rw [u 0 _ (h.2 0).1]; exact (sameTick k h i j).1
  have t' : tick (face (face z g) f) b = 1 := by
    change tick (face z g) (f.toOrderHom b) = 1
    rw [u 0 _ (h.2 0).2.1]; exact (sameTick k h i j).2
  exact (piece_get e' h h rfl rfl rfl r t r' t').trans
    (piece_get (U := ⟨_,D₀.atFace g w⟩) rfl (admissible_image f h) h
      (u 0 _ (h.2 0).1) (u 0 _ (h.2 0).2.1) (fix_image u) r' t'
      (sameTick k h i j).1 (sameTick k h i j).2)

lemma obFix (z : Frame.{u} n) (h : Admissible a b s) {f : n ⟶ n} (u : Fixes f s) :
    z.1.ob b = (face z f).1.ob b := by
  change _ = z.1.ob (f.toOrderHom b)
  rw [u 0 _ (h.2 0).2.1]

lemma transportEntry {X Y : Space.{u}} (e : X = Y)
    (f : B.obj (op m) → Y.val.obj (op m)) :
    ∃ g : B.obj (op m) → X.val.obj (op m), HEq g f := by subst Y; exact ⟨_,HEq.rfl⟩

lemma existsEntry (h : Admissible a b s) (i : tick z a = 0) (j : tick z b = 1)
    (e : Sparse s) : ∃ y : Entry B z b m, ∀ f v (u : Fixes f s), HEq y (atRow D₀ h i j f v u) := by
  obtain ⟨p,v,u,k⟩ := adapt h e
  obtain ⟨y,r⟩ := transportEntry (B := B) (m := m) (obFix z h u) (atRow D₀ h i j p v u)
  exact ⟨y,fun f w l => r.trans (at_eq D₀ h i j v w u l (k f l))⟩

def chosen (h : Admissible a b s) i j e := (existsEntry D₀ h i j e).choose

lemma chosen_eq (h : Admissible a b s) i j e {f : n ⟶ n} v (u : Fixes f s) :
    HEq (chosen D₀ h i j e) (atRow D₀ h i j f v u) :=
  (existsEntry D₀ h i j e).choose_spec f v u

section
variable {X Y X' Y' : Space.{u}}
lemma transferNat (α : l ⟶ m)
    {f : B.obj (op m) → Y.val.obj (op m)} {g : B.obj (op l) → Y.val.obj (op l)}
    {f' : B.obj (op m) → Y'.val.obj (op m)} {g' : B.obj (op l) → Y'.val.obj (op l)}
    (d : Y = Y') (ef : HEq f f') (eg : HEq g g')
    (h : ∀ x, g' (B.map α.op x) = Y'.val.map α.op (f' x)) :
    ∀ x, g (B.map α.op x) = Y.val.map α.op (f x) := by
  cases d; cases ef; cases eg; exact h

lemma transferComp
    {f : B.obj (op m) → X.val.obj (op m)} {g : Row X Y m} {k : B.obj (op m) → Y.val.obj (op m)}
    {f' : B.obj (op m) → X'.val.obj (op m)} {g' : Row X' Y' m} {k' : B.obj (op m) → Y'.val.obj (op m)}
    (e : X = X') (d : Y = Y') (ef : HEq f f') (eg : HEq g g') (ek : HEq k k')
    (h : ∀ x, k' x = g' (f' x)) : ∀ x, k x = g (f x) := by
  cases e; cases d; cases ef; cases eg; cases ek; exact h
end

def extract : Rows B z Sparse where
  get h i j v := chosen D₀ h i j v
  nat h i j v _ f w := by
    obtain ⟨p,d,u,_⟩ := adapt h v
    exact transferNat (B := B) f (obFix z h u) (chosen_eq D₀ h i j v d u)
      (chosen_eq D₀ (preFlag h f) i j w d (fun _ => u _))
      ((D₀.atFace p d).nat h _ _ trivial f trivial)
  before {a b c m s t r} h g d E i j k v w := by
    obtain ⟨p,a,u,_⟩ := adapt d v
    have ut : Fixes p t := fun x y hy => u x y (by rw [E]; exact Or.inr hy)
    have eq := (chosen_eq D₀ d i k v a u).trans ((heq_of_eq
      (funext ((D₀.atFace p a).before h g d E (sameTick u d i k).1 (sameTick ut g j k).1
        (sameTick u d i k).2 trivial trivial))).trans (chosen_eq D₀ g j k w a ut).symm)
    exact congrFun (eq_of_heq eq)
  after {a b c m s t r} h g d E i j k v w := by
    obtain ⟨p,a,u,_⟩ := adapt d v
    have us : Fixes p s := fun x y hy => u x y (by rw [E]; exact Or.inl hy)
    have ut : Fixes p t := fun x y hy => u x y (by rw [E]; exact Or.inr hy)
    exact transferComp (B := B) (obFix z h us) (obFix z d u)
      (chosen_eq D₀ h i j w a us)
      (row_congr (X := z.1) (admissible_image p g) g rfl (ut 0 _ (g.2 0).1)
        (ut 0 _ (g.2 0).2.1) (fix_image ut)).symm
      (chosen_eq D₀ d i k v a u)
      ((D₀.atFace p a).after h g d E (sameTick u d i k).1 (sameTick us h i j).2
        (sameTick u d i k).2 trivial trivial)

lemma preEq (p : A ⟶ B) {X Y : Space.{u}} (e : X = Y)
    {f : B.obj (op m) → X.val.obj (op m)} {g : B.obj (op m) → Y.val.obj (op m)}
    (d : HEq f g) : HEq (fun x => f (p.app _ x)) (fun x => g (p.app _ x)) := by
  cases e; cases d; rfl

lemma agreement (p : A ⟶ B) (U : Full A z)
    (w : ∀ {l} (f : l ⟶ n) (v : Miss f), (D₀.atFace f v).pre p = restrict U f)
    (h : Admissible a b s) i j v x :
    (extract D₀).get h i j v (p.app _ x) = U.get h i j trivial x := by
  obtain ⟨f,d,u,_⟩ := adapt h v
  obtain ⟨i',j'⟩ := sameTick u h i j
  have e : HEq (fun x => chosen D₀ h i j v (p.app _ x))
      (((D₀.atFace f d).pre p).get h i' j' trivial) :=
    preEq (m := m) p (obFix z h u) (chosen_eq D₀ h i j v d u)
  rw [w] at e
  exact congrFun (eq_of_heq (e.trans (piece_get (U := ⟨z,U⟩) rfl (admissible_image f h) h
    (u 0 _ (h.2 0).1) (u 0 _ (h.2 0).2.1) (fix_image u) i' j' i j))) x

lemma rangeFix (f : l ⟶ n) (v : Miss f) :
    ∃ p : n ⟶ n, Miss p ∧ ∀ x, p.toOrderHom (f.toOrderHom x) = f.toOrderHom x := by
  obtain ⟨j,e⟩ := v
  obtain ⟨p,⟨k,_,d⟩,u⟩ := coverRange (i := f.toOrderHom 0) f ⟨j,(e 0).symm,e⟩
  exact ⟨p,⟨k,d⟩,u⟩

lemma onFace (R : Full B z)
    (w : ∀ {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s) i j v,
        R.get h i j trivial = (extract D₀).get h i j v)
    (f : l ⟶ n) (v : Miss f) :
    (⟨_,D₀.atFace f v⟩ : Piece B l) = res ⟨z,R⟩ f := by
  obtain ⟨p,d,u⟩ := rangeFix f v
  have e : f ≫ p = f := by ext : 2; exact funext u
  have ep : (⟨_,D₀.atFace f v⟩ : Piece B l) = res ⟨_,D₀.atFace p d⟩ f := by
    refine Eq.trans ?_ (D₀.compat p d f)
    exact (show ∀ (a b : l ⟶ n) (ha : Miss a) (hb : Miss b), a = b →
      (⟨_,D₀.atFace a ha⟩ : Piece B l) = ⟨_,D₀.atFace b hb⟩ by
        rintro _ _ _ _ rfl; rfl) _ _ _ _ e.symm
  apply piece_ext
  · rfl
  intro a b m s h i j i' j'
  have fx : Fixes p (imageFlag f s) := by
    rintro x y ⟨t,_,rfl⟩
    exact u t
  have sp : Sparse (imageFlag f s) := by
    obtain ⟨k,hk⟩ := v
    exact ⟨k,by rintro _ ⟨x,_,hx⟩; exact hk x hx⟩
  obtain ⟨r,t⟩ := sameTick (z := z) fx (admissible_image f h) i j
  exact (piece_get ep h h rfl rfl rfl i j r t).trans
    ((chosen_eq D₀ (admissible_image f h) i j sp d fx).symm.trans
      (heq_of_eq (w (admissible_image f h) i j sp).symm))

lemma liftBoundary (p : A ⟶ B) (hp : anodyneExtensions p) (U : Full A z)
    (sq : CommSq H ∂Δ[n.len].ι (project p)
      (SSet.yonedaEquiv.symm (show (total A).obj (op n) from ⟨z,U⟩))) :
    sq.HasLift := by
  obtain ⟨D,w⟩ := boundary_of_square H p U sq
  obtain ⟨R,e,r⟩ := fill (extract D) p hp U (agreement D p U fun f v => (w f v).2)
  refine ⟨⟨SSet.yonedaEquiv.symm (show (total B).obj (op n) from ⟨z,R⟩),?_,?_⟩⟩
  · ext l x
    let f : l.unop ⟶ n := stdSimplex.objEquiv x.val
    have v : Miss f := by
      obtain ⟨j,hj⟩ := (mem_boundary_iff_notMem_range _).mp x.property
      exact ⟨j,fun t ht => hj ⟨t,ht⟩⟩
    have hx : inBd f v = x := Subtype.ext (stdSimplex.objEquiv.symm_apply_apply x.val)
    rw [← hx]
    exact (onFace D R r f v).symm.trans (w f v).1
  · apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact congrArg (Sigma.mk z) e

theorem trivial_project (p : A ⟶ B) (hp : anodyneExtensions p) :
    Trivial (project p) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro H b sq
  obtain ⟨⟨z,U⟩,rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  exact liftBoundary H p hp U sq

variable {K P : SSet.{u+1}} {F : K ⟶ Spaces.{u}}

abbrev frame (F : K ⟶ Spaces.{u}) (x : At K P n) : Frame.{u} n := (F.app _ x.1,x.2.1)

def encodeAt (S : Sections F P A) (x : At K P n) : Full A (frame F x) where
  get h i j _ := S.send x h i j
  nat h i j _ _ f _ := S.nat x h i j f
  before h g d u i j k _ _ := S.before x h g d u i j k
  after h g d u i j k _ _ := S.after x h g d u i j k

def encode (S : Sections F P A) : Cell K P ⟶ total A where
  app _ := ↾fun x => ⟨_,encodeAt S x⟩
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro x
    change At K P n.unop at x
    apply piece_ext
    · have e := NatTrans.naturality_apply F f x.1
      apply Prod.ext
      · exact e
      · rfl
    intro a b l s h i j i' j'
    exact S.reindex x f.unop h i j

lemma decode (S : Sections F P A) (p : A ⟶ B) (q : Cell K P ⟶ total B)
    (w : q ≫ project p = encode S) :
    ∃ T : Sections F P B, T.pre p = S ∧ encode T = q := by
  have eq {n} (x : At K P n) :
      (⟨_,(q.app _ x).2.pre p⟩ : Piece A n) = ⟨_,encodeAt S x⟩ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app w (op n)) x
  have aux {n} (x : At K P n) := place (q.app _ x) (congrArg (fun V : Piece A n => V.1) (eq x))
  let R := fun {n} (x : At K P n) => (aux x).choose
  have hr {n} (x : At K P n) : (⟨_,R x⟩ : Piece B n) = q.app _ x := (aux x).choose_spec
  refine ⟨⟨fun {_} x {_ _ _ _} h i j => (R x).get h i j trivial,
    fun {_} x {_ _ _ _} h i j {_} f => (R x).nat h i j trivial f trivial,?_,
    fun {_} x {_ _ _ _ _ _ _} h g d u i j k => (R x).before h g d u i j k trivial trivial,
    fun {_} x {_ _ _ _ _ _ _} h g d u i j k => (R x).after h g d u i j k trivial trivial⟩,?_,?_⟩
  · intro n x l f a b m s h i j
    have e : (⟨_,R (pull x f)⟩ : Piece B l) = res ⟨_,R x⟩ f := by
      rw [hr,hr]
      exact NatTrans.naturality_apply q f.op x
    exact piece_get e h h rfl rfl rfl i j i j
  · apply Sections.ext
    intro n x a b m s h i j y
    have e := eq x
    rw [← hr] at e
    exact congrFun (eq_of_heq (piece_get e h h rfl rfl rfl i j i j)) y
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    exact fun x => hr x

open Limits in
theorem extend (p : A ⟶ B) (hp : anodyneExtensions p) (S : Sections F P A) :
    ∃ T : Sections F P B, T.pre p = S := by
  have := trivial_project p hp (initial.to (Cell K P)) (by change Mono _; infer_instance)
  have sq : CommSq (initial.to (total B)) (initial.to _) (project p) (encode S) :=
    ⟨initial.hom_ext _ _⟩
  obtain ⟨T,e,_⟩ := decode S p sq.lift sq.fac_right
  exact ⟨T,e⟩

end Decoration

theorem extension {K : SSet.{u+1}} (F : K ⟶ Spaces.{u}) : Extension F :=
  fun p hp S => Decoration.extend p hp S

end GeoVolumeTwo.MotMappingExistence.Crossing.Limit
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
namespace GeoVolumeTwo.MotMappingExistence.Crossing.Limit
open GeoVolumeTwo.Mot Mot.Kan MotMappingCore MotKan SSet Opposite
open MotMappingCore.LongHom


variable {K P R : SSet.{u+1}} {F : K ⟶ Spaces.{u}} {A B : SSet.{u}}

theorem rawLimit_kan (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) :
    (rawLimit F h).KanComplex := (kan_iff F h).mpr (extension F)

def Sections.change (S : Sections F P A) (i : R ⟶ P) : Sections F R A where
  send x _ _ _ _ h a b := S.send (baseChange i x) h a b
  nat x _ _ _ _ h a b _ f := S.nat (baseChange i x) h a b f
  reindex x _ f _ _ _ _ h a b := by
    have e : baseChange i (pull x f) = pull (baseChange i x) f := by
      refine Prod.ext rfl ?_
      refine Prod.ext rfl ?_
      exact NatTrans.naturality_apply i f.op _
    refine HEq.trans ?_ (S.reindex (baseChange i x) f h a b)
    exact (show ∀ (u v : At K P _) (e : u = v) i j i' j',
      HEq (S.send u h i j) (S.send v h i' j') from by rintro _ _ rfl; intros; rfl) _ _ e _ _ _ _
  before x _ _ _ _ _ _ _ h g d u a b c := S.before (baseChange i x) h g d u a b c
  after x _ _ _ _ _ _ _ h g d u a b c := S.after (baseChange i x) h g d u a b c

namespace Decoration

lemma faithful {S T : Sections F P A} (e : encode S = encode T) : S = T := by
  apply Sections.ext
  intro n x a b m s h i j y
  have d : (⟨_,encodeAt S x⟩ : Piece A n) = ⟨_,encodeAt T x⟩ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e (op n)) x
  exact congrFun (eq_of_heq (piece_get d h h rfl rfl rfl i j i j)) y

lemma relative (p : A ⟶ B) (hp : anodyneExtensions p) (i : R ⟶ P) [Mono i]
    (S : Sections F P A) (T : Sections F R B) (w : T.pre p = S.change i) :
    ∃ U : Sections F P B, U.pre p = S ∧ U.change i = T := by
  let j : Cell K R ⟶ Cell K P := K ◁ (Δ[1] ◁ i)
  have mj : Mono j := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y e
    have inj := (mono_iff_injective (i.app m)).mp inferInstance
    change baseChange i x = baseChange i y at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun t => t.2.1) e
    have e3 := congrArg (fun t => t.2.2) e
    exact Prod.ext e1 (Prod.ext e2 (inj e3))
  have := trivial_project p hp j mj
  have sq : CommSq (encode T) j (project p) (encode S) :=
    ⟨show encode (T.pre p) = encode (S.change i) from congrArg encode w⟩
  obtain ⟨U,h,k⟩ := decode S p sq.lift sq.fac_right
  refine ⟨U,h,faithful ?_⟩
  change j ≫ encode U = encode T
  rw [k,sq.fac_left]
end Decoration

end GeoVolumeTwo.MotMappingExistence.Crossing.Limit
