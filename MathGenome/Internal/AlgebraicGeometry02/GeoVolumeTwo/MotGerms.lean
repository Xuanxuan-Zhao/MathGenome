import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Sites.LocallyBijective
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFiltered
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCopowers
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotGerms
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSite
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotKan

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u
namespace GeoVolumeTwo.MotGerms
open MotSite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {X : Site k} {x : (obj X).left}

lemma siteGood (Y : Site k) : smProperty k (obj Y) :=
  ((fromSkeleton _).obj Y).property

lemma arrow_ext {Y : Site k} {f g : X ⟶ Y} (h : arrow f = arrow g) : f = g :=
  (forgetSite k).map_injective (Over.OverMorphism.ext h)

lemma realize {Y : Site k} (f : (obj X).left ⟶ (obj Y).left)
    (h : f ≫ (obj Y).hom = (obj X).hom) : ∃ g : X ⟶ Y, arrow g = f := by
  let F := forgetSite k
  let a : obj X ⟶ obj Y := Over.homMk f h
  refine ⟨F.preimage a, ?_⟩
  change (F.map (F.preimage a)).left = _
  rw [Functor.map_preimage]
  rfl

lemma refineBy (A : Neighborhood x) {D : SchemeOverRing k} (hd : smProperty k D)
    (d : D ⟶ obj A.base) (he : Etale d.left)
    (m : Spec ((obj X).left.residueField x) ⟶ D.left) (hm : m ≫ d.left = A.mark) :
    ∃ (B : Neighborhood x) (r : B ⟶ A) (i : (obj B.base).left ⟶ D.left),
      arrow r.hom = i ≫ d.left ∧ B.mark ≫ i = m := by
  let C : Sm k := ⟨D, hd⟩
  let Y := toSkeleton C
  let e : obj Y ≅ D := (smProperty k).ι.mapIso (fromSkeletonToSkeletonIso C)
  obtain ⟨f,hf⟩ := realize (X := Y) (Y := A.base) (e.hom.left ≫ d.left)
    (by rw [Category.assoc, Over.w, Over.w])
  have em : (m ≫ e.inv.left) ≫ e.hom.left = m := by
    rw [Category.assoc, ← Over.comp_left, e.inv_hom_id, Over.id_left, Category.comp_id]
  have fm : (m ≫ e.inv.left) ≫ arrow f = A.mark := by rw [hf, ← Category.assoc, em, hm]
  have := A.et
  let B : Neighborhood x := ⟨Y, f ≫ A.p, by rw [compArrow,hf]; infer_instance,
    m ≫ e.inv.left, by rw [compArrow, ← Category.assoc, fm, A.fac]⟩
  exact ⟨B, ⟨f, rfl, fm⟩, e.hom.left, hf, em⟩

lemma pullRefine (A : Neighborhood x) {D Z : SchemeOverRing k}
    (hd : smProperty k D) (hz : smProperty k Z) (p : D ⟶ Z) (hp : Etale p.left)
    (f : obj A.base ⟶ Z) (m : Spec ((obj X).left.residueField x) ⟶ D.left)
    (hm : m ≫ p.left = A.mark ≫ f.left) :
    ∃ (B : Neighborhood x) (r : B ⟶ A) (i : (obj B.base).left ⟶ D.left),
      i ≫ p.left = arrow r.hom ≫ f.left ∧ B.mark ≫ i = m := by
  obtain ⟨B,r,i,hi,mi⟩ := refineBy A (stable p f hz hd (siteGood _) hp)
    (changedMap p f) (by change Etale (pullback.snd p.left f.left); infer_instance)
    (pullback.lift m A.mark hm) (pullback.lift_snd _ _ _)
  refine ⟨B,r,i ≫ pullback.fst p.left f.left, ?_, ?_⟩
  · rw [hi,Category.assoc,pullback.condition,Category.assoc]; rfl
  · rw [← Category.assoc, mi, pullback.lift_fst]

lemma liftEtale (A : Neighborhood x) {Y Z : Site k} (p : Y ⟶ Z) (hp : Etale (arrow p))
    (f : A.base ⟶ Z) (m : Spec ((obj X).left.residueField x) ⟶ (obj Y).left)
    (hm : m ≫ arrow p = A.mark ≫ arrow f) :
    ∃ (B : Neighborhood x) (r : B ⟶ A) (i : B.base ⟶ Y),
      i ≫ p = r.hom ≫ f ∧ B.mark ≫ arrow i = m := by
  let F := forgetSite k
  obtain ⟨B,r,i,hi,mi⟩ := pullRefine A (siteGood Y) (siteGood Z) (F.map p) hp (F.map f) m hm
  obtain ⟨l,hl⟩ := realize (X := B.base) (Y := Y) i (by
    rw [← Over.w (F.map p), ← Category.assoc, hi, Category.assoc, Over.w]
    exact Over.w (F.map r.hom))
  exact ⟨B,r,l,arrow_ext (by rw [compArrow,compArrow,hl]; exact hi),by rw [hl,mi]⟩

lemma equalize (A : Neighborhood x) {Y Z : Site k} (p : Y ⟶ Z) (hp : Etale (arrow p))
    (f g : A.base ⟶ Y) (h : f ≫ p = g ≫ p) (m : A.mark ≫ arrow f = A.mark ≫ arrow g) :
    ∃ (B : Neighborhood x) (r : B ⟶ A), r.hom ≫ f = r.hom ≫ g := by
  let F := forgetSite k
  let D := change (F.map p) (F.map p)
  let d : obj Y ⟶ D := Over.homMk (pullback.diagonal (arrow p)) (by
    change _ ≫ pullback.snd (arrow p) (arrow p) ≫ (obj Y).hom = _
    rw [← Category.assoc,pullback.diagonal_snd,Category.id_comp])
  have eq : arrow f ≫ arrow p = arrow g ≫ arrow p := by rw [← compArrow,← compArrow,h]
  let t : obj A.base ⟶ D := Over.homMk (pullback.lift _ _ eq) (by
    change _ ≫ pullback.snd (arrow p) (arrow p) ≫ (obj Y).hom = _
    rw [← Category.assoc,pullback.lift_snd]
    exact Over.w (F.map g))
  have hd : Etale d.left := by change Etale (pullback.diagonal (arrow p)); infer_instance
  have ht : (A.mark ≫ arrow f) ≫ d.left = A.mark ≫ t.left := by
    change _ ≫ pullback.diagonal (arrow p) = _ ≫ pullback.lift _ _ eq
    apply pullback.hom_ext <;> simp [m]
  obtain ⟨B,r,i,hi,_⟩ := pullRefine A (siteGood Y)
    (stable _ _ (siteGood Z) (siteGood Y) (siteGood Y) hp) d hd t _ ht
  change i ≫ pullback.diagonal (arrow p) = _ ≫ pullback.lift _ _ eq at hi
  have l := congrArg (· ≫ pullback.fst (arrow p) (arrow p)) hi
  have s := congrArg (· ≫ pullback.snd (arrow p) (arrow p)) hi
  simp only [Category.assoc,pullback.diagonal_fst,pullback.diagonal_snd,
    Category.comp_id,pullback.lift_fst,pullback.lift_snd] at l s
  exact ⟨B,r,arrow_ext (by rw [compArrow,compArrow,← l,s])⟩

def center (x : (obj X).left) : Neighborhood x :=
  ⟨X, 𝟙 X, by change Etale (𝟙 _); infer_instance, (obj X).left.fromSpecResidueField x,
    by change _ ≫ 𝟙 _ = _; rw [Category.comp_id]⟩

theorem filtered : Expected.filtered.{u} := by
  intro k _ X x
  have : Small.{u} (Site k) := (smallSite k).2.1
  have : Small.{u} (Neighborhood x) := by
    let code : Neighborhood x → Σ Y : Site k, (Y ⟶ X) ×
        (Spec ((obj X).left.residueField x) ⟶ (obj Y).left) := fun A => ⟨A.base,A.p,A.mark⟩
    apply small_of_injective (f := code)
    rintro ⟨Y,p,h,m,w⟩ ⟨Z,q,i,n,v⟩ e
    simp only [code, Sigma.mk.injEq] at e
    obtain ⟨rfl,e⟩ := e
    cases eq_of_heq e
    rfl
  refine ⟨inferInstance, { nonempty := ⟨center x⟩, cone_objs := ?_, cone_maps := ?_ }⟩
  · intro A B
    obtain ⟨C,r,i,h,m⟩ := liftEtale A B.p B.et A.p B.mark (B.fac.trans A.fac.symm)
    exact ⟨C,r,⟨i,h.trans r.over,m⟩,trivial⟩
  · intro A B f g
    obtain ⟨C,r,h⟩ := equalize A B.p B.et f.hom g.hom (f.over.trans g.over.symm)
      (f.marked.trans g.marked.symm)
    exact ⟨C,r,Refinement.ext h⟩

section
variable [EssentiallySmall.{u} (Neighborhood x)]
variable {C : Type (u+1)} [Category.{u} C] [HasColimits.{u} C]

abbrev idx (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)] :
    (SmallModel.{u} (Neighborhood x))ᵒᵖ ⥤ (Neighborhood x)ᵒᵖ :=
  (equivSmallModel _).inverse.op

def bigCone (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]
    (P : (Site k)ᵒᵖ ⥤ C) : Cocone ((forgetN x).op ⋙ P) :=
  (Functor.Final.extendCocone (F := idx x) (G := (forgetN x).op ⋙ P)).obj
    (colimit.cocone (stages x ⋙ P))

def bigColim (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]
    (P : (Site k)ᵒᵖ ⥤ C) : IsColimit (bigCone x P) :=
  (Functor.Final.isColimitExtendCoconeEquiv (idx x) (G := (forgetN x).op ⋙ P) _).symm
    (colimit.isColimit (stages x ⋙ P))

abbrev leg (P : (Site k)ᵒᵖ ⥤ C) (A : Neighborhood x) :
    P.obj (op A.base) ⟶ (germ x C).obj P := (bigCone x P).ι.app (op A)

lemma leg_map {P Q : (Site k)ᵒᵖ ⥤ C} (f : P ⟶ Q) (A : Neighborhood x) :
    leg P A ≫ (germ x C).map f = f.app (op A.base) ≫ leg Q A := by
  let a := Functor.Final.homToLift (idx x) (op A)
  unfold leg bigCone
  rw [Functor.Final.extendCocone_obj_ι_app' _ a,Functor.Final.extendCocone_obj_ι_app' _ a]
  rw [Category.assoc]
  change P.map ((forgetN x).op.map a) ≫ colimit.ι (stages x ⋙ P) _ ≫ colimMap (Functor.whiskerLeft (stages x) f) = _
  rw [ι_colimMap]
  exact f.naturality_assoc ((forgetN x).op.map a) (colimit.ι (stages x ⋙ Q) (Functor.Final.lift (idx x) (op A)))

abbrev H (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)] :=
  yoneda ⋙ germ x (Type u)
variable {Y Z : Site k}
def rep (A : Neighborhood x) (f : A.base ⟶ Y) : (H x).obj Y := leg (yoneda.obj Y) A f

lemma post (A : Neighborhood x) (f : A.base ⟶ Y) (p : Y ⟶ Z) :
    (H x).map p (rep A f) = rep A (f ≫ p) :=
  ConcreteCategory.congr_hom (leg_map (yoneda.map p) A) f

lemma reps (y : (H x).obj Y) : ∃ (A : Neighborhood x) (f : A.base ⟶ Y), rep A f = y := by
  obtain ⟨A,f,h⟩ := Types.jointly_surjective_of_isColimit (bigColim x (yoneda.obj Y)) y
  exact ⟨A.unop,f,h⟩

lemma restrictLeg (P : (Site k)ᵒᵖ ⥤ C) {A B : Neighborhood x} (r : B ⟶ A) :
    P.map r.hom.op ≫ leg P B = leg P A := (bigCone x P).w r.op

private lemma yoneda_apply {D : Type u} {S T : Site k} (g : T ⟶ S) (l : (yoneda.obj Y).obj (op T) ⟶ D)
    (m : (yoneda.obj Y).obj (op S) ⟶ D) (e : (yoneda.obj Y).map g.op ≫ l = m) (f : S ⟶ Y) :
    l (g ≫ f) = m f := ConcreteCategory.congr_hom e f

lemma restrictRep {A B : Neighborhood x} (r : B ⟶ A) (f : A.base ⟶ Y) :
    rep B (r.hom ≫ f) = rep A f :=
  yoneda_apply r.hom (leg (yoneda.obj Y) B) (leg (yoneda.obj Y) A) (restrictLeg _ r) f

lemma common {A B : Neighborhood x} {f : A.base ⟶ Y} {g : B.base ⟶ Y}
    (h : rep A f = rep B g) :
    ∃ (D : Neighborhood x) (r : D ⟶ A) (s : D ⟶ B), r.hom ≫ f = s.hom ≫ g := by
  have : IsCofiltered (Neighborhood x) := (filtered x).2
  obtain ⟨D,r,s,e⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (bigColim x (yoneda.obj Y))
    (i := op A) (j := op B) (xi := f) (xj := g)).mp h
  exact ⟨D.unop,r.unop,s.unop,e⟩

lemma monoH (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)] (j : Y ⟶ Z)
    [Mono (arrow j)] : Mono ((H x).map j) := by
  rw [mono_iff_injective]
  intro a b h
  obtain ⟨A,f,rfl⟩ := reps a
  obtain ⟨B,g,rfl⟩ := reps b
  rw [post,post] at h
  obtain ⟨D,r,s,e⟩ := common h
  have eq : r.hom ≫ f = s.hom ≫ g := by
    apply arrow_ext
    apply (cancel_mono (arrow j)).mp
    rw [← compArrow,← compArrow, Category.assoc,Category.assoc,e]
  rw [← restrictRep r,← restrictRep s,eq]

lemma pullH (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]
    {U V W : Site k} (j : U ⟶ Z) (p : V ⟶ Z) (a : W ⟶ U) (b : W ⟶ V)
    [Mono (arrow j)] (h : IsPullback (arrow a) (arrow b) (arrow j) (arrow p)) :
    IsPullback ((H x).map a) ((H x).map b) ((H x).map j) ((H x).map p) := by
  have := h.mono_snd_of_mono
  have := monoH x b
  rw [Types.isPullback_iff]
  refine ⟨?_, fun _ _ e => (mono_iff_injective _).mp ‹Mono ((H x).map b)› e.2, ?_⟩
  · rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg _ (arrow_ext (by rw [compArrow,compArrow,h.w]))
  intro u v e
  obtain ⟨A,f,rfl⟩ := reps u
  obtain ⟨B,g,rfl⟩ := reps v
  rw [post,post] at e
  obtain ⟨D,r,s,eq⟩ := common e
  have he : arrow (r.hom ≫ f) ≫ arrow j = arrow (s.hom ≫ g) ≫ arrow p := by
    rw [← compArrow,← compArrow,Category.assoc,Category.assoc,eq]
  obtain ⟨l,hl⟩ := realize (X := D.base) (Y := W) (h.lift _ _ he) (by
    rw [← Over.w ((forgetSite k).map a), ← Category.assoc]
    change (_ ≫ arrow a) ≫ _ = _
    rw [h.lift_fst]
    exact Over.w ((forgetSite k).map (r.hom ≫ f)))
  refine ⟨rep D l, ?_, ?_⟩
  · rw [post,← restrictRep r]
    exact congrArg (rep D) (arrow_ext (by rw [compArrow,hl,h.lift_fst]))
  · rw [post,← restrictRep s]
    exact congrArg (rep D) (arrow_ext (by rw [compArrow,hl,h.lift_snd]))

lemma inRange (A : Neighborhood x) (f : A.base ⟶ Z) (p : Y ⟶ Z) (hp : Etale (arrow p))
    (m : Spec ((obj X).left.residueField x) ⟶ (obj Y).left)
    (hm : m ≫ arrow p = A.mark ≫ arrow f) :
    rep A f ∈ Set.range ((H x).map p) := by
  obtain ⟨B,r,i,e,_⟩ := liftEtale A p hp f m hm
  exact ⟨rep B i,by rw [post,e,restrictRep]⟩

lemma overOpen (A : Neighborhood x) (f : A.base ⟶ Z) (j : Y ⟶ Z) [IsOpenImmersion (arrow j)]
    {z : Spec ((obj X).left.residueField x)} (hz : (A.mark ≫ arrow f) z ∈ Set.range (arrow j)) :
    rep A f ∈ Set.range ((H x).map j) := by
  have hs : Set.range (A.mark ≫ arrow f) ⊆ Set.range (arrow j) := by
    rintro _ ⟨w,rfl⟩
    rwa [Subsingleton.elim w z]
  exact inRange A f j inferInstance _ (IsOpenImmersion.lift_fac _ _ hs)

lemma uniqueMarked {S V : Scheme.{u}} (p : V ⟶ S) {T : Scheme.{u}} (t : T ⟶ S)
    [IsIso (pullback.snd p t)] {f g : T ⟶ V} (a : f ≫ p = t) (b : g ≫ p = t) : f = g := by
  let l := pullback.lift f (𝟙 T) (a.trans (Category.id_comp _).symm)
  let r := pullback.lift g (𝟙 T) (b.trans (Category.id_comp _).symm)
  have e : l = r := by apply (cancel_mono (pullback.snd p t)).mp; simp [l,r]
  simpa [l,r] using congrArg (· ≫ pullback.fst p t) e

theorem generators : Expected.generators.{u} := by
  intro k _ X x _
  change (∀ E : Site k, IsEmpty (obj E).left → IsEmpty ((H x).obj E)) ∧ _
  constructor
  · intro E h
    constructor
    intro y
    obtain ⟨A,f,_⟩ := reps y
    exact h.false ((A.mark ≫ arrow f) default)
  intro Z U V W j p a b he hs
  have := he.1
  have := hs.mono_snd_of_mono
  have := monoH x j
  have pb := pullH x j p a b hs
  refine ⟨monoH x b, Types.isPushout_of_isPullback_of_mono' pb ?_ ?_⟩
  · apply Set.eq_univ_of_forall
    intro y
    obtain ⟨A,f,rfl⟩ := reps y
    let t := A.mark ≫ arrow f
    by_cases hz : ∃ z, t z ∈ Set.range (arrow j)
    · obtain ⟨z,hz⟩ := hz
      exact Or.inl (overOpen A f j (z := z) hz)
    have := he.2.2 _ t (not_exists.mp hz)
    exact Or.inr (inRange A f p he.2.1 (inv (pullback.snd (arrow p) t) ≫ pullback.fst _ _)
      (by rw [Category.assoc,pullback.condition,IsIso.inv_hom_id_assoc]))
  intro y z hy _ e
  obtain ⟨A,f,rfl⟩ := reps y
  obtain ⟨B,g,rfl⟩ := reps z
  rw [post,post] at e
  obtain ⟨D,r,s,h⟩ := common e
  rw [← restrictRep r] at hy ⊢
  rw [← restrictRep s]
  let l := r.hom ≫ f
  let q := s.hom ≫ g
  have w : l ≫ p = q ≫ p := by simp only [l,q,Category.assoc,h]
  let t := D.mark ≫ arrow (l ≫ p)
  have ht : ∀ z, t z ∉ Set.range (arrow j) := by
    intro z hz
    obtain ⟨u,hu⟩ := overOpen D (l ≫ p) j (z := z) hz
    obtain ⟨v,_,hv⟩ := Types.exists_of_isPullback pb u (rep D l) (hu.trans (post D l p).symm)
    exact hy ⟨v,hv⟩
  have := he.2.2 _ t ht
  have m : D.mark ≫ arrow l = D.mark ≫ arrow q :=
    uniqueMarked (arrow p) t (by rw [Category.assoc,← compArrow])
      (by rw [Category.assoc,← compArrow,← w])
  obtain ⟨L,i,hi⟩ := equalize D p he.2.1 l q w m
  exact (restrictRep i l).symm.trans ((congrArg (rep L) hi).trans (restrictRep i q))
end

open HomotopicalAlgebra MonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

section
variable [EssentiallySmall.{u} (Neighborhood x)] {P Q : Pre k}

lemma finiteLifting (f : P ⟶ Q) {L M : SSet.{u}} [L.Finite] [M.Finite] (i : L ⟶ M)
    (h : ∀ A, HasLiftingProperty i (f.app A)) :
    HasLiftingProperty i ((germ x SSet).map f) := by
  have : IsCofiltered (Neighborhood x) := (filtered x).2
  have := (isCardinalFiltered_aleph0_iff.{u} (Neighborhood x)ᵒᵖ).mpr inferInstance
  constructor
  intro l r sq
  have := Cardinal.fact_isRegular_aleph0.{u}
  obtain ⟨A,a,b,ha,hb,e⟩ := IsCardinalPresentable.exists_commSq_of_isColimit
    Cardinal.aleph0.{u} (Functor.whiskerLeft (forgetN x).op f) (bigColim x P) (bigColim x Q)
    ((germ x SSet).map f) (fun A => leg_map f A.unop)
    (show CommSq i l r ((germ x SSet).map f) from ⟨sq.w.symm⟩)
  have s : CommSq a i (f.app (op A.unop.base)) b := ⟨e.w.symm⟩
  have := h (op A.unop.base)
  exact ⟨⟨s.lift ≫ leg P A.unop, by rw [← Category.assoc,s.fac_left]; exact ha,
    by rw [Category.assoc,leg_map,← Category.assoc,s.fac_right]; exact hb⟩⟩

lemma germFib (f : P ⟶ Q) (h : ∀ A, Fibration (f.app A)) :
    Fibration ((germ x SSet).map f) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro L M i hi
  simp only [SSet.modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hi
  obtain ⟨n,⟨a⟩⟩ := hi
  exact finiteLifting f _ (fun A => by have := h A; infer_instance)

lemma germTrivial (f : P ⟶ Q) (h : ∀ A, Mot.Kan.Trivial (f.app A)) :
    Mot.Kan.Trivial ((germ x SSet).map f) :=
  (MotKan.boundary _).mp fun n => finiteLifting f _ fun A => (MotKan.boundary _).mpr (h A) n

lemma germFinite (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)] :
    PreservesFiniteLimits (germ x SSet) := by
  have : IsCofiltered (Neighborhood x) := (filtered x).2
  have : IsCofiltered (SmallModel.{u} (Neighborhood x)) :=
    IsCofiltered.of_equivalence (equivSmallModel _)
  let J := (SmallModel.{u} (Neighborhood x))ᵒᵖ
  have : PreservesFiniteLimits (colim : (J ⥤ SSet.{u}) ⥤ _) := by
    constructor
    intro K _ _
    apply preservesLimitsOfShape_of_evaluation
    intro k
    apply preservesLimitsOfShape_of_natIso (preservesColimitNatIso ((evaluation _ _).obj k)).symm
  unfold germ
  infer_instance

lemma germColimits (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)] :
    PreservesColimitsOfSize.{u,u} (germ x SSet) := by
  unfold germ
  infer_instance

lemma tensors (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)] (K : SSet.{u}) :
    PreservesColimitsOfShape (SmallModel.{u} (Neighborhood x))ᵒᵖ (tensorRight K) := by
  infer_instance
end

section
open MotMappingCopowers MotFiltered.Strict MotMappingCore
open SSet CartesianMonoidalCategory
variable {A B C D U V : SSet.{u}}

lemma relExtension [B.KanComplex] {i : U ⟶ A} (hi : anodyneExtensions i)
    {a b : A ⟶ B} (w : i ≫ a = i ≫ b) : Rel a b := by
  obtain ⟨H,h,k,_⟩ := relUnique i hi a b w
  exact .rel _ _ ⟨H,h,k⟩

lemma compareWeak [A.KanComplex] [B.KanComplex] [C.KanComplex] [D.KanComplex]
    (f : U ⟶ V) (i : U ⟶ A) (j : V ⟶ B) (hi : anodyneExtensions i)
    (hj : anodyneExtensions j) (g : A ⟶ B) (w : i ≫ g = f ≫ j)
    (p : U ⟶ C) (q : V ⟶ D) (h : C ⟶ D) (e : p ≫ h = f ≫ q)
    (c : C ⟶ A) (d : D ⟶ B) (l : p ≫ c = i) (r : q ≫ d = j)
    (m : Rel (c ≫ g) (h ≫ d)) (wh : Mot.WeakEquivalence h) :
    Mot.WeakEquivalence g := by
  obtain ⟨a,ha⟩ := extendKan i hi p
  obtain ⟨b,hb⟩ := extendKan j hj q
  obtain ⟨s,hs,ht⟩ := inverse h wh
  have z : Rel (g ≫ b) (a ≫ h) := relExtension hi (by
    rw [← Category.assoc,w,Category.assoc,hb,← Category.assoc,ha,e])
  apply isoOfInverse g (b ≫ s ≫ c)
  · rw [← Category.assoc]
    refine .trans _ _ _ (MotMappingCopowers.post z (s ≫ c)) ?_
    have t := preRel a (MotMappingCopowers.post (.symm _ _ (.rel _ _ ht)) c)
    rw [Category.id_comp,Category.assoc,← Category.assoc a h] at t
    exact .trans _ _ _ t (relExtension hi (by rw [← Category.assoc,ha,l,Category.comp_id]))
  · simp only [Category.assoc]
    refine .trans _ _ _ (preRel b (preRel s m)) ?_
    have t := preRel b (MotMappingCopowers.post (.symm _ _ (.rel _ _ hs)) d)
    rw [Category.id_comp,Category.assoc] at t
    exact .trans _ _ _ t (relExtension hj (by rw [← Category.assoc,hb,r,Category.comp_id]))

lemma replaceWeak (f : U ⟶ V) (i : U ⟶ A) (j : V ⟶ B)
    [A.KanComplex] [B.KanComplex] (hi : anodyneExtensions i)
    (hj : anodyneExtensions j) (g : A ⟶ B) (w : i ≫ g = f ≫ j)
    (hf : Mot.WeakEquivalence f) : Mot.WeakEquivalence g := by
  obtain ⟨C,D,p,q,h,hp,hq,e,s,t⟩ := hf
  have := C.property
  have := D.property
  obtain ⟨c,l⟩ := extendKan p hp i
  obtain ⟨d,r⟩ := extendKan q hq j
  exact compareWeak f i j hi hj g w p q h e c d l r
    (relExtension hp (by rw [← Category.assoc,l,w,← Category.assoc p h,e,Category.assoc,r]))
    ((MotKan.weakIso h).mpr ⟨s,t⟩)

lemma weakBoundary [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (hf : Mot.WeakEquivalence f) :
    Mot.Kan.WeakTest f := by
  intro n a b e
  apply (MotKan.homotopyTest f).mpr hf n a b (fst _ _ ≫ a ≫ f)
  · rw [ι₀_fst_assoc]
  · rw [ι₁_fst_assoc,e]

lemma germKan (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]
    (P : Pre k) (h : ∀ A, (P.obj A).KanComplex) : ((germ x SSet).obj P).KanComplex := by
  have : IsCofiltered (Neighborhood x) := (filtered x).2
  have : IsCofiltered (SmallModel.{u} (Neighborhood x)) :=
    IsCofiltered.of_equivalence (equivSmallModel _)
  exact MotFiltered.Strict.kan (colimit.isColimit (stages x ⋙ P)) (fun _ => h _)

lemma germKanWeak (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]
    {P Q : Pre k} (f : P ⟶ Q) (hp : ∀ A, (P.obj A).KanComplex)
    (hq : ∀ A, (Q.obj A).KanComplex) (hf : ∀ A, Mot.WeakEquivalence (f.app A)) :
    Mot.WeakEquivalence ((germ x SSet).map f) := by
  have := germKan x P hp
  have := germKan x Q hq
  apply MotMappingEnriched.weak_of_boundary
  intro n l r w
  have : IsCofiltered (Neighborhood x) := (filtered x).2
  have := (isCardinalFiltered_aleph0_iff.{u} (Neighborhood x)ᵒᵖ).mpr inferInstance
  have := Cardinal.fact_isRegular_aleph0.{u}
  obtain ⟨A,a,b,ha,hb,e⟩ := IsCardinalPresentable.exists_commSq_of_isColimit
    Cardinal.aleph0.{u} (Functor.whiskerLeft (forgetN x).op f) (bigColim x P) (bigColim x Q)
    ((germ x SSet).map f) (fun A => leg_map f A.unop)
    (show CommSq ∂Δ[n].ι l r ((germ x SSet).map f) from ⟨w.symm⟩)
  have := hp (op A.unop.base)
  have := hq (op A.unop.base)
  obtain ⟨d,K,u,v,t,z⟩ := weakBoundary _ (hf (op A.unop.base)) n a b e.w.symm
  change a ≫ leg P A.unop = l at ha
  refine ⟨d ≫ leg P A.unop,K ≫ leg Q A.unop,?_,?_,?_,?_⟩
  · rw [← Category.assoc,u,ha]
  · rw [← Category.assoc,v,Category.assoc,Category.assoc,leg_map]
  · rw [← Category.assoc,t]; exact hb
  · rw [← Category.assoc,z,Category.assoc,Category.assoc,← ha,Category.assoc,leg_map]
end

section
variable [EssentiallySmall.{u} (Neighborhood x)] {P Q : Pre k}

def back (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]
    (P : Pre k) (R : SSet.{u} ⥤ SSet.{u}) :
    (germ x SSet).obj (P ⋙ R) ⟶ R.obj ((germ x SSet).obj P) :=
  (bigColim x (P ⋙ R)).desc (R.mapCocone (bigCone x P))

lemma leg_back (P : Pre k) (R : SSet.{u} ⥤ SSet.{u}) (A : Neighborhood x) :
    leg (P ⋙ R) A ≫ back x P R = R.map (leg P A) :=
  (bigColim x (P ⋙ R)).fac (R.mapCocone (bigCone x P)) (op A)

lemma back_unit (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]
    (P : Pre k) {R : SSet.{u} ⥤ SSet.{u}} (η : 𝟭 _ ⟶ R) :
    (germ x SSet).map (Functor.whiskerLeft P η) ≫ back x P R =
      η.app ((germ x SSet).obj P) := by
  apply (bigColim x P).hom_ext
  intro A
  change leg P A.unop ≫ _ = leg P A.unop ≫ _
  rw [← Category.assoc,leg_map,Category.assoc,leg_back]
  exact (η.naturality (leg P A.unop)).symm

lemma back_nat (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]
    (f : P ⟶ Q) (R : SSet.{u} ⥤ SSet.{u}) :
    back x P R ≫ R.map ((germ x SSet).map f) =
      (germ x SSet).map (Functor.whiskerRight f R) ≫ back x Q R := by
  apply (bigColim x (P ⋙ R)).hom_ext
  intro A
  change leg (P ⋙ R) A.unop ≫ _ = leg (P ⋙ R) A.unop ≫ _
  rw [← Category.assoc,leg_back,← R.map_comp,leg_map,R.map_comp,
    ← Category.assoc (leg _ _),leg_map,Category.assoc,leg_back]
  rfl

lemma germWeak (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]
    (f : P ⟶ Q) (hf : ∀ A, Mot.WeakEquivalence (f.app A)) :
    Mot.WeakEquivalence ((germ x SSet).map f) := by
  obtain ⟨R,η,hR⟩ := MotKan.replacement.{u}
  let G := germ x SSet
  have kr (Y) := (hR Y).2.1
  have ar (Y) := (hR Y).1
  have kp : ∀ A, ((P ⋙ R).obj A).KanComplex := fun _ => kr _
  have kq : ∀ A, ((Q ⋙ R).obj A).KanComplex := fun _ => kr _
  have := germKan x _ kp
  have := germKan x _ kq
  have hw := germKanWeak x (Functor.whiskerRight f R) kp kq
    (fun A => replaceWeak (f.app A) _ _ (ar _) (ar _) _ (η.naturality (f.app A)).symm (hf A))
  have eq : G.map (Functor.whiskerLeft P η) ≫ G.map (Functor.whiskerRight f R) =
      G.map f ≫ G.map (Functor.whiskerLeft Q η) := by
    rw [← G.map_comp,← G.map_comp]
    apply congrArg G.map
    apply NatTrans.ext
    funext A
    exact (η.naturality (f.app A)).symm
  have t := compareWeak (G.map f) _ _ (ar _) (ar _) (R.map (G.map f))
    (η.naturality _).symm _ _ _ eq (back x P R) (back x Q R)
    (back_unit x P η) (back_unit x Q η) (by rw [back_nat]; exact .refl _) hw
  exact ⟨⟨_,kr (G.obj P)⟩,⟨_,kr (G.obj Q)⟩,η.app _,η.app _,R.map (G.map f),
    ar _,ar _,(η.naturality _).symm,(MotKan.weakIso _).mp t⟩
end

theorem exactness : Expected.exactness.{u} := by
  intro k _ X x _
  exact ⟨germColimits x,germFinite x,tensors x,fun f => ⟨germFib f,germWeak x f⟩⟩

open Mot hiding arrow
open MotFiltered.Strict
abbrev Test := SSet.{u} ⥤ Type u

def Finitary (F : Test.{u}) : Prop :=
  ∀ {I : Type u} [SmallCategory I] [IsFiltered I] {D : I ⥤ SSet.{u}} {c : Cocone D},
    Limits.IsColimit c → Nonempty (Limits.IsColimit (F.mapCocone c))

def total (n : ℕ) : Test.{u} where
  obj A := Σ s : Vertex A, homotopyGroup n s
  map f := ↾fun a => ⟨f.app _ a.1,onGroup f n a.1 a.2⟩
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro a
    refine Sigma.ext ?_ ?_
    · rfl
    exact heq_of_eq (congrFun (MotKan.groupId n a.1) a.2)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    refine Sigma.ext ?_ ?_
    · rfl
    exact heq_of_eq (congrFun (MotKan.groupComp f g n a.1) a.2)

abbrev verts : Test.{u} := SSet.evaluation.obj (op ⦋0⦌)
def basepoint (n : ℕ) : total.{u} n ⟶ verts where
  app _ := ↾fun a => a.1
  naturality _ _ _ := rfl

abbrev oneTest : Test.{u} := (Functor.const _).obj PUnit
def componentBase : SSet.π₀Functor.{u} ⟶ oneTest where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

lemma finiteOne : Finitary oneTest.{u} := by
  intro I _ _ D c hc
  exact ⟨Types.FilteredColimit.isColimitOf' _ _ (fun _ => ⟨Classical.choice (IsFiltered.nonempty (C := I)), PUnit.unit,rfl⟩)
    (fun i _ _ _ => ⟨i,𝟙 i,rfl⟩)⟩

lemma finiteComponents : Finitary SSet.π₀Functor.{u} := by
  intro I _ _ D c hc
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ (fun a => ?_) (fun i x y e => ?_)⟩
  · obtain ⟨i,x,h⟩ := components hc a
    exact ⟨i,x,h.symm⟩
  · exact componentEquality hc x y e

lemma finiteVerts : Finitary verts.{u} := by
  intro I _ _ D c hc
  exact ⟨isColimitOfPreserves ((evaluation _ _).obj (op ⦋0⦌)) hc⟩

lemma finiteTotal (n : ℕ) : Finitary (total.{u} n) := by
  intro I _ _ D c hc
  have hv := (finiteVerts hc).some
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ ?_ ?_⟩
  · rintro ⟨s,t⟩
    obtain ⟨i,x,rfl⟩ := Types.jointly_surjective_of_isColimit hv s
    induction t using Quot.inductionOn with
    | _ a =>
      obtain ⟨j,f,b,h⟩ := sphere hc (i := i) x a
      have w := ConcreteCategory.congr_hom (NatTrans.congr_app (c.w f) _) x
      refine ⟨j,⟨_,Quot.mk _ b⟩,Sigma.ext w.symm ?_⟩
      have aux {A : SSet.{u}} {x y : Vertex A} (e : x = y)
          {a : sphereRep n x} {b : sphereRep n y} (h : b.val = a.val) :
          HEq (Quot.mk relHomotopic a) (Quot.mk relHomotopic b) := by
        subst y
        rw [show b = a from Subtype.ext h]
      exact aux w.symm (a := a) (b := onRep (c.ι.app j) b) h
  · rintro i ⟨x,a⟩ ⟨y,b⟩ e
    have w : (c.ι.app i).app _ x = (c.ι.app i).app _ y := congrArg Sigma.fst e
    obtain ⟨j,f,h⟩ := (Types.FilteredColimit.isColimit_eq_iff' hv (i := i) x y).mp w
    let F := total.{u} n
    have aux (z t : F.obj (D.obj j)) (hz : z.1 = t.1)
        (he : F.map (c.ι.app j) z = F.map (c.ι.app j) t) :
        ∃ (k : I) (g : j ⟶ k), F.map (D.map g) z = F.map (D.map g) t := by
      obtain ⟨z,a⟩ := z
      obtain ⟨t,b⟩ := t
      change z = t at hz
      subst t
      have h' : onGroup (c.ι.app j) n z a = onGroup (c.ι.app j) n z b :=
        eq_of_heq (Sigma.mk.inj he).2
      obtain ⟨k,g,eg⟩ := groupEquality hc (i := j) a b h'
      exact ⟨k,g,Sigma.ext rfl (heq_of_eq eg)⟩
    obtain ⟨k,g,eg⟩ := aux (F.map (D.map f) ⟨x,a⟩) (F.map (D.map f) ⟨y,b⟩) h (by
      rw [← Functor.map_comp_apply,← Functor.map_comp_apply,c.w]; exact e)
    refine ⟨k,f ≫ g,?_⟩
    change F.map (D.map (f ≫ g)) _ = F.map (D.map (f ≫ g)) _
    rw [D.map_comp,Functor.map_comp_apply,Functor.map_comp_apply]
    exact eg

section
variable {F B : Test.{u}} {P Q : Pre k}
variable [EssentiallySmall.{u} (Neighborhood x)]

def testColim (hf : Finitary F) (P : Pre k) (x : (obj X).left)
    [EssentiallySmall.{u} (Neighborhood x)] :
    Limits.IsColimit (F.mapCocone (bigCone x P)) := by
  have : IsCofiltered (Neighborhood x) := (filtered x).2
  have : IsCofiltered (SmallModel.{u} (Neighborhood x)) :=
    IsCofiltered.of_equivalence (equivSmallModel _)
  refine (Functor.Final.isColimitWhiskerEquiv (idx x) _).toFun ?_
  exact (hf ((Functor.Final.isColimitWhiskerEquiv (idx x) _).symm (bigColim x P))).some

lemma represent (hf : Finitary F) (a : F.obj ((germ x SSet).obj P)) :
    ∃ (A : Neighborhood x) (s : F.obj (P.obj (op A.base))), F.map (leg P A) s = a := by
  obtain ⟨A,s,h⟩ := Types.jointly_surjective_of_isColimit (testColim hf P x) a
  exact ⟨A.unop,s,h⟩

lemma equalLater (hf : Finitary F) (A : Neighborhood x) {a b : F.obj (P.obj (op A.base))}
    (h : F.map (leg P A) a = F.map (leg P A) b) :
    ∃ (D : Neighborhood x) (r : D ⟶ A), F.map (P.map r.hom.op) a = F.map (P.map r.hom.op) b := by
  have : IsCofiltered (Neighborhood x) := (filtered x).2
  obtain ⟨D,r,e⟩ := (Types.FilteredColimit.isColimit_eq_iff' (testColim hf P x)
    (i := op A) a b).mp h
  exact ⟨D.unop,r.unop,e⟩

lemma restrictTest (F : Test.{u}) (P : Pre k) {A D : Neighborhood x} (r : D ⟶ A)
    (a : F.obj (P.obj (op A.base))) :
    F.map (leg P D) (F.map (P.map r.hom.op) a) = F.map (leg P A) a := by
  rw [← Functor.map_comp_apply,restrictLeg]

lemma pairRep (hf : Finitary F) (hb : Finitary B)
    (a : F.obj ((germ x SSet).obj P)) (b : B.obj ((germ x SSet).obj Q)) :
    ∃ (A : Neighborhood x) (s : F.obj (P.obj (op A.base))) (t : B.obj (Q.obj (op A.base))),
      F.map (leg P A) s = a ∧ B.map (leg Q A) t = b := by
  obtain ⟨A,s,rfl⟩ := represent hf a
  obtain ⟨D,t,rfl⟩ := represent hb b
  have := (filtered x).2
  obtain ⟨E,r,u,_⟩ := IsCofilteredOrEmpty.cone_objs A D
  exact ⟨E,_,_,restrictTest F P r s,restrictTest B Q u t⟩

omit [EssentiallySmall.{u} (Neighborhood x)] in
lemma refineLocal (A : Neighborhood x) (R : ∀ {Y : Site k}, (Y ⟶ A.base) → Prop)
    (h : Locally R) : ∃ (D : Neighborhood x) (r : D ⟶ A), R r.hom := by
  obtain ⟨⟨z,b⟩,hb⟩ := (Scheme.SpecToEquivOfField ((obj X).left.residueField x)
    (obj A.base).left).symm.surjective A.mark
  obtain ⟨E,e⟩ := h z
  let D : Neighborhood x := ⟨E.base,E.p ≫ A.p,by
    have := E.et
    have := A.et
    rw [compArrow]
    infer_instance,Spec.map b ≫ E.mark,by
      rw [compArrow,Category.assoc,← Category.assoc E.mark,E.fac,← Category.assoc]
      change Spec.map b ≫ (obj A.base).left.fromSpecResidueField z = A.mark at hb
      rw [hb,A.fac]⟩
  exact ⟨D,⟨E.p,rfl,by change (Spec.map b ≫ E.mark) ≫ _ = _; rw [Category.assoc,E.fac]; exact hb⟩,e⟩

def CartesianTest (p : F ⟶ B) {U V : SSet.{u}} (g : U ⟶ V) : Prop :=
  (∀ a b, p.app U a = p.app U b → F.map g a = F.map g b → a = b) ∧
  ∀ s b, B.map g s = p.app V b → ∃ a, p.app U a = s ∧ F.map g a = b

def LocalTest (p : F ⟶ B) (f : P ⟶ Q) (X : Site k) : Prop :=
  (∀ a b, p.app _ a = p.app _ b → F.map (f.app (op X)) a = F.map (f.app (op X)) b →
    Locally (X := X) fun r => F.map (P.map r.op) a = F.map (P.map r.op) b) ∧
  ∀ s b, B.map (f.app (op X)) s = p.app _ b →
    Locally (X := X) fun {Y} r => ∃ a,
      p.app _ a = B.map (P.map r.op) s ∧ F.map (f.app (op Y)) a = F.map (Q.map r.op) b

lemma testNat (F : Test.{u}) (f : P ⟶ Q) (A : Neighborhood x) (a : F.obj (P.obj (op A.base))) :
    F.map ((germ x SSet).map f) (F.map (leg P A) a) =
      F.map (leg Q A) (F.map (f.app (op A.base)) a) := by
  rw [← Functor.map_comp_apply,leg_map,Functor.map_comp_apply]

lemma testRestrict (F : Test.{u}) (f : P ⟶ Q) {Y Z : Site k} (r : Z ⟶ Y)
    (a : F.obj (P.obj (op Y))) :
    F.map (f.app (op Z)) (F.map (P.map r.op) a) =
      F.map (Q.map r.op) (F.map (f.app (op Y)) a) := by
  rw [← Functor.map_comp_apply,f.naturality,Functor.map_comp_apply]

lemma testForward (hf : Finitary F) (hb : Finitary B) (p : F ⟶ B) (f : P ⟶ Q)
    (hl : ∀ Y, LocalTest p f Y) : CartesianTest p ((germ x SSet).map f) := by
  constructor
  · intro a b e w
    obtain ⟨A,s,t,rfl,rfl⟩ := pairRep hf hf a b
    rw [p.naturality_apply,p.naturality_apply] at e
    rw [testNat,testNat] at w
    obtain ⟨D,r,er⟩ := equalLater hb A e
    obtain ⟨E,u,eu⟩ := equalLater hf D (a := F.map (Q.map r.hom.op) (F.map (f.app (op A.base)) s))
      (b := F.map (Q.map r.hom.op) (F.map (f.app (op A.base)) t)) (by rw [restrictTest,restrictTest]; exact w)
    have ep : p.app _ (F.map (P.map u.hom.op) (F.map (P.map r.hom.op) s)) =
        p.app _ (F.map (P.map u.hom.op) (F.map (P.map r.hom.op) t)) := by
      rw [p.naturality_apply,p.naturality_apply,p.naturality_apply,p.naturality_apply,er]
    obtain ⟨L,v,hv⟩ := refineLocal E _ ((hl E.base).1 _ _ ep (by
      rw [testRestrict,testRestrict,testRestrict,testRestrict]; exact eu))
    exact (show _ from by
      have h := congrArg (F.map (leg P L)) hv
      simp only [restrictTest] at h
      exact h)
  · intro s b w
    obtain ⟨A,t,d,rfl,rfl⟩ := pairRep hb hf s b
    rw [testNat,p.naturality_apply] at w
    obtain ⟨D,r,er⟩ := equalLater hb A w
    obtain ⟨E,u,a,e,h⟩ := refineLocal D _ ((hl D.base).2 (B.map (P.map r.hom.op) t)
      (F.map (Q.map r.hom.op) d) (by rw [testRestrict,p.naturality_apply]; exact er))
    refine ⟨F.map (leg P E) a,?_,?_⟩
    · rw [p.naturality_apply,e,restrictTest,restrictTest]
    · rw [testNat,h,restrictTest,restrictTest]

def toCenter (A : Neighborhood x) : A ⟶ center x :=
  ⟨A.p,Category.comp_id _,A.fac⟩

lemma legCenter (F : Test.{u}) (P : Pre k) (A : Neighborhood x) (a : F.obj (P.obj (op X))) :
    F.map (leg P (center x)) a = F.map (leg P A) (F.map (P.map A.p.op) a) :=
  (restrictTest F P (toCenter A) a).symm

omit [EssentiallySmall.{u} (Neighborhood x)] in
lemma resComp (F : Test.{u}) (P : Pre k) {A D : Neighborhood x} (r : D ⟶ A)
    (a : F.obj (P.obj (op X))) :
    F.map (P.map r.hom.op) (F.map (P.map A.p.op) a) = F.map (P.map D.p.op) a := by
  rw [← Functor.map_comp_apply,← P.map_comp,← op_comp,r.over]

end

lemma testBackward {F B : Test.{u}} {P Q : Pre k}
    [∀ (X : Site k) (x : (obj X).left), EssentiallySmall.{u} (Neighborhood x)]
    (hf : Finitary F) (hb : Finitary B) (p : F ⟶ B) (f : P ⟶ Q)
    (hl : ∀ x : (obj X).left, CartesianTest p ((germ x SSet).map f)) :
    LocalTest p f X := by
  constructor
  · intro a b e w x
    have he := (hl x).1 (F.map (leg P (center x)) a) (F.map (leg P (center x)) b)
      (by rw [p.naturality_apply,p.naturality_apply]; exact congrArg (B.map (leg P (center x))) e)
      (by rw [testNat,testNat]; exact congrArg (F.map (leg Q (center x))) w)
    obtain ⟨D,r,h⟩ := equalLater hf (center x) he
    have hr : r.hom = D.p := (Category.comp_id _).symm.trans r.over
    exact ⟨D,by rw [← hr]; exact h⟩
  intro s b e x
  obtain ⟨a,ha,ea⟩ := (hl x).2 (B.map (leg P (center x)) s) (F.map (leg Q (center x)) b)
    (by rw [testNat,p.naturality_apply]; exact congrArg (B.map (leg Q (center x))) e)
  obtain ⟨A,t,rfl⟩ := represent hf a
  rw [p.naturality_apply,legCenter B P A] at ha
  rw [testNat,legCenter F Q A] at ea
  obtain ⟨D,r,h⟩ := equalLater hb A ha
  obtain ⟨E,u,w⟩ := equalLater hf D (P := Q)
    (a := F.map (Q.map r.hom.op) (F.map (f.app (op A.base)) t))
    (b := F.map (Q.map r.hom.op) (F.map (Q.map A.p.op) b))
    (by rw [restrictTest,restrictTest]; exact ea)
  refine ⟨E,F.map (P.map u.hom.op) (F.map (P.map r.hom.op) t),?_,?_⟩
  · rw [p.naturality_apply,p.naturality_apply,h,resComp,resComp]
  · rw [testRestrict,testRestrict,w,resComp,resComp]

lemma componentsIff {A D : SSet.{u}} (g : A ⟶ D) :
    CartesianTest componentBase g ↔ Function.Bijective (SSet.mapπ₀ g) := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun _ _ e => h _ _ rfl e,fun b => by
      obtain ⟨a,_,e⟩ := k PUnit.unit b rfl
      exact ⟨a,e⟩⟩
  · rintro ⟨h,k⟩
    refine ⟨fun _ _ _ e => h e,fun _ b _ => ?_⟩
    obtain ⟨a,e⟩ := k b
    exact ⟨a,rfl,e⟩

lemma groupsIff {A D : SSet.{u}} (g : A ⟶ D) (n : ℕ) :
    CartesianTest (basepoint n) g ↔ ∀ s : Vertex A, Function.Bijective (onGroup g n s) := by
  constructor
  · rintro ⟨h,k⟩ s
    constructor
    · intro a b e
      have w := h ⟨s,a⟩ ⟨s,b⟩ rfl (Sigma.ext rfl (heq_of_eq e))
      exact eq_of_heq (Sigma.mk.inj w).2
    · intro b
      obtain ⟨⟨t,a⟩,et,e⟩ := k s ⟨_,b⟩ rfl
      change t = s at et
      subst t
      exact ⟨a,eq_of_heq (Sigma.mk.inj e).2⟩
  · intro h
    constructor
    · rintro ⟨s,a⟩ ⟨t,b⟩ e w
      change s = t at e
      subst t
      exact Sigma.ext rfl (heq_of_eq ((h s).1 (eq_of_heq (Sigma.mk.inj w).2)))
    · rintro s ⟨t,b⟩ e
      change g.app _ s = t at e
      subst t
      obtain ⟨a,w⟩ := (h s).2 b
      exact ⟨⟨s,a⟩,rfl,Sigma.ext rfl (heq_of_eq w)⟩

lemma localIff {P Q : Pre k} (f : P ⟶ Q) :
    LocalIso f ↔ ∀ X : Site k, LocalTest componentBase f X ∧
      ∀ n : ℕ, LocalTest (basepoint (n+1)) f X := by
  constructor
  · intro h X
    obtain ⟨i,j,g⟩ := h X
    constructor
    · refine ⟨fun a b _ e => i a b e, fun _ b _ x => ?_⟩
      obtain ⟨A,a,e⟩ := j b x
      exact ⟨A,a,rfl,e⟩
    intro n
    constructor
    · rintro ⟨s,a⟩ ⟨t,b⟩ e w x
      change s = t at e
      subst t
      obtain ⟨A,hA⟩ := (g n s).1 a b (eq_of_heq (Sigma.mk.inj w).2) x
      exact ⟨A,Sigma.ext rfl (heq_of_eq hA)⟩
    · rintro s ⟨t,b⟩ e x
      change (f.app (op X)).app _ s = t at e
      subst t
      obtain ⟨A,a,w⟩ := (g n s).2 b x
      have z := ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality A.p.op) _) s
      exact ⟨A,⟨_,a⟩,rfl,Sigma.ext z w⟩
  · intro h X
    obtain ⟨⟨i,j⟩,g⟩ := h X
    refine ⟨fun a b e => i a b rfl e,fun b x => ?_, fun n s => ⟨?_,?_⟩⟩
    · obtain ⟨A,a,_,e⟩ := j PUnit.unit b rfl x
      exact ⟨A,a,e⟩
    · intro a b e x
      obtain ⟨A,w⟩ := (g n).1 ⟨s,a⟩ ⟨s,b⟩ rfl (Sigma.ext rfl (heq_of_eq e)) x
      exact ⟨A,eq_of_heq (Sigma.mk.inj w).2⟩
    · intro b x
      obtain ⟨A,⟨t,a⟩,et,e⟩ := (g n).2 s ⟨_,b⟩ rfl x
      change t = (P.map A.p.op).app _ s at et
      subst t
      exact ⟨A,a,(Sigma.mk.inj e).2⟩

theorem detection : Expected.detection.{u} := by
  intro k _ _ P Q f hp hq
  have aux (X : Site k) (x : (obj X).left) :
      WeakEquivalence ((germ x SSet).map f) ↔
      CartesianTest componentBase ((germ x SSet).map f) ∧
        ∀ n : ℕ, CartesianTest (basepoint (n+1)) ((germ x SSet).map f) := by
    have := germKan x P hp
    have := germKan x Q hq
    simp only [MotKan.weakIso,MotKan.SphereIso,componentsIff,groupsIff]
  rw [localIff]
  constructor
  · intro h X x
    exact (aux X x).mpr ⟨testForward finiteComponents finiteOne _ f (fun Y => (h Y).1),
      fun n => testForward (finiteTotal _) finiteVerts _ f (fun Y => (h Y).2 n)⟩
  · intro h X
    exact ⟨testBackward finiteComponents finiteOne _ f (fun x => ((aux X x).mp (h X x)).1),
      fun n => testBackward (finiteTotal _) finiteVerts _ f
        (fun x => ((aux X x).mp (h X x)).2 n)⟩

section SheafComparison
variable {F B : Test.{u}} (p : F ⟶ B) {P Q : Pre k} (f : P ⟶ Q)

/-- Classes of the target based at images of sections of the source.
For the component test the base is terminal. -/
def relativeClasses : (Site k)ᵒᵖ ⥤ Type (u+1) where
  obj Y := ULift.{u+1} { z : B.obj (P.obj Y) × F.obj (Q.obj Y) //
    B.map (f.app Y) z.1 = p.app _ z.2 }
  map {Y Z} r := ↾fun z => ⟨⟨(B.map (P.map r) z.down.val.1, F.map (Q.map r) z.down.val.2), by
    dsimp
    rw [← Functor.map_comp_apply,f.naturality,Functor.map_comp_apply,z.down.property,
      p.naturality_apply]⟩⟩
  map_id Y := by
    apply ConcreteCategory.hom_ext
    intro z
    apply ULift.ext
    apply Subtype.ext
    simp
  map_comp r s := by
    apply ConcreteCategory.hom_ext
    intro z
    apply ULift.ext
    apply Subtype.ext
    simp

def classMap : (P ⋙ F) ⋙ uliftFunctor.{u+1} ⟶ relativeClasses p f where
  app Y := ↾fun a => ⟨⟨(p.app _ a.down, F.map (f.app Y) a.down),
    (p.naturality_apply (f.app Y) a.down).symm⟩⟩
  naturality Y Z r := by
    apply ConcreteCategory.hom_ext
    intro a
    apply ULift.ext
    apply Subtype.ext
    change (p.app _ (F.map (P.map r) a.down),F.map (f.app Z) (F.map (P.map r) a.down)) =
      (B.map (P.map r) (p.app _ a.down), F.map (Q.map r) (F.map (f.app Y) a.down))
    rw [p.naturality_apply,← Functor.map_comp_apply,f.naturality,Functor.map_comp_apply]

def nis (k : Type u) [Field k] := (MotSite.topology k).choose

lemma nis_mem (R : Sieve X) : R ∈ nis k X ↔ Locally (X := X) (fun r => R r) := by
  unfold nis
  rw [(MotSite.topology k).choose_spec]
  constructor
  · intro h x
    obtain ⟨Y,r,hr,he,m,e⟩ := h x
    exact ⟨⟨Y,r,he,m,e⟩,hr⟩
  · intro h x
    obtain ⟨A,e⟩ := h x
    exact ⟨A.base,A.p,e,A.et,A.mark,A.fac⟩

lemma sheafTest :
    IsIso ((presheafToSheaf (nis k) (Type (u+1))).map (classMap p f)) ↔
      ∀ X, LocalTest p f X := by
  rw [← GrothendieckTopology.W_iff,GrothendieckTopology.W_iff_isLocallyBijective]
  constructor
  · rintro ⟨i,j⟩ X
    constructor
    · intro a b e w x
      have eq : (classMap p f).app (op X) ⟨a⟩ = (classMap p f).app (op X) ⟨b⟩ :=
        ULift.ext (Subtype.ext (Prod.ext e w))
      obtain ⟨A,h⟩ := (nis_mem _).mp (i.equalizerSieve_mem _ _ eq) x
      exact ⟨A,congrArg ULift.down h⟩
    · intro s b e x
      obtain ⟨A,⟨a⟩,w⟩ := (nis_mem _).mp (j.imageSieve_mem (U := X) ⟨⟨(s,b),e⟩⟩) x
      have z := congrArg (fun v => v.down.val) w
      exact ⟨A,a,congrArg Prod.fst z,congrArg Prod.snd z⟩
  · intro h
    constructor
    · constructor
      rintro X ⟨a⟩ ⟨b⟩ e
      have z := congrArg (fun v => v.down.val) e
      apply (nis_mem _).mpr
      intro x
      obtain ⟨A,w⟩ := (h X.unop).1 a b (congrArg Prod.fst z) (congrArg Prod.snd z) x
      exact ⟨A,congrArg ULift.up w⟩
    · constructor
      rintro X ⟨⟨⟨s,b⟩,e⟩⟩
      apply (nis_mem _).mpr
      intro x
      obtain ⟨A,a,u,v⟩ := (h X).2 s b e x
      exact ⟨A,⟨a⟩,ULift.ext (Subtype.ext (Prod.ext u v))⟩

theorem associatedSheaves :
    LocalIso f ↔
      IsIso ((presheafToSheaf (nis k) (Type (u+1))).map (classMap componentBase f)) ∧
      ∀ n : ℕ, IsIso ((presheafToSheaf (nis k) (Type (u+1))).map (classMap (basepoint (n+1)) f)) := by
  simp only [sheafTest,localIff]
  exact ⟨fun h => ⟨fun Y => (h Y).1,fun n Y => (h Y).2 n⟩,
    fun h Y => ⟨h.1 Y,fun n => h.2 n Y⟩⟩
end SheafComparison

section Realization
abbrev Bisimp := SimplexCategoryᵒᵖ ⥤ SSet.{u}

/-- Realization of a simplicial space in the diagonal model. -/
def diagonalModel : Bisimp.{u} ⥤ SSet.{u} :=
  Functor.currying.functor ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

variable (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]

/-- The germ of an objectwise realization is the realization of the
degreewise germs. This applies in particular to simplicial replacements,
whose levels are coproducts preserved by germColimits. -/
def realizationIso (D : SimplexCategoryᵒᵖ ⥤ Pre k) :
    (germ x SSet).obj (D.flip ⋙ diagonalModel) ≅
      diagonalModel.obj (D ⋙ germ x SSet) := by
  let J := (SmallModel.{u} (Neighborhood x))ᵒᵖ
  let E : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u} :=
    D ⋙ (Functor.whiskeringLeft _ _ _).obj (stages x)
  have : PreservesColimitsOfShape J diagonalModel.{u} := by
    unfold diagonalModel
    infer_instance
  exact (preservesColimitIso diagonalModel E.flip).symm ≪≫
    diagonalModel.mapIso (colimitFlipIsoCompColim E)

abbrev discreteModel : Type u ⥤ SSet.{u} := Functor.const _

def discreteIso (D : (Site k)ᵒᵖ ⥤ Type u) :
    (germ x SSet).obj (D ⋙ discreteModel) ≅
      discreteModel.obj ((germ x (Type u)).obj D) :=
  (preservesColimitIso discreteModel (stages x ⋙ D)).symm

def tensorIso (P : Pre k) (K : SSet.{u}) :
    (germ x SSet).obj (P ⋙ tensorRight K) ≅ (germ x SSet).obj P ⊗ K := by
  have := tensors x K
  exact (preservesColimitIso (tensorRight K) (stages x ⋙ P)).symm
end Realization

section Bar
universe v w
variable {I : Type u} [SmallCategory I] {C : Type v} [Category.{w} C] [HasCoproducts.{u} C]
    (D : I ⥤ C)

abbrev strings (m : SimplexCategoryᵒᵖ) (s : (nerve I).obj m) := D.obj (s.obj 0)

def initialArrow {m n : SimplexCategoryᵒᵖ} (r : m ⟶ n) (s : (nerve I).obj m) :
    s.obj 0 ⟶ ((nerve I).map r s).obj 0 :=
  s.map (homOfLE (Fin.zero_le (r.unop.toOrderHom 0)))

def barMap {m n : SimplexCategoryᵒᵖ} (r : m ⟶ n) :
    ∐ (strings D m) ⟶ ∐ (strings D n) :=
  Sigma.desc fun s => D.map (initialArrow r s) ≫ Sigma.ι (strings D n) ((nerve I).map r s)

@[reassoc]
lemma bar_ι {m n : SimplexCategoryᵒᵖ} (r : m ⟶ n) (s : (nerve I).obj m) :
    Sigma.ι _ s ≫ barMap D r = D.map (initialArrow r s) ≫
      Sigma.ι (strings D n) ((nerve I).map r s) :=
  by unfold barMap; rw [Sigma.ι_comp_desc]

def simplicialReplacement : SimplexCategoryᵒᵖ ⥤ C where
  obj m := ∐ (strings D m)
  map r := barMap D r
  map_id m := by
    apply Sigma.hom_ext
    intro s
    rw [bar_ι,Category.comp_id]
    have e : initialArrow (𝟙 m) s = 𝟙 (s.obj 0) := s.map_id 0
    rw [e,D.map_id,Category.id_comp]
    rfl
  map_comp {m n l} r t := by
    apply Sigma.hom_ext
    intro s
    rw [bar_ι,bar_ι_assoc,bar_ι,← Category.assoc,← D.map_comp]
    have e : initialArrow r s ≫ initialArrow t ((nerve I).map r s) = initialArrow (r ≫ t) s := by
      let φ : Fin (n.unop.len+1) ⥤ Fin (m.unop.len+1) := (SimplexCategory.toCat.map r.unop).toFunctor
      let ψ : Fin (l.unop.len+1) ⥤ Fin (n.unop.len+1) := (SimplexCategory.toCat.map t.unop).toFunctor
      exact (s.map_comp (homOfLE (Fin.zero_le (φ.obj 0)))
        (φ.map (homOfLE (Fin.zero_le (ψ.obj 0))))).symm
    rw [e]
    rfl
end Bar

local instance preCoproducts : HasCoproducts.{u} (Pre k) := by
  intro J
  apply functorCategoryHasColimitsOfShape

def barIso (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]
    {I : Type u} [SmallCategory I] (D : I ⥤ Pre k) :
    simplicialReplacement (D ⋙ germ x SSet) ≅ simplicialReplacement D ⋙ germ x SSet := by
  let G := germ x SSet
  have := germColimits x
  refine NatIso.ofComponents (fun m => (PreservesCoproduct.iso G (strings D m)).symm) ?_
  intro m n r
  change barMap (D ⋙ G) r ≫ sigmaComparison G (strings D n) =
    sigmaComparison G (strings D m) ≫ G.map (barMap D r)
  apply Sigma.hom_ext
  intro s
  have aux (l : SimplexCategoryᵒᵖ) (a : (nerve I).obj l) :
      Sigma.ι (strings (D ⋙ G) l) a ≫ sigmaComparison G (strings D l) =
        G.map (Sigma.ι (strings D l) a) := ι_comp_sigmaComparison G (strings D l) a
  rw [bar_ι_assoc,aux,← Category.assoc (Sigma.ι _ s),aux,← G.map_comp,bar_ι,G.map_comp]
  rfl

/-- Bousfield–Kan homotopy colimits of arbitrary small diagrams. -/
def homotopyColimitIso (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]
    {I : Type u} [SmallCategory I] (D : I ⥤ Pre k) :
    (germ x SSet).obj ((simplicialReplacement D).flip ⋙ diagonalModel) ≅
      diagonalModel.obj (simplicialReplacement (D ⋙ germ x SSet)) :=
  realizationIso x (simplicialReplacement D) ≪≫ diagonalModel.mapIso (barIso x D).symm

section
variable (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]

abbrev represented : Site k ⥤ Pre k :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj discreteModel

def representedIso :
    H x ⋙ discreteModel ≅ represented ⋙ germ x SSet :=
  NatIso.ofComponents (fun Y => (discreteIso x (yoneda.obj Y)).symm) (by
    intro Y Z f
    exact (preservesColimitNatIso (J := (SmallModel.{u} (Neighborhood x))ᵒᵖ)
      discreteModel).hom.naturality (Functor.whiskerLeft (stages x) (yoneda.map f)))

lemma representedSquare {Z U V W : Site k} (j : U ⟶ Z) (p : V ⟶ Z)
    (a : W ⟶ U) (b : W ⟶ V) (he : Elementary (arrow j) (arrow p))
    (hs : IsPullback (arrow a) (arrow b) (arrow j) (arrow p)) :
    let G := represented ⋙ germ x SSet
    IsPushout (G.map a) (G.map b) (G.map j) (G.map p) := by
  let e := representedIso x
  have h := discreteModel.map_isPushout (((generators x).2 j p a b he hs).2)
  exact h.of_iso (e.app W) (e.app U) (e.app V) (e.app Z)
    (e.hom.naturality a) (e.hom.naturality b) (e.hom.naturality j) (e.hom.naturality p)

lemma representedEmpty (E : Site k) (h : IsEmpty (obj E).left) :
    ∀ m, IsEmpty (((represented ⋙ germ x SSet).obj E).obj m) := by
  intro m
  have : IsEmpty ((H x).obj E) := (generators x).1 E h
  exact ⟨fun z => this.false (((representedIso x).inv.app E).app m z)⟩
end
end GeoVolumeTwo.MotGerms
