import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotAffineBundle
import Mathlib.AlgebraicGeometry.Noetherian
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotAffineBundle
open MotSite Mot.Motivic
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] (M : Model k)
open SSet.HomotopyCategory

def realization : Site k ⥤ (H M).HomotopyCategory where
  obj X := mk ((M.j ≫ localization M).app _ (nerveEquiv.symm X))
  map p := homMk ((nerve.edgeMk p).map (M.j ≫ localization M))
  map_id X := by rw [nerve.edgeMk_id, SSet.Edge.map_id, homMk_id]
  map_comp p q := by
    exact (homMk_comp_homMk (((nerve.nonempty_compStruct_iff p q _).2 rfl).some.map _)).symm

theorem isoMap {E X : Site k} (p : E ⟶ X) [IsIso (MotSite.arrow p)] :
    IsIso ((realization M).map p) := by
  have : IsIso ((Over.forget _).map ((forgetSite k).map p)) := inferInstanceAs (IsIso (MotSite.arrow p))
  have : IsIso ((forgetSite k).map p) :=
    isIso_of_reflects_iso _ (Over.forget _)
  have := isIso_of_reflects_iso p (forgetSite k)
  infer_instance

theorem emptyBase {E X : Site k} (p : E ⟶ X) [IsEmpty (obj X).left] :
    IsIso ((realization M).map p) := isoMap M p

theorem isoOfEdge {C : SSet.{u+1}} {x y : Mot.Vertex C} {e : SSet.Edge x y}
    (h : IsIso (homMk (SSet.Edge.mk' e.edge))) : IsIso (homMk e) := by
  rcases e with ⟨a,rfl,rfl⟩
  exact h

theorem lineMap {E X : Site k} (p : E ⟶ X)
    (i : (obj E).left ≅ 𝔸(PUnit.{u+1}; (obj X).left))
    (hi : i.hom ≫ (𝔸(PUnit.{u+1}; (obj X).left) ↘ (obj X).left) = MotSite.arrow p) :
    IsIso ((realization M).map p) := by
  have h : Line (k := k) (nerve.edgeMk p).edge := ⟨E,X,p,rfl,i,hi⟩
  apply isoOfEdge
  exact M.line.inverts _ ⟨_, h, rfl⟩

variable {E X U V : Scheme.{u}}

def TrivialOver (p : E ⟶ X) (j : U ⟶ X) : Prop :=
  ∃ (n : ℕ) (a : 𝔸(ULift.{u} (Fin n); U) ⟶ E),
    IsPullback a (𝔸(ULift.{u} (Fin n); U) ↘ U) p j

theorem TrivialOver.restrict {p : E ⟶ X} {j : U ⟶ X} (h : TrivialOver p j)
    (l : V ⟶ X) [IsOpenImmersion j] (hl : Set.range l ⊆ Set.range j) :
    TrivialOver p l := by
  obtain ⟨n,a,ha⟩ := h
  have t := (AffineSpace.isPullback_map (n := ULift.{u} (Fin n))
    (IsOpenImmersion.lift j l hl)).paste_horiz ha
  rw [IsOpenImmersion.lift_fac] at t
  exact ⟨n,_,t⟩

theorem localTrivial {p : E ⟶ X} (h : Bundle p) (x : X) :
    ∃ W : X.Opens, x ∈ W ∧ TrivialOver p W.ι := by
  obtain ⟨U,j,hj,hx,n,i,hi⟩ := h x
  have sq : IsPullback i.inv (𝔸(ULift.{u} (Fin n); U) ↘ U)
      (pullback.snd p j) (𝟙 U) :=
    .of_horiz_isIso ⟨by rw [← hi, Iso.inv_hom_id_assoc, Category.comp_id]⟩
  have t := sq.paste_horiz (IsPullback.of_hasPullback p j)
  rw [Category.id_comp] at t
  have ht : TrivialOver p j := ⟨n,_,t⟩
  exact ⟨j.opensRange,hx,ht.restrict _ (by rw [Scheme.Opens.range_ι]; exact Set.Subset.rfl)⟩

/-- Choose a finite subcover. When adding a chart, the overlap with the previous
union is itself trivial since it lies inside that chart. -/
theorem finiteDescent {p : E ⟶ X} [CompactSpace X] (h : Bundle p)
    (P : X.Opens → Prop) (empty : P ⊥)
    (chart : ∀ W : X.Opens, TrivialOver p W.ι → P W)
    (glue : ∀ W Z, P W → P Z → P (W ⊓ Z) → P (W ⊔ Z)) : P ⊤ := by
  classical
  choose W hx ht using localTrivial h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (W x : Set X)) (fun x => (W x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  have eq : s.sup W = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨hmem,hx'⟩ := Set.mem_iUnion.mp hi
    exact (Finset.le_sup (f := W) hmem : W i ≤ s.sup W) hx'
  rw [← eq]
  clear eq hs
  induction s using Finset.induction_on with
  | empty => simpa using empty
  | @insert i s hi ih =>
    rw [Finset.sup_insert]
    apply glue _ _ (chart _ (ht i)) ih
    apply chart
    apply (ht i).restrict
    rw [Scheme.Opens.range_ι,Scheme.Opens.range_ι]
    exact inf_le_left

open AffineSpace
abbrev π (I : Type u) (S : Scheme.{u}) := (𝔸(I; S) ↘ S)
abbrev One := PUnit.{u+1}

theorem zeroDim (I : Type u) [IsEmpty I] (S : Scheme.{u}) : IsIso (π I S) := by
  refine ⟨homOfVector (𝟙 S) (fun _ => 0), ?_, homOfVector_over _ _⟩
  apply AffineSpace.hom_ext
  · simp [π]
  · exact fun i => isEmptyElim i

variable (I : Type u) (S : Scheme.{u})
def dropCoord := reindex (some : I → Option I) S

def splitSpace : 𝔸(Option I; S) ≅ 𝔸(One; 𝔸(I; S)) where
  hom := homOfVector (dropCoord I S) (fun _ => coord S (none : Option I))
  inv := homOfVector (π One 𝔸(I; S) ≫ π I S)
    (fun i => match i with
      | none => coord 𝔸(I; S) (PUnit.unit : One)
      | some j => (π One 𝔸(I; S)).appTop (coord S j))
  hom_inv_id := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc,homOfVector_over,Category.id_comp, ← Category.assoc,homOfVector_over]; exact reindex_over _ _
    · intro i
      cases i with
      | none => simp
      | some j =>
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, homOfVector_appTop_coord]
        dsimp only
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
        simp [π,dropCoord]
  inv_hom_id := by
    apply AffineSpace.hom_ext
    · simp only [Category.assoc,homOfVector_over,Category.id_comp]
      apply AffineSpace.hom_ext
      · simp [π,dropCoord]
      · intro i
        simp [dropCoord,π]
    · rintro ⟨⟩
      simp


def renameSpace {A B : Type u} (e : A ≃ B) : 𝔸(B; S) ≅ 𝔸(A; S) where
  hom := reindex e S
  inv := reindex e.symm S
  hom_inv_id := by apply AffineSpace.hom_ext <;> simp
  inv_hom_id := by apply AffineSpace.hom_ext <;> simp

lemma siteRep (Y : SchemeOverRing k) (hy : smProperty k Y) :
    ∃ Z : Site k, Nonempty (obj Z ≅ Y) :=
  ⟨toSkeleton (⟨Y,hy⟩ : Sm k), ⟨(smProperty k).ι.mapIso (fromSkeletonToSkeletonIso _)⟩⟩

lemma siteGood (Z : Site k) : smProperty k (obj Z) :=
  ((fromSkeleton _).obj Z).property

set_option maxHeartbeats 800000
/-- The scheme obtained by dropping one coordinate embeds in the total space
by the zero section, so its projective immersion comes from that of the total space. -/
lemma intermediate [Finite I] {D B : Site k} (p : D ⟶ B)
    (i : (obj D).left ≅ 𝔸(One; 𝔸(I; (obj B).left)))
    (hi : i.hom ≫ π One 𝔸(I; (obj B).left) ≫ π I (obj B).left = MotSite.arrow p) :
    smProperty k (Over.mk (π I (obj B).left ≫ (obj B).hom)) := by
  let T := 𝔸(I; (obj B).left)
  let z : T ⟶ 𝔸(One; T) := homOfVector (𝟙 T) (fun _ => 0)
  have hz : z ≫ π One T = 𝟙 T := homOfVector_over _ _
  have : IsImmersion (z ≫ π One T) := by rw [hz]; infer_instance
  have := IsImmersion.of_comp z (π One T)
  obtain ⟨m,j,hj⟩ := (siteGood D).2.2.2
  obtain ⟨hs,hl,hq,_⟩ := siteGood B
  have he : i.inv ≫ MotSite.arrow p = π One T ≫ π I (obj B).left := by
    rw [← hi,Iso.inv_hom_id_assoc]
  refine ⟨?_,?_,?_,m,Over.homMk (z ≫ i.inv ≫ j.left) ?_,?_⟩
  · change Smooth (π I (obj B).left ≫ (obj B).hom)
    unfold π; infer_instance
  · change LocallyOfFiniteType (π I (obj B).left ≫ (obj B).hom)
    unfold π; infer_instance
  · change QuasiCompact (π I (obj B).left ≫ (obj B).hom)
    unfold π; infer_instance
  · simp only [Category.assoc,Over.w j]
    rw [← Over.w ((forgetSite k).map p)]
    change z ≫ i.inv ≫ MotSite.arrow p ≫ (obj B).hom = π I (obj B).left ≫ (obj B).hom
    rw [← Category.assoc i.inv,he,Category.assoc (π One T),← Category.assoc,hz,Category.id_comp]
  · change IsImmersion (z ≫ i.inv ≫ j.left)
    infer_instance

lemma liftArrow {A B : Site k} (f : (obj A).left ⟶ (obj B).left)
    (h : f ≫ (obj B).hom = (obj A).hom) : ∃ g : A ⟶ B, MotSite.arrow g = f := by
  refine ⟨(forgetSite k).preimage (Over.homMk f h), ?_⟩
  rw [MotSite.arrow, Functor.map_preimage]
  rfl

lemma arrow_inj {A B : Site k} {f g : A ⟶ B} (h : MotSite.arrow f = MotSite.arrow g) :
    f = g := (forgetSite k).map_injective (Over.OverMorphism.ext h)

def Projects (M : Model k) (I : Type u) : Prop :=
  ∀ {D B : Site k} (p : D ⟶ B) (i : (obj D).left ≅ 𝔸(I; (obj B).left)),
    i.hom ≫ π I (obj B).left = MotSite.arrow p → IsIso ((realization M).map p)

lemma projectStep [Finite I] (ih : Projects M I) {D B : Site k} (p : D ⟶ B)
    (i : (obj D).left ≅ 𝔸(One; 𝔸(I; (obj B).left)))
    (hi : i.hom ≫ π One 𝔸(I; (obj B).left) ≫ π I (obj B).left = MotSite.arrow p) :
    IsIso ((realization M).map p) := by
  obtain ⟨Z,⟨e⟩⟩ := siteRep _ (intermediate I p i hi)
  let T := 𝔸(I; (obj B).left)
  let a : (obj Z).left ≅ T := (Over.forget _).mapIso e
  obtain ⟨g,hg⟩ := liftArrow (A := Z) (B := B) (a.hom ≫ π I (obj B).left)
    (by rw [Category.assoc]; exact Over.w e.hom)
  let b : (obj D).left ≅ 𝔸(One; (obj Z).left) :=
    i ≪≫ (AffineSpace.functor.obj (Opposite.op One)).mapIso a.symm
  have eq : (b.hom ≫ π One (obj Z).left) ≫ MotSite.arrow g = MotSite.arrow p := by
    change ((i.hom ≫ AffineSpace.map One a.inv) ≫ _) ≫ _ = _
    rw [Category.assoc i.hom,AffineSpace.map_over,hg]
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    exact hi
  obtain ⟨f,hf⟩ := liftArrow (A := D) (B := Z) (b.hom ≫ π One (obj Z).left) (by
    rw [← Over.w ((forgetSite k).map g),← Category.assoc,eq]
    exact Over.w ((forgetSite k).map p))
  have hfg : f ≫ g = p := by
    apply arrow_inj
    rw [MotSite.arrow,Functor.map_comp,Over.comp_left]
    exact (congrArg (· ≫ MotSite.arrow g) hf).trans eq
  have := ih g a hg.symm
  have := lineMap M f b hf.symm
  rw [← hfg,Functor.map_comp]
  infer_instance

theorem projections [Finite I] : Projects M I := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro D B p i hi
    apply ih p (i ≪≫ renameSpace _ e)
    rw [Iso.trans_hom,Category.assoc]
    exact (congrArg (i.hom ≫ ·) (reindex_over e _)).trans hi
  | h_empty =>
    intro D B p i hi
    have := zeroDim PEmpty.{u+1} (obj B).left
    have : IsIso (MotSite.arrow p) := by rw [← hi]; infer_instance
    exact isoMap M p
  | @h_option A _ ih =>
    intro D B p i hi
    apply projectStep M A ih p (i ≪≫ splitSpace A _)
    rw [Iso.trans_hom,Category.assoc,← Category.assoc (splitSpace A _).hom]
    change i.hom ≫ (homOfVector _ _ ≫ _) ≫ _ = _
    rw [homOfVector_over]
    exact (congrArg (i.hom ≫ ·) (reindex_over some _)).trans hi

def GoodOver {D B : Site k} (p : D ⟶ B) (W : (obj B).left.Opens) : Prop :=
  ∀ {F Y : Site k} (q : F ⟶ Y) (a : (obj F).left ⟶ (obj D).left)
    (j : (obj Y).left ⟶ (obj B).left), IsOpenImmersion j → Set.range j = ↑W →
    IsPullback a (MotSite.arrow q) (MotSite.arrow p) j → IsIso ((realization M).map q)

lemma goodChart {D B : Site k} (p : D ⟶ B) (W : (obj B).left.Opens)
    (ht : TrivialOver (MotSite.arrow p) W.ι) : GoodOver M p W := by
  intro F Y q a j hj he sq
  obtain ⟨n,b,t⟩ := ht.restrict j (by rw [he,Scheme.Opens.range_ι])
  exact projections M (ULift.{u} (Fin n)) q (sq.isoIsPullback _ _ t)
    (sq.isoIsPullback_hom_snd _ _ t)

lemma goodEmpty {D B : Site k} (p : D ⟶ B) : GoodOver M p ⊥ := by
  intro F Y q a j hj he sq
  have : IsEmpty (obj Y).left := ⟨fun y => by
    have h : j y ∈ Set.range j := ⟨y,rfl⟩
    rw [he] at h
    exact h⟩
  exact emptyBase M q

def BinaryDescent : Prop :=
  ∀ {D B : Site k} (p : D ⟶ B) (W Z : (obj B).left.Opens),
    W ⊔ Z = ⊤ → GoodOver M p W → GoodOver M p Z → GoodOver M p (W ⊓ Z) →
      IsIso ((realization M).map p)

lemma goodUnion (glue : BinaryDescent M) {D B : Site k} (p : D ⟶ B)
    (W Z : (obj B).left.Opens) (hw : GoodOver M p W) (hz : GoodOver M p Z)
    (hi : GoodOver M p (W ⊓ Z)) : GoodOver M p (W ⊔ Z) := by
  intro F Y q a j hj he sq
  have restr : ∀ V : (obj B).left.Opens, V ≤ W ⊔ Z → GoodOver M p V →
      GoodOver M q (j ⁻¹ᵁ V) := by
    intro V hv hV G T r b l hl hr t
    apply hV r (b ≫ a) (l ≫ j) (by infer_instance) _ (t.paste_horiz sq)
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      have h : l y ∈ Set.range l := ⟨_,rfl⟩
      rw [hr] at h
      exact h
    · intro hx
      obtain ⟨y,rfl⟩ := (show x ∈ Set.range j by rw [he]; exact hv hx)
      obtain ⟨z,rfl⟩ := (show y ∈ Set.range l by rw [hr]; exact hx)
      exact ⟨z,rfl⟩
  refine glue q (j ⁻¹ᵁ W) (j ⁻¹ᵁ Z) ?_ (restr W le_sup_left hw)
    (restr Z le_sup_right hz) (restr _ (inf_le_left.trans le_sup_left) hi)
  apply top_unique
  intro x _
  have h : j x ∈ Set.range j := ⟨_,rfl⟩
  rw [he] at h
  exact h

theorem reduction (glue : ∀ {k : Type u} [Field k] (N : Model k), BinaryDescent N) :
    Expected.equivalence.{u} := by
  intro k _ N D B p hp
  have := (siteGood B).2.2.1
  have := QuasiCompact.compactSpace_of_compactSpace (obj B).hom
  have h : GoodOver N p ⊤ := finiteDescent hp (GoodOver N p) (goodEmpty N p) (goodChart N p)
    (goodUnion N (glue N) p)
  exact h p (𝟙 _) (𝟙 _) (by infer_instance) (by ext x; exact ⟨fun _ => trivial,fun _ => ⟨x,rfl⟩⟩)
    (.of_horiz_isIso ⟨by simp⟩)

theorem elementaryPair (j : U ⟶ X) (l : V ⟶ X) [IsOpenImmersion j] [IsOpenImmersion l]
    (cover : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range l) : Elementary j l := by
  refine ⟨inferInstance,inferInstance,?_⟩
  intro T _ t ht
  have h : Set.range t ⊆ Set.range l := by
    rintro _ ⟨x,rfl⟩
    exact (cover _).resolve_left (ht x)
  let s := pullback.lift (IsOpenImmersion.lift l t h) (𝟙 T)
    (show _ = 𝟙 T ≫ t by rw [IsOpenImmersion.lift_fac,Category.id_comp])
  have hs : s ≫ pullback.snd l t = 𝟙 T := pullback.lift_snd _ _ _
  exact ⟨s, (cancel_mono (pullback.snd l t)).mp (by rw [Category.assoc,hs];simp), hs⟩

theorem elementaryBaseChange (j : U ⟶ X) (l : V ⟶ X) [IsOpenImmersion j]
    [IsOpenImmersion l] (cover : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range l) (p : E ⟶ X) :
    Elementary (pullback.snd j p) (pullback.snd l p) := by
  apply elementaryPair
  intro x
  rw [IsOpenImmersion.range_pullbackSnd,IsOpenImmersion.range_pullbackSnd]
  exact cover (p x)

lemma siteOpen {B : Site k} (j : U ⟶ (obj B).left) [IsOpenImmersion j] :
    smProperty k (Over.mk (j ≫ (obj B).hom)) := by
  obtain ⟨hs,hl,hq,m,i,hi⟩ := siteGood B
  have := LocallyOfFiniteType.isLocallyNoetherian (obj B).hom
  refine ⟨?_,?_,?_,m,Over.homMk (j ≫ i.left) (by rw [Category.assoc,Over.w];rfl),?_⟩
  · change Smooth (j ≫ (obj B).hom)
    infer_instance
  · change LocallyOfFiniteType (j ≫ (obj B).hom)
    infer_instance
  · change QuasiCompact (j ≫ (obj B).hom)
    infer_instance
  · change IsImmersion (j ≫ i.left)
    infer_instance

lemma openRepresentative {B : Site k} (W : (obj B).left.Opens) :
    ∃ (Y : Site k) (j : Y ⟶ B), IsOpenImmersion (MotSite.arrow j) ∧
      Set.range (MotSite.arrow j) = ↑W := by
  obtain ⟨Y,⟨e⟩⟩ := siteRep _ (siteOpen (B := B) W.ι)
  let a : (obj Y).left ≅ W.toScheme := (Over.forget _).mapIso e
  obtain ⟨j,hj⟩ := liftArrow (A := Y) (B := B) (a.hom ≫ W.ι)
    (by rw [Category.assoc]; exact Over.w e.hom)
  refine ⟨Y,j,by rw [hj]; infer_instance,?_⟩
  rw [hj,← Scheme.Opens.range_ι W]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨a.hom y,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨a.inv y,by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]⟩

structure Restrict {D B Y : Site k} (p : D ⟶ B) (j : Y ⟶ B) where
  F : Site k
  a : F ⟶ D
  q : F ⟶ Y
  sq : IsPullback (MotSite.arrow a) (MotSite.arrow q) (MotSite.arrow p) (MotSite.arrow j)

lemma restrictExists {D B Y : Site k} (p : D ⟶ B) (j : Y ⟶ B)
    [IsOpenImmersion (MotSite.arrow j)] : Nonempty (Restrict p j) := by
  let f := MotSite.arrow p
  let g := MotSite.arrow j
  obtain ⟨F,⟨e⟩⟩ := siteRep _ (siteOpen (B := D) (pullback.fst f g))
  let i : (obj F).left ≅ pullback f g := (Over.forget _).mapIso e
  have hi : i.hom ≫ pullback.fst f g ≫ (obj D).hom = (obj F).hom := Over.w e.hom
  obtain ⟨a,ha⟩ := liftArrow (A := F) (B := D) (i.hom ≫ pullback.fst f g)
    (by rw [Category.assoc]; exact hi)
  have hp : f ≫ (obj B).hom = (obj D).hom := Over.w ((forgetSite k).map p)
  have hj : g ≫ (obj B).hom = (obj Y).hom := Over.w ((forgetSite k).map j)
  obtain ⟨q,hq⟩ := liftArrow (A := F) (B := Y) (i.hom ≫ pullback.snd f g)
    (by rw [Category.assoc,← hj,← Category.assoc (pullback.snd f g),
      ← pullback.condition,Category.assoc (pullback.fst f g),hp,hi])
  refine ⟨F,a,q,?_⟩
  rw [ha,hq]
  have s : IsPullback i.hom (i.hom ≫ pullback.snd f g) (pullback.snd f g) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [Category.comp_id]⟩
  have t := s.paste_horiz (IsPullback.of_hasPullback f g)
  rw [Category.id_comp] at t
  exact t

lemma interRange {B Y Z : Site k} (j : Y ⟶ B) (l : Z ⟶ B)
    [IsOpenImmersion (MotSite.arrow j)] (s : Restrict j l) :
    Set.range (MotSite.arrow (s.a ≫ j)) =
      Set.range (MotSite.arrow j) ∩ Set.range (MotSite.arrow l) := by
  rw [← IsOpenImmersion.range_pullback_to_base_of_left]
  change Set.range (MotSite.arrow s.a ≫ MotSite.arrow j) = _
  rw [← s.sq.isoPullback_hom_fst, Category.assoc]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨s.sq.isoPullback.hom y,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨s.sq.isoPullback.inv y,by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]⟩

/-- The gluing property for a pullback of a two-open square. -/
def Excision : Prop :=
  ∀ {D B Y Z : Site k} (p : D ⟶ B) (j : Y ⟶ B) (l : Z ⟶ B)
    (s : Restrict j l) (u : Restrict p j) (v : Restrict p l) (w : Restrict p (s.a ≫ j)),
    IsOpenImmersion (MotSite.arrow l) →
    Elementary (MotSite.arrow j) (MotSite.arrow l) →
    Elementary (MotSite.arrow u.a) (MotSite.arrow v.a) →
    IsIso ((realization M).map u.q) → IsIso ((realization M).map v.q) →
    IsIso ((realization M).map w.q) → IsIso ((realization M).map p)

lemma Restrict.range {D B Y : Site k} {p : D ⟶ B} {j : Y ⟶ B}
    [IsOpenImmersion (MotSite.arrow j)] (s : Restrict p j) :
    Set.range (MotSite.arrow s.a) = MotSite.arrow p ⁻¹' Set.range (MotSite.arrow j) := by
  change Set.range (MotSite.arrow s.a) = ↑(MotSite.arrow p ⁻¹ᵁ (MotSite.arrow j).opensRange)
  rw [← IsOpenImmersion.range_pullbackFst,← s.sq.isoPullback_hom_fst]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨s.sq.isoPullback.hom y,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨s.sq.isoPullback.inv y,by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]⟩

lemma Restrict.openImmersion {D B Y : Site k} {p : D ⟶ B} {j : Y ⟶ B}
    [IsOpenImmersion (MotSite.arrow j)] (s : Restrict p j) :
    IsOpenImmersion (MotSite.arrow s.a) := by
  rw [← s.sq.isoPullback_hom_fst]
  infer_instance

theorem binaryOfExcision (h : Excision M) : BinaryDescent M := by
  intro D B p W Z union hw hz hi
  obtain ⟨Y,j,hj,ej⟩ := openRepresentative (B := B) W
  obtain ⟨T,l,hl,el⟩ := openRepresentative (B := B) Z
  obtain ⟨s⟩ := restrictExists j l
  obtain ⟨u⟩ := restrictExists p j
  obtain ⟨v⟩ := restrictExists p l
  have := s.openImmersion
  have hs : IsOpenImmersion (MotSite.arrow (s.a ≫ j)) := by
    change IsOpenImmersion (MotSite.arrow s.a ≫ MotSite.arrow j)
    infer_instance
  obtain ⟨w⟩ := restrictExists p (s.a ≫ j)
  have cover : ∀ x : (obj B).left, x ∈ Set.range (MotSite.arrow j) ∨
      x ∈ Set.range (MotSite.arrow l) := by
    intro x
    rw [ej,el]
    change x ∈ W ⊔ Z
    rw [union]
    trivial
  have := u.openImmersion
  have := v.openImmersion
  refine h p j l s u v w hl (elementaryPair _ _ cover) (elementaryPair _ _ ?_)
    (hw u.q _ _ hj ej u.sq) (hz v.q _ _ hl el v.sq) (hi w.q _ _ hs ?_ w.sq)
  · intro x
    rw [u.range,v.range]
    exact cover (MotSite.arrow p x)
  · rw [interRange,ej,el]
    rfl

open Mot in
theorem localizedComparison (f : Span ⟶ B k) (d : Vertex (cocones f)) (hd : Square d) :
    IsIso (homMk ((SSet.Edge.mk' (M.squares f d hd).map).map (localization M))) := by
  have h := M.nis.inverts (M.squares f d hd).map (Or.inr ⟨f,d,hd,rfl⟩)
  let a := (SSet.Edge.mk' (M.squares f d hd).map).map M.nis.L
  have : IsIso (homMk a) := isoOfEdge h
  exact (SSet.mapHomotopyCategory M.line.L).map_isIso (homMk a)


open Mot Mot.MappingCore MotMappingPointwise MotMappingCore MotMappingCore.Pointwise
open MonoidalCategory MonoidalClosed

lemma edgeEnd {C : SSet.{u}} (e : C _⦋1⦌) (i : Fin 2) :
    name (SSet.yonedaEquiv.symm e) ≫ evalAt C 1 i = SSet.const (C.δ i.rev e) := by
  rw [← end_uncurry,name,uncurry_curry,← Category.assoc]
  change atVertex 1 i ≫ SSet.yonedaEquiv.symm e = _
  rw [atVertex,SSet.const_comp]
  congr 1
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm,SSet.yonedaEquiv_symm_zero]
  fin_cases i
  · change _ = SSet.stdSimplex.δ 1 ≫ _; rw [SSet.stdSimplex.δ_one_eq_const,SSet.const_comp]; rfl
  · change _ = SSet.stdSimplex.δ 0 ≫ _; rw [SSet.stdSimplex.δ_zero_eq_const,SSet.const_comp]; rfl

lemma moveColimit {C J : SSet.{u}} [C.Quasicategory] {f : J ⟶ C}
    {x y : Vertex (cocones f)} (e : SSet.Edge x y)
    (h : Good e.edge.val.1) (hx : Mot.IsColimit f x) : Mot.IsColimit f y := by
  have : (cocones f).Quasicategory := pathsQuasi _ _
  apply moveInitial (x := x) (y := y) (name (SSet.yonedaEquiv.symm e.edge)) _ _ _ hx
  · exact (edgeEnd e.edge 0).trans (congrArg SSet.const e.src_eq)
  · exact (edgeEnd e.edge 1).trans (congrArg SSet.const e.tgt_eq)
  · rw [readSimplex,name,uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
    exact pathsGood _ h



lemma spanSmall : Small.{u} Span.{u}.N := by
  let := Fintype.ofFinite Span.{u}.N
  exact small_of_injective (Fintype.equivFin Span.{u}.N).injective

theorem squareColimit (f : Motivic.Span ⟶ B k) (d : Vertex (cocones f)) (hd : Square d) :
    Mot.IsColimit _ ((mapCocone (f ≫ M.j) (localization M)).app _ (M.squares f d hd).target) := by
  let c := M.squares f d hd
  have : (H M).Quasicategory := M.line.generated.1.1.choose_spec.1
  apply moveColimit (c.factor.map (mapCocone (f ≫ M.j) (localization M)))
  · exact (good_iff ((SSet.Edge.mk' c.map).map (localization M))).mpr
      (localizedComparison M f d hd)
  · have h := (imageCocone_iff _ M.nis.L c.source).mp
      (M.nis.preserves _ spanSmall _ c.source c.colimit)
    have t := (imageCocone_iff _ M.line.L _).mp
      (M.line.preserves _ spanSmall _ _ h)
    exact t

open scoped SSet.modelCategoryQuillen
open SSet MotMappingCore.Pointwise.Comparison
section
variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D)
  [InnerFibration p] {x y : Vertex C}

omit [C.Quasicategory] [D.Quasicategory] [InnerFibration p] in
lemma liftEdge (h : Border.Local p x y) (a : Edge (p.app _ x) (p.app _ y)) :
    ∃ e : Edge x y, e.map p = a := by
  let U := (⊥ : (MotMappingPointwise.pt.{u}).Subcomplex)
  obtain ⟨d,s,t,_,l⟩ := h U (Subcomplex.isInitialBot.to _) (name (yonedaEquiv.symm a.edge))
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
    ((edgeEnd a.edge 0).trans (congrArg SSet.const a.src_eq))
    ((edgeEnd a.edge 1).trans (congrArg SSet.const a.tgt_eq))
    (Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨edgeOf d s t,?_⟩
  apply Edge.ext
  change p.app _ (readSimplex d) = a.edge
  rw [← readAct,l,readSimplex,name,uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]

/-- Lift the boundary of a triangle in the diagram category, prescribing
the identity as its long edge. -/
lemma reflectId (h : Border.Local p x x) (e : Edge x y) (f : Edge y x)
    (ht : homMk (e.map p) ≫ homMk (f.map p) = 𝟙 _) :
    homMk e ≫ homMk f = 𝟙 _ := by
  obtain ⟨t⟩ := triangle (e.map p) (f.map p) ((Edge.id x).map p)
    (by rw [Edge.map_id,homMk_id]; exact ht)
  obtain ⟨g,w⟩ := Truncated.Quasicategory₂.fill21 e.toTruncated f.toTruncated
  let v := Edge.CompStruct.ofTruncated w
  let a := yonedaEquiv.symm v.simplex
  have r : ∂Δ[1].ι ≫ yonedaEquiv.symm (Edge.id x).edge = ∂Δ[1].ι ≫ stdSimplex.δ 1 ≫ a := by
    apply SSet.boundary.hom_ext
    intro i
    simp only [← Category.assoc,SSet.boundary.ι_ι]
    unfold a
    erw [Category.assoc,stdSimplex.δ_comp_yonedaEquiv_symm,stdSimplex.δ_comp_yonedaEquiv_symm,v.d₁,
      stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases i
    · erw [Edge.tgt_eq,Edge.tgt_eq]
    · erw [Edge.src_eq,Edge.src_eq]
  obtain ⟨b,l,k⟩ := Border.splice 1 a _ r
  have hb : b ≫ p = ∂Δ[2].ι ≫ yonedaEquiv.symm t.simplex := by
    apply SSet.boundary.hom_ext
    intro i
    rw [← Category.assoc,← Category.assoc,SSet.boundary.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases i
    · erw [k _ (by decide),t.d₀]
      unfold a
      erw [stdSimplex.δ_comp_yonedaEquiv_symm,v.d₀,yonedaEquiv_symm_comp]
      rfl
    · erw [l,t.d₁,yonedaEquiv_symm_comp]; rfl
    · erw [k _ (by decide),t.d₂]
      unfold a
      erw [stdSimplex.δ_comp_yonedaEquiv_symm,v.d₂,yonedaEquiv_symm_comp]
      rfl
  have ends (i : Fin 2) : (SSet.boundary.ι (1 : Fin 3) ≫ b).app _
      (stdSimplex.obj₀Equiv.symm i) = x := by
    rw [l]
    have eq := edgeEnd (Edge.id x).edge i
    rw [← end_uncurry,name,uncurry_curry,← Category.assoc] at eq
    have u := ConcreteCategory.congr_hom (NatTrans.congr_app eq (Opposite.op ⦋0⦌)) PUnit.unit
    refine Eq.trans u ?_
    rw [Mot.MappingUniversal.constVertex]
    fin_cases i
    · exact (Edge.id x).src_eq
    · exact (Edge.id x).tgt_eq
  obtain ⟨d,hd,_⟩ := Border.boundaryLift 1 p b _ hb (by
    rw [show b.app _ (Border.point 0) = x from ends 0,
      show b.app _ (Border.point (Fin.last 2)) = x from ends 1]
    exact h)
  have face (i : Fin 3) : yonedaEquiv.symm (C.δ i (yonedaEquiv d)) = SSet.boundary.ι i ≫ b := by
    rw [← hd,← Category.assoc,SSet.boundary.ι_ι,← stdSimplex.δ_comp_yonedaEquiv_symm,Equiv.symm_apply_apply]
  rw [← homMk_id x]
  apply homMk_comp_homMk
  refine Edge.CompStruct.mk (yonedaEquiv d) ?_ ?_ ?_
  · apply SSet.yonedaEquiv.symm.injective
    erw [face 2,k _ (by decide)]
    unfold a
    rw [stdSimplex.δ_comp_yonedaEquiv_symm,v.d₂]
  · apply SSet.yonedaEquiv.symm.injective
    erw [face 0,k _ (by decide)]
    unfold a
    rw [stdSimplex.δ_comp_yonedaEquiv_symm,v.d₀]
  · exact yonedaEquiv.symm.injective ((face 1).trans l)

lemma reflectIso (hx : ∀ z, Border.Local p x z) (hy : ∀ z, Border.Local p y z)
    (e : Edge x y) (he : IsIso (homMk (e.map p))) : IsIso (homMk e) := by
  obtain ⟨a,ha⟩ := representative (inv (homMk (e.map p)))
  obtain ⟨f,hf⟩ := liftEdge p (hy x) a
  exact ⟨homMk f,reflectId p (hx x) e f (by erw [hf,ha,IsIso.hom_inv_id]),
    reflectId p (hy y) f e (by erw [hf,ha,IsIso.inv_hom_id])⟩
end

/-- On colimit cocones the projection to diagrams reflects equivalences.
Evaluation at the tip then preserves the resulting equivalence. -/
lemma tipIso {A C : SSet.{u}} [A.Quasicategory] [C.Quasicategory] {g : A ⟶ C}
    {x y : Vertex (Frame 0 g)} (e : Edge x y)
    (hx : Universal 0 (Frame.pin x)) (hy : Universal 0 (Frame.pin y))
    (he : IsIso (homMk (e.map Frame.proj))) :
    IsIso (homMk (e.map Frame.tip)) := by
  have := Frame.inner 0 g
  have : IsIso (homMk e) := reflectIso Frame.proj (fun z => Frame.localOfUniversal x z hx)
    (fun z => Frame.localOfUniversal y z hy) e he
  exact (mapHomotopyCategory Frame.tip).map_isIso (homMk e)

section Cube
variable {D B Y Z : Site k}

lemma arrComp {A B C : Site k} (a : A ⟶ B) (b : B ⟶ C) :
    MotSite.arrow (a ≫ b) = MotSite.arrow a ≫ MotSite.arrow b := by
  rw [MotSite.arrow,Functor.map_comp,Over.comp_left]

lemma Restrict.comm {p : D ⟶ B} {j : Y ⟶ B} (s : Restrict p j) :
    s.a ≫ p = s.q ≫ j := by
  apply arrow_inj
  rw [arrComp,arrComp,s.sq.w]

lemma restrictMap {p : D ⟶ B} {j : Y ⟶ B} {l : Z ⟶ B}
    (u : Restrict p j) (w : Restrict p l) (a : Z ⟶ Y) (ha : a ≫ j = l) :
    ∃ b : w.F ⟶ u.F, b ≫ u.a = w.a ∧ b ≫ u.q = w.q ≫ a ∧
      IsPullback (MotSite.arrow b) (MotSite.arrow w.q) (MotSite.arrow u.q) (MotSite.arrow a) := by
  subst l
  have h := w.sq
  rw [arrComp] at h
  have eq : MotSite.arrow w.a ≫ MotSite.arrow p =
      MotSite.arrow (w.q ≫ a) ≫ MotSite.arrow j := by rw [arrComp,Category.assoc,h.w]
  let b := u.sq.lift _ _ eq
  have hb : b ≫ MotSite.arrow u.a = MotSite.arrow w.a := u.sq.lift_fst _ _ _
  have hc : b ≫ MotSite.arrow u.q = MotSite.arrow (w.q ≫ a) := u.sq.lift_snd _ _ _
  obtain ⟨t,ht⟩ := liftArrow (A := w.F) (B := u.F) b (by
    have hu : MotSite.arrow u.a ≫ (obj D).hom = (obj u.F).hom := Over.w ((forgetSite k).map u.a)
    rw [← hu,← Category.assoc,hb]
    exact Over.w ((forgetSite k).map w.a))
  refine ⟨t,arrow_inj ?_,arrow_inj ?_,?_⟩
  · rw [arrComp,ht,hb]
  · rw [arrComp,ht,hc]
  · rw [ht]
    rw [← hb] at h
    exact h.of_right (hc.trans (arrComp _ _)) u.sq

lemma upperSquare {p : D ⟶ B} {j : Y ⟶ B} {l : Z ⟶ B} (s : Restrict j l)
    (u : Restrict p j) (v : Restrict p l) (w : Restrict p (s.a ≫ j)) :
    ∃ (a : w.F ⟶ u.F) (b : w.F ⟶ v.F),
      a ≫ u.q = w.q ≫ s.a ∧ b ≫ v.q = w.q ≫ s.q ∧ a ≫ u.a = b ≫ v.a ∧
      IsPullback (MotSite.arrow a) (MotSite.arrow b) (MotSite.arrow u.a) (MotSite.arrow v.a) := by
  obtain ⟨a,ha,ea,sa⟩ := restrictMap u w s.a rfl
  obtain ⟨b,hb,eb,_⟩ := restrictMap v w s.q s.comm.symm
  have comm := ha.trans hb.symm
  have c := congrArg MotSite.arrow comm
  rw [arrComp,arrComp] at c
  refine ⟨a,b,ea,eb,comm,?_⟩
  have h := sa.paste_vert s.sq
  rw [← arrComp,← eb,arrComp,← u.sq.w] at h
  exact h.of_bot c v.sq

end Cube
end GeoVolumeTwo.MotAffineBundle
end

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
namespace GeoVolumeTwo.MotAffineBundle
open Mot Mot.Motivic MotMappingCore Mot.MappingCore MotMappingPointwise
open SSet
set_option backward.isDefEq.respectTransparency false

def label : Fin 3 → WalkingSpan
  | 0 => .zero
  | 1 => .left
  | 2 => .right

def link (i j : Fin 3) (h : i = 0 ∨ i = j) : label i ⟶ label j := by
  match i,j with
  | 0,0 => exact 𝟙 _
  | 0,1 => exact WalkingSpan.Hom.fst
  | 0,2 => exact WalkingSpan.Hom.snd
  | 1,1 => exact 𝟙 _
  | 2,2 => exact 𝟙 _
  | 1,0 | 1,2 | 2,0 | 2,1 => simp at h

def walk {n : SimplexCategoryᵒᵖ} (s : Motivic.Span.{u}.obj n) :
    Fin (n.unop.len+1) ⥤ WalkingSpan where
  obj i := label (stdSimplex.asOrderHom s.val i)
  map {i j} a := link _ _ (by
    have h := (stdSimplex.asOrderHom s.val).monotone (leOfHom a)
    by_contra! e
    have h1 : stdSimplex.asOrderHom s.val i = 1 := by apply Fin.ext; change _ = (1 : ℕ); omega
    have h2 : stdSimplex.asOrderHom s.val j = 2 := by apply Fin.ext; change _ = (2 : ℕ); omega
    apply (mem_horn_iff 0 s.val).mp s.property
    apply Set.eq_univ_of_forall
    intro t
    fin_cases t
    · exact Or.inr rfl
    · exact Or.inl ⟨i,h1⟩
    · exact Or.inl ⟨j,h2⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def line {n : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u+1}).obj n) :
    Fin (n.unop.len+1) ⥤ Fin 2 := (stdSimplex.asOrderHom s).monotone.functor

abbrev Grid := Fin 2 × WalkingSpan × Fin 2
variable {C : Type (u+1)} [Category.{u} C]

/-- The three directions are the cocone leg, the span, and the map from
the total space to the base. -/
def grid (R : Grid ⥤ C) :
    Δ[1] ⊗ (Motivic.Span ⊗ Δ[1]) ⟶ nerve C where
  app _ := ↾fun t => ((line t.1).prod' ((walk t.2.1).prod' (line t.2.2))) ⋙ R
  naturality _ _ _ := rfl


abbrev Vert (C : Type (u+1)) [Category.{u} C] := Fin 2 ⥤ C
variable {F : WalkingSpan ⥤ Vert C} {P : Vert C}
def cube (l : F ⟶ (Functor.const _).obj P) : Grid ⥤ C :=
  Functor.uncurry.obj ((ComposableArrows.mk₁ l) ⋙ Functor.uncurry)

def roof (P : Vert C) : Δ[1] ⟶ nerve C where
  app _ := ↾fun t => line t ⋙ P
  naturality _ _ _ := rfl

open CartesianMonoidalCategory
lemma topGrid (l : F ⟶ (Functor.const _).obj P) :
    atEnd 1 _ ≫ grid (cube l) = snd _ _ ≫ roof P := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  change ((line.{u} (stdSimplex.const 1 1 n)).prod' ((walk z.1).prod' (line z.2))) ⋙ cube l = line z.2 ⋙ P
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j a
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  change 𝟙 _ ≫ 𝟙 _ ≫ P.map ((line z.2).map a) = _
  rw [Category.id_comp,Category.id_comp]; rfl


open Mot.MappingUniversal MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
section
variable {J A D : SSet.{u}}
abbrev Fr (J A : SSet.{u}) := Frame 0 (diagonal J A)

lemma frameCocone (z : Vertex (Fr J A)) (f : J ⟶ A)
    (h : Frame.proj.app _ z = Named f) :
    ∃ d : Vertex (Mot.cocones f), d.val.1 = Frame.tip.app _ z ∧
      d.val.2 = Frame.line.app _ z := by
  have t : ∃ d : Vertex (MotMappingPointwise.Span 0 (SSet.const (Frame.proj.app _ z)) (diagonal J A)),
      d.val.1 = Frame.tip.app _ z ∧ d.val.2 = Frame.line.app _ z :=
    ⟨Frame.pin z,rfl,rfl⟩
  rw [h,constName] at t
  exact t

lemma pinColimit (z : Vertex (Fr J A)) (f : J ⟶ A) (h : Frame.proj.app _ z = Named f)
    (d : Vertex (Mot.cocones f)) (hd : Mot.IsColimit f d)
    (hx : d.val.1 = Frame.tip.app _ z) (hl : d.val.2 = Frame.line.app _ z) :
    Universal 0 (Frame.pin z) := by
  have move (b : A ⟶ Mapping J A) (hb : b = fixedDiagram f)
      (v : Vertex (MotMappingPointwise.Span 0 b (diagonal J A)))
      (e : d.val.1 = v.val.1) (r : d.val.2 = v.val.2) : Universal 0 v := by
    subst b
    have eq : d = v := Subtype.ext (Prod.ext e r)
    rw [← eq]
    exact hd
  exact move _ (by rw [h,constName];rfl) (Frame.pin z) hx hl

lemma framePost (p : A ⟶ D) (a : Δ[1] ⟶ Fr J A) :
    ∃ b : Δ[1] ⟶ Fr J D, b ≫ Frame.proj = (a ≫ Frame.proj) ≫ (ihom J).map p ∧
      b ≫ Frame.tip = (a ≫ Frame.tip) ≫ p ∧
      b ≫ Frame.line = (a ≫ Frame.line) ≫ act ((ihom J).map p) := by
  apply Frame.make
  · rw [atI,ev]; exact congrArg (· ≫ (ihom J).map p) (Frame.sides a).1
  · rw [atI,ev,Category.assoc (a ≫ Frame.tip),diagNat,← Category.assoc]
    exact congrArg (· ≫ (ihom J).map p) (Frame.sides a).2

end

abbrev botGrid (l : F ⟶ (Functor.const _).obj P) :=
  atEnd 0 _ ≫ grid (cube l)

def gridLine (l : F ⟶ (Functor.const _).obj P) :=
  curry (curry (Family.inter Motivic.Span Δ[1] Δ[1] ≫ grid (cube l)))

lemma gridFrame (l : F ⟶ (Functor.const _).obj P) :
    ∃ a : Δ[1] ⟶ Fr Motivic.Span (nerve C),
      a ≫ Frame.proj = curry (botGrid l) ∧ a ≫ Frame.tip = roof P ∧
      a ≫ Frame.line = gridLine l := by
  apply Frame.make
  · rw [atI,← end_uncurry,gridLine,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_curry]; rfl
  · rw [atI,← end_uncurry,gridLine,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,diagonal,uncurry_natural_left,uncurry_curry]
    exact topGrid l

def vertexAt (i : Fin 2) : Vertex (Δ[1] : SSet.{u+1}) := stdSimplex.obj₀Equiv.symm i

def row (l : F ⟶ (Functor.const _).obj P) (i : Fin 2) : Motivic.Span ⟶ nerve C :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (vertexAt i)) ≫ botGrid l

lemma gridName (l : F ⟶ (Functor.const _).obj P) (i : Fin 2) :
    (curry (botGrid l)).app _ (vertexAt i) = Named (row l i) := by
  have h : SSet.const (X := MotMappingPointwise.pt) (vertexAt i) ≫ curry (botGrid l) =
      name (row l i) := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,name,uncurry_curry]
    rfl
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit
  simpa [Named] using e

abbrev stdEdge : (Δ[1] : SSet.{u+1}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

lemma legAt (l : F ⟶ (Functor.const _).obj P) (i : Fin 2)
    (d : Vertex (Mot.cocones (row l i))) (e : d.val.2 = (gridLine l).app _ (vertexAt i))
    (x : Vertex Motivic.Span.{u}) :
    Relations.component (legs (row l i) d) x =
      (grid (cube l)).app _ (stdEdge, (SSet.const (X := Δ[1]) x).app _ stdEdge,
        (SSet.const (X := Δ[1]) (vertexAt i)).app _ stdEdge) := by
  unfold Relations.component legs
  rw [e,← SSet.const_comp,uncurry_natural_left,uncurry_curry,
    ← SSet.const_comp,gridLine,uncurry_natural_left,uncurry_natural_left,uncurry_curry,
    uncurry_natural_left,uncurry_curry]
  rfl

lemma roofAt (P : Vert C) (i : Fin 2) : (roof P).app _ (vertexAt i) =
    nerveEquiv.symm (P.obj i) := ComposableArrows.ext₀ rfl

lemma roofEdge (P : Vert C) :
    SSet.yonedaEquiv (roof P) = P := ComposableArrows.ext₁ rfl rfl (by simp; rfl)

open WalkingSpan.Hom

lemma rowLeft (l : F ⟶ (Functor.const _).obj P) (i : Fin 2) :
    SSet.yonedaEquiv (branch 2 (by decide) ≫ row l i) =
    (nerve.edgeMk ((F.map WalkingSpan.Hom.fst).app i)).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  change 𝟙 _ ≫ (F.map WalkingSpan.Hom.fst).app i ≫ (F.obj .left).map (𝟙 i) =
    (F.map WalkingSpan.Hom.fst).app i
  simp

lemma legLeft (l : F ⟶ (Functor.const _).obj P) (i : Fin 2)
    (d : Vertex (Mot.cocones (row l i))) (e : d.val.2 = (gridLine l).app _ (vertexAt i)) :
    Relations.component (legs (row l i) d) ((branch 2 (by decide)).app _ (vertexAt 1)) =
    (nerve.edgeMk ((l.app .left).app i)).edge := by
  rw [legAt l i d e]
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  change (l.app .left).app i ≫ 𝟙 _ ≫ P.map (𝟙 i) = (l.app .left).app i
  simp

lemma vertical (l : F ⟶ (Functor.const _).obj P) (x : Vertex Motivic.Span.{u}) :
    (evaluate (nerve C) x).app _ (SSet.yonedaEquiv (curry (botGrid l))) =
      F.obj (label (stdSimplex.asOrderHom x.val 0)) := by
  rw [← SSet.yonedaEquiv_comp]
  have h := Family.atK x (curry (botGrid l))
  rw [← h,uncurry_curry]
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  let y := label (stdSimplex.asOrderHom x.val 0)
  change 𝟙 _ ≫ (F.map (link _ _ _)).app 0 ≫ (F.obj y).map _ = _
  have he : ∀ a : y ⟶ y, F.map a = 𝟙 (F.obj y) := fun a => by rw [Subsingleton.elim a (𝟙 y),F.map_id]
  erw [he,NatTrans.id_app,Category.id_comp,Category.id_comp]
  rfl
lemma rowRight (l : F ⟶ (Functor.const _).obj P) (i : Fin 2) :
    SSet.yonedaEquiv (branch 1 (by decide) ≫ row l i) =
    (nerve.edgeMk ((F.map WalkingSpan.Hom.snd).app i)).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  change 𝟙 _ ≫ (F.map WalkingSpan.Hom.snd).app i ≫ (F.obj .right).map (𝟙 i) =
    (F.map WalkingSpan.Hom.snd).app i
  simp

lemma legRight (l : F ⟶ (Functor.const _).obj P) (i : Fin 2)
    (d : Vertex (Mot.cocones (row l i))) (e : d.val.2 = (gridLine l).app _ (vertexAt i)) :
    Relations.component (legs (row l i) d) ((branch 1 (by decide)).app _ (vertexAt 1)) =
    (nerve.edgeMk ((l.app .right).app i)).edge := by
  rw [legAt l i d e]
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  change (l.app .right).app i ≫ 𝟙 _ ≫ P.map (𝟙 i) = (l.app .right).app i
  simp


lemma postName {J A D : SSet.{u}} (f : J ⟶ A) (p : A ⟶ D) :
    ((ihom J).map p).app _ (Named f) = Named (f ≫ p) := by
  have h : name f ≫ (ihom J).map p = name (f ≫ p) := by
    apply uncurry_injective
    rw [name,name,uncurry_natural_right,uncurry_curry,uncurry_curry,Category.assoc]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) PUnit.unit

lemma evalPost {J A D : SSet.{u}} (j : Vertex J) (p : A ⟶ D) :
    (ihom J).map p ≫ evaluate D j = evaluate A j ≫ p := by
  have h := uncurry_natural_right (𝟙 (Mapping J A)) p
  rw [Category.id_comp] at h
  rw [← Family.atK,h,← Category.assoc]; rfl

variable {k : Type u} [Field k] (M : Model k)
abbrev realize := M.j ≫ localization M

lemma pinSquare {f : Motivic.Span ⟶ B k} {d : Vertex (Mot.cocones f)} (h : Square d)
    (z : Vertex (Fr Motivic.Span (H M)))
    (hp : Frame.proj.app _ z = Named (f ≫ realize M))
    (ht : Frame.tip.app _ z = (realize M).app _ d.val.1)
    (hl : Frame.line.app _ z = (act ((ihom Motivic.Span).map (realize M))).app _ d.val.2) :
    Universal 0 (Frame.pin z) := by
  have w := squareColimit M f d h
  have e := (M.squares f d h).image
  apply pinColimit z _ hp _ w
  · rw [ht]
    exact congrArg ((localization M).app _) e.1
  · rw [hl]
    have := congrArg ((act ((ihom Motivic.Span).map (localization M))).app _) e.2
    unfold realize
    rw [CategoryTheory.Functor.map_comp,act,CategoryTheory.Functor.map_comp]
    exact this

section
variable {G : WalkingSpan ⥤ Vert (MotSite.Site k)} {Q : Vert (MotSite.Site k)}
    (l : G ⟶ (Functor.const _).obj Q)

def GridSquare (i : Fin 2) : Prop :=
  MotSite.Elementary (MotSite.arrow ((l.app .left).app i)) (MotSite.arrow ((l.app .right).app i)) ∧
  IsPullback (MotSite.arrow ((G.map WalkingSpan.Hom.fst).app i))
    (MotSite.arrow ((G.map WalkingSpan.Hom.snd).app i))
    (MotSite.arrow ((l.app .left).app i)) (MotSite.arrow ((l.app .right).app i))

lemma pinGrid (i : Fin 2) (h : GridSquare l i) (a : Δ[1] ⟶ Fr Motivic.Span (B k))
    (ap : a ≫ Frame.proj = curry (botGrid l)) (atip : a ≫ Frame.tip = roof Q)
    (al : a ≫ Frame.line = gridLine l)
    (b : Δ[1] ⟶ Fr Motivic.Span (H M))
    (bp : b ≫ Frame.proj = (a ≫ Frame.proj) ≫ (ihom Motivic.Span).map (realize M))
    (bt : b ≫ Frame.tip = (a ≫ Frame.tip) ≫ realize M)
    (bl : b ≫ Frame.line = (a ≫ Frame.line) ≫ act ((ihom Motivic.Span).map (realize M))) :
    Universal 0 (Frame.pin (b.app _ (vertexAt i))) := by
  have ev {X : SSet.{u+1}} {s t : Δ[1] ⟶ X} (e : s = t) :
      s.app _ (vertexAt i) = t.app _ (vertexAt i) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e _) _
  have pa : Frame.proj.app _ (a.app _ (vertexAt i)) = Named (row l i) :=
    (ev ap).trans (gridName l i)
  obtain ⟨d,dt,dl⟩ := frameCocone _ _ pa
  have le := dl.trans (ev al)
  have hs : Square d := by
    exact ⟨(G.obj .zero).obj i, (G.obj .left).obj i, (G.obj .right).obj i, Q.obj i,
      (G.map WalkingSpan.Hom.fst).app i, (G.map WalkingSpan.Hom.snd).app i,
      (l.app .left).app i, (l.app .right).app i,h.1,h.2,
      dt.trans ((ev atip).trans (roofAt Q i)),rowLeft l i,rowRight l i,
      legLeft l i d le,legRight l i d le⟩
  apply pinSquare M hs
  · exact (ev bp).trans ((congrArg (((ihom Motivic.Span).map (realize M)).app _) pa).trans
      (postName _ _))
  · exact (ev bt).trans (congrArg ((realize M).app _) dt.symm)
  · exact (ev bl).trans (congrArg ((act ((ihom Motivic.Span).map (realize M))).app _) dl.symm)

/-- Apply pointwise detection to the vertical transformation between the two
spans, and pass to the tips of their localized colimit cocones. -/
lemma gridExcision (hs : ∀ i, GridSquare l i)
    (hv : ∀ y, Good ((realize M).app _ (G.obj y))) :
    Good ((realize M).app _ Q) := by
  have : (H M).Quasicategory := M.line.generated.1.1.choose_spec.1
  obtain ⟨a,ap,atip,al⟩ := gridFrame l
  obtain ⟨b,bp,bt,bl⟩ := framePost (realize M) a
  have pins := fun i => pinGrid M l i (hs i) a ap atip al b bp bt bl
  let e := Edge.mk' (SSet.yonedaEquiv b)
  have ep : Good (SSet.yonedaEquiv (b ≫ Frame.proj)) := by
    apply detect
    intro x
    rw [bp,ap,← SSet.yonedaEquiv_comp,Category.assoc,evalPost,← Category.assoc,
      SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,vertical]
    exact hv _
  have hx : Universal 0 (Frame.pin ((Fr Motivic.Span (H M)).δ 1 (SSet.yonedaEquiv b))) := by
    have ee : (Fr Motivic.Span (H M)).δ 1 (SSet.yonedaEquiv b) = b.app _ (vertexAt 0) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm,Equiv.symm_apply_apply,stdSimplex.δ_one_eq_const,SSet.const_comp,SSet.yonedaEquiv_symm_zero]
      rfl
    rw [ee]
    exact pins 0
  have hy : Universal 0 (Frame.pin ((Fr Motivic.Span (H M)).δ 0 (SSet.yonedaEquiv b))) := by
    have ee : (Fr Motivic.Span (H M)).δ 0 (SSet.yonedaEquiv b) = b.app _ (vertexAt 1) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm,Equiv.symm_apply_apply,stdSimplex.δ_zero_eq_const,SSet.const_comp,SSet.yonedaEquiv_symm_zero]
      rfl
    rw [ee]
    exact pins 1
  rw [SSet.yonedaEquiv_comp] at ep
  have ht := (good_iff (e.map Frame.tip)).mpr
    (tipIso e hx hy ((good_iff (e.map Frame.proj)).mp ep))
  change Good (Frame.tip.app _ (SSet.yonedaEquiv b)) at ht
  rw [← SSet.yonedaEquiv_comp,bt,atip,SSet.yonedaEquiv_comp,roofEdge] at ht
  exact ht
end

open MotSite
abbrev path {D B : Site k} (p : D ⟶ B) : Vert (Site k) := ComposableArrows.mk₁ p

def pathMap {D B Y Z : Site k} {p : D ⟶ B} {q : Y ⟶ Z}
    (a : D ⟶ Y) (b : B ⟶ Z) (h : a ≫ q = p ≫ b) : path p ⟶ path q :=
  ComposableArrows.homMk₁ a b h.symm

lemma pathGood {D B : Site k} (p : D ⟶ B) :
    Good ((realize M).app _ (path p)) ↔ IsIso ((realization M).map p) :=
  good_iff ((nerve.edgeMk p).map (realize M))

theorem excision : Excision M := by
  intro D B Y Z p j r s u v w _ hb hd hu hv hw
  obtain ⟨a,b,ea,eb,c,t⟩ := upperSquare s u v w
  let G := CategoryTheory.Limits.span (pathMap a s.a ea) (pathMap b s.q eb)
  let L : path u.q ⟶ path p := pathMap u.a j u.comm
  let R : path v.q ⟶ path p := pathMap v.a r v.comm
  let T : path w.q ⟶ path p := pathMap (a ≫ u.a) (s.a ≫ j) (by rw [Category.assoc,u.comm,← Category.assoc,ea,Category.assoc])
  let l : G ⟶ (Functor.const _).obj (path p) := spanHomMk T L R
    (by
      apply ComposableArrows.hom_ext₁
      · change a ≫ u.a = (a ≫ u.a) ≫ 𝟙 _
        rw [Category.comp_id]
      · change s.a ≫ j = (s.a ≫ j) ≫ 𝟙 _
        rw [Category.comp_id])
    (by
      apply ComposableArrows.hom_ext₁
      · change b ≫ v.a = (a ≫ u.a) ≫ 𝟙 _
        rw [← c,Category.comp_id]
      · change s.q ≫ r = (s.a ≫ j) ≫ 𝟙 _
        rw [s.comm,Category.comp_id])
  apply (pathGood M p).mp
  apply gridExcision M l
  · intro i
    fin_cases i
    · exact ⟨hd,t⟩
    · exact ⟨hb,s.sq⟩
  · rintro (_ | _ | _)
    · exact (pathGood M w.q).mpr hw
    · exact (pathGood M u.q).mpr hu
    · exact (pathGood M v.q).mpr hv

theorem equivalence_conditional : Expected.equivalence.{u} :=
  reduction (fun N => binaryOfExcision N (excision N))

end GeoVolumeTwo.MotAffineBundle

universe v8_closure_429bf91db994b67e_u0
theorem _root_.«GeoVolumeTwo».«MotAffineBundle».«equivalence» : _root_.«GeoVolumeTwo».«MotAffineBundle».«Expected».«equivalence».{v8_closure_429bf91db994b67e_u0} :=
  @_root_.«GeoVolumeTwo».«MotAffineBundle».«equivalence_conditional».{v8_closure_429bf91db994b67e_u0}
