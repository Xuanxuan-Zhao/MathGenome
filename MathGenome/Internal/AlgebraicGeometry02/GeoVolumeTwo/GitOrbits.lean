import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiFiniteFiberTests
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitOrbits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Dimension
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Flag.SmoothOrbit
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open LinearAlgebraicGroups Topology Set
open GeoVolumeTwo.GIT
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
noncomputable section
namespace GeoVolumeTwo.GitOrbits
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

/- On some nonempty relative open of C a constructible predicate is constant. -/
private lemma refineOpen {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    (hs : IsConstructible s) (C : Set Y) (hC : C.Nonempty) :
    ∃ U : Set Y, IsOpen U ∧ (U ∩ C).Nonempty ∧ (U ∩ C ⊆ s ∨ U ∩ C ⊆ sᶜ) := by
  induction hs using IsConstructible.empty_union_induction generalizing C with
  | open_retrocompact U hU _ =>
    by_cases h : (U ∩ C).Nonempty
    · exact ⟨U, hU, h, .inl inter_subset_left⟩
    · exact ⟨univ, isOpen_univ, by simpa, .inr fun x hx hxU => h ⟨x,hxU,hx.2⟩⟩
  | compl s _ ih =>
    obtain ⟨U,hU,h,h'⟩ := ih C hC
    exact ⟨U,hU,h,by rw [compl_compl]; exact h'.symm⟩
  | union s _ t _ ih jh =>
    obtain ⟨U,hU,h,h'|h'⟩ := ih C hC
    · exact ⟨U,hU,h,.inl (h'.trans subset_union_left)⟩
    obtain ⟨V,hV,hv,hv'⟩ := jh _ h
    refine ⟨V ∩ U,hV.inter hU,by rwa [inter_assoc],?_⟩
    rw [inter_assoc]
    rcases hv' with a|a
    · exact .inl (a.trans subset_union_right)
    · exact .inr fun x hx he => he.elim (h' hx.2) (a hx)

private lemma goodPoint {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    (hs : IsConstructible s) (h : s.Nonempty) :
    (s ∩ interior (coborder s)).Nonempty := by
  obtain ⟨U,hU,⟨y,hy,hy'⟩,h'⟩ := refineOpen hs (closure s) h.closure
  obtain ⟨z,hz,hzs⟩ := mem_closure_iff.mp hy' U hU hy
  rcases h' with a|a
  · exact ⟨z,hzs,interior_maximal (s := coborder s) (t := U) (fun w hw => mem_coborder_iff_imp.mpr fun he => a ⟨hw,he⟩) hU hz⟩
  · exact (a ⟨hz,subset_closure hzs⟩ hzs).elim

variable {S : Scheme.{u}} {T G X : Over S} [GrpObj G] [ModObj G X]

def translate (g : T ⟶ G) (X : Over S) [ModObj G X] : T ⊗ X ⟶ T ⊗ X :=
  lift (fst T X) ((fst T X ≫ g) • snd T X)

lemma translate_apply (g : T ⟶ G) {Y : Over S} (a : Y ⟶ T) (b : Y ⟶ X) :
    lift a b ≫ translate g X = lift a ((a ≫ g) • b) := by
  simp [translate, comp_lift, ModObj.comp_smul]

def orb (G : Over S) [GrpObj G] [ModObj G X] (x : T ⟶ X) : T ⊗ G ⟶ T ⊗ X :=
  lift (fst T G) (snd T G • (fst T G ≫ x))

lemma translate_orb (g : T ⟶ G) (x : T ⟶ X) :
    orb G x ≫ translate g X =
      lift (fst T G) ((fst T G ≫ g) * snd T G) ≫ orb G x := by
  simp [orb, translate_apply, comp_lift, ModObj.comp_smul, mul_smul]

lemma tr_inv (g : T ⟶ G) (x : (T ⊗ X).left) :
    (translate g⁻¹ X).left ((translate g X).left x) = x := by
  have h : translate g X ≫ translate g⁻¹ X = 𝟙 _ := by
    unfold translate
    simp [comp_lift, ModObj.comp_smul, GrpObj.comp_inv]
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, h, Over.id_left]
  rfl

lemma tr_mem (g : T ⟶ G) (x : T ⟶ X) :
    MapsTo (translate g X).left (orbit G x) (orbit G x) := by
  rintro _ ⟨z,rfl⟩
  change (translate g X).left ((orb G x).left z) ∈ Set.range (orb G x).left
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, translate_orb, Over.comp_left,
    Scheme.Hom.comp_apply]
  exact mem_range_self _

lemma tr_boundary (g : T ⟶ G) (x : T ⟶ X) :
    MapsTo (translate g X).left (closure (orbit G x) \ orbit G x)
      (closure (orbit G x) \ orbit G x) := by
  intro z hz
  refine ⟨(tr_mem g x).closure (translate g X).left.continuous hz.1, fun h => hz.2 ?_⟩
  simpa only [tr_inv] using tr_mem g⁻¹ x h

lemma tr_good (g : T ⟶ G) (x : T ⟶ X) :
    (translate g X).left ⁻¹' interior (coborder (orbit G x)) ⊆
      interior (coborder (orbit G x)) := by
  apply interior_maximal _ (isOpen_interior.preimage (translate g X).left.continuous)
  intro z hz h
  exact interior_subset hz (tr_boundary g x h)

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
local notation "B" => (Over.mk (fieldSpecMap k K) : SchemeOver k)

omit [IsAlgClosed K] in
lemma ftNoeth {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType f] [QuasiCompact f] : IsNoetherian Y := by
  haveI := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace Y := (quasiCompact_iff_compactSpace f).mp inferInstance
  exact {}

lemma rationalLift {G : SchemeOver k} [LocallyOfFiniteType G.hom]
    (z : (B ⊗ G).left) (hz : IsClosed {z}) (t : (B).left) :
    ∃ g : B ⟶ G, (lift (𝟙 B) g).left t = z := by
  let p := (fst B G).left
  haveI : LocallyOfFiniteType p := by unfold p; rw [Over.fst_left]; infer_instance
  let q := pointOfClosedPoint (K := K) p z hz
  have hq : q ≫ p = 𝟙 _ := pointOfClosedPoint_comp p z hz
  let l : B ⟶ B ⊗ G := Over.homMk q (by
    change q ≫ p ≫ (B).hom = (B).hom
    rw [← Category.assoc,hq,Category.id_comp])
  have hl : l ≫ fst B G = 𝟙 B := Over.OverMorphism.ext hq
  refine ⟨l ≫ snd B G, ?_⟩
  rw [← hl, ← comp_lift, lift_fst_snd, Category.comp_id]
  exact pointOfClosedPoint_apply p z hz t


lemma eval_orb (x : T ⟶ X) (g : T ⟶ G) :
    lift (𝟙 T) g ≫ orb G x = lift (𝟙 T) (g • x) := by
  simp [orb, comp_lift, ModObj.comp_smul]

lemma eval_tr (x : T ⟶ X) (g h : T ⟶ G) :
    lift (𝟙 T) g ≫ orb G x ≫ translate (h * g⁻¹) X =
      lift (𝟙 T) h ≫ orb G x := by
  rw [← Category.assoc, eval_orb, eval_orb, translate_apply, Category.id_comp,
    ← mul_smul, inv_mul_cancel_right]

section
variable {G X : SchemeOver k} [GrpObj G] [ModObj G X]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

/- The complement of the test open or closed set has locally closed preimage in the group.
A nonempty such preimage would contain a rational point over the algebraically closed field. -/
omit [QuasiCompact G.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] in
lemma allOrbit (x : B ⟶ X) {U : Set (B ⊗ X).left} (hu : IsLocallyClosed Uᶜ)
    (h : ∀ (g : B ⟶ G) (t : (B).left), (lift (𝟙 B) (g • x)).left t ∈ U) :
    orbit G x ⊆ U := by
  haveI : LocallyOfFiniteType (fst B G).left := by rw [Over.fst_left]; infer_instance
  haveI : JacobsonSpace (B ⊗ G).left := LocallyOfFiniteType.jacobsonSpace (Y := Spec (CommRingCat.of K)) (fst B G).left
  rintro _ ⟨z,rfl⟩
  change (orb G x).left z ∈ U
  by_contra hn
  obtain ⟨w,hw,hc⟩ := nonempty_inter_closedPoints
    (show ((orb G x).left ⁻¹' Uᶜ).Nonempty from ⟨z,hn⟩)
    (hu.preimage (orb G x).left.continuous)
  let t : (B).left := IsLocalRing.closedPoint K
  obtain ⟨g,rfl⟩ := rationalLift w hc t
  apply hw
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, eval_orb]
  exact h g t

omit [IsAlgClosed K] in
lemma orbConstructible (x : B ⟶ X) : IsConstructible (orbit G x) := by
  haveI : LocallyOfFiniteType (fst B G).left := by rw [Over.fst_left]; infer_instance
  haveI : QuasiCompact (fst B G).left := by rw [Over.fst_left]; infer_instance
  haveI : LocallyOfFiniteType (fst B X).left := by rw [Over.fst_left]; infer_instance
  haveI : QuasiCompact (fst B X).left := by rw [Over.fst_left]; infer_instance
  haveI := ftNoeth (K := K) (fst B G).left
  haveI := ftNoeth (K := K) (fst B X).left
  haveI : LocallyOfFiniteType ((orb G x).left ≫ (fst B X).left) := by
    rw [← Over.comp_left, orb, lift_fst]
    infer_instance
  haveI := locallyOfFiniteType_of_comp (orb G x).left (fst B X).left
  change IsConstructible (Set.range (orb G x).left)
  rw [← Set.image_univ]
  exact Dimension.constructibleImage _ .univ

lemma lc (x : B ⟶ X) : IsLocallyClosed (orbit G x) := by
  have hne : (orbit G x).Nonempty := by
    let t : (B).left := IsLocalRing.closedPoint K
    exact ⟨_, (lift (𝟙 B) (1 : B ⟶ G)).left t, rfl⟩
  obtain ⟨z,hz,hi⟩ := goodPoint (orbConstructible (G := G) x) hne
  rw [isLocallyClosed_iff_isLocallyClosedAt]
  intro y hy
  rw [isLocallyClosedAt_iff_coborder_mem_nhds, ← mem_interior_iff_mem_nhds]
  refine allOrbit (G := G) x isOpen_interior.isClosed_compl.isLocallyClosed ?_ hy
  intro g t
  by_contra hn
  have hs : orbit G x ⊆ (interior (coborder (orbit G x)))ᶜ := by
    apply allOrbit x
    · rw [compl_compl]; exact isOpen_interior.isLocallyClosed
    intro h u hu
    have he : u = t := @Subsingleton.elim (PrimeSpectrum K) _ _ _
    subst u
    apply hn
    apply tr_good (h * g⁻¹) x
    rw [Set.mem_preimage]
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← eval_orb, Category.assoc,
      eval_tr, eval_orb]
    exact hu
  exact hs hz hi

lemma orbit_boundary_subset (x y : B ⟶ X) (t : (B).left)
    (h : (lift (𝟙 B) y).left t ∈ closure (orbit G x) \ orbit G x) :
    orbit G y ⊆ closure (orbit G x) \ orbit G x := by
  apply allOrbit y (lc (G := G) x).isOpen_coborder.isLocallyClosed
  intro g u
  have he : u = t := @Subsingleton.elim (PrimeSpectrum K) _ _ _
  subst u
  have ht := tr_boundary g x h
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, translate_apply, Category.id_comp] at ht
  exact ht
end

theorem locallyClosed : Specs.GeoVolumeTwo.GitOrbits.locallyClosed.{u} := by
  intro k _ _ G X _ hg _ _ K _ _ _ x
  obtain ⟨_,_,_,_⟩ := hg
  exact lc x

open private dense_open_dimension boundary_dim_lt from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Flag.SmoothOrbit
open private vanishingSubschemeIsReduced from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SchemeComponentDimensions

/- Compute dimension on the reduced closure, where the locally closed set is dense open. -/
omit [IsAlgClosed K] in
lemma smallerBoundary {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType p] [QuasiCompact p] {s r : Set Y}
    (hs : IsLocallyClosed s) (hn : s.Nonempty) (hr : r ⊆ closure s \ s) :
    topologicalKrullDim (closure s) = topologicalKrullDim s ∧
      topologicalKrullDim r < topologicalKrullDim s := by
  let C : TopologicalSpace.Closeds Y := ⟨closure s,isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let i := I.subschemeι
  have hi : range i = closure s := by
    rw [show i = I.subschemeι from rfl, Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
  let U : I.subscheme.Opens := ⟨i ⁻¹' coborder s,hs.isOpen_coborder.preimage i.continuous⟩
  have hu : i '' (U : Set I.subscheme) = s := by
    change i '' (i ⁻¹' coborder s) = s
    rw [image_preimage_eq_inter_range,hi,coborder_inter_closure]
  have hd : Dense (U : Set I.subscheme) := by
    intro z
    rw [i.isEmbedding.closure_eq_preimage_closure_image,hu,← hi]
    exact Set.mem_range_self z
  haveI : Nonempty I.subscheme := by
    obtain ⟨y,hy⟩ := hn
    obtain ⟨z,_⟩ := (show y ∈ range i by rw [hi]; exact subset_closure hy)
    exact ⟨z⟩
  haveI := vanishingSubschemeIsReduced C
  haveI := ftNoeth (i ≫ p)
  obtain ⟨n,hdim,hdU⟩ := dense_open_dimension (i ≫ p) U hd
  have he := fun W : Set I.subscheme => IsHomeomorph.topologicalKrullDim_eq _
    (i.isEmbedding.homeomorphImage W).isHomeomorph
  have hdS := he U
  rw [hu] at hdS
  rw [← hdS, show topologicalKrullDim ↥(U : Set I.subscheme) = n from hdU]
  have hh := IsHomeomorph.topologicalKrullDim_eq _ i.isEmbedding.toHomeomorph.isHomeomorph
  rw [hi] at hh
  refine ⟨hh.symm.trans hdim,?_⟩
  have hsub : r ⊆ i '' (U : Set I.subscheme)ᶜ := by
    intro y hy
    obtain ⟨hc,ns⟩ := hr hy
    rw [← hi] at hc
    obtain ⟨z,rfl⟩ := hc
    exact ⟨z,fun h => ns (hu ▸ (show i z ∈ i '' (U : Set I.subscheme) from ⟨z,h,rfl⟩)),rfl⟩
  apply (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans_lt
  rw [← he]
  exact boundary_dim_lt hd U.isOpen hdim

theorem boundaryDimension : Specs.GeoVolumeTwo.GitOrbits.boundaryDimension.{u} := by
  intro k _ _ G X _ hg _ _ K _ _ _ x y T t h
  obtain ⟨_,_,_,_⟩ := hg
  haveI : LocallyOfFiniteType (fst T X).left := by rw [Over.fst_left]; infer_instance
  haveI : QuasiCompact (fst T X).left := by rw [Over.fst_left]; infer_instance
  exact (smallerBoundary (K := K) (fst T X).left (lc x)
    ⟨_,(lift (𝟙 T) (1 : T ⟶ G.X)).left t,rfl⟩ (orbit_boundary_subset x y t h)).2

open CategoryTheory.Limits
/- View the scheme-theoretic stabilizer over the original base. -/
def stabObj (G : Over S) [GrpObj G] [ModObj G X] (x : T ⟶ X) : Over S :=
  Over.mk ((stabilizer G x).hom ≫ T.hom)

abbrev inc (G : Over S) [GrpObj G] [ModObj G X] (x : T ⟶ X) :
    stabObj G x ⟶ T ⊗ G :=
  Over.homMk (equalizer.ι (snd T G • (fst T G ≫ x)).left (fst T G ≫ x).left)
    (Category.assoc _ _ _).symm

lemma inc_ext {x : T ⟶ X} {Y : Over S} {a b : Y ⟶ stabObj G x}
    (h : a ≫ inc G x = b ≫ inc G x) : a = b := by
  apply Over.OverMorphism.ext
  haveI : Mono (inc G x).left := inferInstanceAs (Mono (equalizer.ι (snd T G • (fst T G ≫ x)).left (fst T G ≫ x).left))
  exact (cancel_mono (inc G x).left).mp (congrArg Over.Hom.left h)

lemma fixes (G : Over S) [GrpObj G] [ModObj G X] (x : T ⟶ X) :
    (inc G x ≫ snd T G) • (inc G x ≫ fst T G ≫ x) = inc G x ≫ fst T G ≫ x := by
  rw [← ModObj.comp_smul]
  exact Over.OverMorphism.ext (equalizer.condition _ _)

def intoStab {x : T ⟶ X} {Y : Over S} (a : Y ⟶ T) (g : Y ⟶ G)
    (h : g • (a ≫ x) = a ≫ x) : Y ⟶ stabObj G x := by
  have e : lift a g ≫ (snd T G • (fst T G ≫ x)) = lift a g ≫ fst T G ≫ x := by
    simp [ModObj.comp_smul,h]
  let l := equalizer.lift (lift a g).left (congrArg Over.Hom.left e :
    (lift a g).left ≫ (snd T G • (fst T G ≫ x)).left =
      (lift a g).left ≫ (fst T G ≫ x).left)
  refine Over.homMk l ?_
  change l ≫ ((inc G x).left ≫ (fst T G).left) ≫ T.hom = Y.hom
  rw [← Category.assoc, ← Category.assoc, show l ≫ (inc G x).left = _ from equalizer.lift_ι _ _,
    Category.assoc, Over.w, Over.w]

@[simp, reassoc] lemma intoStab_inc {x : T ⟶ X} {Y : Over S} (a : Y ⟶ T) (g : Y ⟶ G)
    (h : g • (a ≫ x) = a ≫ x) : intoStab a g h ≫ inc G x = lift a g :=
  Over.OverMorphism.ext (equalizer.lift_ι _ _)


lemma pbCriterion {C : Type*} [Category C] {P A D E : C} (i : P ⟶ A) (p : P ⟶ D)
    (f : A ⟶ E) (g : D ⟶ E) (w : i ≫ f = p ≫ g)
    (ex : ∀ {W : C} (a : W ⟶ A) (b : W ⟶ D), a ≫ f = b ≫ g →
      ∃ l : W ⟶ P, l ≫ i = a ∧ l ≫ p = b)
    (uniq : ∀ {W : C} (l m : W ⟶ P), l ≫ i = m ≫ i → l ≫ p = m ≫ p → l = m) :
    IsPullback i p f g := by
  apply IsPullback.of_isLimit (c := PullbackCone.mk i p w)
  refine PullbackCone.IsLimit.mk w (fun c => (ex c.fst c.snd c.condition).choose)
    (fun c => (ex c.fst c.snd c.condition).choose_spec.1)
    (fun c => (ex c.fst c.snd c.condition).choose_spec.2) ?_
  intro c l h₁ h₂
  exact uniq _ _ (h₁.trans (ex c.fst c.snd c.condition).choose_spec.1.symm)
    (h₂.trans (ex c.fst c.snd c.condition).choose_spec.2.symm)

lemma orb_eq {W : Over S} (x : T ⟶ X) (u : W ⟶ T ⊗ G) (a : W ⟶ T) (b : W ⟶ X) :
    u ≫ orb G x = lift a b ↔ u ≫ fst T G = a ∧ (u ≫ snd T G) • (a ≫ x) = b := by
  rw [orb, comp_lift, ModObj.comp_smul]
  constructor
  · intro h
    have e := congrArg (· ≫ fst T X) h
    have d := congrArg (· ≫ snd T X) h
    simp only [lift_fst, lift_snd] at e d
    exact ⟨e,by rw [← e, Category.assoc]; exact d⟩
  · rintro ⟨e,d⟩
    rw [← Category.assoc,e,d]

lemma stabPB {R : Over S} (x : T ⟶ X) (a : R ⟶ T) (G : Over S) [GrpObj G] [ModObj G X] :
    let j := inc G (a ≫ x)
    IsPullback (lift (j ≫ fst R G ≫ a) (j ≫ snd R G)) (j ≫ fst R G)
      (orb G x) (lift a (a ≫ x)) := by
  intro j
  apply pbCriterion
  · rw [comp_lift (j ≫ fst R G), orb_eq]
    simpa only [lift_fst,lift_snd,Category.assoc,true_and] using fixes G (a ≫ x)
  · intro W u v h
    rw [comp_lift v,orb_eq] at h
    have e : (u ≫ snd T G) • (v ≫ a ≫ x) = v ≫ a ≫ x := by simpa using h.2
    refine ⟨intoStab v (u ≫ snd T G) e, ?_, ?_⟩
    · simp only [j,comp_lift,intoStab_inc_assoc,lift_fst_assoc,lift_snd,← h.1,lift_comp_fst_snd]
    · rw [← Category.assoc,intoStab_inc,lift_fst]
  · intro W l m h h'
    apply inc_ext
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc] using h'
    · simpa only [Category.assoc,lift_snd] using congrArg (· ≫ snd T G) h


/- After choosing a lift g of a point of the orbit, left multiplication by g identifies
the stabilizer of the extended point with the entire scheme fiber. -/
lemma translatedPB {R : Over S} (x : T ⟶ X) (a : R ⟶ T) (g : R ⟶ G) :
    let j := inc G (a ≫ x)
    let p := j ≫ fst R G
    IsPullback (lift (p ≫ a) ((p ≫ g) * (j ≫ snd R G))) p
      (orb G x) (lift a (g • (a ≫ x))) := by
  intro j p
  apply pbCriterion
  · rw [comp_lift p, orb_eq, lift_fst,lift_snd,ModObj.comp_smul,mul_smul,Category.assoc]
    exact ⟨rfl,congrArg ((p ≫ g) • ·) (by simpa [p,j] using fixes G (a ≫ x))⟩
  · intro W u v h
    rw [comp_lift v,orb_eq,ModObj.comp_smul, Category.assoc] at h
    have e : ((v ≫ g)⁻¹ * (u ≫ snd T G)) • (v ≫ a ≫ x) = v ≫ a ≫ x := by
      rw [mul_smul,h.2,inv_smul_smul]
    let l := intoStab v _ e
    have hl : l ≫ p = v := by unfold p; rw [← Category.assoc,intoStab_inc,lift_fst]
    refine ⟨l, ?_,hl⟩
    rw [comp_lift,MonObj.comp_mul,← Category.assoc,hl,← Category.assoc,hl,
      ← Category.assoc,intoStab_inc,lift_snd,mul_inv_cancel_left,← h.1,lift_comp_fst_snd]
  · intro W l m h h'
    apply inc_ext
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [p,Category.assoc] using h'
    · have e := congrArg (· ≫ snd T G) h
      simp only [comp_lift,lift_snd,MonObj.comp_mul,← Category.assoc l p,← Category.assoc m p,h',mul_right_inj] at e
      simpa only [Category.assoc] using e

lemma pbLeft {P A D E : Over S} {i : P ⟶ A} {p : P ⟶ D}
    {f : A ⟶ E} {g : D ⟶ E} (h : IsPullback i p f g) :
    IsPullback i.left p.left f.left g.left := h.map (Over.forget S)

lemma stabPB_id (G : Over S) [GrpObj G] [ModObj G X] (x : T ⟶ X) :
    IsPullback (inc G x).left (stabilizer G x).hom (orb G x).left (lift (𝟙 T) x).left := by
  have h := stabPB x (𝟙 T) G
  simp only [Category.id_comp,Category.comp_id,lift_comp_fst_snd] at h
  exact pbLeft h


section Dim
variable {F L : Type u} [Field F] [Field L] {A D P : Scheme.{u}}

lemma dimIso (e : P ≅ A) : topologicalKrullDim P = topologicalKrullDim A :=
  IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph

lemma dimField (f : A ⟶ Spec (.of F)) [LocallyOfFiniteType f] [QuasiCompact f]
    (a : Spec (.of L) ⟶ Spec (.of F)) :
    topologicalKrullDim ↑(pullback f a) = topologicalKrullDim A := by
  let b : CommRingCat.of F ⟶ CommRingCat.of L := Spec.preimage a
  letI : Algebra F L := b.hom.toAlgebra
  rw [← Spec.map_preimage a]
  exact Dimension.dimensionBaseChange F L f

lemma dimFiber (f : A ⟶ D) [LocallyOfFiniteType f] [QuasiCompact f]
    (a : Spec (.of L) ⟶ D) (t : Spec (.of L)) :
    topologicalKrullDim ↑(pullback f a) = topologicalKrullDim (f.fiber (a t)) := by
  have ht : t = IsLocalRing.closedPoint L := Subsingleton.elim _ _
  subst t
  let y := a (IsLocalRing.closedPoint L)
  let b := Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo a))
  let q := pullback.snd f (D.fromSpecResidueField y)
  have h := (IsPullback.of_hasPullback q b).paste_horiz
    (IsPullback.of_hasPullback f (D.fromSpecResidueField y))
  rw [show b ≫ D.fromSpecResidueField y = a from
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L D a] at h
  exact (dimIso h.isoPullback).symm.trans (dimField (F := D.residueField y) q b)

omit [IsAlgClosed K] in
lemma orbFiberDim {X : SchemeOver k} (G : SchemeOver k) [GrpObj G] [ModObj G X] (x : B ⟶ X)
    [LocallyOfFiniteType (orb G x).left] [QuasiCompact (orb G x).left]
    (z : (B ⊗ G).left) :
    topologicalKrullDim ((orb G x).left.fiber ((orb G x).left z)) =
      topologicalKrullDim (stabilizer G x).left := by
  let Y := (B ⊗ G).left
  let R : SchemeOver k := Over.mk (Y.fromSpecResidueField z ≫ (B ⊗ G).hom)
  let u : R ⟶ B ⊗ G := Over.homMk (Y.fromSpecResidueField z)
  let a := u ≫ fst B G
  let g := u ≫ snd B G
  have h := translatedPB x a g
  have e : lift a (g • (a ≫ x)) = u ≫ orb G x := by
    symm
    rw [orb_eq]
    exact ⟨rfl,rfl⟩
  rw [e] at h
  let t := IsLocalRing.closedPoint (Y.residueField z)
  have d := dimFiber (L := Y.residueField z) (orb G x).left (u ≫ orb G x).left t
  rw [Over.comp_left,Scheme.Hom.comp_apply,show u.left t = z from Y.fromSpecResidueField_apply z t] at d
  have d' := dimIso (pbLeft h).isoPullback
  have d'' := dimIso (pbLeft (stabPB x a G)).isoPullback
  have he : (lift a (a ≫ x)).left = a.left ≫ (lift (𝟙 B) x).left := by
    rw [← Over.comp_left,comp_lift,Category.comp_id]
  rw [he] at d''
  let p := (stabilizer G x).hom
  have hp := stabPB_id G x
  have hpb := (IsPullback.of_hasPullback p a.left).paste_horiz hp
  haveI : LocallyOfFiniteType p := MorphismProperty.of_isPullback
    (P := @LocallyOfFiniteType) hp inferInstance
  haveI : QuasiCompact p := MorphismProperty.of_isPullback
    (P := @QuasiCompact) hp inferInstance
  have hf : topologicalKrullDim ↑(pullback p a.left) = topologicalKrullDim (stabilizer G x).left := by
    exact dimField (F := K) (L := Y.residueField z) p a.left
  exact d.symm.trans (d'.symm.trans (d''.trans ((dimIso hpb.isoPullback).symm.trans hf)))
end Dim

open SchemeFoundations.ChowCycleSpecs
open private pointDim_add_fiber pointDim_residue_trdeg from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
section
variable {F : Type u} [Field F] {A D : Scheme.{u}}

lemma maxPoint (p : A ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p]
    (hn : Nonempty A) : ∃ x : A, pointDim x = topologicalKrullDim A := by
  obtain ⟨C,hC,_⟩ := Dimension.dimensionMaxComponent p hn
  let i := (Specs.SchemeComponentDimensions.componentIdeal A C).subschemeι
  have hi : Set.range i = C.val := (Dimension.componentStructure A C).2.2.1
  have hh := IsHomeomorph.topologicalKrullDim_eq _ i.isEmbedding.toHomeomorph.isHomeomorph
  rw [hi] at hh
  refine ⟨C.property.1.genericPoint,?_⟩
  rw [pointDim,C.property.1.isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents _ C.property)]
  exact (hC.trans hh).symm

lemma maxClosure (p : A ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p]
    {s : Set A} (hn : s.Nonempty) : ∃ y ∈ closure s,
      pointDim y = topologicalKrullDim (closure s) := by
  let I := Scheme.IdealSheafData.vanishingIdeal
    (X := A) ⟨closure s,isClosed_closure⟩
  let i := I.subschemeι
  have hi : range i = closure s := by
    rw [show i = I.subschemeι from rfl, Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
  obtain ⟨x,hx⟩ := maxPoint (i ≫ p) (by
    obtain ⟨_,hz⟩ := hn.closure
    rw [← hi] at hz
    exact ⟨hz.choose⟩)
  have hh := IsHomeomorph.topologicalKrullDim_eq _ i.isEmbedding.toHomeomorph.isHomeomorph
  rw [hi] at hh
  refine ⟨i x,hi ▸ Set.mem_range_self x,?_⟩
  rw [← hh,← hx,pointDim,pointDim,← image_singleton,i.isClosedEmbedding.closure_image_eq]
  exact (IsHomeomorph.topologicalKrullDim_eq _
    (i.isEmbedding.homeomorphImage _).isHomeomorph).symm


lemma pointAdd (p : D ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : A ⟶ D) [LocallyOfFiniteType f] [QuasiCompact f] (x : A) :
    pointDim x = pointDim (f x) + pointDim (f.asFiber x) := by
  let q := pullback.snd f (D.fromSpecResidueField (f x))
  obtain ⟨m,hm,_⟩ := pointDim_residue_trdeg p (f x)
  obtain ⟨n,hn,_⟩ := pointDim_residue_trdeg (k := D.residueField (f x)) q (f.asFiber x)
  exact (pointDim_add_fiber p f x hm hn).trans (by
    rw [Nat.cast_add]
    exact congrArg₂ (· + ·) hm.symm hn.symm)

/- Maximize the dimension of a point closure first in the image and then in the fiber.
The tower formula for transcendence degrees gives additivity at each point. -/
lemma dimConstantFiber (p : D ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : A ⟶ D) [LocallyOfFiniteType f] [QuasiCompact f] (hn : Nonempty A)
    (hl : IsLocallyClosed (range f)) {d : WithBot ℕ∞}
    (he : ∀ x, topologicalKrullDim (f.fiber (f x)) = d) :
    topologicalKrullDim (range f) + d = topologicalKrullDim A := by
  have hne : (range f).Nonempty := Set.range_nonempty _
  obtain ⟨hc,hb⟩ := smallerBoundary p hl hne (Subset.rfl : closure (range f) \ range f ⊆ _)
  apply le_antisymm
  · obtain ⟨y,hy,hd⟩ := maxClosure p hne
    have hym : y ∈ range f := by
      by_contra h
      have hcl : IsClosed (closure (range f) \ range f) := isOpen_compl_iff.mp hl.isOpen_coborder
      have hsub := closure_minimal (singleton_subset_iff.mpr (show y ∈ closure (range f) \ range f
        from ⟨hy,h⟩)) hcl
      exact (not_lt_of_ge (hd.trans hc).ge)
        ((IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans_lt hb)
    obtain ⟨w,rfl⟩ := hym
    let q := pullback.snd f (D.fromSpecResidueField (f w))
    obtain ⟨z,hz⟩ := maxPoint (F := D.residueField (f w)) q ⟨f.asFiber w⟩
    have hx : f (f.fiberι (f w) z) = f w := (f.fiberHomeo _ z).property
    have aux (y : D) (x : A) (h : f x = y) (z : f.fiber y) (h' : f.fiberι y z = x) :
        pointDim y + pointDim z ≤ topologicalKrullDim A := by
      subst y
      have e : z = f.asFiber x :=
        (f.fiberι _).isEmbedding.injective (h'.trans (f.fiberι_asFiber x).symm)
      rw [e,← pointAdd p f x]
      exact topologicalKrullDim_subspace_le _ _
    have zz : pointDim (X := f.fiber (f w)) z = d := hz.trans (he w)
    rw [← hd.trans hc,← zz]
    exact aux _ _ hx z rfl
  · obtain ⟨x,hx⟩ := maxPoint (f ≫ p) hn
    rw [← hx,pointAdd p f x,← hc,← he x]
    exact add_le_add (IsEmbedding.inclusion (closure_mono
      (singleton_subset_iff.mpr (Set.mem_range_self x : f x ∈ range f)))).isInducing.topologicalKrullDim_le
      (topologicalKrullDim_subspace_le _ _)
end

theorem orbitDimension : Specs.GeoVolumeTwo.GitOrbits.orbitDimension.{u} := by
  intro k _ _ G X _ hg _ _ K _ _ _ x
  obtain ⟨_,_,_,_⟩ := hg
  let T : SchemeOver k := Over.mk (fieldSpecMap k K)
  haveI : LocallyOfFiniteType (fst T G.X).left := by rw [Over.fst_left]; infer_instance
  haveI : QuasiCompact (fst T G.X).left := by rw [Over.fst_left]; infer_instance
  haveI : LocallyOfFiniteType (fst T X).left := by rw [Over.fst_left]; infer_instance
  haveI : QuasiCompact (fst T X).left := by rw [Over.fst_left]; infer_instance
  haveI := ftNoeth (K := K) (fst T G.X).left
  haveI : LocallyOfFiniteType ((orb G.X x).left ≫ (fst T X).left) := by
    rw [← Over.comp_left, orb, lift_fst]
    infer_instance
  haveI := locallyOfFiniteType_of_comp (orb G.X x).left (fst T X).left
  have hn : Nonempty (T ⊗ G.X).left :=
    ⟨(lift (𝟙 T) (1 : T ⟶ G.X)).left (IsLocalRing.closedPoint K)⟩
  exact (dimConstantFiber (F := K) (fst T X).left (orb G.X x).left hn (lc x)
    (orbFiberDim G.X x)).trans ((dimIso (pullbackSymmetry T.hom G.X.hom)).trans
      (Dimension.dimensionBaseChange k K G.X.hom))

section
variable {A D P : Scheme.{u}} {F : Type u} [Field F]
    {i : P ⟶ A} {p : P ⟶ Spec (.of F)} {f : A ⟶ D} {b : Spec (.of F) ⟶ D}
    [LocallyOfFiniteType f] [QuasiCompact f]

omit [QuasiCompact f] in
lemma openSingleton (sq : IsPullback i p f b) (z : P) (hz : f.QuasiFiniteAt (i z)) :
    IsOpen ({z} : Set P) := by
  let j := f.quasiFiniteLocus.ι
  let v := pullback.snd j i
  let u := pullback.fst j i
  have h := (IsPullback.of_hasPullback j i).paste_vert sq
  haveI : LocallyQuasiFinite (v ≫ p) := MorphismProperty.of_isPullback
    (P := @LocallyQuasiFinite) h inferInstance
  haveI := IsLocallyArtinian.of_locallyQuasiFinite (v ≫ p)
  let y : f.quasiFiniteLocus := ⟨i z,hz⟩
  obtain ⟨w,_,hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := i) y z rfl
  simpa only [image_singleton, show v w = z from hw] using v.isOpenEmbedding.isOpenMap _ (isOpen_discrete {w})

lemma qfOfSmall (sq : IsPullback i p f b) (z : P) (hd : topologicalKrullDim P ≤ 0) :
    f.QuasiFiniteAt (i z) := by
  let y := f (i z)
  have he : y = b (p z) := by
    change f (i z) = _
    rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply]
  have hd' : topologicalKrullDim (f.fiber y) ≤ 0 := by
    rw [he, ← dimFiber f b (p z), ← dimIso sq.isoPullback]
    exact hd
  haveI : IsLocallyNoetherian (f.fiber y) := by
    unfold Scheme.Hom.fiber
    exact LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f (D.fromSpecResidueField y))
  haveI : IsLocallyArtinian (f.fiber y) := .of_topologicalKrullDim_le_zero hd'
  rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber]
  exact isOpen_discrete _
end

def stabOne (G : Over S) [GrpObj G] [ModObj G X] (x : T ⟶ X) : T ⟶ stabObj G x :=
  intoStab (𝟙 T) 1 (one_smul _ _)

lemma stabOne_inc (G : Over S) [GrpObj G] [ModObj G X] (x : T ⟶ X) :
    stabOne G x ≫ inc G x = lift (𝟙 T) 1 := intoStab_inc _ _ _

def stabTr {x : T ⟶ X} (g : T ⟶ G) (h : g • x = x) : stabObj G x ⟶ stabObj G x :=
  let j := inc G x
  let p := j ≫ fst T G
  intoStab p ((p ≫ g) * (j ≫ snd T G)) (by
    have hf : (j ≫ snd T G) • (p ≫ x) = p ≫ x := by
      unfold p j; rw [Category.assoc,fixes]
    rw [mul_smul,hf,← ModObj.comp_smul,h])

lemma stabTr_inc {x : T ⟶ X} (g : T ⟶ G) (h : g • x = x) :
    stabTr g h ≫ inc G x = lift (inc G x ≫ fst T G)
      (((inc G x ≫ fst T G) ≫ g) * (inc G x ≫ snd T G)) :=
  by unfold stabTr; exact intoStab_inc _ _ _

lemma stabTr_comp {x : T ⟶ X} (g : T ⟶ G) (h : g • x = x) (h' : g⁻¹ • x = x) :
    stabTr g h ≫ stabTr g⁻¹ h' = 𝟙 _ := by
  apply inc_ext
  rw [Category.assoc,stabTr_inc,comp_lift,MonObj.comp_mul]
  simp only [← Category.assoc, stabTr_inc,lift_fst,lift_snd,GrpObj.comp_inv,
    inv_mul_cancel_left,Category.id_comp,lift_comp_fst_snd]


lemma trStabIso {x : T ⟶ X} (g : T ⟶ G) (h : g • x = x) :
    IsIso (stabTr g h).left := by
  have h' : g⁻¹ • x = x := by
    exact (congrArg (g⁻¹ • ·) h.symm).trans (inv_smul_smul _ _)
  have hr : stabTr g⁻¹ h' ≫ stabTr g h = 𝟙 _ := by
    simpa only [inv_inv] using stabTr_comp g⁻¹ h' (by rwa [inv_inv])
  exact ⟨(stabTr g⁻¹ h').left, congrArg Over.Hom.left (stabTr_comp g h h'),
    congrArg Over.Hom.left hr⟩

lemma stabTr_point {x : T ⟶ X} (l : T ⟶ stabObj G x)
    (hl : l ≫ inc G x ≫ fst T G = 𝟙 T) :
    ∃ (g : T ⟶ G) (h : g • x = x), stabOne G x ≫ stabTr g h = l := by
  let g := l ≫ inc G x ≫ snd T G
  have h : g • x = x := by
    have e := congrArg (l ≫ ·) (fixes G x)
    rw [ModObj.comp_smul,← Category.assoc (inc G x) (fst T G),
      ← Category.assoc l _ x,hl,Category.id_comp] at e
    exact e
  refine ⟨g,h,?_⟩
  apply inc_ext
  simp only [Category.assoc,stabTr_inc,comp_lift,MonObj.comp_mul,
    ← Category.assoc (stabOne G x) (inc G x),stabOne_inc,lift_fst,lift_snd,
    lift_fst_assoc,Category.id_comp,mul_one]
  rw [← hl]
  simp only [g,← Category.assoc,lift_comp_fst_snd]

/- An isolated identity gives isolated closed points by translation. The Jacobson property
then forces every point of the geometric stabilizer to be isolated. -/
lemma stabDimSmall {G X : SchemeOver k} [GrpObj G] [ModObj G X]
    (x : B ⟶ X) [LocallyOfFiniteType (stabilizer G x).hom] (t : (B).left)
    (ho : IsOpen {(stabOne G x).left t}) :
    schemeDimension (stabilizer G x).left ≤ 0 := by
  let P := (stabilizer G x).left
  let p : P ⟶ Spec (.of K) := (stabilizer G x).hom
  haveI : LocallyOfFiniteType p := ‹LocallyOfFiniteType (stabilizer G x).hom›
  haveI : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace p
  have h : ∀ z ∈ closedPoints P, IsOpen ({z} : Set P) := by
    intro z hz
    let q := pointOfClosedPoint p z hz
    have hq : q ≫ p = 𝟙 _ := pointOfClosedPoint_comp p z hz
    let l : B ⟶ stabObj G x := Over.homMk q (by
      change q ≫ p ≫ (B).hom = (B).hom
      rw [← Category.assoc,hq,Category.id_comp])
    obtain ⟨g,hg,he⟩ := stabTr_point (G := G) (x := x) l (Over.OverMorphism.ext hq)
    haveI := trStabIso g hg
    have e : (stabTr g hg).left ((stabOne G x).left t) = z := by
      rw [← Scheme.Hom.comp_apply,← Over.comp_left,he]
      exact pointOfClosedPoint_apply p z hz t
    change IsOpen ({z} : Set (stabObj G x).left)
    simpa only [image_singleton,e] using! (stabTr g hg).left.isOpenEmbedding.isOpenMap _ ho
  have hc : IsOpen (closedPoints P) := by
    rw [← (closedPoints P).biUnion_of_singleton]
    exact isOpen_biUnion h
  haveI : DiscreteTopology P := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro z
    apply h
    by_contra hn
    obtain ⟨_,ha,hb⟩ := nonempty_inter_closedPoints
      (show (closedPoints P)ᶜ.Nonempty from ⟨z,hn⟩) hc.isClosed_compl.isLocallyClosed
    exact ha hb
  exact topologicalKrullDim_zero_of_discreteTopology P

def stabGraph (G : Over S) [GrpObj G] [ModObj G X] (x : T ⟶ X) :
    stabObj G x ⟶ X ⊗ G :=
  lift (inc G x ≫ fst T G ≫ x) (inc G x ≫ snd T G)

/- The stabilizer is the fiber of (x,g) ↦ (x,g • x) over (x,x). -/
lemma graphPB (G : Over S) [GrpObj G] [ModObj G X] (x : T ⟶ X) :
    IsPullback (stabGraph G x).left (stabilizer G x).hom
      (orb G (𝟙 X)).left (lift x x).left := by
  have h := stabPB (𝟙 X) x G
  simp only [Category.comp_id] at h
  exact pbLeft h

lemma graphOne (G : Over S) [GrpObj G] [ModObj G X] (x : T ⟶ X) :
    stabOne G x ≫ stabGraph G x = x ≫ lift (𝟙 X) (1 : X ⟶ G) := by
  simp only [stabGraph,comp_lift,← Category.assoc,stabOne_inc,lift_fst,lift_snd,
    Category.id_comp,Category.comp_id,MonObj.comp_one]

theorem stabilizerLocus : Specs.GeoVolumeTwo.GitOrbits.stabilizerLocus.{u} := by
  intro k _ _ G X _ hg _ _
  obtain ⟨_,_,_,_⟩ := hg
  let f := (orb G.X (𝟙 X)).left
  let e := (lift (𝟙 X) (1 : X ⟶ G.X)).left
  haveI : LocallyOfFiniteType (fst X G.X).left := by rw [Over.fst_left]; infer_instance
  haveI : QuasiCompact (fst X G.X).left := by rw [Over.fst_left]; infer_instance
  haveI := ftNoeth ((fst X G.X).left ≫ X.hom)
  haveI : LocallyOfFiniteType (f ≫ (fst X X).left) := by
    unfold f
    rw [← Over.comp_left, orb, lift_fst]
    infer_instance
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f (fst X X).left
  haveI : QuasiCompact f := inferInstance
  have hopen : IsOpen {z | f.fiberDimensionAt z = 0} := by
    simp_rw [← SchemeFoundations.QuasiFiniteFiberTests.quasiFiniteAtIffFiberDimensionAtEqZero]
    exact f.isOpen_quasiFiniteAt
  refine ⟨(e ⁻¹' {z | f.fiberDimensionAt z = 0})ᶜ,
    (hopen.preimage e.continuous).isClosed_compl, ?_⟩
  intro K _ _ _ x t
  have sq := graphPB G.X x
  haveI : LocallyOfFiniteType (stabilizer G.X x).hom :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq ‹LocallyOfFiniteType f›
  let z := (stabOne G.X x).left t
  have hz : e (x.left t) = (stabGraph G.X x).left z := by
    unfold z e
    rw [← Scheme.Hom.comp_apply,← Over.comp_left,← graphOne,Over.comp_left,Scheme.Hom.comp_apply]
  change ¬ f.fiberDimensionAt (e (x.left t)) = 0 ↔ _
  rw [← SchemeFoundations.QuasiFiniteFiberTests.quasiFiniteAtIffFiberDimensionAtEqZero]
  rw [hz,← not_le]
  apply not_congr
  exact ⟨fun h => stabDimSmall x t (openSingleton (F := K) sq z h),
    qfOfSmall (F := K) sq z⟩

end GeoVolumeTwo.GitOrbits
